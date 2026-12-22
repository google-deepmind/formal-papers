module

public import PaperLib.Geometry.Convex.Transversal.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Range

import PaperLib.Geometry.Convex.MinkowskiCaratheodory

/-!
# Affine and Hyperplane Transversals, Consistent Separation, and Line-Projection Scalars

This module develops the foundational definitions and characterizations for affine transversals,
codimension-one inner-product hyperplanes, consistent convex separation, and Hilbert
line-projection closest scalars:

1. **Affine $k$-transversals, ordered line transversals, and inner-product hyperplanes**:
   over an arbitrary division ring `𝕜` and `𝕜`-module `E`, `AffineSubspace.IsTransversal` and
   `AffineSubspace.HasTransversal` capture $k$-dimensional affine subspaces meeting every member
   of a family `𝓕 : Set (Set E)` (with equivalence bridges over `ℝ` to the indexed-family
   predicates `Convex.IsAffineTransversal`, `Convex.HasAffineTransversal`,
   `Convex.HasLineTransversal`, and `Convex.HasHyperplaneTransversal` from
   `PaperLib.Geometry.Convex.Transversal.Basic`). Over `ℝ`,
   `AffineSubspace.IsOrderedLineTransversal` and `AffineSubspace.HasOrderedLineTransversal`
   formalize oriented line transversals to ordered triples `(A, B, C)`, together with
   strict-parameter and closed-segment characterizations under disjointness
   (`AffineSubspace.hasOrderedLineTransversal_iff_strict`,
   `AffineSubspace.hasOrderedLineTransversal_iff_segment`). Over `RCLike 𝕜`,
   `AffineSubspace.hyperplaneOfInner` constructs the affine hyperplane
   `{w : EuclideanSpace 𝕜 (Fin d) | inner 𝕜 u w = c}` of direction dimension `d - 1` for `u ≠ 0`.
2. **Consistent separation, Kirchberger reduction, and affine-dependence lifting**:
   for real vector spaces `E` and `F`, `Convex.SeparatesConsistently 𝓕 P` states that a finite
   family `𝓕 : Finset (Set E)` admits a point assignment `φ : ↥𝓕 → F` in `P` preserving convex-hull
   disjointness across all subfamily pairs. We establish its contrapositive intersection form
   (`Convex.separatesConsistently_iff_nonempty_inter`), automatic member nonemptiness
   (`Convex.SeparatesConsistently.nonempty_of_mem`), Kirchberger reduction to subfamily pairs of
   combined size at most `Module.finrank ℝ F + 2` (`Convex.separatesConsistently_iff_card_add_le`,
   `Convex.separatesConsistently_euclidean_iff_card_add_le`), and equivalence with real
   affine-dependence lifting for nonempty convex families
   (`Convex.separatesConsistently_iff_affine_dependence`).
3. **Hilbert line-projection closest-scalar map**:
   over `RCLike 𝕜` and an inner product space `H` over `𝕜` compatible with `ℝ`,
   `Convex.lineProjScalar` sends each `x : H` to the unique minimal-norm element of the compact
   `ℝ`-convex scalar image `(fun y ↦ inner 𝕜 x y) '' K`. We prove membership, norm minimality,
   uniqueness, the real variational inequality (`Convex.norm_sq_lineProjScalar_le_re`), the zero
   criterion (`Convex.lineProjScalar_eq_zero_iff`), oddness (`Convex.lineProjScalar_neg`),
   continuity (`Convex.continuous_lineProjScalar`), and compatibility with
   `Submodule.starProjection (𝕜 ∙ x)` for unit vectors `x`.

## Main declarations

- `AffineSubspace.IsTransversal`, `AffineSubspace.isTransversal_def`,
  `AffineSubspace.isTransversal_iff`, `AffineSubspace.isTransversal_iff_of_finite`,
  `AffineSubspace.isTransversal_empty_iff`, `AffineSubspace.IsTransversal.nonempty`,
  `AffineSubspace.IsTransversal.finite`, `AffineSubspace.IsTransversal.finrank`,
  `AffineSubspace.IsTransversal.inter_nonempty`, `AffineSubspace.IsTransversal.mono`,
  `AffineSubspace.IsTransversal.mono_sets`,
  `AffineSubspace.isTransversal_range_iff_isAffineTransversal`,
  `AffineSubspace.isTransversal_iff_isAffineTransversal`
- `AffineSubspace.HasTransversal`, `AffineSubspace.hasTransversal_def`,
  `AffineSubspace.hasTransversal_iff`, `AffineSubspace.HasTransversal.mono`,
  `AffineSubspace.hasTransversal_range_iff_hasAffineTransversal`,
  `AffineSubspace.hasTransversal_iff_hasAffineTransversal`,
  `AffineSubspace.hasTransversal_one_iff_hasLineTransversal`,
  `AffineSubspace.hasTransversal_finrank_sub_one_iff_hasHyperplaneTransversal`
- `AffineSubspace.IsOrderedLineTransversal`, `AffineSubspace.isOrderedLineTransversal_def`,
  `AffineSubspace.isOrderedLineTransversal_iff`,
  `AffineSubspace.IsOrderedLineTransversal.isTransversal`
- `AffineSubspace.HasOrderedLineTransversal`, `AffineSubspace.hasOrderedLineTransversal_def`,
  `AffineSubspace.hasOrderedLineTransversal_iff`,
  `AffineSubspace.hasOrderedLineTransversal_iff_strict`,
  `AffineSubspace.hasOrderedLineTransversal_iff_segment`
- `AffineSubspace.hyperplaneOfInner`, `AffineSubspace.hyperplaneOfInner_def`,
  `AffineSubspace.hyperplaneOfInner_nonempty`, `AffineSubspace.mem_hyperplaneOfInner_iff`,
  `AffineSubspace.coe_hyperplaneOfInner`, `AffineSubspace.finrank_direction_hyperplaneOfInner`,
  `AffineSubspace.hasTransversal_empty_hyperplane`
- `Convex.SeparatesConsistently`, `Convex.separatesConsistently_def`,
  `Convex.separatesConsistently_iff`, `Convex.SeparatesConsistently.mono_right`,
  `Convex.exists_separatesConsistently_iff`, `Convex.separatesConsistently_iff_nonempty_inter`,
  `Convex.SeparatesConsistently.nonempty_of_mem`,
  `Convex.separatesConsistently_iff_card_add_le`,
  `Convex.separatesConsistently_euclidean_iff_card_add_le`,
  `Convex.separatesConsistently_iff_affine_dependence`
- `Convex.lineProjScalar`, `Convex.lineProjScalar_mem`, `Convex.norm_lineProjScalar_le`,
  `Convex.lineProjScalar_unique`, `Convex.norm_sq_lineProjScalar_le_re`,
  `Convex.lineProjScalar_eq_zero_iff`, `Convex.lineProjScalar_eq_of_forall_inner_eq`,
  `Convex.lineProjScalar_neg`, `Convex.continuous_lineProjScalar`,
  `Convex.lineProjScalar_smul_mem_starProjection`,
  `Convex.norm_lineProjScalar_smul_le_of_mem_starProjection`

## References

* Daniel McGinnis, *A complex analogue of the Goodman-Pollack-Wenger theorem*, arXiv:2303.16467
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

/-! ### 1. Affine `k`-Transversals, Ordered Line Transversals, and Inner-Product Hyperplanes -/

namespace AffineSubspace

section IsTransversal

variable {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- An affine subspace `T` of a left `𝕜`-module `E` over a division ring `𝕜` is a
**`k`-transversal** to a collection `𝓕` of subsets of `E` if `T` is nonempty, its direction
subspace `T.direction` is finite-dimensional over `𝕜` of `𝕜`-dimension `k`, and `T` has nonempty
intersection with every member `A ∈ 𝓕`. -/
def IsTransversal (T : AffineSubspace 𝕜 E) (k : ℕ) (𝓕 : Set (Set E)) : Prop :=
  (T : Set E).Nonempty ∧ Module.Finite 𝕜 T.direction ∧ Module.finrank 𝕜 T.direction = k ∧
    ∀ A ∈ 𝓕, ((T : Set E) ∩ A).Nonempty

/-- Definitional unfolding of `AffineSubspace.IsTransversal`. -/
theorem isTransversal_def (T : AffineSubspace 𝕜 E) (k : ℕ) (𝓕 : Set (Set E)) :
    T.IsTransversal k 𝓕 =
      ((T : Set E).Nonempty ∧ Module.Finite 𝕜 T.direction ∧ Module.finrank 𝕜 T.direction = k ∧
        ∀ A ∈ 𝓕, ((T : Set E) ∩ A).Nonempty) := by rfl

/-- Characterization of `AffineSubspace.IsTransversal` in terms of nonemptiness, finite-dimensional
direction of `finrank` equal to `k`, and nonempty intersection with each member set. -/
@[simp, grind =]
theorem isTransversal_iff {T : AffineSubspace 𝕜 E} {k : ℕ} {𝓕 : Set (Set E)} :
    T.IsTransversal k 𝓕 ↔
      (T : Set E).Nonempty ∧ Module.Finite 𝕜 T.direction ∧ Module.finrank 𝕜 T.direction = k ∧
        ∀ A ∈ 𝓕, ((T : Set E) ∩ A).Nonempty := Iff.rfl

/-- In a finite-dimensional `𝕜`-module `E`, `Module.Finite 𝕜 T.direction` holds automatically, so
`T.IsTransversal k 𝓕` reduces to nonemptiness of `T`, `Module.finrank 𝕜 T.direction = k`, and
nonempty intersection with each member of `𝓕`. -/
theorem isTransversal_iff_of_finite [Module.Finite 𝕜 E] {T : AffineSubspace 𝕜 E} {k : ℕ}
    {𝓕 : Set (Set E)} :
    T.IsTransversal k 𝓕 ↔
      (T : Set E).Nonempty ∧ Module.finrank 𝕜 T.direction = k ∧
        ∀ A ∈ 𝓕, ((T : Set E) ∩ A).Nonempty := by
  simp [isTransversal_iff, (inferInstance : Module.Finite 𝕜 T.direction)]

/-- An affine subspace `T` is a `k`-transversal to the empty family if and only if `T` is nonempty
and `T.direction` is finite-dimensional over `𝕜` with `Module.finrank 𝕜 T.direction = k`. -/
theorem isTransversal_empty_iff {T : AffineSubspace 𝕜 E} {k : ℕ} :
    T.IsTransversal k (∅ : Set (Set E)) ↔
      (T : Set E).Nonempty ∧ Module.Finite 𝕜 T.direction ∧ Module.finrank 𝕜 T.direction = k := by
  simp

/-- Every `k`-transversal `T` is nonempty. -/
theorem IsTransversal.nonempty {T : AffineSubspace 𝕜 E} {k : ℕ} {𝓕 : Set (Set E)}
    (hT : T.IsTransversal k 𝓕) : (T : Set E).Nonempty :=
  hT.1

/-- The direction subspace of every `k`-transversal `T` is finite-dimensional over `𝕜`. -/
theorem IsTransversal.finite {T : AffineSubspace 𝕜 E} {k : ℕ} {𝓕 : Set (Set E)}
    (hT : T.IsTransversal k 𝓕) : Module.Finite 𝕜 T.direction :=
  hT.2.1

/-- The direction subspace of a `k`-transversal `T` has `𝕜`-dimension `k`. -/
theorem IsTransversal.finrank {T : AffineSubspace 𝕜 E} {k : ℕ} {𝓕 : Set (Set E)}
    (hT : T.IsTransversal k 𝓕) : Module.finrank 𝕜 T.direction = k :=
  hT.2.2.1

/-- Every `k`-transversal `T` to `𝓕` meets every member `A ∈ 𝓕`. -/
theorem IsTransversal.inter_nonempty {T : AffineSubspace 𝕜 E} {k : ℕ} {𝓕 : Set (Set E)}
    (hT : T.IsTransversal k 𝓕) {A : Set E} (hA : A ∈ 𝓕) : ((T : Set E) ∩ A).Nonempty :=
  hT.2.2.2 A hA

/-- Monotonicity of `AffineSubspace.IsTransversal` under restricting to a smaller family of
subsets `𝓕' ⊆ 𝓕`. -/
theorem IsTransversal.mono {T : AffineSubspace 𝕜 E} {k : ℕ} {𝓕 𝓕' : Set (Set E)}
    (hT : T.IsTransversal k 𝓕) (hsub : 𝓕' ⊆ 𝓕) : T.IsTransversal k 𝓕' :=
  ⟨hT.1, hT.2.1, hT.2.2.1, fun A hA ↦ hT.2.2.2 A (hsub hA)⟩

/-- Setwise monotonicity of `AffineSubspace.IsTransversal`: if every member `B ∈ 𝓕'` contains some
member `A ∈ 𝓕`, any `k`-transversal to `𝓕` is also a `k`-transversal to `𝓕'`. -/
theorem IsTransversal.mono_sets {T : AffineSubspace 𝕜 E} {k : ℕ} {𝓕 𝓕' : Set (Set E)}
    (hT : T.IsTransversal k 𝓕) (hsets : ∀ B ∈ 𝓕', ∃ A ∈ 𝓕, A ⊆ B) : T.IsTransversal k 𝓕' := by
  refine ⟨hT.1, hT.2.1, hT.2.2.1, fun B hB ↦ ?_⟩
  obtain ⟨A, hA, hAB⟩ := hsets B hB
  exact (hT.2.2.2 A hA).mono (Set.inter_subset_inter_right _ hAB)

end IsTransversal

section HasTransversal

/-- A family `𝓕` of subsets of `E` **admits a `k`-transversal** over `𝕜` if there exists an affine
subspace `T : AffineSubspace 𝕜 E` such that `T.IsTransversal k 𝓕`. -/
def HasTransversal (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (k : ℕ) (𝓕 : Set (Set E)) : Prop :=
  ∃ T : AffineSubspace 𝕜 E, T.IsTransversal k 𝓕

/-- Definitional unfolding of `AffineSubspace.HasTransversal`. -/
theorem hasTransversal_def (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (k : ℕ) (𝓕 : Set (Set E)) :
    HasTransversal 𝕜 k 𝓕 = ∃ T : AffineSubspace 𝕜 E, T.IsTransversal k 𝓕 := by rfl

/-- Existential characterization of `AffineSubspace.HasTransversal`. -/
@[simp, grind =]
theorem hasTransversal_iff {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {k : ℕ} {𝓕 : Set (Set E)} :
    HasTransversal 𝕜 k 𝓕 ↔ ∃ T : AffineSubspace 𝕜 E, T.IsTransversal k 𝓕 := Iff.rfl

/-- Monotonicity of `AffineSubspace.HasTransversal` under restricting to a subfamily `𝓕' ⊆ 𝓕`. -/
theorem HasTransversal.mono {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {k : ℕ} {𝓕 𝓕' : Set (Set E)} (h : HasTransversal 𝕜 k 𝓕) (hsub : 𝓕' ⊆ 𝓕) :
    HasTransversal 𝕜 k 𝓕' :=
  let ⟨T, hT⟩ := h; ⟨T, hT.mono hsub⟩

end HasTransversal

section RealIndexedBridges

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Over `ℝ`, `T.IsTransversal k (Set.range F)` for an indexed family `F : ι → Set E` agrees with
`Convex.IsAffineTransversal k F T`. -/
theorem isTransversal_range_iff_isAffineTransversal {ι : Type*} {k : ℕ} {F : ι → Set E}
    {T : AffineSubspace ℝ E} :
    T.IsTransversal k (Set.range F) ↔ Convex.IsAffineTransversal k F T := by
  simp only [isTransversal_iff, Convex.isAffineTransversal_iff, Set.forall_mem_range,
    Set.inter_comm (T : Set E)]

/-- Over `ℝ`, `T.IsTransversal k 𝓕` for a set family `𝓕 : Set (Set E)` agrees with
`Convex.IsAffineTransversal k (Subtype.val : ↥𝓕 → Set E) T`. -/
theorem isTransversal_iff_isAffineTransversal {k : ℕ} {𝓕 : Set (Set E)}
    {T : AffineSubspace ℝ E} :
    T.IsTransversal k 𝓕 ↔ Convex.IsAffineTransversal k (Subtype.val : ↥𝓕 → Set E) T := by
  rw [← isTransversal_range_iff_isAffineTransversal, Subtype.range_val]

/-- Over `ℝ`, `AffineSubspace.HasTransversal ℝ k (Set.range F)` agrees with
`Convex.HasAffineTransversal k F`. -/
theorem hasTransversal_range_iff_hasAffineTransversal {ι : Type*} {k : ℕ} {F : ι → Set E} :
    HasTransversal ℝ k (Set.range F) ↔ Convex.HasAffineTransversal k F := by
  simp only [hasTransversal_iff, Convex.hasAffineTransversal_def,
    isTransversal_range_iff_isAffineTransversal]

/-- Over `ℝ`, `AffineSubspace.HasTransversal ℝ k 𝓕` agrees with
`Convex.HasAffineTransversal k (Subtype.val : ↥𝓕 → Set E)`. -/
theorem hasTransversal_iff_hasAffineTransversal {k : ℕ} {𝓕 : Set (Set E)} :
    HasTransversal ℝ k 𝓕 ↔ Convex.HasAffineTransversal k (Subtype.val : ↥𝓕 → Set E) := by
  rw [← hasTransversal_range_iff_hasAffineTransversal, Subtype.range_val]

/-- Over `ℝ`, `AffineSubspace.HasTransversal ℝ 1 𝓕` agrees with
`Convex.HasLineTransversal (Subtype.val : ↥𝓕 → Set E)`. -/
theorem hasTransversal_one_iff_hasLineTransversal {𝓕 : Set (Set E)} :
    HasTransversal ℝ 1 𝓕 ↔ Convex.HasLineTransversal (Subtype.val : ↥𝓕 → Set E) := by
  rw [hasTransversal_iff_hasAffineTransversal, Convex.hasLineTransversal_def]

/-- Over a nontrivial finite-dimensional real vector space `E`,
`AffineSubspace.HasTransversal ℝ (Module.finrank ℝ E - 1) 𝓕` agrees with
`Convex.HasHyperplaneTransversal (Subtype.val : ↥𝓕 → Set E)`. -/
theorem hasTransversal_finrank_sub_one_iff_hasHyperplaneTransversal [FiniteDimensional ℝ E]
    [Nontrivial E] {𝓕 : Set (Set E)} :
    HasTransversal ℝ (Module.finrank ℝ E - 1) 𝓕 ↔
      Convex.HasHyperplaneTransversal (Subtype.val : ↥𝓕 → Set E) := by
  rw [hasTransversal_iff_hasAffineTransversal,
    Convex.hasHyperplaneTransversal_iff_hasAffineTransversal]

end RealIndexedBridges

section OrderedLineTransversal

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma finrank_direction_range_of_injective {γ : ℝ →ᵃ[ℝ] E} (hγ : Function.Injective γ) :
    Module.finrank ℝ γ.range.direction = 1 := by
  rw [γ.direction_range_eq_range_linear,
    LinearMap.finrank_range_of_inj (γ.linear_injective_iff.mpr hγ), Module.finrank_self]

/-- An affine subspace `T` of a real vector space `E` is an **ordered line transversal** to the
ordered triple `(A, B, C)` if `T` is the affine range of an injective `ℝ`-affine map
`γ : ℝ →ᵃ[ℝ] E` admitting parameters `t₁ ≤ t₂ ≤ t₃` with `γ t₁ ∈ A`, `γ t₂ ∈ B`, and
`γ t₃ ∈ C`. -/
def IsOrderedLineTransversal (T : AffineSubspace ℝ E) (A B C : Set E) : Prop :=
  ∃ γ : ℝ →ᵃ[ℝ] E, Function.Injective γ ∧ γ.range = T ∧
    ∃ t₁ t₂ t₃ : ℝ, t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ γ t₁ ∈ A ∧ γ t₂ ∈ B ∧ γ t₃ ∈ C

/-- Definitional unfolding of `AffineSubspace.IsOrderedLineTransversal`. -/
theorem isOrderedLineTransversal_def (T : AffineSubspace ℝ E) (A B C : Set E) :
    T.IsOrderedLineTransversal A B C =
      (∃ γ : ℝ →ᵃ[ℝ] E, Function.Injective γ ∧ γ.range = T ∧
        ∃ t₁ t₂ t₃ : ℝ, t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ γ t₁ ∈ A ∧ γ t₂ ∈ B ∧ γ t₃ ∈ C) := by
  rfl

/-- Characterization of `AffineSubspace.IsOrderedLineTransversal` via an injective `ℝ`-affine line
parametrization. -/
@[simp, grind =]
theorem isOrderedLineTransversal_iff {T : AffineSubspace ℝ E} {A B C : Set E} :
    T.IsOrderedLineTransversal A B C ↔
      ∃ γ : ℝ →ᵃ[ℝ] E, Function.Injective γ ∧ γ.range = T ∧
        ∃ t₁ t₂ t₃ : ℝ, t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ γ t₁ ∈ A ∧ γ t₂ ∈ B ∧ γ t₃ ∈ C :=
  Iff.rfl

/-- Every ordered line transversal `T` to `(A, B, C)` is a `1`-transversal to `{A, B, C}`. -/
theorem IsOrderedLineTransversal.isTransversal {T : AffineSubspace ℝ E} {A B C : Set E}
    (hT : T.IsOrderedLineTransversal A B C) :
    T.IsTransversal 1 ({A, B, C} : Set (Set E)) := by
  obtain ⟨γ, hγ, rfl, t₁, t₂, t₃, -, -, ht₁, ht₂, ht₃⟩ := hT
  have hfin : Module.Finite ℝ γ.range.direction := by
    rw [γ.direction_range_eq_range_linear]
    infer_instance
  refine ⟨⟨γ 0, γ.mem_range_self 0⟩, hfin, finrank_direction_range_of_injective hγ, ?_⟩
  rintro X (rfl | rfl | rfl)
  · exact ⟨γ t₁, γ.mem_range_self t₁, ht₁⟩
  · exact ⟨γ t₂, γ.mem_range_self t₂, ht₂⟩
  · exact ⟨γ t₃, γ.mem_range_self t₃, ht₃⟩

/-- An ordered triple `(A, B, C)` of subsets of a real vector space `E` **admits an ordered line
transversal** if there exists an affine subspace `T : AffineSubspace ℝ E` that is an ordered line
transversal to `(A, B, C)`. -/
def HasOrderedLineTransversal (A B C : Set E) : Prop :=
  ∃ T : AffineSubspace ℝ E, T.IsOrderedLineTransversal A B C

/-- Definitional unfolding of `AffineSubspace.HasOrderedLineTransversal`. -/
theorem hasOrderedLineTransversal_def (A B C : Set E) :
    HasOrderedLineTransversal A B C =
      ∃ T : AffineSubspace ℝ E, T.IsOrderedLineTransversal A B C := by
  rfl

/-- Existential characterization of `AffineSubspace.HasOrderedLineTransversal`. -/
@[simp, grind =]
theorem hasOrderedLineTransversal_iff {A B C : Set E} :
    HasOrderedLineTransversal A B C ↔
      ∃ T : AffineSubspace ℝ E, T.IsOrderedLineTransversal A B C :=
  Iff.rfl

/-- When `A` is disjoint from `B` and `B` is disjoint from `C`, the triple `(A, B, C)` admits an
ordered line transversal if and only if there exist an injective `ℝ`-affine map `γ : ℝ →ᵃ[ℝ] E`
and strictly ordered parameters `t₁ < t₂ < t₃` with `γ t₁ ∈ A`, `γ t₂ ∈ B`, and `γ t₃ ∈ C`. -/
theorem hasOrderedLineTransversal_iff_strict {A B C : Set E}
    (hAB : Disjoint A B) (hBC : Disjoint B C) :
    HasOrderedLineTransversal A B C ↔
      ∃ γ : ℝ →ᵃ[ℝ] E, Function.Injective γ ∧
        ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ γ t₁ ∈ A ∧ γ t₂ ∈ B ∧ γ t₃ ∈ C := by
  constructor
  · rintro ⟨_, γ, hγ, rfl, t₁, t₂, t₃, h12, h23, ht₁, ht₂, ht₃⟩
    have h12' : t₁ < t₂ := h12.lt_of_ne fun heq ↦
      Set.disjoint_left.mp hAB ht₁ (heq ▸ ht₂)
    have h23' : t₂ < t₃ := h23.lt_of_ne fun heq ↦
      Set.disjoint_left.mp hBC ht₂ (heq ▸ ht₃)
    exact ⟨γ, hγ, t₁, t₂, t₃, h12', h23', ht₁, ht₂, ht₃⟩
  · rintro ⟨γ, hγ, t₁, t₂, t₃, h12, h23, ht₁, ht₂, ht₃⟩
    exact ⟨γ.range, γ, hγ, rfl, t₁, t₂, t₃, h12.le, h23.le, ht₁, ht₂, ht₃⟩

/-- When `A` and `C` are disjoint, the triple `(A, B, C)` admits an ordered line transversal if
and only if there exist a `1`-dimensional affine subspace `T` of `E` and points `p₁ ∈ T ∩ A`,
`p₂ ∈ T ∩ B`, and `p₃ ∈ T ∩ C` such that `p₂ ∈ segment ℝ p₁ p₃`. -/
theorem hasOrderedLineTransversal_iff_segment {A B C : Set E} (hAC : Disjoint A C) :
    HasOrderedLineTransversal A B C ↔
      ∃ T : AffineSubspace ℝ E, Module.finrank ℝ T.direction = 1 ∧
        ∃ p₁ ∈ (T : Set E) ∩ A, ∃ p₂ ∈ (T : Set E) ∩ B, ∃ p₃ ∈ (T : Set E) ∩ C,
          p₂ ∈ segment ℝ p₁ p₃ := by
  constructor
  · rintro ⟨_, γ, hγ, rfl, t₁, t₂, t₃, h12, h23, ht₁, ht₂, ht₃⟩
    refine ⟨γ.range, finrank_direction_range_of_injective hγ,
      γ t₁, ⟨γ.mem_range_self t₁, ht₁⟩,
      γ t₂, ⟨γ.mem_range_self t₂, ht₂⟩,
      γ t₃, ⟨γ.mem_range_self t₃, ht₃⟩, ?_⟩
    rw [← _root_.image_segment ℝ γ t₁ t₃, segment_eq_Icc (h12.trans h23)]
    exact ⟨t₂, ⟨h12, h23⟩, rfl⟩
  · rintro ⟨T, hdim, p₁, ⟨hp₁T, hp₁A⟩, p₂, ⟨-, hp₂B⟩, p₃, ⟨hp₃T, hp₃C⟩, hp₂_seg⟩
    have hp₁₃ : p₁ ≠ p₃ := fun heq ↦ Set.disjoint_left.mp hAC hp₁A (heq ▸ hp₃C)
    let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p₁ p₃
    have hγ_inj : Function.Injective γ := AffineMap.lineMap_injective ℝ hp₁₃
    have hγ_le : γ.range ≤ T := by
      rintro _ ⟨t, rfl⟩
      exact AffineMap.lineMap_mem t hp₁T hp₃T
    have hT_fin : FiniteDimensional ℝ T.direction :=
      FiniteDimensional.of_finrank_pos (by omega)
    have hdir_eq : γ.range.direction = T.direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hγ_le)
        ((finrank_direction_range_of_injective hγ_inj).trans hdim.symm)
    have hrange_eq : γ.range = T :=
      AffineSubspace.ext_of_direction_eq hdir_eq
        ⟨p₁, ⟨0, AffineMap.lineMap_apply_zero p₁ p₃⟩, hp₁T⟩
    rw [segment_eq_image_lineMap] at hp₂_seg
    obtain ⟨t₂, ⟨ht₂0, ht₂1⟩, rfl⟩ := hp₂_seg
    refine ⟨T, γ, hγ_inj, hrange_eq, 0, t₂, 1, ht₂0, ht₂1, ?_, hp₂B, ?_⟩
    · simpa [γ] using hp₁A
    · simpa [γ] using hp₃C

end OrderedLineTransversal

section HyperplaneOfInner

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- The affine hyperplane `{w : EuclideanSpace 𝕜 (Fin d) | inner 𝕜 u w = c}` (for `u ≠ 0`),
constructed as the translate of `LinearMap.ker (innerSL 𝕜 u).toLinearMap` through the basepoint
`(c / inner 𝕜 u u) • u`. -/
noncomputable def hyperplaneOfInner (u : EuclideanSpace 𝕜 (Fin d)) (c : 𝕜) :
    AffineSubspace 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
  AffineSubspace.mk' ((c / inner 𝕜 u u) • u) (LinearMap.ker (innerSL 𝕜 u).toLinearMap)

/-- Definitional unfolding of `AffineSubspace.hyperplaneOfInner`. -/
theorem hyperplaneOfInner_def (u : EuclideanSpace 𝕜 (Fin d)) (c : 𝕜) :
    hyperplaneOfInner u c =
      AffineSubspace.mk' ((c / inner 𝕜 u u) • u) (LinearMap.ker (innerSL 𝕜 u).toLinearMap) := by
  rfl

/-- For a nonzero normal vector `u ≠ 0`, a point `w` belongs to
`AffineSubspace.hyperplaneOfInner u c` if and only if `inner 𝕜 u w = c`. -/
@[simp, grind =]
theorem mem_hyperplaneOfInner_iff {u : EuclideanSpace 𝕜 (Fin d)} (hu : u ≠ 0) {c : 𝕜}
    {w : EuclideanSpace 𝕜 (Fin d)} :
    w ∈ hyperplaneOfInner u c ↔ inner 𝕜 u w = c := by
  have huu : inner 𝕜 u u ≠ 0 := inner_self_ne_zero.mpr hu
  rw [hyperplaneOfInner_def, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right, inner_smul_right,
    div_mul_cancel₀ c huu, sub_eq_zero]

/-- For a nonzero normal vector `u ≠ 0`, the carrier set of `AffineSubspace.hyperplaneOfInner u c`
is the inner-product level set `{w | inner 𝕜 u w = c}`. -/
theorem coe_hyperplaneOfInner {u : EuclideanSpace 𝕜 (Fin d)} (hu : u ≠ 0) (c : 𝕜) :
    (hyperplaneOfInner u c : Set (EuclideanSpace 𝕜 (Fin d))) = {w | inner 𝕜 u w = c} := by
  ext w
  simp [hu]

/-- For any nonzero vector `u : EuclideanSpace 𝕜 (Fin d)` (`u ≠ 0`) and scalar `c : 𝕜`, the
direction subspace of `AffineSubspace.hyperplaneOfInner u c` has `𝕜`-dimension `d - 1`. -/
theorem finrank_direction_hyperplaneOfInner {u : EuclideanSpace 𝕜 (Fin d)} (hu : u ≠ 0) (c : 𝕜) :
    Module.finrank 𝕜 (hyperplaneOfInner u c).direction = d - 1 := by
  rw [hyperplaneOfInner_def, AffineSubspace.direction_mk']
  let φ : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] 𝕜 := (innerSL 𝕜 u).toLinearMap
  have huu : inner 𝕜 u u ≠ 0 := inner_self_ne_zero.mpr hu
  have hsurj : Function.Surjective φ := fun s ↦
    ⟨(s / inner 𝕜 u u) • u, by
      change inner 𝕜 u ((s / inner 𝕜 u u) • u) = s
      rw [inner_smul_right, div_mul_cancel₀ s huu]⟩
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrn
  change Module.finrank 𝕜 (LinearMap.ker φ) = d - 1
  omega

/-- Every inner-product hyperplane `AffineSubspace.hyperplaneOfInner u c` is nonempty
(containing `(c / inner 𝕜 u u) • u`). -/
theorem hyperplaneOfInner_nonempty (u : EuclideanSpace 𝕜 (Fin d)) (c : 𝕜) :
    (hyperplaneOfInner u c : Set (EuclideanSpace 𝕜 (Fin d))).Nonempty :=
  ⟨(c / inner 𝕜 u u) • u, AffineSubspace.self_mem_mk' _ _⟩

/-- For `1 ≤ d`, the empty family of subsets of `EuclideanSpace 𝕜 (Fin d)` admits a
`(d - 1)`-transversal over `𝕜`. -/
theorem hasTransversal_empty_hyperplane (hd : 1 ≤ d) :
    HasTransversal 𝕜 (d - 1) (∅ : Set (Set (EuclideanSpace 𝕜 (Fin d)))) := by
  let u : EuclideanSpace 𝕜 (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu : u ≠ 0 := by
    intro h0
    have h1 : u ⟨0, hd⟩ = 0 := by simp [h0]
    simp [u] at h1
  exact ⟨hyperplaneOfInner u 0,
    isTransversal_empty_iff.mpr
      ⟨hyperplaneOfInner_nonempty u 0, inferInstance, finrank_direction_hyperplaneOfInner hu 0⟩⟩

end HyperplaneOfInner

end AffineSubspace

/-! ### 2. Consistent Separation, Kirchberger Reduction, and Affine Dependences -/

namespace Convex

section SeparatesConsistently

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A finite family `𝓕 : Finset (Set E)` of subsets of a real vector space `E` **separates
consistently** with a target subset `P ⊆ F` of a real vector space `F` if there exists a map
`φ : ↥𝓕 → F` taking values in `P` such that whenever two subfamilies `𝓕₁, 𝓕₂ ⊆ 𝓕` have disjoint
convex hulls of their unions in `E`, their images under `φ` have disjoint convex hulls in `F`. -/
def SeparatesConsistently (𝓕 : Finset (Set E)) (P : Set F) : Prop :=
  ∃ φ : ↥𝓕 → F, (∀ A, φ A ∈ P) ∧
    ∀ 𝓕₁ 𝓕₂ : Finset ↥𝓕,
      Disjoint (convexHull ℝ (⋃ A ∈ 𝓕₁, (A : Set E)))
        (convexHull ℝ (⋃ B ∈ 𝓕₂, (B : Set E))) →
      Disjoint (convexHull ℝ (φ '' (𝓕₁ : Set ↥𝓕)))
        (convexHull ℝ (φ '' (𝓕₂ : Set ↥𝓕)))

/-- Definitional unfolding of `Convex.SeparatesConsistently`. -/
theorem separatesConsistently_def (𝓕 : Finset (Set E)) (P : Set F) :
    SeparatesConsistently 𝓕 P =
      (∃ φ : ↥𝓕 → F, (∀ A, φ A ∈ P) ∧
        ∀ 𝓕₁ 𝓕₂ : Finset ↥𝓕,
          Disjoint (convexHull ℝ (⋃ A ∈ 𝓕₁, (A : Set E)))
            (convexHull ℝ (⋃ B ∈ 𝓕₂, (B : Set E))) →
          Disjoint (convexHull ℝ (φ '' (𝓕₁ : Set ↥𝓕)))
            (convexHull ℝ (φ '' (𝓕₂ : Set ↥𝓕)))) := by
  rfl

/-- Characterization of `Convex.SeparatesConsistently` via preservation of disjointness of convex
hulls across subfamily pairs. -/
theorem separatesConsistently_iff {𝓕 : Finset (Set E)} {P : Set F} :
    SeparatesConsistently 𝓕 P ↔
      ∃ φ : ↥𝓕 → F, (∀ A, φ A ∈ P) ∧
        ∀ 𝓕₁ 𝓕₂ : Finset ↥𝓕,
          Disjoint (convexHull ℝ (⋃ A ∈ 𝓕₁, (A : Set E)))
            (convexHull ℝ (⋃ B ∈ 𝓕₂, (B : Set E))) →
          Disjoint (convexHull ℝ (φ '' (𝓕₁ : Set ↥𝓕)))
            (convexHull ℝ (φ '' (𝓕₂ : Set ↥𝓕))) :=
  Iff.rfl

/-- Monotonicity of `Convex.SeparatesConsistently` in the target set `P ⊆ Q`. -/
theorem SeparatesConsistently.mono_right {𝓕 : Finset (Set E)} {P Q : Set F}
    (h : SeparatesConsistently 𝓕 P) (hPQ : P ⊆ Q) :
    SeparatesConsistently 𝓕 Q := by
  obtain ⟨φ, hφP, hdisj⟩ := h
  exact ⟨φ, fun A ↦ hPQ (hφP A), hdisj⟩

/-- A finite family `𝓕` separates consistently with some subset `P : Set F` if and only if it
separates consistently with `Set.univ : Set F`. -/
@[simp, grind =]
theorem exists_separatesConsistently_iff {𝓕 : Finset (Set E)} :
    (∃ P : Set F, SeparatesConsistently 𝓕 P) ↔ SeparatesConsistently 𝓕 (Set.univ : Set F) :=
  ⟨fun ⟨_, h⟩ ↦ h.mono_right (Set.subset_univ _), fun h ↦ ⟨Set.univ, h⟩⟩

/-- Contrapositive characterization of `Convex.SeparatesConsistently`: `𝓕` separates consistently
with `P` if and only if there exists `φ : ↥𝓕 → F` landing in `P` such that nonempty intersection
of the convex hulls of `φ '' 𝓕₁` and `φ '' 𝓕₂` implies nonempty intersection of the convex hulls
of the unions of `𝓕₁` and `𝓕₂` in `E`. -/
theorem separatesConsistently_iff_nonempty_inter {𝓕 : Finset (Set E)} {P : Set F} :
    SeparatesConsistently 𝓕 P ↔
      ∃ φ : ↥𝓕 → F, (∀ A, φ A ∈ P) ∧
        ∀ 𝓕₁ 𝓕₂ : Finset ↥𝓕,
          (convexHull ℝ (φ '' (𝓕₁ : Set ↥𝓕)) ∩
            convexHull ℝ (φ '' (𝓕₂ : Set ↥𝓕))).Nonempty →
          (convexHull ℝ (⋃ A ∈ 𝓕₁, (A : Set E)) ∩
            convexHull ℝ (⋃ B ∈ 𝓕₂, (B : Set E))).Nonempty := by
  rw [separatesConsistently_iff]
  refine exists_congr fun φ ↦ and_congr_right fun _ ↦
    forall₂_congr fun 𝓕₁ 𝓕₂ ↦ ?_
  simp only [← Set.not_disjoint_iff_nonempty_inter, not_imp_not]

/-- Every member set `A ∈ 𝓕` of a family `𝓕` that separates consistently with `P` is nonempty. -/
theorem SeparatesConsistently.nonempty_of_mem {𝓕 : Finset (Set E)} {P : Set F}
    (h : SeparatesConsistently 𝓕 P) {A : Set E} (hA : A ∈ 𝓕) :
    A.Nonempty := by
  obtain ⟨φ, -, hne⟩ := separatesConsistently_iff_nonempty_inter.mp h
  let a : ↥𝓕 := ⟨A, hA⟩
  have hφ_mem : φ a ∈ convexHull ℝ (φ '' (({a} : Finset ↥𝓕) : Set ↥𝓕)) :=
    subset_convexHull ℝ _ ⟨a, by simp, rfl⟩
  obtain ⟨x, hx, -⟩ := hne {a} {a} ⟨φ a, hφ_mem, hφ_mem⟩
  have hxA : x ∈ convexHull ℝ A := by
    simpa only [Finset.mem_singleton, iUnion_iUnion_eq_left] using hx
  exact convexHull_nonempty_iff.mp ⟨x, hxA⟩

private lemma exists_subfinset_image_eq {α β : Type*} {𝓕₀ : Finset α}
    {φ : α → β} {S₀ : Finset β} (hS₀ : (S₀ : Set β) ⊆ φ '' (𝓕₀ : Set α)) :
    ∃ 𝓖 ⊆ 𝓕₀, 𝓖.card ≤ S₀.card ∧ φ '' (𝓖 : Set α) = (S₀ : Set β) := by
  classical
  choose f hf_mem hf_eq using fun u : S₀ ↦ by simpa using hS₀ u.property
  refine ⟨S₀.attach.image f, fun x hx ↦ ?_, Finset.card_image_le.trans (by simp),
    Subset.antisymm ?_ fun y hy ↦
      ⟨f ⟨y, hy⟩, Finset.mem_image_of_mem f (Finset.mem_attach _ ⟨y, hy⟩), hf_eq ⟨y, hy⟩⟩⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem u
  · rintro _ ⟨x, hx, rfl⟩; obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx; exact hf_eq u ▸ u.property

/-- **Kirchberger Reduction for Consistent Separation**: when `F` is finite-dimensional over `ℝ`,
`Convex.SeparatesConsistently 𝓕 P` holds if and only if there exists `φ : ↥𝓕 → F` landing in `P`
that preserves convex-hull disjointness for all subfamily pairs `𝓕₁, 𝓕₂ ⊆ 𝓕` satisfying
`𝓕₁.card + 𝓕₂.card ≤ Module.finrank ℝ F + 2`. -/
theorem separatesConsistently_iff_card_add_le [FiniteDimensional ℝ F]
    {𝓕 : Finset (Set E)} {P : Set F} :
    SeparatesConsistently 𝓕 P ↔
      ∃ φ : ↥𝓕 → F, (∀ A, φ A ∈ P) ∧
        ∀ 𝓕₁ 𝓕₂ : Finset ↥𝓕, 𝓕₁.card + 𝓕₂.card ≤ Module.finrank ℝ F + 2 →
          Disjoint (convexHull ℝ (⋃ A ∈ 𝓕₁, (A : Set E)))
            (convexHull ℝ (⋃ B ∈ 𝓕₂, (B : Set E))) →
          Disjoint (convexHull ℝ (φ '' (𝓕₁ : Set ↥𝓕)))
            (convexHull ℝ (φ '' (𝓕₂ : Set ↥𝓕))) := by
  refine ⟨fun ⟨φ, hφP, hdisj⟩ ↦ ⟨φ, hφP, fun 𝓕₁ 𝓕₂ _ ↦ hdisj 𝓕₁ 𝓕₂⟩, ?_⟩
  rintro ⟨φ, hφP, hcard⟩
  refine ⟨φ, hφP, fun 𝓕₁ 𝓕₂ hdisj ↦ kirchberger_disjoint_convexHull.mpr ?_⟩
  intro A₀ B₀ hA₀ hB₀ hAB_card
  obtain ⟨𝓖₁, h𝓖₁_sub, h𝓖₁_card, h𝓖₁_img⟩ := exists_subfinset_image_eq hA₀
  obtain ⟨𝓖₂, h𝓖₂_sub, h𝓖₂_card, h𝓖₂_img⟩ := exists_subfinset_image_eq hB₀
  have hdisj' : Disjoint (convexHull ℝ (⋃ A ∈ 𝓖₁, (A : Set E)))
      (convexHull ℝ (⋃ B ∈ 𝓖₂, (B : Set E))) :=
    hdisj.mono
      (convexHull_mono (biUnion_mono h𝓖₁_sub fun _ _ ↦ Subset.rfl))
      (convexHull_mono (biUnion_mono h𝓖₂_sub fun _ _ ↦ Subset.rfl))
  simpa only [h𝓖₁_img, h𝓖₂_img] using hcard 𝓖₁ 𝓖₂ (by omega) hdisj'

/-- Euclidean specialization of `Convex.separatesConsistently_iff_card_add_le` for target space
`EuclideanSpace ℝ (Fin k)`: `Convex.SeparatesConsistently 𝓕 P` holds if and only if disjointness
of convex hulls is preserved for all subfamily pairs `𝓕₁, 𝓕₂ ⊆ 𝓕` with
`𝓕₁.card + 𝓕₂.card ≤ k + 2`. -/
theorem separatesConsistently_euclidean_iff_card_add_le {k : ℕ}
    {𝓕 : Finset (Set E)} {P : Set (EuclideanSpace ℝ (Fin k))} :
    SeparatesConsistently 𝓕 P ↔
      ∃ φ : ↥𝓕 → EuclideanSpace ℝ (Fin k), (∀ A, φ A ∈ P) ∧
        ∀ 𝓕₁ 𝓕₂ : Finset ↥𝓕, 𝓕₁.card + 𝓕₂.card ≤ k + 2 →
          Disjoint (convexHull ℝ (⋃ A ∈ 𝓕₁, (A : Set E)))
            (convexHull ℝ (⋃ B ∈ 𝓕₂, (B : Set E))) →
          Disjoint (convexHull ℝ (φ '' (𝓕₁ : Set ↥𝓕)))
            (convexHull ℝ (φ '' (𝓕₂ : Set ↥𝓕))) := by
  simpa only [finrank_euclideanSpace_fin] using
    (separatesConsistently_iff_card_add_le (𝓕 := 𝓕) (P := P))

private lemma exists_weights_of_mem_convexHull_biUnion {𝓕 : Finset (Set E)}
    (h𝓕_conv : ∀ A ∈ 𝓕, Convex ℝ A) (h𝓕_ne : ∀ A ∈ 𝓕, A.Nonempty)
    {𝓖 : Finset ↥𝓕} {x : E} (hx : x ∈ convexHull ℝ (⋃ A ∈ 𝓖, (A : Set E))) :
    ∃ (w : ↥𝓕 → ℝ) (q : ↥𝓕 → E),
      (∀ A ∈ 𝓖, 0 ≤ w A) ∧ ∑ A ∈ 𝓖, w A = 1 ∧
      (∀ A ∈ 𝓖, q A ∈ (A : Set E)) ∧ ∑ A ∈ 𝓖, w A • q A = x := by
  classical
  choose q₀ hq₀ using fun A : ↥𝓕 ↦ h𝓕_ne A.val A.property
  let C : Set E := {z | ∃ (w : ↥𝓕 → ℝ) (q : ↥𝓕 → E),
    (∀ A ∈ 𝓖, 0 ≤ w A) ∧ ∑ A ∈ 𝓖, w A = 1 ∧
    (∀ A ∈ 𝓖, q A ∈ (A : Set E)) ∧ ∑ A ∈ 𝓖, w A • q A = z}
  suffices hsub : convexHull ℝ (⋃ A ∈ 𝓖, (A : Set E)) ⊆ C from hsub hx
  refine convexHull_min ?_ ?_
  · intro z hz
    obtain ⟨A₀, hA₀, hzA₀⟩ := mem_iUnion₂.mp hz
    refine ⟨fun A ↦ if A = A₀ then 1 else 0, fun A ↦ if A = A₀ then z else q₀ A,
      fun A _ ↦ by dsimp only; split_ifs <;> norm_num, by simp [hA₀],
      fun A _ ↦ by dsimp only; split_ifs with h; exacts [h ▸ hzA₀, hq₀ A], ?_⟩
    have hcongr : ∑ A ∈ 𝓖, (if A = A₀ then (1 : ℝ) else 0) • (if A = A₀ then z else q₀ A) =
        ∑ A ∈ 𝓖, if A = A₀ then z else 0 :=
      Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> simp
    rw [hcongr]
    simp [hA₀]
  · rintro z₁ ⟨w₁, q₁, hw₁_nn, hw₁_sum, hq₁_mem, rfl⟩
      z₂ ⟨w₂, q₂, hw₂_nn, hw₂_sum, hq₂_mem, rfl⟩ α β hα hβ hαβ
    let w : ↥𝓕 → ℝ := fun A ↦ α * w₁ A + β * w₂ A
    let q : ↥𝓕 → E := fun A ↦
      if w A = 0 then q₁ A else ((α * w₁ A) / w A) • q₁ A + ((β * w₂ A) / w A) • q₂ A
    refine ⟨w, q, fun A hA ↦ add_nonneg (mul_nonneg hα (hw₁_nn A hA)) (mul_nonneg hβ (hw₂_nn A hA)),
      ?_, fun A hA ↦ ?_, ?_⟩
    · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, hαβ]
    · simp only [q]
      split_ifs with hw0
      · exact hq₁_mem A hA
      · have hw_pos : 0 < w A := lt_of_le_of_ne
          (add_nonneg (mul_nonneg hα (hw₁_nn A hA)) (mul_nonneg hβ (hw₂_nn A hA)))
          (Ne.symm hw0)
        exact h𝓕_conv A.val A.property (hq₁_mem A hA) (hq₂_mem A hA)
          (div_nonneg (mul_nonneg hα (hw₁_nn A hA)) hw_pos.le)
          (div_nonneg (mul_nonneg hβ (hw₂_nn A hA)) hw_pos.le)
          (by rw [← add_div, div_self hw0])
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      simp only [q]
      split_ifs with hw0
      · have h1 : α * w₁ A = 0 := by
          linarith [mul_nonneg hα (hw₁_nn A hA), mul_nonneg hβ (hw₂_nn A hA)]
        have h2 : β * w₂ A = 0 := by linarith
        simp [hw0, smul_smul, h1, h2]
      · simp only [smul_add, smul_smul, mul_div_cancel₀ _ hw0]

private lemma exists_weights_of_mem_convexHull_image {α : Type*} {𝓖 : Finset α} {φ : α → F}
    {q : F} (hq : q ∈ convexHull ℝ (φ '' (𝓖 : Set α))) :
    ∃ u : α → ℝ, (∀ A ∈ 𝓖, 0 ≤ u A) ∧ ∑ A ∈ 𝓖, u A = 1 ∧ ∑ A ∈ 𝓖, u A • φ A = q := by
  classical
  let C : Set F := {z | ∃ u : α → ℝ,
    (∀ A ∈ 𝓖, 0 ≤ u A) ∧ ∑ A ∈ 𝓖, u A = 1 ∧ ∑ A ∈ 𝓖, u A • φ A = z}
  suffices hsub : convexHull ℝ (φ '' (𝓖 : Set α)) ⊆ C from hsub hq
  refine convexHull_min ?_ ?_
  · rintro _ ⟨A₀, hA₀, rfl⟩
    exact ⟨fun A ↦ if A = A₀ then 1 else 0, fun A _ ↦ by dsimp only; split_ifs <;> norm_num,
      by simp [Finset.mem_coe.mp hA₀], by simp [ite_smul, Finset.mem_coe.mp hA₀]⟩
  · rintro z₁ ⟨u₁, hu₁_nn, hu₁_sum, rfl⟩ z₂ ⟨u₂, hu₂_nn, hu₂_sum, rfl⟩ α β hα hβ hαβ
    refine ⟨fun A ↦ α * u₁ A + β * u₂ A,
      fun A hA ↦ add_nonneg (mul_nonneg hα (hu₁_nn A hA)) (mul_nonneg hβ (hu₂_nn A hA)),
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu₁_sum, hu₂_sum, hαβ],
      by simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩

private lemma sum_disjoint_ite_eq_sub {α M : Type*} [DecidableEq α] [AddCommGroup M]
    {s₁ s₂ : Finset α} (hdisj : Disjoint s₁ s₂) (f g : α → M) :
    (∑ x ∈ s₁ ∪ s₂, if x ∈ s₁ then f x else if x ∈ s₂ then -g x else 0) =
      (∑ x ∈ s₁, f x) - ∑ y ∈ s₂, g y := by
  rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ by simp [hx])
    (Finset.sum_congr rfl fun y hy ↦ by simp [Finset.disjoint_right.mp hdisj hy, hy])

/-- **Affine-Dependence Lifting Characterization of Consistent Separation**: for a finite family
`𝓕` of nonempty convex subsets of `E`, `Convex.SeparatesConsistently 𝓕 P` holds if and only if
there exists `φ : ↥𝓕 → F` taking values in `P` such that every nontrivial sign-separated affine
dependence `∑ A ∈ 𝓕₁ ∪ 𝓕₂, a A = 0`, `∑ A ∈ 𝓕₁ ∪ 𝓕₂, a A • φ A = 0` (`a ≥ 0` and not identically
zero on `𝓕₁`, `a ≤ 0` on `𝓕₂`) lifts via nonnegative rescaling weights `r A ≥ 0` and witness
points `p A ∈ A` to a nontrivial affine dependence `∑ A ∈ 𝓕₁ ∪ 𝓕₂, r A * a A = 0`,
`∑ A ∈ 𝓕₁ ∪ 𝓕₂, (r A * a A) • p A = 0` in `E`. -/
theorem separatesConsistently_iff_affine_dependence {𝓕 : Finset (Set E)} {P : Set F}
    (h𝓕_conv : ∀ A ∈ 𝓕, Convex ℝ A) (h𝓕_ne : ∀ A ∈ 𝓕, A.Nonempty) :
    SeparatesConsistently 𝓕 P ↔
      ∃ φ : ↥𝓕 → F, (∀ A, φ A ∈ P) ∧
        ∀ (𝓕₁ 𝓕₂ : Finset ↥𝓕) (a : ↥𝓕 → ℝ),
          (∀ A ∈ 𝓕₁, 0 ≤ a A) →
          (∃ A ∈ 𝓕₁, a A ≠ 0) →
          (∀ B ∈ 𝓕₂, a B ≤ 0) →
          ∑ A ∈ 𝓕₁ ∪ 𝓕₂, a A = 0 →
          ∑ A ∈ 𝓕₁ ∪ 𝓕₂, a A • φ A = 0 →
          ∃ (r : ↥𝓕 → ℝ) (p : ↥𝓕 → E),
            (∀ A ∈ 𝓕₁ ∪ 𝓕₂, 0 ≤ r A) ∧
            (∀ A ∈ 𝓕₁ ∪ 𝓕₂, p A ∈ (A : Set E)) ∧
            (∃ A ∈ 𝓕₁ ∪ 𝓕₂, r A * a A ≠ 0) ∧
            ∑ A ∈ 𝓕₁ ∪ 𝓕₂, r A * a A = 0 ∧
            ∑ A ∈ 𝓕₁ ∪ 𝓕₂, (r A * a A) • p A = 0 := by
  classical
  rw [separatesConsistently_iff_nonempty_inter]
  refine exists_congr fun φ ↦ and_congr_right fun _ ↦ ⟨fun hsep ↦ ?_, fun hlift ↦ ?_⟩
  · intro 𝓕₁ 𝓕₂ a ha₁ ⟨A₀, hA₀, haA₀⟩ ha₂ hsum0 hφ0
    let 𝓕₁p : Finset ↥𝓕 := 𝓕₁.filter fun A ↦ 0 < a A
    let 𝓕₂m : Finset ↥𝓕 := 𝓕₂.filter fun B ↦ a B < 0
    have hdisj_pm : Disjoint 𝓕₁p 𝓕₂m := Finset.disjoint_left.mpr fun C hCp hCm ↦
      lt_asymm (Finset.mem_filter.mp hCp).2 (Finset.mem_filter.mp hCm).2
    have hsub_pm : 𝓕₁p ∪ 𝓕₂m ⊆ 𝓕₁ ∪ 𝓕₂ :=
      Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have ha_zero_off : ∀ C ∈ 𝓕₁ ∪ 𝓕₂, C ∉ 𝓕₁p ∪ 𝓕₂m → a C = 0 := by
      intro C hC hCnot
      rcases Finset.mem_union.mp hC with hC₁ | hC₂
      · have hnot : ¬ 0 < a C := fun hpos ↦
          hCnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC₁, hpos⟩))
        linarith [ha₁ C hC₁]
      · have hnot : ¬ a C < 0 := fun hneg ↦
          hCnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC₂, hneg⟩))
        linarith [ha₂ C hC₂]
    have hA₀_mem : A₀ ∈ 𝓕₁p := Finset.mem_filter.mpr
      ⟨hA₀, lt_of_le_of_ne (ha₁ A₀ hA₀) haA₀.symm⟩
    have hS_pos : 0 < ∑ A ∈ 𝓕₁p, a A :=
      Finset.sum_pos (fun A hA ↦ (Finset.mem_filter.mp hA).2) ⟨A₀, hA₀_mem⟩
    have hsum_pm : (∑ A ∈ 𝓕₁p, a A) + ∑ B ∈ 𝓕₂m, a B = 0 := by
      rw [← Finset.sum_union hdisj_pm, Finset.sum_subset hsub_pm ha_zero_off, hsum0]
    have hφ_pm : (∑ A ∈ 𝓕₁p, a A • φ A) + ∑ B ∈ 𝓕₂m, a B • φ B = 0 := by
      rw [← Finset.sum_union hdisj_pm,
        Finset.sum_subset hsub_pm fun C hC hCn ↦ by simp [ha_zero_off C hC hCn], hφ0]
    have hS₂_pos : 0 < ∑ B ∈ 𝓕₂m, -a B := by
      rw [Finset.sum_neg_distrib]
      linarith
    have hcm_eq : 𝓕₁p.centerMass a φ = 𝓕₂m.centerMass (-a) φ := by
      rw [Finset.centerMass_neg_left]
      exact Finset.centerMass_of_sum_add_sum_eq_zero hsum_pm hφ_pm
    have hcm₁ : 𝓕₁p.centerMass a φ ∈ convexHull ℝ (φ '' (𝓕₁p : Set ↥𝓕)) :=
      𝓕₁p.centerMass_mem_convexHull (fun A hA ↦ (Finset.mem_filter.mp hA).2.le) hS_pos
        fun A hA ↦ ⟨A, hA, rfl⟩
    have hcm₂ : 𝓕₁p.centerMass a φ ∈ convexHull ℝ (φ '' (𝓕₂m : Set ↥𝓕)) := by
      rw [hcm_eq]
      exact 𝓕₂m.centerMass_mem_convexHull
        (fun B hB ↦ neg_nonneg.mpr (Finset.mem_filter.mp hB).2.le) hS₂_pos
        fun B hB ↦ ⟨B, hB, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := hsep 𝓕₁p 𝓕₂m ⟨𝓕₁p.centerMass a φ, hcm₁, hcm₂⟩
    obtain ⟨w₁, q₁, hw₁_nn, hw₁_sum, hq₁_mem, hw₁_eq⟩ :=
      exists_weights_of_mem_convexHull_biUnion h𝓕_conv h𝓕_ne hx₁
    obtain ⟨w₂, q₂, hw₂_nn, hw₂_sum, hq₂_mem, hw₂_eq⟩ :=
      exists_weights_of_mem_convexHull_biUnion h𝓕_conv h𝓕_ne hx₂
    choose q₀ hq₀ using fun C : ↥𝓕 ↦ h𝓕_ne C.val C.property
    let r : ↥𝓕 → ℝ := fun C ↦
      if C ∈ 𝓕₁p then w₁ C / a C else if C ∈ 𝓕₂m then w₂ C / (-a C) else 0
    let p : ↥𝓕 → E := fun C ↦
      if C ∈ 𝓕₁p then q₁ C else if C ∈ 𝓕₂m then q₂ C else q₀ C
    have hr_mul : ∀ C, r C * a C =
        if C ∈ 𝓕₁p then w₁ C else if C ∈ 𝓕₂m then -w₂ C else 0 := by
      intro C
      simp only [r]
      split_ifs with hCp hCm
      · exact div_mul_cancel₀ _ (Finset.mem_filter.mp hCp).2.ne'
      · have haC : a C ≠ 0 := (Finset.mem_filter.mp hCm).2.ne
        field_simp [haC]
      · simp
    obtain ⟨A₁, hA₁p, hw₁A₁⟩ : ∃ A₁ ∈ 𝓕₁p, w₁ A₁ ≠ 0 := by
      by_contra! hall0
      have h0 : ∑ A ∈ 𝓕₁p, w₁ A = 0 := Finset.sum_eq_zero hall0
      linarith
    have hr_off : ∀ C, C ∉ 𝓕₁p ∪ 𝓕₂m → r C * a C = 0 := fun C hCn ↦ by
      rw [Finset.mem_union, not_or] at hCn
      simp [hr_mul, hCn.1, hCn.2]
    refine ⟨r, p, fun C _ ↦ ?_, fun C _ ↦ ?_,
      ⟨A₁, hsub_pm (Finset.mem_union_left _ hA₁p), by simp [hr_mul, hA₁p, hw₁A₁]⟩, ?_, ?_⟩
    · simp only [r]; split_ifs with hCp hCm
      · exact div_nonneg (hw₁_nn C hCp) (Finset.mem_filter.mp hCp).2.le
      · exact div_nonneg (hw₂_nn C hCm) (neg_nonneg.mpr (Finset.mem_filter.mp hCm).2.le)
      · exact le_rfl
    · simp only [p]; split_ifs with hCp hCm
      · exact hq₁_mem C hCp
      · exact hq₂_mem C hCm
      · exact hq₀ C
    · rw [← Finset.sum_subset hsub_pm fun C _ hCn ↦ hr_off C hCn]
      simpa [hr_mul, hw₁_sum, hw₂_sum] using sum_disjoint_ite_eq_sub hdisj_pm w₁ w₂
    · rw [← Finset.sum_subset hsub_pm fun C _ hCn ↦ by simp [hr_off C hCn]]
      have hc : (∑ C ∈ 𝓕₁p ∪ 𝓕₂m, (r C * a C) • p C) =
          ∑ C ∈ 𝓕₁p ∪ 𝓕₂m, if C ∈ 𝓕₁p then w₁ C • q₁ C
            else if C ∈ 𝓕₂m then -(w₂ C • q₂ C) else 0 :=
        Finset.sum_congr rfl fun C _ ↦ by rw [hr_mul]; dsimp only [p]; split_ifs <;> simp
      rw [hc, sum_disjoint_ite_eq_sub hdisj_pm, hw₁_eq, hw₂_eq, sub_self]
  · intro 𝓕₁ 𝓕₂ ⟨q, hq₁, hq₂⟩
    by_cases hinter : (𝓕₁ ∩ 𝓕₂).Nonempty
    · obtain ⟨A₀, hA₀⟩ := hinter
      obtain ⟨hA₀₁, hA₀₂⟩ := Finset.mem_inter.mp hA₀
      obtain ⟨x, hx⟩ := h𝓕_ne A₀.val A₀.property
      exact ⟨x, subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨A₀, hA₀₁, hx⟩),
        subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨A₀, hA₀₂, hx⟩)⟩
    · have hdisj : Disjoint 𝓕₁ 𝓕₂ :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
      obtain ⟨u, hu_nn, hu_sum, hu_eq⟩ := exists_weights_of_mem_convexHull_image hq₁
      obtain ⟨v, hv_nn, hv_sum, hv_eq⟩ := exists_weights_of_mem_convexHull_image hq₂
      let a : ↥𝓕 → ℝ := fun C ↦ if C ∈ 𝓕₁ then u C else if C ∈ 𝓕₂ then -v C else 0
      have ha₁ : ∀ A ∈ 𝓕₁, 0 ≤ a A := fun A hA ↦ by simp [a, hA, hu_nn A hA]
      have ha_ne : ∃ A ∈ 𝓕₁, a A ≠ 0 := by
        by_contra! hall0
        have h0 : ∑ A ∈ 𝓕₁, u A = 0 :=
          Finset.sum_eq_zero fun A hA ↦ by simpa [a, hA] using hall0 A hA
        linarith
      have ha₂ : ∀ B ∈ 𝓕₂, a B ≤ 0 := fun B hB ↦ by
        simp [a, Finset.disjoint_right.mp hdisj hB, hB, hv_nn B hB]
      have hsum0 : ∑ C ∈ 𝓕₁ ∪ 𝓕₂, a C = 0 := by
        simpa [a, hu_sum, hv_sum] using sum_disjoint_ite_eq_sub hdisj u v
      have hφ0 : ∑ C ∈ 𝓕₁ ∪ 𝓕₂, a C • φ C = 0 := by
        have hc : (∑ C ∈ 𝓕₁ ∪ 𝓕₂, a C • φ C) =
            ∑ C ∈ 𝓕₁ ∪ 𝓕₂, if C ∈ 𝓕₁ then u C • φ C else if C ∈ 𝓕₂ then -(v C • φ C) else 0 :=
          Finset.sum_congr rfl fun C _ ↦ by dsimp only [a]; split_ifs <;> simp
        rw [hc, sum_disjoint_ite_eq_sub hdisj, hu_eq, hv_eq, sub_self]
      obtain ⟨r, p, hr_nn, hp_mem, ⟨C₀, hC₀_mem, hC₀_ne⟩, hra_sum0, hrap_sum0⟩ :=
        hlift 𝓕₁ 𝓕₂ a ha₁ ha_ne ha₂ hsum0 hφ0
      rw [Finset.sum_union hdisj] at hra_sum0 hrap_sum0
      have hra₁_nn : ∀ A ∈ 𝓕₁, 0 ≤ r A * a A := fun A hA ↦
        mul_nonneg (hr_nn A (Finset.mem_union_left _ hA)) (ha₁ A hA)
      have hra₂_nn : ∀ B ∈ 𝓕₂, 0 ≤ -(r B * a B) := fun B hB ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (hr_nn B (Finset.mem_union_right _ hB)) (ha₂ B hB))
      have hW_pos : 0 < ∑ A ∈ 𝓕₁, r A * a A := by
        rcases Finset.mem_union.mp hC₀_mem with hC₀₁ | hC₀₂
        · exact lt_of_lt_of_le (lt_of_le_of_ne (hra₁_nn C₀ hC₀₁) hC₀_ne.symm)
            (Finset.single_le_sum hra₁_nn hC₀₁)
        · have hpos₂ := lt_of_lt_of_le
            (lt_of_le_of_ne (hra₂_nn C₀ hC₀₂) (by simpa using hC₀_ne.symm))
            (Finset.single_le_sum hra₂_nn hC₀₂)
          rw [Finset.sum_neg_distrib] at hpos₂; linarith
      have hW₂_pos : 0 < ∑ B ∈ 𝓕₂, -(r B * a B) := by rw [Finset.sum_neg_distrib]; linarith
      let z : E := 𝓕₁.centerMass (fun A ↦ r A * a A) p
      have hz_eq : z = 𝓕₂.centerMass (fun B ↦ -(r B * a B)) p := by
        change z = 𝓕₂.centerMass (-(fun B ↦ r B * a B)) p
        rw [Finset.centerMass_neg_left]
        exact Finset.centerMass_of_sum_add_sum_eq_zero (z := p) hra_sum0 hrap_sum0
      have hz₁ : z ∈ convexHull ℝ (⋃ A ∈ 𝓕₁, (A : Set E)) :=
        𝓕₁.centerMass_mem_convexHull hra₁_nn hW_pos fun A hA ↦
          mem_iUnion₂.mpr ⟨A, hA, hp_mem A (Finset.mem_union_left _ hA)⟩
      have hz₂ : z ∈ convexHull ℝ (⋃ B ∈ 𝓕₂, (B : Set E)) := by
        rw [hz_eq]
        exact 𝓕₂.centerMass_mem_convexHull hra₂_nn hW₂_pos fun B hB ↦
          mem_iUnion₂.mpr ⟨B, hB, hp_mem B (Finset.mem_union_right _ hB)⟩
      exact ⟨z, hz₁, hz₂⟩

end SeparatesConsistently

/-! ### 3. Hilbert Line-Projection Closest-Scalar Map -/

section LineProjScalar

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Module ℝ H] [IsScalarTower ℝ 𝕜 H]

/-- The **Hilbert line-projection closest-scalar map** `Convex.lineProjScalar` associated with a
nonempty, compact, `ℝ`-convex subset `K ⊆ H`: for each `x : H`, it returns the unique minimal-norm
element of the compact `ℝ`-convex scalar image `(fun y ↦ inner 𝕜 x y) '' K ⊆ 𝕜`. -/
noncomputable def lineProjScalar (K : Set H) (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (x : H) : 𝕜 :=
  (exists_norm_eq_iInf_of_complete_convex
    (hK_ne.image fun y ↦ inner 𝕜 x y)
    (hK_comp.image (innerSL 𝕜 x).continuous).isComplete
    (hK_conv.linear_image ((innerSL 𝕜 x).toLinearMap.restrictScalars ℝ))
    (0 : 𝕜)).choose

section Properties

variable {K : Set H} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)

private lemma lineProjScalar_norm_eq_iInf (x : H) :
    lineProjScalar K hK_ne hK_comp hK_conv x ∈ (fun y ↦ inner 𝕜 x y) '' K ∧
      ‖(0 : 𝕜) - lineProjScalar K hK_ne hK_comp hK_conv x‖ =
        ⨅ w : ((fun y ↦ inner 𝕜 x y) '' K), ‖(0 : 𝕜) - (w : 𝕜)‖ :=
  (exists_norm_eq_iInf_of_complete_convex
    (hK_ne.image fun y ↦ inner 𝕜 x y)
    (hK_comp.image (innerSL 𝕜 x).continuous).isComplete
    (hK_conv.linear_image ((innerSL 𝕜 x).toLinearMap.restrictScalars ℝ))
    (0 : 𝕜)).choose_spec

/-- For every `x : H`, `Convex.lineProjScalar K hK_ne hK_comp hK_conv x` belongs to the scalar
image `(fun y ↦ inner 𝕜 x y) '' K`. -/
theorem lineProjScalar_mem (x : H) :
    lineProjScalar K hK_ne hK_comp hK_conv x ∈ (fun y ↦ inner 𝕜 x y) '' K :=
  (lineProjScalar_norm_eq_iInf hK_ne hK_comp hK_conv x).1

/-- For every `x : H` and `y ∈ K`, `‖Convex.lineProjScalar K hK_ne hK_comp hK_conv x‖` is at most
`‖inner 𝕜 x y‖`. -/
theorem norm_lineProjScalar_le {x y : H} (hy : y ∈ K) :
    ‖lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv x‖ ≤ ‖inner 𝕜 x y‖ := by
  have hspec := (lineProjScalar_norm_eq_iInf (𝕜 := 𝕜) hK_ne hK_comp hK_conv x).2
  simp only [zero_sub, norm_neg] at hspec
  rw [hspec]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    (⟨inner 𝕜 x y, y, hy, rfl⟩ : ((fun z ↦ inner 𝕜 x z) '' K))

private lemma real_inner_scalar_eq (u v : 𝕜) :
    inner ℝ u v = RCLike.re (star u * v) := by
  change RCLike.re (inner 𝕜 u v) = RCLike.re (star u * v)
  rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]

/-- **Variational Inequality for `Convex.lineProjScalar`**: for every `x : H` and `y ∈ K`,
`‖p‖ ^ 2 ≤ RCLike.re (star p * inner 𝕜 x y)` where
`p = lineProjScalar K hK_ne hK_comp hK_conv x`. -/
theorem norm_sq_lineProjScalar_le_re {x y : H} (hy : y ∈ K) :
    ‖lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv x‖ ^ 2 ≤
      RCLike.re (star (lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv x) * inner 𝕜 x y) := by
  obtain ⟨hmem, hmin⟩ := lineProjScalar_norm_eq_iInf (𝕜 := 𝕜) hK_ne hK_comp hK_conv x
  have hS_conv : Convex ℝ ((fun z ↦ inner 𝕜 x z) '' K) :=
    hK_conv.linear_image ((innerSL 𝕜 x).toLinearMap.restrictScalars ℝ)
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hS_conv hmem).mp hmin
    (inner 𝕜 x y) ⟨y, hy, rfl⟩
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_scalar_eq] at hvar
  linarith

/-- **Uniqueness of `Convex.lineProjScalar`**: any element `c ∈ (fun y ↦ inner 𝕜 x y) '' K` whose
norm is at most `‖inner 𝕜 x y‖` for all `y ∈ K` equals
`Convex.lineProjScalar K hK_ne hK_comp hK_conv x`. -/
theorem lineProjScalar_unique {x : H} {c : 𝕜}
    (hc_mem : c ∈ (fun y ↦ inner 𝕜 x y) '' K)
    (hc_le : ∀ y ∈ K, ‖c‖ ≤ ‖inner 𝕜 x y‖) :
    c = lineProjScalar K hK_ne hK_comp hK_conv x := by
  set p : 𝕜 := lineProjScalar K hK_ne hK_comp hK_conv x
  have hS_conv : Convex ℝ ((fun z ↦ inner 𝕜 x z) '' K) :=
    hK_conv.linear_image ((innerSL 𝕜 x).toLinearMap.restrictScalars ℝ)
  have hc_iInf : ‖(0 : 𝕜) - c‖ = ⨅ w : ((fun z ↦ inner 𝕜 x z) '' K), ‖(0 : 𝕜) - (w : 𝕜)‖ := by
    have : Nonempty ((fun z ↦ inner 𝕜 x z) '' K) := ⟨⟨c, hc_mem⟩⟩
    simp only [zero_sub, norm_neg]
    refine le_antisymm (le_ciInf fun ⟨_, y, hy, rfl⟩ ↦ hc_le y hy)
      (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
        (⟨c, hc_mem⟩ : ((fun z ↦ inner 𝕜 x z) '' K)))
  have hvar_c := (norm_eq_iInf_iff_real_inner_le_zero hS_conv hc_mem).mp hc_iInf
    p (lineProjScalar_mem hK_ne hK_comp hK_conv x)
  obtain ⟨hp_mem, hp_iInf⟩ := lineProjScalar_norm_eq_iInf (𝕜 := 𝕜) hK_ne hK_comp hK_conv x
  have hvar_p := (norm_eq_iInf_iff_real_inner_le_zero hS_conv hp_mem).mp hp_iInf c hc_mem
  have hnorm_sq : ‖c - p‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hcalc : inner ℝ (c - p) (c - p) =
        inner ℝ ((0 : 𝕜) - c) (p - c) + inner ℝ ((0 : 𝕜) - p) (c - p) := by
      simp only [zero_sub, inner_neg_left, inner_sub_left, inner_sub_right]; ring
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (sq_eq_zero_iff.mp
    (le_antisymm hnorm_sq (sq_nonneg _))).le)

/-- **Oddness of `Convex.lineProjScalar`**: negating the direction vector `x` negates the closest
scalar. -/
@[simp]
theorem lineProjScalar_neg (x : H) :
    lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv (-x) =
      -lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv x := by
  refine (lineProjScalar_unique (𝕜 := 𝕜) hK_ne hK_comp hK_conv ?_ fun y hy ↦ ?_).symm
  · obtain ⟨y₀, hy₀, hxy₀⟩ := lineProjScalar_mem (𝕜 := 𝕜) hK_ne hK_comp hK_conv x
    exact ⟨y₀, hy₀, by simp [inner_neg_left, hxy₀]⟩
  · simpa [inner_neg_left] using norm_lineProjScalar_le (𝕜 := 𝕜) hK_ne hK_comp hK_conv (x := x) hy

/-- **Continuity of `Convex.lineProjScalar`**: the map
`x ↦ lineProjScalar K hK_ne hK_comp hK_conv x` from `H` to `𝕜` is continuous. -/
theorem continuous_lineProjScalar :
    Continuous (lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv) := by
  obtain ⟨M, hM_pos, hM_bound⟩ := hK_comp.isBounded.exists_pos_norm_le
  let f : H → 𝕜 := lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv
  have hsq_bound : ∀ x x' : H, ‖f x - f x'‖ ^ 2 ≤ M ^ 2 * (‖x‖ + ‖x'‖) * ‖x - x'‖ := by
    intro x x'
    obtain ⟨y, hyK, hy_eq⟩ := lineProjScalar_mem (𝕜 := 𝕜) hK_ne hK_comp hK_conv x
    obtain ⟨y', hy'K, hy'_eq⟩ := lineProjScalar_mem (𝕜 := 𝕜) hK_ne hK_comp hK_conv x'
    have hy_f : inner 𝕜 x y = f x := hy_eq
    have hy'_f : inner 𝕜 x' y' = f x' := hy'_eq
    let w : 𝕜 := inner 𝕜 x y'
    let w' : 𝕜 := inner 𝕜 x' y
    have hvar₁ : inner ℝ (f x) (f x - w) ≤ 0 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_scalar_eq]
      linarith [norm_sq_lineProjScalar_le_re (𝕜 := 𝕜) hK_ne hK_comp hK_conv (x := x) hy'K]
    have hvar₂ : inner ℝ (f x') (f x' - w') ≤ 0 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_scalar_eq]
      linarith [norm_sq_lineProjScalar_le_re (𝕜 := 𝕜) hK_ne hK_comp hK_conv (x := x') hyK]
    have hdecomp : ‖f x - f x'‖ ^ 2 =
        inner ℝ (f x) (f x - w) + inner ℝ (f x) (w - f x') +
          inner ℝ (f x') (f x' - w') + inner ℝ (f x') (w' - f x) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]; ring
    have hfx_le : ‖f x‖ ≤ M * ‖x‖ := by
      rw [← hy_f]
      exact (norm_inner_le_norm x y).trans
        ((mul_le_mul_of_nonneg_left (hM_bound y hyK) (norm_nonneg x)).trans_eq (mul_comm _ _))
    have hfx'_le : ‖f x'‖ ≤ M * ‖x'‖ := by
      rw [← hy'_f]
      exact (norm_inner_le_norm x' y').trans
        ((mul_le_mul_of_nonneg_left (hM_bound y' hy'K) (norm_nonneg x')).trans_eq (mul_comm _ _))
    have hw_diff : ‖w - f x'‖ ≤ M * ‖x - x'‖ := by
      rw [show w - f x' = inner 𝕜 (x - x') y' by rw [← hy'_f, ← inner_sub_left]]
      exact (norm_inner_le_norm (x - x') y').trans
        ((mul_le_mul_of_nonneg_left (hM_bound y' hy'K) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hw'_diff : ‖w' - f x‖ ≤ M * ‖x - x'‖ := by
      rw [show w' - f x = inner 𝕜 (x' - x) y by rw [← hy_f, ← inner_sub_left]]
      exact (norm_inner_le_norm (x' - x) y).trans <| by
        rw [norm_sub_rev, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_bound y hyK) (norm_nonneg _)
    have hcs₁ : inner ℝ (f x) (w - f x') ≤ (M * ‖x‖) * (M * ‖x - x'‖) :=
      (real_inner_le_norm (f x) (w - f x')).trans
        (mul_le_mul hfx_le hw_diff (norm_nonneg _) (mul_nonneg hM_pos.le (norm_nonneg _)))
    have hcs₂ : inner ℝ (f x') (w' - f x) ≤ (M * ‖x'‖) * (M * ‖x - x'‖) :=
      (real_inner_le_norm (f x') (w' - f x)).trans
        (mul_le_mul hfx'_le hw'_diff (norm_nonneg _) (mul_nonneg hM_pos.le (norm_nonneg _)))
    linarith [show (M * ‖x‖) * (M * ‖x - x'‖) + (M * ‖x'‖) * (M * ‖x - x'‖) =
      M ^ 2 * (‖x‖ + ‖x'‖) * ‖x - x'‖ by ring]
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let D : ℝ := M ^ 2 * (2 * ‖x‖ + 1) + 1
  have hD_pos : 0 < D := by positivity
  refine ⟨min 1 (ε ^ 2 / D), lt_min zero_lt_one (div_pos (sq_pos_of_pos hε) hD_pos), ?_⟩
  intro x' hx'
  have hx'_lt1 : ‖x' - x‖ < 1 := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hx' (min_le_left _ _)
  have hx'_ltD : ‖x - x'‖ < ε ^ 2 / D := by
    simpa [dist_eq_norm, norm_sub_rev] using lt_of_lt_of_le hx' (min_le_right _ _)
  have hsum_le : ‖x‖ + ‖x'‖ ≤ 2 * ‖x‖ + 1 := by linarith [norm_sub_norm_le x' x]
  have hsq_lt : ‖f x' - f x‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_rev]
    calc ‖f x - f x'‖ ^ 2 ≤ M ^ 2 * (‖x‖ + ‖x'‖) * ‖x - x'‖ := hsq_bound x x'
      _ ≤ M ^ 2 * (2 * ‖x‖ + 1) * ‖x - x'‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg M)) (norm_nonneg _)
      _ ≤ D * ‖x - x'‖ :=
          mul_le_mul_of_nonneg_right (by simp [D]) (norm_nonneg _)
      _ < D * (ε ^ 2 / D) := mul_lt_mul_of_pos_left hx'_ltD hD_pos
      _ = ε ^ 2 := mul_div_cancel₀ _ hD_pos.ne'
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/-- For any unit vector `x : H` (`‖x‖ = 1`), `(lineProjScalar K hK_ne hK_comp hK_conv x) • x`
belongs to the orthogonal projection `Submodule.starProjection (𝕜 ∙ x) '' K` of `K` onto
`𝕜 ∙ x`. -/
theorem lineProjScalar_smul_mem_starProjection {x : H} (hx : ‖x‖ = 1) :
    (lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv x) • x ∈
      Submodule.starProjection (𝕜 ∙ x) '' K := by
  obtain ⟨y, hy, hxy⟩ := lineProjScalar_mem (𝕜 := 𝕜) hK_ne hK_comp hK_conv x
  have hxy' : inner 𝕜 x y = lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv x := hxy
  exact ⟨y, hy, by rw [Submodule.starProjection_unit_singleton 𝕜 hx y, hxy']⟩

/-- For any unit vector `x : H` (`‖x‖ = 1`), `(lineProjScalar K hK_ne hK_comp hK_conv x) • x` has
minimal norm among all vectors in `Submodule.starProjection (𝕜 ∙ x) '' K`. -/
theorem norm_lineProjScalar_smul_le_of_mem_starProjection {x z : H} (hx : ‖x‖ = 1)
    (hz : z ∈ Submodule.starProjection (𝕜 ∙ x) '' K) :
    ‖(lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv x) • x‖ ≤ ‖z‖ := by
  obtain ⟨y, hy, rfl⟩ := hz
  rw [Submodule.starProjection_unit_singleton 𝕜 hx y, norm_smul, norm_smul, hx, mul_one, mul_one]
  exact norm_lineProjScalar_le (𝕜 := 𝕜) hK_ne hK_comp hK_conv hy

end Properties

/-- **Zero Criterion for `Convex.lineProjScalar`**: the closest scalar vanishes if and only if
some `y ∈ K` is orthogonal to `x` (`inner 𝕜 x y = 0`). -/
@[simp]
theorem lineProjScalar_eq_zero_iff {K : Set H} {hK_ne : K.Nonempty} {hK_comp : IsCompact K}
    {hK_conv : Convex ℝ K} {x : H} :
    lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv x = 0 ↔ ∃ y ∈ K, inner 𝕜 x y = 0 := by
  constructor
  · intro h0
    obtain ⟨y, hy, hxy⟩ := lineProjScalar_mem (𝕜 := 𝕜) hK_ne hK_comp hK_conv x
    exact ⟨y, hy, hxy.trans h0⟩
  · rintro ⟨y, hy, hxy⟩
    have hle := norm_lineProjScalar_le (𝕜 := 𝕜) hK_ne hK_comp hK_conv (x := x) hy
    rw [hxy, norm_zero] at hle
    exact norm_le_zero_iff.mp hle

/-- If `inner 𝕜 x y = c` for every `y ∈ K`, then
`Convex.lineProjScalar K hK_ne hK_comp hK_conv x = c`. -/
theorem lineProjScalar_eq_of_forall_inner_eq {K : Set H} {hK_ne : K.Nonempty}
    {hK_comp : IsCompact K} {hK_conv : Convex ℝ K} {x : H} {c : 𝕜}
    (hc : ∀ y ∈ K, inner 𝕜 x y = c) :
    lineProjScalar (𝕜 := 𝕜) K hK_ne hK_comp hK_conv x = c := by
  have ⟨y₀, hy₀⟩ := hK_ne
  exact (lineProjScalar_unique (𝕜 := 𝕜) hK_ne hK_comp hK_conv ⟨y₀, hy₀, hc y₀ hy₀⟩
    fun y hy ↦ by rw [hc y hy]).symm

end LineProjScalar

end Convex
