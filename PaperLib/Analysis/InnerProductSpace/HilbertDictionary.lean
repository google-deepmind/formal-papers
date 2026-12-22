module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Symmetric Hilbert Dictionaries, Variation Spaces, and Matching Pursuit

Domain-agnostic theory of symmetric unit-vector dictionaries in normed and real inner product
spaces, variation balls $B_1(\mathbb{D}) = \overline{\mathrm{conv}}(\mathbb{D})$ and variation
norms $\|f\|_{\mathcal{K}_1(\mathbb{D})}$, matching pursuit (the pure greedy algorithm with and
without shrinkage) together with its greedy norm-minimization equivalence and residual dual
formulation, isometric invariance, uniqueness under strict inner-product gaps, the
finite-dimensional exponential decay obstruction, infinite-dimensional $\ell^2(\mathbb{N})$
realization, and benchmark finite-dimensional witnesses on $\mathbb{R}^2$.

## Main declarations

* Dictionaries and variation spaces (`InnerProductSpace`):
  `IsSymmetricUnitDictionary`, `isSymmetricUnitDictionary_def`, `isSymmetricUnitDictionary_iff`,
  `IsSymmetricUnitDictionary.zero_notMem`, `IsSymmetricUnitDictionary.symmUnion`,
  `IsSymmetricUnitDictionary.mem_symmUnion`, `isSymmetricUnitDictionary_symmUnion`,
  `isSymmetricUnitDictionary_image_linearIsometry`,
  `variationBall`, `variationBall_def`, `convex_variationBall`, `isClosed_variationBall`,
  `subset_variationBall`, `convexHull_subset_variationBall`, `zero_mem_variationBall`,
  `neg_mem_variationBall_iff`, `norm_le_one_of_mem_variationBall`,
  `variationBall_subset_closedBall`, `variationBall_image_linearIsometry`,
  `MemVariationSpace`, `memVariationSpace_def`, `memVariationSpace_iff`,
  `memVariationSpace_of_mem`, `MemVariationSpace.zero`, `MemVariationSpace.smul`,
  `MemVariationSpace.neg`, `MemVariationSpace.add`, `memVariationSpace_of_mem_span`,
  `memVariationSpace_image_linearIsometry_iff`,
  `variationNorm`, `variationNorm_def`, `variationNorm_nonneg`, `variationNorm_zero`,
  `norm_le_variationNorm`, `variationNorm_pos_of_ne_zero`, `variationNorm_le_of_mem_smul`,
  `variationNorm_smul`, `variationNorm_neg`, `variationNorm_add_le`,
  `variationNorm_image_linearIsometry`.
* Matching pursuit and pure greedy algorithms (`InnerProductSpace`):
  `IsGreedyMaxAtom`, `isGreedyMaxAtom_def`, `isGreedyMaxAtom_iff`,
  `IsGreedyMinAtom`, `isGreedyMinAtom_def`, `isGreedyMinAtom_iff`,
  `isGreedyMaxAtom_neg_iff_isGreedyMinAtom`, `isGreedyMaxAtom_iff_exists_nonneg_isMinNorm`,
  `isGreedyMaxAtom_of_strictGap`, `isGreedyMaxAtom_image_linearIsometry`,
  `IsPureGreedyShrinkageRealization`, `isPureGreedyShrinkageRealization_def`,
  `isPureGreedyShrinkageRealization_iff`, `isPureGreedyShrinkageRealization_iff_ge_one`,
  `norm_sub_sq_succ_of_isPureGreedyShrinkageRealization`,
  `IsPureGreedyShrinkageRealization.image_linearIsometry`,
  `IsPureGreedyRealization`, `isPureGreedyRealization_def`, `isPureGreedyRealization_iff`,
  `norm_sub_sq_succ_of_isPureGreedyRealization`, `IsPureGreedyRealization.image_linearIsometry`,
  `isPureGreedyRealization_of_strictGap`, `isPureGreedyRealization_unique_of_strictGap`,
  `IsResidualPureGreedyRealization`, `isResidualPureGreedyRealization_def`,
  `isResidualPureGreedyRealization_iff`,
  `isResidualPureGreedyRealization_iff_isPureGreedyRealization`.
* Dimension obstructions and infinite-dimensional $\ell^2$ embeddings (`InnerProductSpace`):
  `exists_norm_sub_sq_le_pow_of_finiteDimensional`,
  `not_pureGreedy_rpow_lower_bound_of_finiteDimensional`,
  `exists_linearIsometry_lp_two_of_not_finiteDimensional`.
* Concrete benchmark witnesses (`InnerProductSpace`):
  `finTwoOrthoDict`, `isSymmetricUnitDictionary_finTwoOrthoDict`,
  `variationNorm_finTwoOrthoDict_half_half`, `pureGreedy_finTwoOrthoDict_terminates`.

## References

* Jason M. Klusowski, Jonathan W. Siegel, *Sharp Convergence Rates for Matching Pursuit*,
  arXiv:2307.07679 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology
open Filter Metric Set

namespace InnerProductSpace

/-! ### 1. Symmetric Unit-Vector Dictionaries and Variation Spaces -/

section Dictionaries

section SymmetricUnit

variable {E : Type*} [NormedAddCommGroup E]

/-- A symmetric collection of unit vectors `D ⊆ E`, i.e. `‖d‖ = 1` and `-d ∈ D` for all
`d ∈ D`. -/
class IsSymmetricUnitDictionary (D : Set E) : Prop where
  /-- Every atom in the dictionary has unit norm. -/
  norm_eq_one : ∀ ⦃d : E⦄, d ∈ D → ‖d‖ = 1
  /-- The dictionary is closed under negation. -/
  neg_mem : ∀ ⦃d : E⦄, d ∈ D → -d ∈ D

/-- Definitional equation for `InnerProductSpace.IsSymmetricUnitDictionary`. -/
theorem isSymmetricUnitDictionary_def (D : Set E) :
    IsSymmetricUnitDictionary D ↔
      (∀ ⦃d : E⦄, d ∈ D → ‖d‖ = 1) ∧ (∀ ⦃d : E⦄, d ∈ D → -d ∈ D) :=
  ⟨fun h ↦ ⟨h.norm_eq_one, h.neg_mem⟩, fun ⟨hn, hneg⟩ ↦ ⟨hn, hneg⟩⟩

/-- Characterization of `InnerProductSpace.IsSymmetricUnitDictionary`. -/
@[simp, grind =]
theorem isSymmetricUnitDictionary_iff {D : Set E} :
    IsSymmetricUnitDictionary D ↔
      (∀ d ∈ D, ‖d‖ = 1) ∧ (∀ d ∈ D, -d ∈ D) :=
  isSymmetricUnitDictionary_def D

/-- The zero vector never belongs to a unit-vector dictionary. -/
theorem IsSymmetricUnitDictionary.zero_notMem {D : Set E} (hD : IsSymmetricUnitDictionary D) :
    (0 : E) ∉ D := fun h0 ↦ by
  have h1 := hD.norm_eq_one h0
  simp at h1

/-- Symmetric closure of a set of vectors: `D ∪ (-D)`. -/
def IsSymmetricUnitDictionary.symmUnion (D : Set E) : Set E :=
  D ∪ Neg.neg '' D

/-- Definitional characterization of `IsSymmetricUnitDictionary.symmUnion`. -/
@[simp, grind =]
theorem IsSymmetricUnitDictionary.mem_symmUnion {D : Set E} {x : E} :
    x ∈ IsSymmetricUnitDictionary.symmUnion D ↔ x ∈ D ∨ -x ∈ D := by
  simp only [IsSymmetricUnitDictionary.symmUnion, mem_union, mem_image]
  refine ⟨fun h ↦ h.imp id fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
    fun h ↦ h.imp id fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩

/-- The symmetric union of a unit-vector set is a symmetric unit-vector dictionary. -/
theorem isSymmetricUnitDictionary_symmUnion {D : Set E} (hD : ∀ d ∈ D, ‖d‖ = 1) :
    IsSymmetricUnitDictionary (IsSymmetricUnitDictionary.symmUnion D) where
  norm_eq_one d hd := by
    rcases IsSymmetricUnitDictionary.mem_symmUnion.mp hd with h | h
    · exact hD d h
    · simpa only [norm_neg] using hD (-d) h
  neg_mem d hd := by
    rw [IsSymmetricUnitDictionary.mem_symmUnion] at hd ⊢
    simpa [neg_neg, or_comm] using hd

end SymmetricUnit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pushing a symmetric unit-vector dictionary forward along a linear isometry preserves the
dictionary property. -/
theorem isSymmetricUnitDictionary_image_linearIsometry {D : Set E}
    (hD : IsSymmetricUnitDictionary D) (Φ : E →ₗᵢ[ℝ] F) :
    IsSymmetricUnitDictionary (Φ '' D) where
  norm_eq_one := by
    rintro _ ⟨d, hd, rfl⟩
    rw [Φ.norm_map]
    exact hD.norm_eq_one hd
  neg_mem := by
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨-d, hD.neg_mem hd, map_neg Φ d⟩

/-- The dictionary variation ball `B₁(D) = closure (convexHull ℝ D)`. -/
def variationBall (D : Set E) : Set E :=
  closure (convexHull ℝ D)

/-- Definitional equation for `InnerProductSpace.variationBall`. -/
theorem variationBall_def (D : Set E) :
    variationBall D = closure (convexHull ℝ D) := rfl

/-- The variation ball `variationBall D` is convex. -/
theorem convex_variationBall (D : Set E) : Convex ℝ (variationBall D) :=
  (convex_convexHull ℝ D).closure

/-- The variation ball `variationBall D` is closed. -/
theorem isClosed_variationBall (D : Set E) : IsClosed (variationBall D) :=
  isClosed_closure

/-- Every dictionary element lies in `variationBall D`. -/
theorem subset_variationBall (D : Set E) : D ⊆ variationBall D :=
  (subset_convexHull ℝ D).trans subset_closure

/-- The convex hull of `D` lies in `variationBall D`. -/
theorem convexHull_subset_variationBall (D : Set E) : convexHull ℝ D ⊆ variationBall D :=
  subset_closure

/-- For a nonempty symmetric dictionary, `0` lies in the variation ball. -/
theorem zero_mem_variationBall {D : Set E} (hD : IsSymmetricUnitDictionary D)
    (hne : D.Nonempty) : (0 : E) ∈ variationBall D := by
  obtain ⟨d, hd⟩ := hne
  have hmem : (1 / 2 : ℝ) • d + (1 / 2 : ℝ) • (-d) ∈ convexHull ℝ D :=
    (convex_convexHull ℝ D) (subset_convexHull ℝ D hd)
      (subset_convexHull ℝ D (hD.neg_mem hd)) (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • d + (1 / 2 : ℝ) • (-d) = 0 := by
    rw [smul_neg, add_neg_cancel]
  exact subset_closure (hzero ▸ hmem)

private theorem nonempty_of_mem_variationBall {D : Set E} {u : E} (hu : u ∈ variationBall D) :
    D.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  simp [variationBall_def, h] at hu

/-- Negation preserves the variation ball of a symmetric dictionary. -/
theorem neg_mem_variationBall_iff {D : Set E} (hD : IsSymmetricUnitDictionary D) {x : E} :
    -x ∈ variationBall D ↔ x ∈ variationBall D := by
  suffices h : ∀ ⦃y : E⦄, y ∈ variationBall D → -y ∈ variationBall D from
    ⟨fun hx ↦ by simpa using h hx, fun hx ↦ h hx⟩
  intro y hy
  have hsub : convexHull ℝ D ⊆ (fun z : E ↦ -z) ⁻¹' variationBall D := by
    refine convexHull_min ?_ ((convex_variationBall D).affine_preimage
      (-LinearMap.id).toAffineMap)
    intro d hd
    change -d ∈ variationBall D
    exact subset_variationBall D (hD.neg_mem hd)
  exact closure_minimal hsub ((isClosed_variationBall D).preimage continuous_neg) hy

/-- Every element of `variationBall D` has norm at most `1` when `D` consists of unit vectors. -/
theorem norm_le_one_of_mem_variationBall {D : Set E} (hD : ∀ d ∈ D, ‖d‖ = 1) {x : E}
    (hx : x ∈ variationBall D) : ‖x‖ ≤ 1 := by
  have hsub : convexHull ℝ D ⊆ closedBall (0 : E) 1 :=
    convexHull_min (fun d hd ↦ by simp [hD d hd]) (convex_closedBall 0 1)
  have hx' : x ∈ closedBall (0 : E) 1 := closure_minimal hsub isClosed_closedBall hx
  simpa using hx'

/-- For unit-vector dictionaries, `variationBall D` is contained in the closed unit ball. -/
theorem variationBall_subset_closedBall {D : Set E} (hD : ∀ d ∈ D, ‖d‖ = 1) :
    variationBall D ⊆ closedBall (0 : E) 1 :=
  fun _ hx ↦ mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_variationBall hD hx)

/-- A linear isometry from a complete space preserves the variation ball of any set. -/
theorem variationBall_image_linearIsometry [CompleteSpace E] (D : Set E) (Φ : E →ₗᵢ[ℝ] F) :
    variationBall (Φ '' D) = Φ '' variationBall D := by
  have himg_closed : IsClosed (Φ '' variationBall D) :=
    (Φ.isometry.isUniformInducing.isComplete_iff.mpr
      (isClosed_variationBall D).isComplete).isClosed
  apply le_antisymm
  · refine closure_minimal (convexHull_min ?_ ?_) himg_closed
    · exact Set.image_mono (subset_variationBall D)
    · simpa only [← LinearIsometry.coe_toLinearMap] using
        (convex_variationBall D).is_linear_image Φ.toLinearMap.isLinear
  · rintro _ ⟨x, hx, rfl⟩
    have hsub : convexHull ℝ D ⊆ Φ ⁻¹' variationBall (Φ '' D) := by
      refine convexHull_min ?_ ((convex_variationBall (Φ '' D)).linear_preimage Φ.toLinearMap)
      intro d hd
      exact subset_variationBall (Φ '' D) ⟨d, hd, rfl⟩
    exact closure_minimal hsub ((isClosed_variationBall (Φ '' D)).preimage Φ.continuous) hx

private theorem smul_variationBall_subset {D : Set E} (hD : IsSymmetricUnitDictionary D)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : s • variationBall D ⊆ t • variationBall D := by
  rintro x ⟨u, hu, rfl⟩
  dsimp only
  have hne := nonempty_of_mem_variationBall hu
  have ht : 0 < t := hs.trans_le hst
  have h0 : (0 : E) ∈ variationBall D := zero_mem_variationBall hD hne
  refine ⟨(s / t) • u + (1 - s / t) • (0 : E), ?_, ?_⟩
  · exact (convex_variationBall D) hu h0 (div_nonneg hs.le ht.le)
      (sub_nonneg.mpr ((div_le_one ht).mpr hst)) (by ring)
  · dsimp only
    rw [smul_zero, add_zero, smul_smul, mul_div_cancel₀ _ ht.ne']

/-- Membership in the variation space `K₁(D)`: `f ∈ t • B₁(D)` for some `t > 0`. -/
def MemVariationSpace (D : Set E) (f : E) : Prop :=
  ∃ t : ℝ, 0 < t ∧ f ∈ t • variationBall D

/-- Definitional equation for `InnerProductSpace.MemVariationSpace`. -/
theorem memVariationSpace_def (D : Set E) (f : E) :
    MemVariationSpace D f = ∃ t : ℝ, 0 < t ∧ f ∈ t • variationBall D := rfl

/-- Characterization of `InnerProductSpace.MemVariationSpace`. -/
@[simp, grind =]
theorem memVariationSpace_iff {D : Set E} {f : E} :
    MemVariationSpace D f ↔ ∃ t : ℝ, 0 < t ∧ f ∈ t • variationBall D := Iff.rfl

/-- Every dictionary element lies in the variation space. -/
theorem memVariationSpace_of_mem {D : Set E} {d : E} (hd : d ∈ D) : MemVariationSpace D d :=
  ⟨1, one_pos, by simpa using subset_variationBall D hd⟩

/-- For a nonempty symmetric dictionary, `0` lies in the variation space. -/
theorem MemVariationSpace.zero {D : Set E} (hD : IsSymmetricUnitDictionary D)
    (hne : D.Nonempty) : MemVariationSpace D 0 :=
  ⟨1, one_pos, by simpa using zero_mem_variationBall hD hne⟩

/-- Scalar multiples of elements in the variation space of a symmetric dictionary remain in the
variation space. -/
theorem MemVariationSpace.smul {D : Set E} (hD : IsSymmetricUnitDictionary D) (c : ℝ)
    {f : E} (hf : MemVariationSpace D f) : MemVariationSpace D (c • f) := by
  obtain ⟨t, ht, u, hu, rfl⟩ := hf
  dsimp only
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]
    exact MemVariationSpace.zero hD (nonempty_of_mem_variationBall hu)
  · refine ⟨|c| * t, mul_pos (abs_pos.mpr hc) ht, ?_⟩
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · refine ⟨-u, (neg_mem_variationBall_iff hD).mpr hu, ?_⟩
      dsimp only
      rw [abs_of_neg hc_neg]
      module
    · refine ⟨u, hu, ?_⟩
      dsimp only
      rw [abs_of_pos hc_pos, smul_smul]

/-- Negation preserves membership in the variation space of a symmetric dictionary. -/
theorem MemVariationSpace.neg {D : Set E} (hD : IsSymmetricUnitDictionary D)
    {f : E} (hf : MemVariationSpace D f) : MemVariationSpace D (-f) := by
  simpa using hf.smul hD (-1)

/-- Sums of elements in the variation space remain in the variation space. -/
theorem MemVariationSpace.add {D : Set E} {f g : E}
    (hf : MemVariationSpace D f) (hg : MemVariationSpace D g) : MemVariationSpace D (f + g) := by
  obtain ⟨t₁, ht₁, u₁, hu₁, rfl⟩ := hf
  obtain ⟨t₂, ht₂, u₂, hu₂, rfl⟩ := hg
  dsimp only
  have h12 : 0 < t₁ + t₂ := add_pos ht₁ ht₂
  refine ⟨t₁ + t₂, h12, (t₁ / (t₁ + t₂)) • u₁ + (t₂ / (t₁ + t₂)) • u₂, ?_, ?_⟩
  · exact (convex_variationBall D) hu₁ hu₂ (div_nonneg ht₁.le h12.le)
      (div_nonneg ht₂.le h12.le) (by field_simp)
  · dsimp only
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12.ne', mul_div_cancel₀ _ h12.ne']

/-- Every element in the linear span of a nonempty symmetric dictionary belongs to the variation
space. -/
theorem memVariationSpace_of_mem_span {D : Set E} (hD : IsSymmetricUnitDictionary D)
    (hne : D.Nonempty) {f : E} (hf : f ∈ Submodule.span ℝ D) :
    MemVariationSpace D f := by
  refine Submodule.span_induction (fun _ hx ↦ memVariationSpace_of_mem hx)
    (MemVariationSpace.zero hD hne) (fun _ _ _ _ hx hy ↦ hx.add hy)
    (fun c _ _ hx ↦ hx.smul hD c) hf

/-- A linear isometry from a complete space preserves membership in the variation space. -/
theorem memVariationSpace_image_linearIsometry_iff [CompleteSpace E] {D : Set E}
    (Φ : E →ₗᵢ[ℝ] F) {f : E} :
    MemVariationSpace (Φ '' D) (Φ f) ↔ MemVariationSpace D f := by
  simp only [memVariationSpace_iff, variationBall_image_linearIsometry D Φ]
  constructor <;> rintro ⟨t, ht, u, hu, hfu⟩
  · dsimp only at hfu
    rcases hu with ⟨v, hv, rfl⟩
    exact ⟨t, ht, v, hv, Φ.injective (by simpa [map_smul] using hfu)⟩
  · dsimp only at hfu
    exact ⟨t, ht, Φ u, ⟨u, hu, rfl⟩, by dsimp only; rw [← map_smul, hfu]⟩

/-- The variation norm `‖f‖_{K₁(D)} = inf {t > 0 | f ∈ t • B₁(D)}`. Guarded on
`MemVariationSpace D f` (`0` outside). -/
def variationNorm (D : Set E) (f : E) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ f ∈ t • variationBall D}

/-- Definitional equation for `InnerProductSpace.variationNorm`. -/
theorem variationNorm_def (D : Set E) (f : E) :
    variationNorm D f = sInf {t : ℝ | 0 < t ∧ f ∈ t • variationBall D} := rfl

private theorem variationNorm_set_bddBelow (D : Set E) (f : E) :
    BddBelow {t : ℝ | 0 < t ∧ f ∈ t • variationBall D} :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

/-- The variation norm is always nonnegative. -/
theorem variationNorm_nonneg (D : Set E) (f : E) : 0 ≤ variationNorm D f :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- The variation norm of `0` is `0` for a nonempty symmetric dictionary. -/
theorem variationNorm_zero {D : Set E} (hD : IsSymmetricUnitDictionary D) (hne : D.Nonempty) :
    variationNorm D 0 = 0 := by
  refine le_antisymm ?_ (variationNorm_nonneg D 0)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact csInf_le (variationNorm_set_bddBelow D 0)
    ⟨hε, 0, zero_mem_variationBall hD hne, smul_zero ε⟩

/-- If `f ∈ t • variationBall D` with `0 < t`, then `variationNorm D f ≤ t`. -/
theorem variationNorm_le_of_mem_smul {D : Set E} {f : E} {t : ℝ} (ht : 0 < t)
    (hft : f ∈ t • variationBall D) : variationNorm D f ≤ t :=
  csInf_le (variationNorm_set_bddBelow D f) ⟨ht, hft⟩

/-- For a unit dictionary and `f ∈ K₁(D)`, the ambient norm is bounded by the variation norm:
`‖f‖ ≤ variationNorm D f`. -/
theorem norm_le_variationNorm {D : Set E} (hD : IsSymmetricUnitDictionary D) {f : E}
    (hf : MemVariationSpace D f) : ‖f‖ ≤ variationNorm D f := by
  refine le_csInf hf fun t ht ↦ ?_
  rcases ht.2 with ⟨u, hu, rfl⟩
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg ht.1.le]
  exact mul_le_of_le_one_right ht.1.le (norm_le_one_of_mem_variationBall hD.norm_eq_one hu)

/-- A nonzero element of the variation space of a unit dictionary has strictly positive variation
norm. -/
theorem variationNorm_pos_of_ne_zero {D : Set E} (hD : IsSymmetricUnitDictionary D) {f : E}
    (hf : MemVariationSpace D f) (hne : f ≠ 0) : 0 < variationNorm D f :=
  (norm_pos_iff.mpr hne).trans_le (norm_le_variationNorm hD hf)

private theorem mem_smul_variationBall_of_lt {D : Set E} (hD : IsSymmetricUnitDictionary D)
    {f : E} (hf : MemVariationSpace D f) {t : ℝ} (ht : variationNorm D f < t) :
    f ∈ t • variationBall D := by
  obtain ⟨s, hs, hst⟩ := (csInf_lt_iff (variationNorm_set_bddBelow D f) hf).mp ht
  exact smul_variationBall_subset hD hs.1 hst.le hs.2

/-- Homogeneity of the variation norm on `K₁(D)`: `‖c • f‖_{K₁(D)} = |c| * ‖f‖_{K₁(D)}`. -/
theorem variationNorm_smul {D : Set E} (hD : IsSymmetricUnitDictionary D) (c : ℝ) {f : E}
    (hf : MemVariationSpace D f) : variationNorm D (c • f) = |c| * variationNorm D f := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨_, _, u, hu, _⟩ := hf
    simp [variationNorm_zero hD (nonempty_of_mem_variationBall hu)]
  have hcf : MemVariationSpace D (c • f) := hf.smul hD c
  have hle : ∀ (d : ℝ) (g : E), d ≠ 0 → MemVariationSpace D g →
      variationNorm D (d • g) ≤ |d| * variationNorm D g := by
    intro d g hd hg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hεd : 0 < ε / |d| := div_pos hε (abs_pos.mpr hd)
    obtain ⟨u, hu, hgu⟩ := mem_smul_variationBall_of_lt hD hg (lt_add_of_pos_right _ hεd)
    dsimp only at hgu
    have hu_mem : d • u ∈ |d| • variationBall D := by
      rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
      · refine ⟨-u, (neg_mem_variationBall_iff hD).mpr hu, ?_⟩
        dsimp only
        rw [abs_of_neg hd_neg, smul_neg, neg_smul, neg_neg]
      · refine ⟨u, hu, ?_⟩
        dsimp only
        rw [abs_of_pos hd_pos]
    obtain ⟨v, hv, huv⟩ := hu_mem
    dsimp only at huv
    have hpos : 0 < |d| * (variationNorm D g + ε / |d|) :=
      mul_pos (abs_pos.mpr hd) (add_pos_of_nonneg_of_pos (variationNorm_nonneg D g) hεd)
    have hmem : d • g ∈ (|d| * (variationNorm D g + ε / |d|)) • variationBall D := by
      refine ⟨v, hv, ?_⟩
      dsimp only
      rw [mul_comm |d|, mul_smul, huv, smul_comm _ d u, hgu]
    refine (variationNorm_le_of_mem_smul hpos hmem).trans_eq ?_
    rw [mul_add, mul_div_cancel₀ _ (abs_ne_zero.mpr hd)]
  refine le_antisymm (hle c f hc hf) ?_
  have hinv := hle c⁻¹ (c • f) (inv_ne_zero hc) hcf
  rw [inv_smul_smul₀ hc, abs_inv] at hinv
  exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv

/-- Negation invariance of the variation norm on `K₁(D)`. -/
theorem variationNorm_neg {D : Set E} (hD : IsSymmetricUnitDictionary D) {f : E}
    (hf : MemVariationSpace D f) : variationNorm D (-f) = variationNorm D f := by
  simpa using variationNorm_smul hD (-1) hf

/-- Triangle inequality for the variation norm on `K₁(D)`. -/
theorem variationNorm_add_le {D : Set E} (hD : IsSymmetricUnitDictionary D) {f g : E}
    (hf : MemVariationSpace D f) (hg : MemVariationSpace D g) :
    variationNorm D (f + g) ≤ variationNorm D f + variationNorm D g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set t₁ : ℝ := variationNorm D f + ε / 2
  set t₂ : ℝ := variationNorm D g + ε / 2
  have ht₁ : 0 < t₁ := add_pos_of_nonneg_of_pos (variationNorm_nonneg D f) (half_pos hε)
  have ht₂ : 0 < t₂ := add_pos_of_nonneg_of_pos (variationNorm_nonneg D g) (half_pos hε)
  have h12 : 0 < t₁ + t₂ := add_pos ht₁ ht₂
  obtain ⟨u₁, hu₁, hfu₁⟩ := mem_smul_variationBall_of_lt hD hf (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨u₂, hu₂, hgu₂⟩ := mem_smul_variationBall_of_lt hD hg (lt_add_of_pos_right _ (half_pos hε))
  dsimp only at hfu₁ hgu₂
  have hmem : f + g ∈ (t₁ + t₂) • variationBall D := by
    refine ⟨(t₁ / (t₁ + t₂)) • u₁ + (t₂ / (t₁ + t₂)) • u₂, ?_, ?_⟩
    · exact (convex_variationBall D) hu₁ hu₂ (div_nonneg ht₁.le h12.le)
        (div_nonneg ht₂.le h12.le) (by field_simp)
    · dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12.ne', mul_div_cancel₀ _ h12.ne',
        hfu₁, hgu₂]
  refine (variationNorm_le_of_mem_smul h12 hmem).trans_eq ?_
  dsimp [t₁, t₂]
  ring

/-- A linear isometry from a complete space preserves the variation norm. -/
theorem variationNorm_image_linearIsometry [CompleteSpace E] (D : Set E) (Φ : E →ₗᵢ[ℝ] F)
    (f : E) : variationNorm (Φ '' D) (Φ f) = variationNorm D f := by
  refine congrArg sInf (Set.ext fun t ↦ and_congr_right fun _ ↦ ?_)
  rw [variationBall_image_linearIsometry]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hfu⟩
    dsimp only at hfu
    exact ⟨u, hu, Φ.injective (by simpa [map_smul] using hfu)⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Φ u, ⟨u, hu, rfl⟩, by dsimp only; rw [map_smul]⟩

end Dictionaries

/-! ### 2. Matching Pursuit and the Pure Greedy Algorithm -/

section MatchingPursuit

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- `IsGreedyMaxAtom D r d` asserts that `d ∈ D` maximizes `d' ↦ ⟪r, d'⟫_ℝ` over `D`. -/
def IsGreedyMaxAtom (D : Set H) (r d : H) : Prop :=
  d ∈ D ∧ ∀ d' ∈ D, ⟪r, d'⟫_ℝ ≤ ⟪r, d⟫_ℝ

/-- Definitional equation for `InnerProductSpace.IsGreedyMaxAtom`. -/
theorem isGreedyMaxAtom_def (D : Set H) (r d : H) :
    IsGreedyMaxAtom D r d = (d ∈ D ∧ ∀ d' ∈ D, ⟪r, d'⟫_ℝ ≤ ⟪r, d⟫_ℝ) := rfl

/-- Characterization of `InnerProductSpace.IsGreedyMaxAtom`. -/
@[simp, grind =]
theorem isGreedyMaxAtom_iff {D : Set H} {r d : H} :
    IsGreedyMaxAtom D r d ↔ d ∈ D ∧ ∀ d' ∈ D, ⟪r, d'⟫_ℝ ≤ ⟪r, d⟫_ℝ := Iff.rfl

/-- `IsGreedyMinAtom D r d` asserts that `d ∈ D` minimizes `d' ↦ ⟪r, d'⟫_ℝ` over `D`. -/
def IsGreedyMinAtom (D : Set H) (r d : H) : Prop :=
  d ∈ D ∧ ∀ d' ∈ D, ⟪r, d⟫_ℝ ≤ ⟪r, d'⟫_ℝ

/-- Definitional equation for `InnerProductSpace.IsGreedyMinAtom`. -/
theorem isGreedyMinAtom_def (D : Set H) (r d : H) :
    IsGreedyMinAtom D r d = (d ∈ D ∧ ∀ d' ∈ D, ⟪r, d⟫_ℝ ≤ ⟪r, d'⟫_ℝ) := rfl

/-- Characterization of `InnerProductSpace.IsGreedyMinAtom`. -/
@[simp, grind =]
theorem isGreedyMinAtom_iff {D : Set H} {r d : H} :
    IsGreedyMinAtom D r d ↔ d ∈ D ∧ ∀ d' ∈ D, ⟪r, d⟫_ℝ ≤ ⟪r, d'⟫_ℝ := Iff.rfl

/-- For a symmetric dictionary, `-d` is a greedy maximizer if and only if `d` is a greedy
minimizer. -/
theorem isGreedyMaxAtom_neg_iff_isGreedyMinAtom {D : Set H} (hD : IsSymmetricUnitDictionary D)
    {r d : H} : IsGreedyMaxAtom D r (-d) ↔ IsGreedyMinAtom D r d := by
  simp only [isGreedyMaxAtom_iff, isGreedyMinAtom_iff, inner_neg_right]
  constructor <;> rintro ⟨hd, hopt⟩
  · refine ⟨by simpa using hD.neg_mem hd, fun d' hd' ↦ ?_⟩
    have h := hopt (-d') (hD.neg_mem hd')
    rw [inner_neg_right] at h
    linarith
  · refine ⟨hD.neg_mem hd, fun d' hd' ↦ ?_⟩
    have h := hopt (-d') (hD.neg_mem hd')
    rw [inner_neg_right] at h
    linarith

private theorem norm_sub_smul_sq_eq_inner_sq {r d : H} (hd : ‖d‖ = 1) (a : ℝ) :
    ‖r - a • d‖ ^ 2 = ‖r‖ ^ 2 - ⟪r, d⟫_ℝ ^ 2 + (a - ⟪r, d⟫_ℝ) ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, hd, mul_one, sq_abs]
  ring

/-- **Pure greedy norm-minimization equivalence.** For a symmetric unit dictionary `D` and atom
`d ∈ D`, `d` maximizes `⟪r, d'⟫` over `D` if and only if `(a, d)` minimizes `‖r - a' • d'‖` over
`a' ∈ ℝ, d' ∈ D` for some nonnegative coefficient `a ≥ 0` (necessarily `a = ⟪r, d⟫`). -/
theorem isGreedyMaxAtom_iff_exists_nonneg_isMinNorm {D : Set H}
    (hD : IsSymmetricUnitDictionary D) {r d : H} (hd : d ∈ D) :
    IsGreedyMaxAtom D r d ↔
      ∃ a : ℝ, 0 ≤ a ∧ ∀ a' : ℝ, ∀ d' ∈ D, ‖r - a • d‖ ≤ ‖r - a' • d'‖ := by
  constructor
  · intro hmax
    have ha_nonneg : 0 ≤ ⟪r, d⟫_ℝ := by
      have hneg : ⟪r, -d⟫_ℝ ≤ ⟪r, d⟫_ℝ := hmax.2 (-d) (hD.neg_mem hd)
      rw [inner_neg_right] at hneg
      linarith
    refine ⟨⟪r, d⟫_ℝ, ha_nonneg, fun a' d' hd' ↦ ?_⟩
    have hneg_d' : -⟪r, d'⟫_ℝ ≤ ⟪r, d⟫_ℝ := by
      simpa [inner_neg_right] using hmax.2 (-d') (hD.neg_mem hd')
    have habs_le : |⟪r, d'⟫_ℝ| ≤ ⟪r, d⟫_ℝ := abs_le.mpr ⟨by linarith, hmax.2 d' hd'⟩
    have hsq : ‖r - ⟪r, d⟫_ℝ • d‖ ^ 2 ≤ ‖r - a' • d'‖ ^ 2 := by
      rw [norm_sub_smul_sq_eq_inner_sq (hD.norm_eq_one hd),
        norm_sub_smul_sq_eq_inner_sq (hD.norm_eq_one hd')]
      have hsq_le : ⟪r, d'⟫_ℝ ^ 2 ≤ ⟪r, d⟫_ℝ ^ 2 := by
        nlinarith [abs_nonneg ⟪r, d'⟫_ℝ, sq_abs ⟪r, d'⟫_ℝ]
      nlinarith [sq_nonneg (a' - ⟪r, d'⟫_ℝ)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · rintro ⟨a, ha, hmin⟩
    have ha_eq : a = ⟪r, d⟫_ℝ := by
      have h1 : ‖r - a • d‖ ^ 2 ≤ ‖r - ⟪r, d⟫_ℝ • d‖ ^ 2 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hmin ⟪r, d⟫_ℝ d hd) 2
      rw [norm_sub_smul_sq_eq_inner_sq (hD.norm_eq_one hd),
        norm_sub_smul_sq_eq_inner_sq (hD.norm_eq_one hd), sub_self, zero_pow two_ne_zero,
        add_zero] at h1
      have hsq : (a - ⟪r, d⟫_ℝ) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    subst ha_eq
    refine ⟨hd, fun d' hd' ↦ ?_⟩
    have h2 : ‖r - ⟪r, d⟫_ℝ • d‖ ^ 2 ≤ ‖r - ⟪r, d'⟫_ℝ • d'‖ ^ 2 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hmin ⟪r, d'⟫_ℝ d' hd') 2
    rw [norm_sub_smul_sq_eq_inner_sq (hD.norm_eq_one hd),
      norm_sub_smul_sq_eq_inner_sq (hD.norm_eq_one hd')] at h2
    have hsq : ⟪r, d'⟫_ℝ ^ 2 ≤ ⟪r, d⟫_ℝ ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' hsq ha).2

/-- A strict inner-product gap certifies greedy maximality of an atom `d ∈ D`. -/
theorem isGreedyMaxAtom_of_strictGap {D : Set H} {r d : H} (hd : d ∈ D)
    (hgap : ∀ d' ∈ D, d' ≠ d → ⟪r, d'⟫_ℝ < ⟪r, d⟫_ℝ) :
    IsGreedyMaxAtom D r d :=
  ⟨hd, fun d' hd' ↦ by
    rcases eq_or_ne d' d with rfl | hne
    · exact le_rfl
    · exact (hgap d' hd' hne).le⟩

/-- Linear isometries preserve greedy maximizers. -/
theorem isGreedyMaxAtom_image_linearIsometry {D : Set H} {r d : H}
    (hmax : IsGreedyMaxAtom D r d) (Φ : H →ₗᵢ[ℝ] H') :
    IsGreedyMaxAtom (Φ '' D) (Φ r) (Φ d) := by
  refine ⟨⟨d, hmax.1, rfl⟩, ?_⟩
  rintro _ ⟨d', hd', rfl⟩
  rw [Φ.inner_map_map, Φ.inner_map_map]
  exact hmax.2 d' hd'

/-- Realization of matching pursuit (the pure greedy algorithm) with shrinkage parameter `s`:
`fSeq 0 = 0`, `dSeq (n + 1)` greedily maximizes `⟪f - fSeq n, d⟫` in `D`, and
`fSeq (n + 1) = fSeq n + (s * ⟪f - fSeq n, dSeq (n + 1)⟫) • dSeq (n + 1)`. -/
def IsPureGreedyShrinkageRealization (D : Set H) (s : ℝ) (f : H)
    (fSeq dSeq : ℕ → H) : Prop :=
  fSeq 0 = 0 ∧
    ∀ n : ℕ, IsGreedyMaxAtom D (f - fSeq n) (dSeq (n + 1)) ∧
      fSeq (n + 1) = fSeq n + (s * ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ) • dSeq (n + 1)

/-- Definitional equation for `InnerProductSpace.IsPureGreedyShrinkageRealization`. -/
theorem isPureGreedyShrinkageRealization_def (D : Set H) (s : ℝ) (f : H)
    (fSeq dSeq : ℕ → H) :
    IsPureGreedyShrinkageRealization D s f fSeq dSeq =
      (fSeq 0 = 0 ∧
        ∀ n : ℕ, IsGreedyMaxAtom D (f - fSeq n) (dSeq (n + 1)) ∧
          fSeq (n + 1) = fSeq n + (s * ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ) • dSeq (n + 1)) := rfl

/-- Characterization of `InnerProductSpace.IsPureGreedyShrinkageRealization`. -/
@[simp, grind =]
theorem isPureGreedyShrinkageRealization_iff {D : Set H} {s : ℝ} {f : H}
    {fSeq dSeq : ℕ → H} :
    IsPureGreedyShrinkageRealization D s f fSeq dSeq ↔
      fSeq 0 = 0 ∧
        ∀ n : ℕ, IsGreedyMaxAtom D (f - fSeq n) (dSeq (n + 1)) ∧
          fSeq (n + 1) = fSeq n + (s * ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ) • dSeq (n + 1) :=
  Iff.rfl

/-- Equivalent `1`-based indexing form (`n ≥ 1`) of `IsPureGreedyShrinkageRealization`. -/
theorem isPureGreedyShrinkageRealization_iff_ge_one {D : Set H} {s : ℝ} {f : H}
    {fSeq dSeq : ℕ → H} :
    IsPureGreedyShrinkageRealization D s f fSeq dSeq ↔
      fSeq 0 = 0 ∧
        ∀ n ≥ 1, IsGreedyMaxAtom D (f - fSeq (n - 1)) (dSeq n) ∧
          fSeq n = fSeq (n - 1) + (s * ⟪f - fSeq (n - 1), dSeq n⟫_ℝ) • dSeq n := by
  refine and_congr_right fun _ ↦ ⟨fun h n hn ↦ ?_, fun h n ↦ by simpa using h (n + 1) (by omega)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using h m

/-- One-step squared residual norm identity for matching pursuit with shrinkage `s`:
`‖f - fSeq (n + 1)‖^2 = ‖f - fSeq n‖^2 - s (2 - s) ⟪f - fSeq n, dSeq (n + 1)⟫^2`. -/
theorem norm_sub_sq_succ_of_isPureGreedyShrinkageRealization {D : Set H}
    (hD : IsSymmetricUnitDictionary D) {s : ℝ} {f : H} {fSeq dSeq : ℕ → H}
    (hPG : IsPureGreedyShrinkageRealization D s f fSeq dSeq) (n : ℕ) :
    ‖f - fSeq (n + 1)‖ ^ 2 =
      ‖f - fSeq n‖ ^ 2 - s * (2 - s) * ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ ^ 2 := by
  obtain ⟨hmax, hstep⟩ := hPG.2 n
  have hdiff : f - fSeq (n + 1) =
      (f - fSeq n) - (s * ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ) • dSeq (n + 1) := by
    rw [hstep, sub_add_eq_sub_sub]
  rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hD.norm_eq_one hmax.1, mul_one,
    sq_abs, inner_smul_right]
  ring

/-- Pushing a matching pursuit realization with shrinkage along a linear isometry yields a
realization for the image dictionary. -/
theorem IsPureGreedyShrinkageRealization.image_linearIsometry {D : Set H} {s : ℝ} {f : H}
    {fSeq dSeq : ℕ → H} (hPG : IsPureGreedyShrinkageRealization D s f fSeq dSeq)
    (Φ : H →ₗᵢ[ℝ] H') :
    IsPureGreedyShrinkageRealization (Φ '' D) s (Φ f) (Φ ∘ fSeq) (Φ ∘ dSeq) := by
  refine ⟨by simp [hPG.1], fun n ↦ ?_⟩
  obtain ⟨hmax, hstep⟩ := hPG.2 n
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_apply, ← map_sub] using isGreedyMaxAtom_image_linearIsometry hmax Φ
  · simp only [Function.comp_apply, hstep, map_add, map_smul, ← map_sub, Φ.inner_map_map]

/-- Realization of standard matching pursuit (the pure greedy algorithm, shrinkage `s = 1`). -/
def IsPureGreedyRealization (D : Set H) (f : H) (fSeq dSeq : ℕ → H) : Prop :=
  IsPureGreedyShrinkageRealization D 1 f fSeq dSeq

/-- Definitional equation for `InnerProductSpace.IsPureGreedyRealization`. -/
theorem isPureGreedyRealization_def (D : Set H) (f : H) (fSeq dSeq : ℕ → H) :
    IsPureGreedyRealization D f fSeq dSeq =
      IsPureGreedyShrinkageRealization D 1 f fSeq dSeq := rfl

/-- Characterization of `InnerProductSpace.IsPureGreedyRealization`. -/
@[simp, grind =]
theorem isPureGreedyRealization_iff {D : Set H} {f : H} {fSeq dSeq : ℕ → H} :
    IsPureGreedyRealization D f fSeq dSeq ↔
      fSeq 0 = 0 ∧
        ∀ n : ℕ, IsGreedyMaxAtom D (f - fSeq n) (dSeq (n + 1)) ∧
          fSeq (n + 1) = fSeq n + ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ • dSeq (n + 1) := by
  simp [IsPureGreedyRealization, one_mul]

/-- One-step squared residual norm drop for matching pursuit:
`‖f - fSeq (n + 1)‖^2 = ‖f - fSeq n‖^2 - ⟪f - fSeq n, dSeq (n + 1)⟫^2`. -/
theorem norm_sub_sq_succ_of_isPureGreedyRealization {D : Set H}
    (hD : IsSymmetricUnitDictionary D) {f : H} {fSeq dSeq : ℕ → H}
    (hPG : IsPureGreedyRealization D f fSeq dSeq) (n : ℕ) :
    ‖f - fSeq (n + 1)‖ ^ 2 = ‖f - fSeq n‖ ^ 2 - ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ ^ 2 := by
  have h := norm_sub_sq_succ_of_isPureGreedyShrinkageRealization hD hPG n
  norm_num at h
  exact h

/-- Pushing a pure greedy realization along a linear isometry yields a pure greedy realization
for the image dictionary. -/
theorem IsPureGreedyRealization.image_linearIsometry {D : Set H} {f : H}
    {fSeq dSeq : ℕ → H} (hPG : IsPureGreedyRealization D f fSeq dSeq) (Φ : H →ₗᵢ[ℝ] H') :
    IsPureGreedyRealization (Φ '' D) (Φ f) (Φ ∘ fSeq) (Φ ∘ dSeq) :=
  IsPureGreedyShrinkageRealization.image_linearIsometry hPG Φ

/-- Strict inner-product gaps at every step construct a pure greedy realization. -/
theorem isPureGreedyRealization_of_strictGap {D : Set H} {f : H} {fSeq dSeq : ℕ → H}
    (h0 : fSeq 0 = 0)
    (hstep : ∀ n : ℕ, dSeq (n + 1) ∈ D ∧
      (∀ d' ∈ D, d' ≠ dSeq (n + 1) → ⟪f - fSeq n, d'⟫_ℝ < ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ) ∧
      fSeq (n + 1) = fSeq n + ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ • dSeq (n + 1)) :
    IsPureGreedyRealization D f fSeq dSeq :=
  isPureGreedyRealization_iff.mpr
    ⟨h0, fun n ↦ ⟨isGreedyMaxAtom_of_strictGap (hstep n).1 (hstep n).2.1, (hstep n).2.2⟩⟩

/-- When each greedy inner-product maximizer is separated from all other dictionary atoms by a
strict gap, the iterates `fSeq` and selected atoms `dSeq (n + 1)` of any matching pursuit
realization are uniquely determined. -/
theorem isPureGreedyRealization_unique_of_strictGap {D : Set H} {f : H} {fSeq dSeq : ℕ → H}
    (h0 : fSeq 0 = 0)
    (hstep : ∀ n : ℕ, dSeq (n + 1) ∈ D ∧
      (∀ d' ∈ D, d' ≠ dSeq (n + 1) → ⟪f - fSeq n, d'⟫_ℝ < ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ) ∧
      fSeq (n + 1) = fSeq n + ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ • dSeq (n + 1))
    {fSeq' dSeq' : ℕ → H} (hPG' : IsPureGreedyRealization D f fSeq' dSeq') :
    (∀ n, fSeq' n = fSeq n) ∧ ∀ n, dSeq' (n + 1) = dSeq (n + 1) := by
  rw [isPureGreedyRealization_iff] at hPG'
  have hf_eq : ∀ n, fSeq' n = fSeq n := by
    intro n
    induction n with
    | zero => exact hPG'.1.trans h0.symm
    | succ n ih =>
      obtain ⟨hmax', hup'⟩ := hPG'.2 n
      have hd_eq : dSeq' (n + 1) = dSeq (n + 1) := by
        by_contra hne
        have hlt := (hstep n).2.1 (dSeq' (n + 1)) hmax'.1 hne
        have hle : ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ ≤ ⟪f - fSeq n, dSeq' (n + 1)⟫_ℝ := by
          simpa [ih] using hmax'.2 (dSeq (n + 1)) (hstep n).1
        linarith
      rw [hup', ih, hd_eq, (hstep n).2.2]
  refine ⟨hf_eq, fun n ↦ ?_⟩
  obtain ⟨hmax', _⟩ := hPG'.2 n
  by_contra hne
  have hlt := (hstep n).2.1 (dSeq' (n + 1)) hmax'.1 hne
  have hle : ⟪f - fSeq n, dSeq (n + 1)⟫_ℝ ≤ ⟪f - fSeq n, dSeq' (n + 1)⟫_ℝ := by
    simpa [hf_eq n] using hmax'.2 (dSeq (n + 1)) (hstep n).1
  linarith

/-- Residual formulation of matching pursuit: `rSeq 0 = f`, `dSeq (n + 1)` minimizes
`⟪rSeq n, d⟫` in `D`, and `rSeq (n + 1) = rSeq n - ⟪rSeq n, dSeq (n + 1)⟫ • dSeq (n + 1)`. -/
def IsResidualPureGreedyRealization (D : Set H) (f : H) (rSeq dSeq : ℕ → H) : Prop :=
  rSeq 0 = f ∧
    ∀ n : ℕ, IsGreedyMinAtom D (rSeq n) (dSeq (n + 1)) ∧
      rSeq (n + 1) = rSeq n - ⟪rSeq n, dSeq (n + 1)⟫_ℝ • dSeq (n + 1)

/-- Definitional equation for `InnerProductSpace.IsResidualPureGreedyRealization`. -/
theorem isResidualPureGreedyRealization_def (D : Set H) (f : H) (rSeq dSeq : ℕ → H) :
    IsResidualPureGreedyRealization D f rSeq dSeq =
      (rSeq 0 = f ∧
        ∀ n : ℕ, IsGreedyMinAtom D (rSeq n) (dSeq (n + 1)) ∧
          rSeq (n + 1) = rSeq n - ⟪rSeq n, dSeq (n + 1)⟫_ℝ • dSeq (n + 1)) := rfl

/-- Characterization of `InnerProductSpace.IsResidualPureGreedyRealization`. -/
@[simp, grind =]
theorem isResidualPureGreedyRealization_iff {D : Set H} {f : H} {rSeq dSeq : ℕ → H} :
    IsResidualPureGreedyRealization D f rSeq dSeq ↔
      rSeq 0 = f ∧
        ∀ n : ℕ, IsGreedyMinAtom D (rSeq n) (dSeq (n + 1)) ∧
          rSeq (n + 1) = rSeq n - ⟪rSeq n, dSeq (n + 1)⟫_ℝ • dSeq (n + 1) := Iff.rfl

/-- For a symmetric dictionary, residual pure greedy realizations coincide with standard pure
greedy realizations via `fSeq n = f - rSeq n` and `dSeq' n = -dSeq n`. -/
theorem isResidualPureGreedyRealization_iff_isPureGreedyRealization {D : Set H}
    (hD : IsSymmetricUnitDictionary D) {f : H} {rSeq dSeq : ℕ → H} :
    IsResidualPureGreedyRealization D f rSeq dSeq ↔
      IsPureGreedyRealization D f (fun n ↦ f - rSeq n) (fun n ↦ -dSeq n) := by
  rw [isResidualPureGreedyRealization_iff, isPureGreedyRealization_iff]
  refine and_congr ⟨fun h0 ↦ by rw [h0, sub_self], fun h0 ↦ (sub_eq_zero.mp h0).symm⟩ ?_
  refine forall_congr' fun n ↦ ?_
  have hsub : f - (f - rSeq n) = rSeq n := sub_sub_cancel f (rSeq n)
  rw [hsub, isGreedyMaxAtom_neg_iff_isGreedyMinAtom hD]
  refine and_congr_right fun _ ↦ ?_
  have hterm : ⟪rSeq n, -dSeq (n + 1)⟫_ℝ • (-dSeq (n + 1)) =
      ⟪rSeq n, dSeq (n + 1)⟫_ℝ • dSeq (n + 1) := by
    rw [inner_neg_right, neg_smul_neg]
  rw [hterm]
  constructor
  · intro hr
    rw [hr]
    abel
  · intro hf
    have hneg : -rSeq (n + 1) = -(rSeq n - ⟪rSeq n, dSeq (n + 1)⟫_ℝ • dSeq (n + 1)) := by
      apply add_left_cancel (a := f)
      rw [← sub_eq_add_neg, hf]
      abel
    exact neg_injective hneg

end MatchingPursuit

/-! ### 3. Finite-Dimensional Obstruction and Infinite-Dimensional `ℓ²` Embedding -/

section DimensionObstructions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma finite_span_subset_of_finiteDimensional [FiniteDimensional ℝ H] (D : Set H) :
    ∃ S : Finset H, (S : Set H) ⊆ D ∧ Submodule.span ℝ D ≤ Submodule.span ℝ (S : Set H) := by
  classical
  set V : Submodule ℝ H := Submodule.span ℝ D
  let b := Module.finBasis ℝ V
  have hsub : ∀ i, ∃ s : Finset H, (s : Set H) ⊆ D ∧ (b i : H) ∈ Submodule.span ℝ (s : Set H) := by
    intro i
    obtain ⟨c, t, htD, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp (b i).property
    refine ⟨t, htD, hsum ▸ Submodule.sum_mem _ fun a ha ↦ ?_⟩
    exact Submodule.smul_mem _ (c a) (Submodule.subset_span ha)
  choose s hsD hsb using hsub
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_biUnion] at hd
    rcases hd with ⟨i, -, hdi⟩
    exact hsD i hdi
  · intro x hx
    have hval : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : H) := by
      have hcoe := congrArg V.subtype (b.sum_repr ⟨x, hx⟩).symm
      rw [map_sum] at hcoe
      simp_rw [map_smul] at hcoe
      exact hcoe
    rw [hval]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.span_mono
      (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem s (Finset.mem_univ i))) (hsb i)

/-- **Finite-dimensional exponential decay obstruction.** In a finite-dimensional real inner
product space, every matching pursuit realization starting from a nonzero `f ∈ K₁(D)` satisfies
exponential error decay `‖f - fSeq n‖^2 ≤ (1 - c^2)^n ‖f‖^2` for some `c ∈ (0, 1]`. -/
theorem exists_norm_sub_sq_le_pow_of_finiteDimensional [FiniteDimensional ℝ H]
    {D : Set H} (hD : IsSymmetricUnitDictionary D) {f : H} (hf : MemVariationSpace D f)
    (hne : f ≠ 0) {fSeq dSeq : ℕ → H} (hPG : IsPureGreedyRealization D f fSeq dSeq) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, ‖f - fSeq n‖ ^ 2 ≤ (1 - c ^ 2) ^ n * ‖f‖ ^ 2 := by
  classical
  set V : Submodule ℝ H := Submodule.span ℝ D
  have hfV : f ∈ V := by
    obtain ⟨t, ht, u, hu, rfl⟩ := hf
    dsimp only
    have hballV : variationBall D ⊆ (V : Set H) :=
      closure_minimal (convexHull_min Submodule.subset_span V.convex)
        V.isClosed_of_finiteDimensional
    exact V.smul_mem t (hballV hu)
  obtain ⟨S, hSD, hVS⟩ := finite_span_subset_of_finiteDimensional D
  have hSne : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hS0
    have hf0 : f ∈ (⊥ : Submodule ℝ H) := by
      simpa [hS0] using hVS hfV
    exact hne hf0
  let g : V → ℝ := fun v ↦ S.sup' hSne fun d ↦ |⟪(v : H), d⟫_ℝ|
  have hg_cont : Continuous g := by
    have hg_eq : g = S.sup' hSne (fun (d : H) (v : V) ↦ |⟪(v : H), d⟫_ℝ|) := by
      ext v
      simp [g]
    rw [hg_eq]
    refine Continuous.finset_sup' hSne fun d _ ↦ ?_
    exact (continuous_subtypeVal.inner continuous_const).abs
  have hsphere_ne : (sphere (0 : V) 1).Nonempty := by
    refine ⟨‖(⟨f, hfV⟩ : V)‖⁻¹ • ⟨f, hfV⟩, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    have hvf : (⟨f, hfV⟩ : V) ≠ 0 := by
      intro h0
      exact hne (congrArg Subtype.val h0)
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvf)
  obtain ⟨v₀, hv₀_sph, hv₀_min⟩ :=
    (isCompact_sphere (0 : V) 1).exists_isMinOn hsphere_ne hg_cont.continuousOn
  set c : ℝ := g v₀
  have hc_pos : 0 < c := by
    by_contra hc_le
    push Not at hc_le
    have hzeroS : ∀ d ∈ S, ⟪(v₀ : H), d⟫_ℝ = 0 := fun d hd ↦ by
      have habs : |⟪(v₀ : H), d⟫_ℝ| ≤ c := Finset.le_sup' (fun x ↦ |⟪(v₀ : H), x⟫_ℝ|) hd
      exact abs_nonpos_iff.mp (habs.trans hc_le)
    have hzeroV : ∀ w ∈ V, ⟪(v₀ : H), w⟫_ℝ = 0 := by
      intro w hw
      have hwS := hVS hw
      refine Submodule.span_induction ?_ (inner_zero_right _) ?_ ?_ hwS
      · intro d hd
        exact hzeroS d hd
      · intro x y _ _ hx hy
        rw [inner_add_right, hx, hy, add_zero]
      · intro a x _ hx
        rw [inner_smul_right, hx, mul_zero]
    have hv0_norm : ‖(v₀ : H)‖ ^ 2 = 0 := by
      simpa [real_inner_self_eq_norm_sq] using hzeroV (v₀ : H) v₀.property
    have hv0_one : ‖(v₀ : H)‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hv₀_sph
    nlinarith [hv0_norm, hv0_one]
  have hc_le_one : c ≤ 1 := by
    refine Finset.sup'_le hSne _ fun d hd ↦ ?_
    have hv0_one : ‖(v₀ : H)‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hv₀_sph
    have hle := abs_real_inner_le_norm (v₀ : H) d
    rwa [hv0_one, hD.norm_eq_one (hSD hd), mul_one] at hle
  have h1c_nonneg : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hr_mem : ∀ n : ℕ, f - fSeq n ∈ V := by
    intro n
    induction n with
    | zero => simpa [hPG.1] using hfV
    | succ n ih =>
      obtain ⟨hmax, hstep⟩ := hPG.2 n
      rw [hstep, sub_add_eq_sub_sub]
      exact V.sub_mem ih (V.smul_mem _ (Submodule.subset_span hmax.1))
  refine ⟨c, hc_pos, hc_le_one, fun n ↦ ?_⟩
  induction n with
  | zero => simp [hPG.1]
  | succ n ih =>
    have hstep_sq : ‖f - fSeq (n + 1)‖ ^ 2 ≤ (1 - c ^ 2) * ‖f - fSeq n‖ ^ 2 := by
      rw [norm_sub_sq_succ_of_isPureGreedyRealization hD hPG n]
      rcases eq_or_ne (f - fSeq n) 0 with hr0 | hrne
      · simp [hr0]
      · set r := f - fSeq n
        set ur : V := ‖r‖⁻¹ • ⟨r, hr_mem n⟩
        have hur_sph : ur ∈ sphere (0 : V) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hrne)
        have hgu : c ≤ g ur := hv₀_min hur_sph
        obtain ⟨d₀, hd₀S, hd₀_ge⟩ :=
          (Finset.le_sup'_iff hSne (f := fun d ↦ |⟪(ur : H), d⟫_ℝ|)).mp hgu
        have hr_norm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hrne
        have hur_coe : (ur : H) = ‖r‖⁻¹ • r := rfl
        rw [hur_coe, inner_smul_left, RCLike.conj_to_real, abs_mul,
          abs_of_pos (inv_pos.mpr hr_norm_pos), inv_mul_eq_div, le_div_iff₀ hr_norm_pos] at hd₀_ge
        obtain ⟨hmax, _⟩ := hPG.2 n
        have hinner_ge : c * ‖r‖ ≤ ⟪r, dSeq (n + 1)⟫_ℝ := by
          rcases le_or_gt 0 ⟪r, d₀⟫_ℝ with h0 | h0
          · rw [abs_of_nonneg h0] at hd₀_ge
            exact hd₀_ge.trans (hmax.2 d₀ (hSD hd₀S))
          · rw [abs_of_neg h0] at hd₀_ge
            have hneg_le : -⟪r, d₀⟫_ℝ ≤ ⟪r, dSeq (n + 1)⟫_ℝ := by
              simpa [inner_neg_right] using hmax.2 (-d₀) (hD.neg_mem (hSD hd₀S))
            exact hd₀_ge.trans hneg_le
        have hsq_ge : c ^ 2 * ‖r‖ ^ 2 ≤ ⟪r, dSeq (n + 1)⟫_ℝ ^ 2 := by
          nlinarith [mul_nonneg hc_pos.le (norm_nonneg r)]
        linarith
    calc ‖f - fSeq (n + 1)‖ ^ 2 ≤ (1 - c ^ 2) * ‖f - fSeq n‖ ^ 2 := hstep_sq
      _ ≤ (1 - c ^ 2) * ((1 - c ^ 2) ^ n * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ih h1c_nonneg
      _ = (1 - c ^ 2) ^ (n + 1) * ‖f‖ ^ 2 := by ring

/-- **Refutation of polynomial lower bounds in finite dimensions.** In any finite-dimensional real
inner product space, matching pursuit on a nonzero `f ∈ K₁(D)` cannot obey a polynomial lower
bound `‖f - fSeq n‖ ≥ C ‖f‖_{K₁(D)} n^{-α}` for `C > 0`. -/
theorem not_pureGreedy_rpow_lower_bound_of_finiteDimensional [FiniteDimensional ℝ H]
    {D : Set H} (hD : IsSymmetricUnitDictionary D) {f : H} (hf : MemVariationSpace D f)
    (hne : f ≠ 0) {fSeq dSeq : ℕ → H} (hPG : IsPureGreedyRealization D f fSeq dSeq)
    {C : ℝ} (hC : 0 < C) (α : ℝ) :
    ¬ ∀ n : ℕ, 1 ≤ n → C * variationNorm D f * (n : ℝ) ^ (-α) ≤ ‖f - fSeq n‖ := by
  intro hlb
  obtain ⟨c, hc_pos, hc_le, hdecay⟩ :=
    exists_norm_sub_sq_le_pow_of_finiteDimensional hD hf hne hPG
  set q : ℝ := 1 - c ^ 2
  have hq_nonneg : 0 ≤ q := by dsimp [q]; nlinarith
  have hq_lt : q < 1 := by dsimp [q]; nlinarith
  have hvn_pos : 0 < variationNorm D f := variationNorm_pos_of_ne_zero hD hf hne
  have hM_pos : 0 < (C * variationNorm D f) ^ 2 := sq_pos_of_pos (mul_pos hC hvn_pos)
  rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
  · have h1 := hlb 1 le_rfl
    have h1_sq : (C * variationNorm D f * ((1 : ℕ) : ℝ) ^ (-α)) ^ 2 ≤ ‖f - fSeq 1‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hd1 := hdecay 1
    rw [pow_one, ← hq0, zero_mul] at hd1
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1_sq
    linarith
  · have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * α) * q ^ n) atTop (𝓝 0) := by
      have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq_pos hq_lt)
      have hrexp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * α) (-Real.log q) hlog).comp
        tendsto_natCast_atTop_atTop
      refine hrexp.congr' (Eventually.of_forall fun n ↦ ?_)
      simp only [Function.comp_apply, neg_neg]
      rw [Real.exp_mul, Real.exp_log hq_pos, Real.rpow_natCast]
    have hf_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hev := (hlim.eventually_lt_const (div_pos hM_pos hf_pos)).and (eventually_ge_atTop 1)
    obtain ⟨n, hlt, hn1⟩ := hev.exists
    have hlb_n := hlb n hn1
    have hsq_lb : (C * variationNorm D f) ^ 2 * (n : ℝ) ^ (-2 * α) ≤ ‖f - fSeq n‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) hlb_n 2
      have hn_pos : (0 : ℝ) < n := by positivity
      have hrpow_sq : ((n : ℝ) ^ (-α)) ^ 2 = (n : ℝ) ^ (-2 * α) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
        ring_nf
      calc (C * variationNorm D f) ^ 2 * (n : ℝ) ^ (-2 * α)
          = (C * variationNorm D f) ^ 2 * ((n : ℝ) ^ (-α)) ^ 2 := by rw [hrpow_sq]
        _ = (C * variationNorm D f * (n : ℝ) ^ (-α)) ^ 2 := by ring
        _ ≤ ‖f - fSeq n‖ ^ 2 := hpow
    have hcomb := hsq_lb.trans (hdecay n)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hrpow_pos : 0 < (n : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos hn_pos _
    have hcancel : (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (-2 * α) = 1 := by
      rw [← Real.rpow_add hn_pos, show 2 * α + -2 * α = 0 by ring, Real.rpow_zero]
    have hcontr : (C * variationNorm D f) ^ 2 ≤ ((n : ℝ) ^ (2 * α) * q ^ n) * ‖f‖ ^ 2 := by
      calc (C * variationNorm D f) ^ 2
          = (n : ℝ) ^ (2 * α) * ((C * variationNorm D f) ^ 2 * (n : ℝ) ^ (-2 * α)) := by
              rw [← mul_assoc, mul_comm ((n : ℝ) ^ (2 * α)), mul_assoc, hcancel, mul_one]
        _ ≤ (n : ℝ) ^ (2 * α) * (q ^ n * ‖f‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcomb hrpow_pos.le
        _ = ((n : ℝ) ^ (2 * α) * q ^ n) * ‖f‖ ^ 2 := by ring
    have hcontr' : (C * variationNorm D f) ^ 2 / ‖f‖ ^ 2 ≤ (n : ℝ) ^ (2 * α) * q ^ n :=
      (div_le_iff₀ hf_pos).mpr hcontr
    linarith

/-- **Infinite-dimensional $\ell^2(\mathbb{N})$ embedding.** Every infinite-dimensional real
Hilbert space admits an isometric linear embedding of $\ell^2(\mathbb{N}; \mathbb{R})$. -/
theorem exists_linearIsometry_lp_two_of_not_finiteDimensional [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) :
    Nonempty (lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] H) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  have hwinf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let _ : Fintype w := Fintype.ofFinite w
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  let e : ℕ ↪ w := Infinite.natEmbedding w
  have hv : Orthonormal ℝ (b ∘ e) := b.orthonormal.comp e e.injective
  exact ⟨hv.orthogonalFamily.linearIsometry⟩

end DimensionObstructions

/-! ### 4. Concrete Benchmark Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Standard signed orthonormal basis dictionary on `ℝ²`: `{±e₀, ±e₁}`. -/
def finTwoOrthoDict : Set (EuclideanSpace ℝ (Fin 2)) :=
  {d | d = EuclideanSpace.single 0 1 ∨ d = -EuclideanSpace.single 0 1 ∨
    d = EuclideanSpace.single 1 1 ∨ d = -EuclideanSpace.single 1 1}

/-- The signed orthonormal basis dictionary on `ℝ²` is a symmetric unit-vector dictionary. -/
theorem isSymmetricUnitDictionary_finTwoOrthoDict :
    IsSymmetricUnitDictionary finTwoOrthoDict where
  norm_eq_one d hd := by
    rcases hd with rfl | rfl | rfl | rfl <;>
      simp [EuclideanSpace.single, PiLp.norm_single]
  neg_mem d hd := by
    rcases hd with rfl | rfl | rfl | rfl <;>
      simp [finTwoOrthoDict]

private lemma finTwoOrthoDict_eq_symm :
    finTwoOrthoDict = IsSymmetricUnitDictionary.symmUnion
      {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)} := by
  ext d
  simp only [finTwoOrthoDict, Set.mem_ofPred_eq, IsSymmetricUnitDictionary.mem_symmUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · rintro ((rfl | rfl) | (h | h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp h))
    · exact Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.mp h)))

/-- Positive separation witness between variation norm and Hilbert norm:
for `f = (1/2) e₀ + (1/2) e₁`, we have `‖f‖_{K₁} = 1` whereas `‖f‖ = √(1/2) < 1`. -/
theorem variationNorm_finTwoOrthoDict_half_half :
    let f : EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1
    MemVariationSpace finTwoOrthoDict f ∧
      variationNorm finTwoOrthoDict f = 1 ∧ ‖f‖ < 1 := by
  intro f
  have hD := isSymmetricUnitDictionary_finTwoOrthoDict
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ finTwoOrthoDict := Or.inl rfl
  have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ finTwoOrthoDict :=
    Or.inr (Or.inr (Or.inl rfl))
  have hf_ball : f ∈ variationBall finTwoOrthoDict := by
    refine subset_closure ?_
    exact (convex_convexHull ℝ finTwoOrthoDict) (subset_convexHull ℝ finTwoOrthoDict he0)
      (subset_convexHull ℝ finTwoOrthoDict he1) (by norm_num) (by norm_num) (by norm_num)
  have hf_mem : MemVariationSpace finTwoOrthoDict f := ⟨1, one_pos, by simpa using hf_ball⟩
  have hle : variationNorm finTwoOrthoDict f ≤ 1 :=
    variationNorm_le_of_mem_smul one_pos (by simpa using hf_ball)
  have hge : 1 ≤ variationNorm finTwoOrthoDict f := by
    refine le_csInf hf_mem fun t ht ↦ ?_
    rcases ht.2 with ⟨u, hu, htu⟩
    dsimp only at htu
    have hball_l1 : variationBall finTwoOrthoDict ⊆ {x | |x 0| + |x 1| ≤ 1} := by
      refine closure_minimal (convexHull_min ?_ ?_) ?_
      · intro d hd
        rcases hd with rfl | rfl | rfl | rfl <;>
          simp
      · intro x hx y hy a b ha hb _
        change |(a • x + b • y) 0| + |(a • x + b • y) 1| ≤ 1
        have hx' : |x 0| + |x 1| ≤ 1 := hx
        have hy' : |y 0| + |y 1| ≤ 1 := hy
        have h0 : |(a • x + b • y) 0| ≤ a * |x 0| + b * |y 0| := by
          simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
            abs_add_le (a * x 0) (b * y 0)
        have h1 : |(a • x + b • y) 1| ≤ a * |x 1| + b * |y 1| := by
          simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
            abs_add_le (a * x 1) (b * y 1)
        nlinarith
      · exact isClosed_le ((continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).add
          (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))) continuous_const
    have hu_l1 : |u 0| + |u 1| ≤ 1 := hball_l1 hu
    have hf0 : f 0 = 1 / 2 := by simp [f]
    have hf1 : f 1 = 1 / 2 := by simp [f]
    have htu0 : f 0 = t * u 0 := by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) htu.symm
    have htu1 : f 1 = t * u 1 := by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) htu.symm
    have hsum : 1 = t * (|u 0| + |u 1|) := by
      have h0 : |u 0| = (1 / 2) / t := by
        have := congrArg abs htu0
        rw [hf0, abs_mul, abs_of_pos ht.1] at this
        linarith [(div_eq_iff ht.1.ne').mpr (by linarith : (1 / 2 : ℝ) = |u 0| * t)]
      have h1 : |u 1| = (1 / 2) / t := by
        have := congrArg abs htu1
        rw [hf1, abs_mul, abs_of_pos ht.1] at this
        linarith [(div_eq_iff ht.1.ne').mpr (by linarith : (1 / 2 : ℝ) = |u 1| * t)]
      rw [h0, h1]
      field_simp [ht.1.ne']
      norm_num
    nlinarith [ht.1]
  have hnorm : ‖f‖ < 1 := by
    have hsq : ‖f‖ ^ 2 < 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [f, Fin.sum_univ_two, PiLp.single_apply]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  exact ⟨hf_mem, le_antisymm hle hge, hnorm⟩

/-- Exact two-step termination witness for matching pursuit with `finTwoOrthoDict` on
`f = e₀ + (1/2) e₁`. -/
theorem pureGreedy_finTwoOrthoDict_terminates :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let f : EuclideanSpace ℝ (Fin 2) := e0 + (1 / 2 : ℝ) • e1
    let dSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      if n = 1 then e0 else e1
    let fSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      if n = 0 then 0 else if n = 1 then e0 else f
    IsPureGreedyRealization finTwoOrthoDict f fSeq dSeq ∧ ∀ n ≥ 2, ‖f - fSeq n‖ = 0 := by
  intro e0 e1 f dSeq fSeq
  have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.single, PiLp.norm_single]
  have inner_e0_e1 : ⟪e0, e1⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_right]
  have inner_e1_e0 : ⟪e1, e0⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_right]
  have inner_f_e0 : ⟪f, e0⟫_ℝ = 1 := by
    simp [f, inner_add_left, inner_smul_left, he0_norm, inner_e1_e0]
  have inner_f_e1 : ⟪f, e1⟫_ℝ = 1 / 2 := by
    simp [f, inner_add_left, inner_smul_left, inner_e0_e1, he1_norm]
  refine ⟨isPureGreedyRealization_iff.mpr ⟨rfl, fun n ↦ ?_⟩, fun n hn ↦ ?_⟩
  · rcases n with _ | _ | n
    · refine ⟨⟨Or.inl rfl, fun d' hd' ↦ ?_⟩, ?_⟩
      · rcases hd' with rfl | rfl | rfl | rfl <;>
          simp [fSeq, dSeq, inner_neg_right, inner_f_e0, inner_f_e1,
            show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = e0 from rfl,
            show EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = e1 from rfl] <;>
          norm_num
      · simp [fSeq, dSeq, inner_f_e0]
    · refine ⟨⟨Or.inr (Or.inr (Or.inl rfl)), fun d' hd' ↦ ?_⟩, ?_⟩
      · have hres : f - fSeq 1 = (1 / 2 : ℝ) • e1 := by simp [fSeq, f]
        rcases hd' with rfl | rfl | rfl | rfl <;>
          simp [hres, dSeq, inner_smul_left, inner_neg_right, inner_e1_e0, he1_norm,
            show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = e0 from rfl,
            show EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = e1 from rfl]
      · simp [fSeq, dSeq, f, inner_smul_left, he1_norm]
    · refine ⟨⟨Or.inr (Or.inr (Or.inl rfl)), fun d' hd' ↦ ?_⟩, ?_⟩
      · simp [fSeq]
      · simp [fSeq]
  · have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    simp [fSeq, hn0, hn1]

end Witnesses

end InnerProductSpace

end
