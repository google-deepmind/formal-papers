module

public import PaperLib.Dynamics.Hamiltonian.NBodyGeometry.Dziobek
public import Mathlib.Analysis.Convex.Independent

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Radon

/-!
# Strictly Convex Configurations, Planar Convex Quadrilaterals, and the Simó–Yoccoz Conjecture

Develops strictly convex $N$-body configurations, sequentially ordered planar convex
quadrilaterals, and the Simó–Yoccoz planar four-body conjecture:

1. **Strictly convex configurations** (`PaperLib.Dynamics.NBodyGeometry.IsStrictlyConvexConfig`,
   `PaperLib.Dynamics.NBodyGeometry.isStrictlyConvexConfig_iff_convexIndependent`,
   `PaperLib.Dynamics.NBodyGeometry.isStrictlyConvexConfig_iff_extremePoints`): collision-free
   configurations
   in which no
   body lies in the convex hull of the remaining bodies, equivalence with `ConvexIndependent ℝ q`
   and extreme points of `convexHull ℝ (Set.range q)`, and full similarity/permutation invariances.
2. **Sequentially ordered planar convex quadrilaterals**
   (`PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad`,
   `PaperLib.Dynamics.NBodyGeometry.quadCyclePerm`,
   `PaperLib.Dynamics.NBodyGeometry.quadReflectPerm`,
   `PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad.isStrictlyConvexConfig`,
   `PaperLib.Dynamics.NBodyGeometry.exists_perm_isSequentiallyOrderedConvexQuad`,
   `PaperLib.Dynamics.NBodyGeometry.isStrictlyConvexConfig_and_not_collinear_iff_exists_perm`):
   non-collinear
   $4$-tuples in
   `EuclideanSpace ℝ (Fin 2)` whose open diagonals intersect, dihedral cyclic/reflection invariance,
   similarity invariance, and Radon-partition characterization.
3. **The Simó–Yoccoz planar four-body conjecture**
   (`PaperLib.Dynamics.NBodyGeometry.SimoYoccozUniquenessFor`,
   `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjectureFor`,
   `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjecture`,
   `PaperLib.Dynamics.NBodyGeometry.simoYoccozConjecture_iff_id`,
   `PaperLib.Dynamics.NBodyGeometry.simoYoccozConjectureFor_iff_centered_unit_inertia`,
   `PaperLib.Dynamics.NBodyGeometry.simoYoccozConjectureFor_iff_isCentralConfiguration`,
   `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjecture.exists_strictlyConvex_dziobek_and_unique`):
   canonical `Prop`
   predicates (Albouy–Fu–Sun uniqueness sub-conjecture and full existence-plus-uniqueness up to
   similarity in each cyclic order), identity-ordering reduction, centered unit-inertia reduction,
   and conditional consequences proved under standard Lean axioms.

## Main declarations

- `PaperLib.Dynamics.NBodyGeometry.IsStrictlyConvexConfig`,
  `PaperLib.Dynamics.NBodyGeometry.isStrictlyConvexConfig_iff_convexIndependent`,
  `PaperLib.Dynamics.NBodyGeometry.isStrictlyConvexConfig_iff_extremePoints`,
  `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig.isStrictlyConvexConfig_iff`:
  strictly convex configurations, convex-independence and extreme-point characterizations, and
  similarity invariance.
- `PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad`,
  `PaperLib.Dynamics.NBodyGeometry.quadCyclePerm`,
  `PaperLib.Dynamics.NBodyGeometry.quadReflectPerm`,
  `PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad.isStrictlyConvexConfig`,
  `PaperLib.Dynamics.NBodyGeometry.exists_perm_isSequentiallyOrderedConvexQuad`,
  `PaperLib.Dynamics.NBodyGeometry.isStrictlyConvexConfig_and_not_collinear_iff_exists_perm`:
  sequentially ordered planar convex quadrilaterals and Radon-partition permutation equivalence.
- `PaperLib.Dynamics.NBodyGeometry.SimoYoccozUniquenessFor`,
  `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjectureFor`,
  `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjecture`,
  `PaperLib.Dynamics.NBodyGeometry.simoYoccozConjecture_iff_id`,
  `PaperLib.Dynamics.NBodyGeometry.simoYoccozUniquenessFor_iff_centered_unit_inertia`,
  `PaperLib.Dynamics.NBodyGeometry.simoYoccozConjectureFor_iff_centered_unit_inertia`,
  `PaperLib.Dynamics.NBodyGeometry.simoYoccozConjectureFor_iff_isCentralConfiguration`,
  `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjecture.exists_strictlyConvex_dziobek_and_unique`:
  canonical `Prop` predicates, reductions, and conditional theorems for the Simó–Yoccoz
  conjecture.

## References

* Manuele Santoprete, *On the Uniqueness of Co-circular Four Body Central Configurations*,
  arXiv:2302.10089 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics.NBodyGeometry

open _root_.Dynamics

open scoped InnerProductSpace

/-! ### Strictly convex configurations -/

section StrictConvexity

variable {N : ℕ} {E : Type*}

/-- An $N$-body configuration `q : Fin N → E` is **strictly convex** if it is collision-free and no
body lies in the convex hull of the remaining bodies (`q i ∉ convexHull ℝ (q '' (Set.univ \ {i}))`
for all `i`). -/
def IsStrictlyConvexConfig [AddCommMonoid E] [Module ℝ E] (q : Fin N → E) : Prop :=
  IsCollisionFree q ∧ ∀ i : Fin N, q i ∉ convexHull ℝ (q '' (Set.univ \ {i}))

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.IsStrictlyConvexConfig`. -/
lemma isStrictlyConvexConfig_def [AddCommMonoid E] [Module ℝ E] (q : Fin N → E) :
    IsStrictlyConvexConfig q =
      (IsCollisionFree q ∧ ∀ i : Fin N, q i ∉ convexHull ℝ (q '' (Set.univ \ {i}))) := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.IsStrictlyConvexConfig`. -/
@[grind =]
lemma isStrictlyConvexConfig_iff [AddCommMonoid E] [Module ℝ E] {q : Fin N → E} :
    IsStrictlyConvexConfig q ↔
      IsCollisionFree q ∧ ∀ i : Fin N, q i ∉ convexHull ℝ (q '' (Set.univ \ {i})) := by rfl

/-- Every strictly convex configuration is collision-free. -/
lemma IsStrictlyConvexConfig.isCollisionFree [AddCommMonoid E] [Module ℝ E] {q : Fin N → E}
    (hq : IsStrictlyConvexConfig q) : IsCollisionFree q := hq.1

/-- In a strictly convex configuration, no body lies in the convex hull of the others. -/
lemma IsStrictlyConvexConfig.notMem_convexHull [AddCommMonoid E] [Module ℝ E] {q : Fin N → E}
    (hq : IsStrictlyConvexConfig q) (i : Fin N) :
    q i ∉ convexHull ℝ (q '' (Set.univ \ {i})) := hq.2 i

section GroupConvex

variable [AddCommGroup E] [Module ℝ E]

/-- Strict convexity of `q : Fin N → E` is equivalent to Mathlib's `ConvexIndependent ℝ q`. -/
theorem isStrictlyConvexConfig_iff_convexIndependent {q : Fin N → E} :
    IsStrictlyConvexConfig q ↔ ConvexIndependent ℝ q := by
  refine ⟨fun ⟨_, hnot⟩ s i hi ↦ by_contra fun his ↦ hnot i
    (convexHull_mono (Set.image_mono (Set.subset_sdiff_singleton (Set.subset_univ s) his)) hi),
    fun hc ↦ ⟨isCollisionFree_iff.mpr fun i j hij h ↦ hij (hc.injective h),
      fun i ↦ convexIndependent_iff_notMem_convexHull_sdiff.mp hc i Set.univ⟩⟩

private lemma notMem_convexHull_sdiff_mem_extremePoints {s : Set E} {x : E} (hx : x ∈ s)
    (hnot : x ∉ convexHull ℝ (s \ {x})) : x ∈ (convexHull ℝ s).extremePoints ℝ := by
  rw [(convex_convexHull ℝ s).mem_extremePoints_iff_convex_sdiff]
  refine ⟨subset_convexHull ℝ s hx, ?_⟩
  by_cases hne : (s \ {x}).Nonempty
  · have hjoin : convexHull ℝ s = convexJoin ℝ {x} (convexHull ℝ (s \ {x})) := by
      nth_rw 1 [← Set.insert_sdiff_self_of_mem hx, convexHull_insert hne]
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨(convex_convexHull ℝ s) hy₁.1 hy₂.1 ha hb hab, fun hEq ↦ ?_⟩
    rcases mem_convexJoin.mp (hjoin ▸ hy₁.1) with ⟨x₁, hx₁, c₁, hc₁, u₁, v₁, _, hv₁, huv₁, hy₁_eq⟩
    rcases mem_convexJoin.mp (hjoin ▸ hy₂.1) with ⟨x₂, hx₂, c₂, hc₂, u₂, v₂, _, hv₂, huv₂, hy₂_eq⟩
    rw [Set.mem_singleton_iff] at hx₁ hx₂ hEq; subst x₁; subst x₂
    have hv₁_pos : 0 < v₁ := lt_of_le_of_ne hv₁ fun hv0 ↦
      hy₁.2 (by simpa [← hv0, show u₁ = 1 by linarith] using hy₁_eq.symm)
    have hv₂_pos : 0 < v₂ := lt_of_le_of_ne hv₂ fun hv0 ↦
      hy₂.2 (by simpa [← hv0, show u₂ = 1 by linarith] using hy₂_eq.symm)
    let B : ℝ := a * v₁ + b * v₂
    have hB_pos : 0 < B := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      exacts [by simpa [B, show b = 1 by linarith] using hv₂_pos,
        add_pos_of_pos_of_nonneg (mul_pos ha' hv₁_pos) (mul_nonneg hb hv₂)]
    have hB_eq : B = 1 - (a * u₁ + b * u₂) := by dsimp [B]; nlinarith [huv₁, huv₂, hab]
    have hxC : B • x = (a * v₁) • c₁ + (b * v₂) • c₂ := by
      rw [hB_eq, sub_smul, one_smul]; nth_rw 1 [← hEq]; rw [← hy₁_eq, ← hy₂_eq]; module
    have hx_eq : x = (a * v₁ / B) • c₁ + (b * v₂ / B) • c₂ := by
      rw [← inv_smul_smul₀ hB_pos.ne' x, hxC, smul_add, smul_smul, smul_smul]; congr 2 <;> ring
    exact hnot (hx_eq ▸ convex_convexHull ℝ (s \ {x}) hc₁ hc₂
      (div_nonneg (mul_nonneg ha hv₁) hB_pos.le) (div_nonneg (mul_nonneg hb hv₂) hB_pos.le)
      (by dsimp [B]; rw [← add_div, div_self hB_pos.ne']))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsx : s = {x} := by
      ext y; simp only [Set.mem_singleton_iff]
      exact ⟨fun hy ↦ by_contra fun hyx ↦ Set.eq_empty_iff_forall_notMem.mp hne y ⟨hy, hyx⟩,
        fun hy ↦ hy ▸ hx⟩
    rw [hsx, convexHull_singleton, Set.sdiff_self]
    exact convex_empty

/-- Strict convexity is equivalent to being collision-free with every point an extreme point of
`convexHull ℝ (Set.range q)`. -/
theorem isStrictlyConvexConfig_iff_extremePoints {q : Fin N → E} :
    IsStrictlyConvexConfig q ↔
      IsCollisionFree q ∧ ∀ i : Fin N, q i ∈ (convexHull ℝ (Set.range q)).extremePoints ℝ := by
  constructor
  · rintro ⟨hcf, hnot⟩
    refine ⟨hcf, fun i ↦ notMem_convexHull_sdiff_mem_extremePoints (Set.mem_range_self i) ?_⟩
    have himg : q '' (Set.univ \ {i}) = Set.range q \ {q i} := by
      ext y
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
        Set.mem_range]
      exact ⟨fun ⟨j, hji, h⟩ ↦ ⟨⟨j, h⟩,
          fun heq ↦ hji (by_contra fun hne ↦ hcf.ne hne (h.trans heq))⟩,
        fun ⟨⟨j, h⟩, hne⟩ ↦ ⟨j, fun heq ↦ hne (h ▸ congrArg q heq), h⟩⟩
    simpa [himg] using hnot i
  · rintro ⟨hcf, hext⟩
    rw [isStrictlyConvexConfig_iff_convexIndependent]
    let f : Fin N ↪ (convexHull ℝ (Set.range q)).extremePoints ℝ :=
      ⟨fun i ↦ ⟨q i, hext i⟩, fun i j h ↦ by_contra fun hij ↦ hcf.ne hij (congrArg (·.val) h)⟩
    convert ((convex_convexHull ℝ (Set.range q)).convexIndependent_extremePoints).comp_embedding f
    rfl

private lemma isStrictlyConvexConfig_comp_affine_injective {F : Type*} [AddCommGroup F]
    [Module ℝ F] (f : F →ᵃ[ℝ] E) (hf : Function.Injective f) (q : Fin N → F) :
    IsStrictlyConvexConfig (f ∘ q) ↔ IsStrictlyConvexConfig q := by
  rw [isStrictlyConvexConfig_iff, isStrictlyConvexConfig_iff,
    show IsCollisionFree (f ∘ q) ↔ IsCollisionFree q by
      simp only [isCollisionFree_iff, Function.comp_apply, hf.ne_iff]]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [show (f ∘ q) '' (Set.univ \ {i}) = f '' (q '' (Set.univ \ {i})) by ext y; simp,
    ← AffineMap.image_convexHull]
  exact not_congr hf.mem_set_image

/-- Translation invariance of `PaperLib.Dynamics.NBodyGeometry.IsStrictlyConvexConfig`. -/
theorem isStrictlyConvexConfig_add_const_iff (q : Fin N → E) (v : E) :
    IsStrictlyConvexConfig (fun i ↦ q i + v) ↔ IsStrictlyConvexConfig q := by
  let f := (AffineEquiv.constVAdd ℝ E v).toAffineMap
  rw [show (fun i ↦ q i + v) = f ∘ q from funext fun i ↦ by simp [f, vadd_eq_add, add_comm]]
  exact isStrictlyConvexConfig_comp_affine_injective f (AffineEquiv.injective _) q

/-- Index-permutation invariance of `PaperLib.Dynamics.NBodyGeometry.IsStrictlyConvexConfig`. -/
theorem isStrictlyConvexConfig_comp_equiv_iff (σ : Fin N ≃ Fin N) (q : Fin N → E) :
    IsStrictlyConvexConfig (q ∘ σ) ↔ IsStrictlyConvexConfig q := by
  rw [isStrictlyConvexConfig_iff, isStrictlyConvexConfig_iff, isCollisionFree_comp_equiv_iff]
  refine and_congr_right fun _ ↦ ?_
  have himg : ∀ i : Fin N, (q ∘ σ) '' (Set.univ \ {i}) = q '' (Set.univ \ {σ i}) := fun i ↦ by
    ext y
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
      Function.comp_apply]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨σ j, fun hs ↦ hj (σ.injective hs), h⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨σ.symm j, fun hs ↦ hj (by rw [← hs, σ.apply_symm_apply]), by simpa using h⟩⟩
  simp_rw [himg, Function.comp_apply]
  exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

end GroupConvex

/-- Nonzero scalar homothety invariance of `PaperLib.Dynamics.NBodyGeometry.IsStrictlyConvexConfig`.
-/
theorem isStrictlyConvexConfig_smul_iff [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    (hr : r ≠ 0) (q : Fin N → E) :
    IsStrictlyConvexConfig (r • q) ↔ IsStrictlyConvexConfig q :=
  isStrictlyConvexConfig_comp_affine_injective (LinearMap.lsmul ℝ E r).toAffineMap
    (fun _ _ h ↦ by simpa [inv_smul_smul₀ hr] using congrArg (r⁻¹ • ·) h) q

/-- Linear-isometry invariance of `PaperLib.Dynamics.NBodyGeometry.IsStrictlyConvexConfig`. -/
theorem isStrictlyConvexConfig_comp_linearIsometry_iff {F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : F →ₗᵢ[ℝ] E)
    (q : Fin N → F) :
    IsStrictlyConvexConfig (ι ∘ q) ↔ IsStrictlyConvexConfig q :=
  isStrictlyConvexConfig_comp_affine_injective ι.toLinearMap.toAffineMap ι.injective q

/-- Euclidean similarity invariance of `PaperLib.Dynamics.NBodyGeometry.IsStrictlyConvexConfig`. -/
theorem IsSimilarConfig.isStrictlyConvexConfig_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q₁ q₂ : Fin N → E} (h : IsSimilarConfig q₁ q₂) :
    IsStrictlyConvexConfig q₁ ↔ IsStrictlyConvexConfig q₂ := by
  rcases isSimilarConfig_iff.mp h with ⟨k, L, v, hk, h⟩
  rw [show q₂ = fun i ↦ (k • (L.toLinearIsometry ∘ q₁)) i + v from funext h,
    isStrictlyConvexConfig_add_const_iff, isStrictlyConvexConfig_smul_iff hk.ne',
    isStrictlyConvexConfig_comp_linearIsometry_iff]

end StrictConvexity

/-! ### Sequentially ordered planar convex quadrilaterals -/

section ConvexQuadAndOrdering

private lemma notMem_convexHull_quad {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x₀ x₁ x₂ x₃ : E} (hnc : ¬ Collinear ℝ ({x₀, x₁, x₂, x₃} : Set E))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hdiag : (1 - s) • x₀ + s • x₂ = (1 - t) • x₁ + t • x₃) :
    x₀ ∉ convexHull ℝ ({x₁, x₂, x₃} : Set E) := by
  intro hx₀
  have hsub : convexHull ℝ ({x₁, x₂, x₃} : Set E) ⊆ {y | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a + b + c = 1 ∧ y = a • x₁ + b • x₂ + c • x₃} := convexHull_min
    (by rintro y (rfl | rfl | rfl)
        exacts [⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩,
          ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩,
          ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩])
    (by rintro _ ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, h1, rfl⟩ _ ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, h2, rfl⟩
          u v hu hv huv
        exact ⟨u * a₁ + v * a₂, u * b₁ + v * b₂, u * c₁ + v * c₂, by positivity, by positivity,
          by positivity, by linear_combination u * h1 + v * h2 + huv, by module⟩)
  rcases hsub hx₀ with ⟨a, b, c, _, hb, _, habc, hx₀_eq⟩
  let w : Fin 3 → ℝ := ![(1 - s) * a - (1 - t), (1 - s) * b + s, (1 - s) * c - t]
  let y : Fin 3 → E := ![x₁, x₂, x₃]
  have hwsum : ∑ i : Fin 3, w i = 0 := by
    rw [Fin.sum_univ_three]; dsimp [w]; linear_combination (1 - s) * habc
  have hvsum : ∑ i : Fin 3, w i • y i = 0 := by
    rw [Fin.sum_univ_three]; dsimp [w, y]; rw [hx₀_eq] at hdiag
    linear_combination (norm := module) hdiag
  have hw1 : w 1 ≠ 0 := by dsimp [w]; linarith [mul_nonneg (sub_nonneg.mpr hs.2.le) hb, hs.1]
  have hle1 : Module.finrank ℝ (vectorSpan ℝ ({x₁, x₂, x₃} : Set E)) ≤ 1 := by
    have hnot_aff : ¬ AffineIndependent ℝ y := fun haff ↦
      hw1 ((affineIndependent_iff.mp haff) Finset.univ w hwsum hvsum 1 (Finset.mem_univ 1))
    rw [show ({x₁, x₂, x₃} : Set E) = Set.range y by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
        Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_fin_one, IsEmpty.exists_iff, or_false, y]; tauto]
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ y (n := 2) (by decide)] at hnot_aff
    omega
  have hx₀_span : x₀ -ᵥ x₁ ∈ vectorSpan ℝ ({x₁, x₂, x₃} : Set E) := by
    rw [show x₀ -ᵥ x₁ = b • (x₂ -ᵥ x₁) + c • (x₃ -ᵥ x₁) by
      rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, hx₀_eq, show a = 1 - b - c by linarith]; module]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))
  have hle_vs : vectorSpan ℝ ({x₀, x₁, x₂, x₃} : Set E) ≤ vectorSpan ℝ ({x₁, x₂, x₃} : Set E) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro z ⟨u, hu, v, hv, rfl⟩; dsimp only
    have hmem : ∀ p ∈ ({x₀, x₁, x₂, x₃} : Set E),
        p -ᵥ x₁ ∈ vectorSpan ℝ ({x₁, x₂, x₃} : Set E) := by
      rintro p (rfl | rfl | rfl | rfl)
      exacts [hx₀_span, by simp, vsub_mem_vectorSpan ℝ (by simp) (by simp),
        vsub_mem_vectorSpan ℝ (by simp) (by simp)]
    rw [← vsub_sub_vsub_cancel_right u v x₁]
    exact Submodule.sub_mem _ (hmem u hu) (hmem v hv)
  exact hnc ((collinear_iff_finrank_le_one).mpr ((Submodule.finrank_mono hle_vs).trans hle1))

/-- A planar $4$-body configuration `q : Fin 4 → EuclideanSpace ℝ (Fin 2)` is a **sequentially
ordered convex quadrilateral** if its vertices are non-collinear and its opposite open diagonals
`openSegment ℝ (q 0) (q 2)` and `openSegment ℝ (q 1) (q 3)` intersect. -/
def IsSequentiallyOrderedConvexQuad (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬ Collinear ℝ (Set.range q) ∧ (openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)).Nonempty

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad`. -/
lemma isSequentiallyOrderedConvexQuad_def (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    IsSequentiallyOrderedConvexQuad q = (¬ Collinear ℝ (Set.range q) ∧
      (openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)).Nonempty) := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad`. -/
@[simp, grind =]
lemma isSequentiallyOrderedConvexQuad_iff {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} :
    IsSequentiallyOrderedConvexQuad q ↔ ¬ Collinear ℝ (Set.range q) ∧
      (openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)).Nonempty := by rfl

/-- Every sequentially ordered convex quadrilateral is non-collinear. -/
lemma IsSequentiallyOrderedConvexQuad.not_collinear {q : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hq : IsSequentiallyOrderedConvexQuad q) : ¬ Collinear ℝ (Set.range q) := hq.1

/-- The $4$-cycle permutation `(0 1 2 3)` on `Fin 4`. -/
def quadCyclePerm : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The diagonal reflection permutation swapping indices `1` and `3` on `Fin 4`. -/
def quadReflectPerm : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 2, 1]
  invFun := ![0, 3, 2, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Cyclic shift invariance of `PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad`. -/
theorem isSequentiallyOrderedConvexQuad_comp_quadCyclePerm_iff
    (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    IsSequentiallyOrderedConvexQuad (q ∘ quadCyclePerm) ↔ IsSequentiallyOrderedConvexQuad q := by
  simp only [isSequentiallyOrderedConvexQuad_iff, Set.range_comp, EquivLike.range_eq_univ,
    Set.image_univ, Function.comp_apply]
  refine and_congr_right fun _ ↦ ?_
  rw [show quadCyclePerm 0 = 1 by rfl, show quadCyclePerm 2 = 3 by rfl,
    show quadCyclePerm 1 = 2 by rfl, show quadCyclePerm 3 = 0 by rfl,
    openSegment_symm ℝ (q 2) (q 0), Set.inter_comm (openSegment ℝ (q 1) (q 3))]

/-- Diagonal reflection invariance of
`PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad`. -/
theorem isSequentiallyOrderedConvexQuad_comp_quadReflectPerm_iff
    (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    IsSequentiallyOrderedConvexQuad (q ∘ quadReflectPerm) ↔
      IsSequentiallyOrderedConvexQuad q := by
  simp only [isSequentiallyOrderedConvexQuad_iff, Set.range_comp, EquivLike.range_eq_univ,
    Set.image_univ, Function.comp_apply]
  refine and_congr_right fun _ ↦ ?_
  rw [show quadReflectPerm 0 = 0 by rfl, show quadReflectPerm 2 = 2 by rfl,
    show quadReflectPerm 1 = 3 by rfl, show quadReflectPerm 3 = 1 by rfl,
    openSegment_symm ℝ (q 3) (q 1)]

private lemma isSequentiallyOrderedConvexQuad_notMem_zero
    {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} (hq : IsSequentiallyOrderedConvexQuad q) :
    q 0 ∉ convexHull ℝ (q '' (Set.univ \ {0})) := by
  rcases hq with ⟨hnc, p, hp02, hp13⟩
  rw [openSegment_eq_image] at hp02 hp13
  rcases hp02 with ⟨s, hs, hsEq⟩
  rcases hp13 with ⟨t, _, htEq⟩
  have hdiag : (1 - s) • q 0 + s • q 2 = (1 - t) • q 1 + t • q 3 := by
    simpa [AffineMap.lineMap_apply_module] using hsEq.trans htEq.symm
  have hrange : Set.range q = ({q 0, q 1, q 2, q 3} : Set _) := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have himg : q '' (Set.univ \ {0}) = {q 1, q 2, q 3} := by
    ext x; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
      Set.mem_insert_iff]
    exact ⟨fun ⟨j, hne, hy⟩ ↦ by subst hy; fin_cases j <;> simp at hne ⊢,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩⟩
  rw [himg]
  exact notMem_convexHull_quad (hrange ▸ hnc) hs hdiag

/-- Any sequentially ordered planar convex quadrilateral is strictly convex. -/
theorem IsSequentiallyOrderedConvexQuad.isStrictlyConvexConfig
    {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} (hq : IsSequentiallyOrderedConvexQuad q) :
    IsStrictlyConvexConfig q := by
  have hrot : ∀ (i : Fin 4) (σ : Equiv.Perm (Fin 4)), σ 0 = i →
      IsSequentiallyOrderedConvexQuad (q ∘ σ) →
      q i ∉ convexHull ℝ (q '' (Set.univ \ {i})) := fun i σ hσ hqσ hmem ↦ by
    have himg : q '' (Set.univ \ {i}) = (q ∘ σ) '' (Set.univ \ {0}) := by
      ext y; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and, Function.comp_apply]
      exact ⟨fun ⟨j, hj, hjy⟩ ↦ ⟨σ.symm j,
          fun h0 ↦ hj (by rw [← hσ, ← h0, σ.apply_symm_apply]), by simpa using hjy⟩,
        fun ⟨j, hj, hjy⟩ ↦ ⟨σ j, fun hji ↦ hj (σ.injective (hji.trans hσ.symm)), hjy⟩⟩
    rw [show q i = (q ∘ σ) 0 by simp [hσ], himg] at hmem
    exact isSequentiallyOrderedConvexQuad_notMem_zero hqσ hmem
  have hnot : ∀ i : Fin 4, q i ∉ convexHull ℝ (q '' (Set.univ \ {i})) := fun i ↦ by
    fin_cases i
    · exact hrot 0 1 rfl hq
    · exact hrot 1 quadCyclePerm rfl
        ((isSequentiallyOrderedConvexQuad_comp_quadCyclePerm_iff q).mpr hq)
    · exact hrot 2 (quadCyclePerm * quadCyclePerm) rfl (by
        change IsSequentiallyOrderedConvexQuad ((q ∘ quadCyclePerm) ∘ quadCyclePerm)
        rwa [isSequentiallyOrderedConvexQuad_comp_quadCyclePerm_iff,
          isSequentiallyOrderedConvexQuad_comp_quadCyclePerm_iff])
    · exact hrot 3 quadCyclePerm.symm rfl (by
        have h1 : (q ∘ quadCyclePerm.symm) ∘ quadCyclePerm = q := funext fun j ↦ by simp
        rwa [← isSequentiallyOrderedConvexQuad_comp_quadCyclePerm_iff (q ∘ quadCyclePerm.symm), h1])
  exact isStrictlyConvexConfig_iff.mpr ⟨isCollisionFree_iff.mpr fun i j hij h ↦
    hnot i (subset_convexHull ℝ _ ⟨j, ⟨Set.mem_univ j, by simpa using hij.symm⟩, h.symm⟩), hnot⟩

private lemma isSequentiallyOrderedConvexQuad_comp_affineEquiv_iff
    (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    IsSequentiallyOrderedConvexQuad (T ∘ q) ↔ IsSequentiallyOrderedConvexQuad q := by
  simp only [isSequentiallyOrderedConvexQuad_iff, Set.range_comp, Function.comp_apply]
  refine and_congr ?_ ?_
  · rw [collinear_iff_finrank_le_one, collinear_iff_finrank_le_one,
      show (⇑T '' Set.range q) = (T.toAffineMap '' Set.range q) from rfl,
      ← AffineMap.map_vectorSpan,
      show Submodule.map T.toAffineMap.linear (vectorSpan ℝ (Set.range q)) =
        Submodule.map T.linear.toLinearMap (vectorSpan ℝ (Set.range q)) from rfl,
      LinearEquiv.finrank_map_eq]
  · have himg : openSegment ℝ (T (q 0)) (T (q 2)) ∩ openSegment ℝ (T (q 1)) (T (q 3)) =
        T.toAffineMap '' (openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)) := by
      rw [Set.image_inter (show Function.Injective T.toAffineMap from T.injective),
        image_openSegment _ T.toAffineMap, image_openSegment _ T.toAffineMap]; rfl
    rw [himg, Set.image_nonempty]

/-- Translation invariance of `PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad`. -/
theorem isSequentiallyOrderedConvexQuad_add_const_iff (q : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    IsSequentiallyOrderedConvexQuad (fun i ↦ q i + v) ↔ IsSequentiallyOrderedConvexQuad q := by
  let T := AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) v
  rw [show (fun i ↦ q i + v) = T ∘ q from funext fun i ↦ by simp [T, vadd_eq_add, add_comm]]
  exact isSequentiallyOrderedConvexQuad_comp_affineEquiv_iff T q

/-- Nonzero scalar homothety invariance of
`PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad`.
-/
theorem isSequentiallyOrderedConvexQuad_smul_iff {r : ℝ} (hr : r ≠ 0)
    (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    IsSequentiallyOrderedConvexQuad (r • q) ↔ IsSequentiallyOrderedConvexQuad q :=
  isSequentiallyOrderedConvexQuad_comp_affineEquiv_iff
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) r hr).toAffineEquiv q

/-- Linear-isometry-equivalence invariance of
`PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad`. -/
theorem isSequentiallyOrderedConvexQuad_comp_linearIsometryEquiv_iff
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    IsSequentiallyOrderedConvexQuad (L ∘ q) ↔ IsSequentiallyOrderedConvexQuad q :=
  isSequentiallyOrderedConvexQuad_comp_affineEquiv_iff L.toLinearEquiv.toAffineEquiv q

/-- Euclidean similarity invariance of
`PaperLib.Dynamics.NBodyGeometry.IsSequentiallyOrderedConvexQuad`. -/
theorem IsSimilarConfig.isSequentiallyOrderedConvexQuad_iff
    {q₁ q₂ : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h : IsSimilarConfig q₁ q₂) :
    IsSequentiallyOrderedConvexQuad q₁ ↔ IsSequentiallyOrderedConvexQuad q₂ := by
  rcases isSimilarConfig_iff.mp h with ⟨k, L, v, hk, h⟩
  rw [show q₂ = fun i ↦ (k • (L ∘ q₁)) i + v from funext h,
    isSequentiallyOrderedConvexQuad_add_const_iff,
    isSequentiallyOrderedConvexQuad_smul_iff hk.ne',
    isSequentiallyOrderedConvexQuad_comp_linearIsometryEquiv_iff]

/-- Every strictly convex non-collinear planar $4$-body configuration can be permuted into a
sequentially ordered convex quadrilateral (via Radon's theorem in the plane). -/
theorem exists_perm_isSequentiallyOrderedConvexQuad {q : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hsc : IsStrictlyConvexConfig q) (hnc : ¬ Collinear ℝ (Set.range q)) :
    ∃ σ : Equiv.Perm (Fin 4), IsSequentiallyOrderedConvexQuad (q ∘ σ) := by
  classical
  have hnot_aff : ¬ AffineIndependent ℝ q := by
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ q (n := 3) (by decide)]
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) ≤ 2 :=
      (Submodule.finrank_le _).trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).le
    omega
  obtain ⟨I, p, hpI, hpIc⟩ := Convex.radon_partition hnot_aff
  let S : Finset (Fin 4) := Finset.univ.filter (· ∈ I)
  have hpS : p ∈ convexHull ℝ (q '' (S : Set (Fin 4))) := by
    rwa [show (S : Set (Fin 4)) = I by ext i; simp [S]]
  have hpSc : p ∈ convexHull ℝ (q '' ((Sᶜ : Finset (Fin 4)) : Set (Fin 4))) := by
    rwa [show ((Sᶜ : Finset (Fin 4)) : Set (Fin 4)) = Iᶜ by ext i; simp [S]]
  have hne_of : ∀ T : Finset (Fin 4), p ∈ convexHull ℝ (q '' (T : Set (Fin 4))) → 0 < T.card :=
    fun T hpT ↦ Finset.card_pos.mpr (by_contra fun h0 ↦ by
      rw [Finset.not_nonempty_iff_eq_empty] at h0; simp [h0] at hpT)
  have hnot_one : ∀ T : Finset (Fin 4), T.card = 1 →
      p ∈ convexHull ℝ (q '' (T : Set (Fin 4))) →
      p ∈ convexHull ℝ (q '' ((Tᶜ : Finset (Fin 4)) : Set (Fin 4))) → False := by
    intro T hT1 hpT hpTc
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hT1
    rw [Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
      Set.mem_singleton_iff] at hpT
    rw [hpT, show ((({i} : Finset (Fin 4))ᶜ : Finset (Fin 4)) : Set (Fin 4)) = Set.univ \ {i} by
      ext j; simp] at hpTc
    exact hsc.notMem_convexHull i hpTc
  have hcard_sum : S.card + Sᶜ.card = 4 := by simp [Fintype.card_fin]
  have hS_pos := hne_of S hpS
  have hSc_pos := hne_of Sᶜ hpSc
  have hS1 : S.card ≠ 1 := fun h ↦ hnot_one S h hpS hpSc
  have hSc1 : Sᶜ.card ≠ 1 := fun h ↦ hnot_one Sᶜ h hpSc (by simpa using hpS)
  obtain ⟨a, c, hac, hSac⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
  obtain ⟨b, d, hbd, hSbd⟩ := Finset.card_eq_two.mp (show Sᶜ.card = 2 by omega)
  have hdisj : ∀ x ∈ S, ∀ y ∈ Sᶜ, x ≠ y := fun x hx y hy h ↦ Finset.mem_compl.mp hy (h ▸ hx)
  have hab := hdisj a (by rw [hSac]; simp) b (by rw [hSbd]; simp)
  have had := hdisj a (by rw [hSac]; simp) d (by rw [hSbd]; simp)
  have hcb := hdisj c (by rw [hSac]; simp) b (by rw [hSbd]; simp)
  have hcd := hdisj c (by rw [hSac]; simp) d (by rw [hSbd]; simp)
  let f : Fin 4 → Fin 4 := ![a, b, c, d]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals first | rfl | exact absurd hij hac | exact absurd hij hab | exact absurd hij had |
      exact absurd hij hbd | exact absurd hij hcb | exact absurd hij hcd |
      exact absurd hij.symm hac | exact absurd hij.symm hab | exact absurd hij.symm had |
      exact absurd hij.symm hbd | exact absurd hij.symm hcb | exact absurd hij.symm hcd
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hp_ac : p ∈ segment ℝ (q a) (q c) := by
    rw [← convexHull_pair]; rw [hSac] at hpS; simpa [Set.image_pair] using hpS
  have hp_bd : p ∈ segment ℝ (q b) (q d) := by
    rw [← convexHull_pair]; rw [hSbd] at hpSc; simpa [Set.image_pair] using hpSc
  have hnot_ep : ∀ {x u v : Fin 4}, x ≠ u → x ≠ v → p ∈ segment ℝ (q u) (q v) → p ≠ q x := by
    intro x u v hxu hxv hp_seg hpx
    have hsub : segment ℝ (q u) (q v) ⊆ convexHull ℝ (q '' (Set.univ \ {x})) := by
      rw [← convexHull_pair]
      exact convexHull_mono (Set.pair_subset_iff.mpr
        ⟨⟨u, by simp [hxu.symm], rfl⟩, ⟨v, by simp [hxv.symm], rfl⟩⟩)
    exact hsc.notMem_convexHull x (hsub (hpx ▸ hp_seg))
  have hopen_ac : p ∈ openSegment ℝ (q a) (q c) := mem_openSegment_of_ne_left_right
    (hnot_ep hab had hp_bd).symm (hnot_ep hcb hcd hp_bd).symm hp_ac
  have hopen_bd : p ∈ openSegment ℝ (q b) (q d) := mem_openSegment_of_ne_left_right
    (hnot_ep hab.symm hcb.symm hp_ac).symm (hnot_ep had.symm hcd.symm hp_ac).symm hp_bd
  refine ⟨σ, ?_⟩
  rw [isSequentiallyOrderedConvexQuad_iff, Set.range_comp, EquivLike.range_eq_univ, Set.image_univ]
  exact ⟨hnc, p, by simpa [σ, f] using hopen_ac, by simpa [σ, f] using hopen_bd⟩

/-- A planar $4$-body configuration is strictly convex and non-collinear if and only if some
permutation of its vertices forms a sequentially ordered convex quadrilateral. -/
theorem isStrictlyConvexConfig_and_not_collinear_iff_exists_perm
    {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} :
    (IsStrictlyConvexConfig q ∧ ¬ Collinear ℝ (Set.range q)) ↔
      ∃ σ : Equiv.Perm (Fin 4), IsSequentiallyOrderedConvexQuad (q ∘ σ) := by
  refine ⟨fun ⟨hsc, hnc⟩ ↦ exists_perm_isSequentiallyOrderedConvexQuad hsc hnc, fun ⟨σ, hord⟩ ↦ ?_⟩
  have hnc := hord.not_collinear
  rw [Set.range_comp, EquivLike.range_eq_univ, Set.image_univ] at hnc
  exact ⟨(isStrictlyConvexConfig_comp_equiv_iff σ q).mp hord.isStrictlyConvexConfig, hnc⟩

end ConvexQuadAndOrdering

/-! ### The Simó–Yoccoz planar four-body conjecture -/

section SimoYoccoz

/-- Uniqueness up to Euclidean similarity among strictly convex planar $4$-body central
configurations in each fixed cyclic ordering `σ` (the Albouy–Fu–Sun uniqueness sub-conjecture). -/
def SimoYoccozUniquenessFor (m : Fin 4 → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin 4), ∀ q₁ q₂ : Fin 4 → EuclideanSpace ℝ (Fin 2),
    IsCentralConfig m q₁ → IsCentralConfig m q₂ →
    IsSequentiallyOrderedConvexQuad (q₁ ∘ σ) →
    IsSequentiallyOrderedConvexQuad (q₂ ∘ σ) → IsSimilarConfig q₁ q₂

/-- The **Simó–Yoccoz conjecture** for a fixed $4$-body mass vector `m : Fin 4 → ℝ`: for every
ordering `σ : Equiv.Perm (Fin 4)`, there exists a planar $4$-body central configuration `q` whose
vertices ordered by `σ` form a sequentially ordered convex quadrilateral, and any two such central
configurations are Euclidean-similar. -/
def SimoYoccozConjectureFor (m : Fin 4 → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin 4),
    (∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsCentralConfig m q ∧ IsSequentiallyOrderedConvexQuad (q ∘ σ)) ∧
    (∀ q₁ q₂ : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsCentralConfig m q₁ → IsCentralConfig m q₂ →
      IsSequentiallyOrderedConvexQuad (q₁ ∘ σ) →
      IsSequentiallyOrderedConvexQuad (q₂ ∘ σ) → IsSimilarConfig q₁ q₂)

/-- The **Simó–Yoccoz conjecture**: `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjectureFor m`
holds for
every positive
$4$-body mass tuple `m : Fin 4 → ℝ`. -/
def SimoYoccozConjecture : Prop :=
  ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → SimoYoccozConjectureFor m

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozUniquenessFor`. -/
lemma simoYoccozUniquenessFor_def (m : Fin 4 → ℝ) :
    SimoYoccozUniquenessFor m =
      ∀ σ : Equiv.Perm (Fin 4), ∀ q₁ q₂ : Fin 4 → EuclideanSpace ℝ (Fin 2),
        IsCentralConfig m q₁ → IsCentralConfig m q₂ →
        IsSequentiallyOrderedConvexQuad (q₁ ∘ σ) →
        IsSequentiallyOrderedConvexQuad (q₂ ∘ σ) → IsSimilarConfig q₁ q₂ := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozUniquenessFor`. -/
@[grind =]
lemma simoYoccozUniquenessFor_iff {m : Fin 4 → ℝ} :
    SimoYoccozUniquenessFor m ↔
      ∀ σ : Equiv.Perm (Fin 4), ∀ q₁ q₂ : Fin 4 → EuclideanSpace ℝ (Fin 2),
        IsCentralConfig m q₁ → IsCentralConfig m q₂ →
        IsSequentiallyOrderedConvexQuad (q₁ ∘ σ) →
        IsSequentiallyOrderedConvexQuad (q₂ ∘ σ) → IsSimilarConfig q₁ q₂ := by rfl

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjectureFor`. -/
lemma simoYoccozConjectureFor_def (m : Fin 4 → ℝ) :
    SimoYoccozConjectureFor m =
      ∀ σ : Equiv.Perm (Fin 4),
        (∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
          IsCentralConfig m q ∧ IsSequentiallyOrderedConvexQuad (q ∘ σ)) ∧
        (∀ q₁ q₂ : Fin 4 → EuclideanSpace ℝ (Fin 2),
          IsCentralConfig m q₁ → IsCentralConfig m q₂ →
          IsSequentiallyOrderedConvexQuad (q₁ ∘ σ) →
          IsSequentiallyOrderedConvexQuad (q₂ ∘ σ) → IsSimilarConfig q₁ q₂) := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjectureFor`. -/
@[grind =]
lemma simoYoccozConjectureFor_iff {m : Fin 4 → ℝ} :
    SimoYoccozConjectureFor m ↔
      ∀ σ : Equiv.Perm (Fin 4),
        (∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
          IsCentralConfig m q ∧ IsSequentiallyOrderedConvexQuad (q ∘ σ)) ∧
        (∀ q₁ q₂ : Fin 4 → EuclideanSpace ℝ (Fin 2),
          IsCentralConfig m q₁ → IsCentralConfig m q₂ →
          IsSequentiallyOrderedConvexQuad (q₁ ∘ σ) →
          IsSequentiallyOrderedConvexQuad (q₂ ∘ σ) → IsSimilarConfig q₁ q₂) := by rfl

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjecture`. -/
lemma simoYoccozConjecture_def :
    SimoYoccozConjecture = ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → SimoYoccozConjectureFor m := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjecture`. -/
@[grind =]
lemma simoYoccozConjecture_iff :
    SimoYoccozConjecture ↔ ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → SimoYoccozConjectureFor m := by rfl

/-- `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjectureFor m` implies
`PaperLib.Dynamics.NBodyGeometry.SimoYoccozUniquenessFor m`. -/
lemma SimoYoccozConjectureFor.simoYoccozUniquenessFor {m : Fin 4 → ℝ}
    (h : SimoYoccozConjectureFor m) : SimoYoccozUniquenessFor m :=
  fun σ ↦ (h σ).2

/-- Mass-permutation invariance of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozUniquenessFor`. -/
theorem simoYoccozUniquenessFor_comp_equiv_iff (τ : Equiv.Perm (Fin 4)) (m : Fin 4 → ℝ) :
    SimoYoccozUniquenessFor (m ∘ τ) ↔ SimoYoccozUniquenessFor m := by
  constructor
  · intro h σ q₁ q₂ h1 h2 ho1 ho2
    exact (isSimilarConfig_comp_equiv_iff τ).mp (h (σ.trans τ.symm) (q₁ ∘ τ) (q₂ ∘ τ)
      ((isCentralConfig_comp_equiv_iff τ).mpr h1) ((isCentralConfig_comp_equiv_iff τ).mpr h2)
      (by rw [show (q₁ ∘ τ) ∘ ⇑(σ.trans τ.symm) = q₁ ∘ σ from funext fun i ↦ by simp]; exact ho1)
      (by rw [show (q₂ ∘ τ) ∘ ⇑(σ.trans τ.symm) = q₂ ∘ σ from funext fun i ↦ by simp]; exact ho2))
  · intro h σ q₁ q₂ h1 h2 ho1 ho2
    have hm' : (m ∘ τ) ∘ τ.symm = m := funext fun i ↦ by simp
    exact (isSimilarConfig_comp_equiv_iff τ.symm).mp (h (σ.trans τ) (q₁ ∘ τ.symm) (q₂ ∘ τ.symm)
      (by simpa [hm'] using (isCentralConfig_comp_equiv_iff τ.symm).mpr h1)
      (by simpa [hm'] using (isCentralConfig_comp_equiv_iff τ.symm).mpr h2)
      (by rw [show (q₁ ∘ τ.symm) ∘ ⇑(σ.trans τ) = q₁ ∘ σ from funext fun i ↦ by simp]; exact ho1)
      (by rw [show (q₂ ∘ τ.symm) ∘ ⇑(σ.trans τ) = q₂ ∘ σ from funext fun i ↦ by simp]; exact ho2))

/-- Mass-permutation invariance of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjectureFor`. -/
theorem simoYoccozConjectureFor_comp_equiv_iff (τ : Equiv.Perm (Fin 4)) (m : Fin 4 → ℝ) :
    SimoYoccozConjectureFor (m ∘ τ) ↔ SimoYoccozConjectureFor m := by
  constructor
  · intro h σ
    refine ⟨?_, (simoYoccozUniquenessFor_comp_equiv_iff τ m).mp (fun τ ↦ (h τ).2) σ⟩
    obtain ⟨q, hcc, hord⟩ := (h (σ.trans τ.symm)).1
    have hm : (m ∘ τ) ∘ τ.symm = m := funext fun i ↦ by simp
    refine ⟨q ∘ τ.symm, by simpa [hm] using (isCentralConfig_comp_equiv_iff τ.symm).mpr hcc, ?_⟩
    rw [show (q ∘ τ.symm) ∘ σ = q ∘ ⇑(σ.trans τ.symm) from funext fun i ↦ by simp]; exact hord
  · intro h σ
    refine ⟨?_, (simoYoccozUniquenessFor_comp_equiv_iff τ m).mpr (fun τ ↦ (h τ).2) σ⟩
    obtain ⟨q, hcc, hord⟩ := (h (σ.trans τ)).1
    refine ⟨q ∘ τ, (isCentralConfig_comp_equiv_iff τ).mpr hcc, ?_⟩
    rw [show (q ∘ τ) ∘ σ = q ∘ ⇑(σ.trans τ) from funext fun i ↦ by simp]; exact hord

/-- Nonzero mass-rescaling invariance of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozUniquenessFor`.
-/
theorem simoYoccozUniquenessFor_smul_mass_iff {c : ℝ} (hc : c ≠ 0) (m : Fin 4 → ℝ) :
    SimoYoccozUniquenessFor (c • m) ↔ SimoYoccozUniquenessFor m := by
  simp only [simoYoccozUniquenessFor_iff, isCentralConfig_smul_mass_iff hc]

/-- Nonzero mass-rescaling invariance of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjectureFor`.
-/
theorem simoYoccozConjectureFor_smul_mass_iff {c : ℝ} (hc : c ≠ 0) (m : Fin 4 → ℝ) :
    SimoYoccozConjectureFor (c • m) ↔ SimoYoccozConjectureFor m := by
  simp only [simoYoccozConjectureFor_iff, isCentralConfig_smul_mass_iff hc]

/-- Symmetry reduction: it suffices to verify `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjecture`
for the
identity
ordering `(0, 1, 2, 3)` across all positive mass tuples. -/
theorem simoYoccozConjecture_iff_id :
    SimoYoccozConjecture ↔
      ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) →
        (∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
          IsCentralConfig m q ∧ IsSequentiallyOrderedConvexQuad q) ∧
        (∀ q₁ q₂ : Fin 4 → EuclideanSpace ℝ (Fin 2),
          IsCentralConfig m q₁ → IsCentralConfig m q₂ →
          IsSequentiallyOrderedConvexQuad q₁ → IsSequentiallyOrderedConvexQuad q₂ →
          IsSimilarConfig q₁ q₂) := by
  refine ⟨fun h m hm ↦ by simpa using h m hm 1, fun h m hm σ ↦ ?_⟩
  have hσ := h (m ∘ σ) (fun i ↦ hm (σ i))
  constructor
  · obtain ⟨q, hcc, hord⟩ := hσ.1
    have hm' : (m ∘ σ) ∘ σ.symm = m := funext fun i ↦ by simp
    refine ⟨q ∘ σ.symm, by simpa [hm'] using (isCentralConfig_comp_equiv_iff σ.symm).mpr hcc, ?_⟩
    rw [show (q ∘ σ.symm) ∘ σ = q from funext fun i ↦ by simp]; exact hord
  · intro q₁ q₂ h1 h2 ho1 ho2
    exact (isSimilarConfig_comp_equiv_iff σ).mp
      (hσ.2 (q₁ ∘ σ) (q₂ ∘ σ) ((isCentralConfig_comp_equiv_iff σ).mpr h1)
        ((isCentralConfig_comp_equiv_iff σ).mpr h2) ho1 ho2)

private lemma exists_normalized_similar {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} (hq : IsCollisionFree q) :
    ∃ s : Fin 4 → EuclideanSpace ℝ (Fin 2),
      barycenter m s = 0 ∧ massNorm m s = 1 ∧ IsSimilarConfig q s := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  let q₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ q i - barycenter m q
  let r : ℝ := massNorm m q₀
  have hr : 0 < r := massNorm_recenter_pos hm (by omega) hq
  refine ⟨r⁻¹ • q₀, ?_, ?_, isSimilarConfig_iff.mpr
    ⟨r⁻¹, LinearIsometryEquiv.refl ℝ _, -(r⁻¹ • barycenter m q),
      inv_pos.mpr hr, fun i ↦ by simp [q₀, sub_eq_add_neg]⟩⟩
  · rw [barycenter_smul, barycenter_sub_barycenter hM q, smul_zero]
  · rw [massNorm_eq_one_iff, massNormSq_smul, ← sq_massNorm_of_pos hr]
    change r⁻¹ ^ 2 * r ^ 2 = 1; field_simp [hr.ne']

/-- Centered unit-inertia reduction for `PaperLib.Dynamics.NBodyGeometry.SimoYoccozUniquenessFor`:
for
positive masses,
uniqueness up to similarity reduces to uniqueness up to orthogonal transformation (`O(2)`) on the
centered unit mass-norm sphere. -/
theorem simoYoccozUniquenessFor_iff_centered_unit_inertia {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) :
    SimoYoccozUniquenessFor m ↔
      ∀ σ : Equiv.Perm (Fin 4), ∀ s₁ s₂ : Fin 4 → EuclideanSpace ℝ (Fin 2),
        barycenter m s₁ = 0 → barycenter m s₂ = 0 → massNorm m s₁ = 1 → massNorm m s₂ = 1 →
        IsCentralConfig m s₁ → IsCentralConfig m s₂ →
        IsSequentiallyOrderedConvexQuad (s₁ ∘ σ) → IsSequentiallyOrderedConvexQuad (s₂ ∘ σ) →
        IsCenteredSimilarConfig s₁ s₂ := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  refine ⟨fun h σ s₁ s₂ hb1 hb2 _ _ hc1 hc2 ho1 ho2 ↦
    (isSimilarConfig_iff_isCenteredSimilarConfig hM hb1 hb2).mp (h σ s₁ s₂ hc1 hc2 ho1 ho2),
    fun h σ q₁ q₂ hc1 hc2 ho1 ho2 ↦ ?_⟩
  obtain ⟨s₁, hb1, hn1, hs1⟩ := exists_normalized_similar hm hc1.isCollisionFree
  obtain ⟨s₂, hb2, hn2, hs2⟩ := exists_normalized_similar hm hc2.isCollisionFree
  exact hs1.trans ((h σ s₁ s₂ hb1 hb2 hn1 hn2 ((hs1.isCentralConfig_iff hM).mp hc1)
    ((hs2.isCentralConfig_iff hM).mp hc2)
    (((isSimilarConfig_comp_equiv_iff σ).mpr hs1).isSequentiallyOrderedConvexQuad_iff.mp ho1)
    (((isSimilarConfig_comp_equiv_iff σ).mpr hs2).isSequentiallyOrderedConvexQuad_iff.mp ho2)
    ).isSimilarConfig.trans hs2.symm)

/-- Centered unit-inertia reduction for `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjectureFor`.
-/
theorem simoYoccozConjectureFor_iff_centered_unit_inertia {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) :
    SimoYoccozConjectureFor m ↔
      ∀ σ : Equiv.Perm (Fin 4),
        (∃ s : Fin 4 → EuclideanSpace ℝ (Fin 2),
          barycenter m s = 0 ∧ massNorm m s = 1 ∧ IsCentralConfig m s ∧
          IsSequentiallyOrderedConvexQuad (s ∘ σ)) ∧
        (∀ s₁ s₂ : Fin 4 → EuclideanSpace ℝ (Fin 2),
          barycenter m s₁ = 0 → barycenter m s₂ = 0 → massNorm m s₁ = 1 → massNorm m s₂ = 1 →
          IsCentralConfig m s₁ → IsCentralConfig m s₂ →
          IsSequentiallyOrderedConvexQuad (s₁ ∘ σ) → IsSequentiallyOrderedConvexQuad (s₂ ∘ σ) →
          IsCenteredSimilarConfig s₁ s₂) := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  constructor
  · intro h σ
    obtain ⟨q, hcc, hord⟩ := (h σ).1
    obtain ⟨s, hb, hn, hs⟩ := exists_normalized_similar hm hcc.isCollisionFree
    exact ⟨⟨s, hb, hn, (hs.isCentralConfig_iff hM).mp hcc,
      ((isSimilarConfig_comp_equiv_iff σ).mpr hs).isSequentiallyOrderedConvexQuad_iff.mp hord⟩,
      (simoYoccozUniquenessFor_iff_centered_unit_inertia hm).mp h.simoYoccozUniquenessFor σ⟩
  · intro h σ
    obtain ⟨s, _, _, hcc, hord⟩ := (h σ).1
    exact ⟨⟨s, hcc, hord⟩,
      (simoYoccozUniquenessFor_iff_centered_unit_inertia hm).mpr (fun τ ↦ (h τ).2) σ⟩

/-- Formulation of `PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjectureFor` directly in terms of
`TauCeti`'s
normalized
`Dynamics.IsCentralConfiguration` on the centered unit mass sphere. -/
theorem simoYoccozConjectureFor_iff_isCentralConfiguration {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) :
    SimoYoccozConjectureFor m ↔
      ∀ σ : Equiv.Perm (Fin 4),
        (∃ s : Fin 4 → EuclideanSpace ℝ (Fin 2),
          IsCentralConfiguration m s ∧ IsSequentiallyOrderedConvexQuad (s ∘ σ)) ∧
        (∀ s₁ s₂ : Fin 4 → EuclideanSpace ℝ (Fin 2),
          IsCentralConfiguration m s₁ → IsCentralConfiguration m s₂ →
          IsSequentiallyOrderedConvexQuad (s₁ ∘ σ) → IsSequentiallyOrderedConvexQuad (s₂ ∘ σ) →
          IsCenteredSimilarConfig s₁ s₂) := by
  have toNorm : ∀ s : Fin 4 → EuclideanSpace ℝ (Fin 2),
      barycenter m s = 0 → massNorm m s = 1 → IsCentralConfig m s →
      IsCentralConfiguration m s := fun s hb hn hcc ↦ by
    obtain ⟨_, hlam⟩ := isCentralConfig_iff.mp hcc
    simpa [hb, hn] using hlam.isCentralConfiguration_recenter_normalize hm (by omega)
  rw [simoYoccozConjectureFor_iff_centered_unit_inertia hm]
  refine forall_congr' fun σ ↦ and_congr ?_ ?_
  · exact ⟨fun ⟨s, hb, hn, hcc, ho⟩ ↦ ⟨s, toNorm s hb hn hcc, ho⟩,
      fun ⟨s, hs, ho⟩ ↦ ⟨s, hs.barycenter_eq_zero hm (by omega), hs.massNorm_eq_one,
        hs.isCentralConfig hm (by omega), ho⟩⟩
  · exact ⟨fun h s₁ s₂ hs₁ hs₂ ho₁ ho₂ ↦ h s₁ s₂ (hs₁.barycenter_eq_zero hm (by omega))
      (hs₂.barycenter_eq_zero hm (by omega)) hs₁.massNorm_eq_one hs₂.massNorm_eq_one
      (hs₁.isCentralConfig hm (by omega)) (hs₂.isCentralConfig hm (by omega)) ho₁ ho₂,
      fun h s₁ s₂ hb₁ hb₂ hn₁ hn₂ hc₁ hc₂ ho₁ ho₂ ↦
        h s₁ s₂ (toNorm s₁ hb₁ hn₁ hc₁) (toNorm s₂ hb₂ hn₂ hc₂) ho₁ ho₂⟩

/-- Standard Lean axioms conditional consequence of
`PaperLib.Dynamics.NBodyGeometry.SimoYoccozConjecture`:
  under the
conjecture, for
every positive mass vector `m : Fin 4 → ℝ` and ordering `σ : Equiv.Perm (Fin 4)` there exists a
strictly convex Dziobek central configuration realizing `σ`, unique up to Euclidean similarity. -/
theorem SimoYoccozConjecture.exists_strictlyConvex_dziobek_and_unique
    (hsy : SimoYoccozConjecture) {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) (σ : Equiv.Perm (Fin 4)) :
    ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsDziobekCentralConfig m q ∧ IsStrictlyConvexConfig q ∧
      IsSequentiallyOrderedConvexQuad (q ∘ σ) ∧
      ∀ q' : Fin 4 → EuclideanSpace ℝ (Fin 2),
        IsCentralConfig m q' → IsSequentiallyOrderedConvexQuad (q' ∘ σ) → IsSimilarConfig q q' := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  obtain ⟨⟨q, hcc, hord⟩, huniq⟩ := hsy m hm σ
  have hnc := hord.not_collinear
  rw [Set.range_comp, EquivLike.range_eq_univ, Set.image_univ] at hnc
  exact ⟨q, (isDziobekCentralConfig_fin_four_euclideanSpace_iff hM).mpr ⟨hcc, hnc⟩,
    (isStrictlyConvexConfig_comp_equiv_iff σ q).mp hord.isStrictlyConvexConfig,
    hord, fun q' hcc' hord' ↦ huniq q q' hcc hcc' hord hord'⟩

end SimoYoccoz

end PaperLib.Dynamics.NBodyGeometry
