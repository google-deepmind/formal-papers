/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Polytope.NormalCone

/-!
# Exposed Vertices of Finite Convex Hulls and Minkowski-Sum Extreme Points

This module characterizes extreme points of finite convex hulls via strict linear maximizers and
irredundancy (`Set.extremePoints`, `Set.exposedPoints`, `Convex.IsPolytope`,
`Convex.supportFaceSet`), and establishes uniqueness, simultaneous strict-maximizer criteria, and
normal-cone relative-interior overlap characterizations (`Convex.normalCone`) for extreme points of
finite Minkowski sums, together with planar positive, negative, and sharpness examples on
`EuclideanSpace ℝ (Fin 2)`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Convex.mem_extremePoints_of_strict_max`, `Convex.forall_mem_convexHull_lt_of_forall_mem_lt`,
  `Convex.tfae_mem_extremePoints_convexHull_finset`,
  `Convex.mem_extremePoints_convexHull_finset_iff_exists_linearMap`,
  `Convex.tfae_mem_extremePoints_convexHull_finset_strongDual`,
  `Convex.mem_extremePoints_convexHull_finset_iff_exists_strongDual`,
  `Convex.IsPolytope.exposedPoints_eq_extremePoints`,
  `Convex.IsPolytope.isFace_singleton_iff_mem_extremePoints`,
  `Convex.mem_extremePoints_convexHull_finset_iff_exists_inner`: exposed-vertex characterizations
  for finite convex hulls and polytopes in real vector spaces, Hausdorff locally convex spaces, and
  real inner product spaces.
* `Convex.eq_of_sum_eq_of_mem_extremePoints_sum`, `Convex.eq_of_add_eq_of_mem_extremePoints_add`,
  `Convex.sum_mem_extremePoints_sum_of_strict_max`, `Convex.tfae_sum_mem_extremePoints_sum`,
  `Convex.sum_mem_extremePoints_sum_iff`, `Convex.sum_mem_extremePoints_sum_iff_mem_finset`,
  `Convex.add_mem_extremePoints_add_iff`, `Convex.sum_mem_extremePoints_sum_iff_exists_strongDual`,
  `Convex.normalCone_sum_singleton`, `Convex.sum_mem_extremePoints_sum_iff_exists_inner`,
  `Convex.add_mem_extremePoints_add_iff_exists_inner`,
  `Convex.IsPolytope.sum_mem_extremePoints_sum_iff_intrinsicInterior_normalCone`,
  `Convex.IsPolytope.add_mem_extremePoints_add_iff_intrinsicInterior_normalCone`: uniqueness,
  simultaneous strict-maximizer criteria, normal-cone intersection, and finite-dimensional
  relative-interior overlap criteria for extreme points of finite Minkowski sums.
* `Convex.mem_extremePoints_triangle_add_segment_fin_two`,
  `Convex.not_mem_extremePoints_triangle_add_segment_fin_two`,
  `Convex.exists_strict_max_not_mem_extremePoints_fin_two`: planar examples on
  `EuclideanSpace ℝ (Fin 2)` illustrating extreme sums, non-extreme sums of extreme points, and
  necessity of convex-hull membership.

## References

* R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series 28, Sections 18 and 19,
  ISBN 0-691-08069-0.
* G. M. Ziegler, *Lectures on Polytopes* (1995), Graduate Texts in Mathematics 152, Chapter 2 and
  Section 7.1, doi:10.1007/978-1-4613-8431-1, ISBN 0-387-94365-X.
* [R. Schneider, *Convex Bodies: The Brunn-Minkowski Theory*][schneider2014] (2014), Encyclopedia of
  Mathematics and its Applications 151, Sections 1.4, 2.2, and 2.4, doi:10.1017/cbo9781139003858,
  ISBN 978-1-107-60101-7, Zbl 1287.52001.
* Jan Snellman, *Hilbert functions over the exterior algebra and f-vectors in higher rank I:
  Amata-Crupi monomial modules, Kozlov polytopes, and r-vectors of simplicial complexes*,
  arXiv:2609.23605 (2026) (source licensed under CC BY 4.0).

## Tags

convex geometry, polytope, extreme point, exposed point, Minkowski sum, normal cone
-/

public section

open Set Finset
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Exposed-vertex characterization for finite convex hulls -/

section FiniteHullLinear
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Any point `x ∈ P` strictly maximizing `φ : E →ₗ[ℝ] ℝ` over `P` is extreme in `P`. -/
theorem mem_extremePoints_of_strict_max {P : Set E} {x : E} (φ : E →ₗ[ℝ] ℝ)
    (hx : x ∈ P) (hmax : ∀ y ∈ P, y ≠ x → φ y < φ x) : x ∈ P.extremePoints ℝ := by
  refine ⟨hx, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hle (z : E) (hz : z ∈ P) : φ z ≤ φ x := by
    by_cases hzx : z = x <;> [exact hzx ▸ le_rfl; exact (hmax z hz hzx).le]
  have hmix' : a * φ x₁ + b * φ x₂ = φ x := by
    simpa [map_add, map_smul, smul_eq_mul] using congrArg φ hmix
  have hadd : a * φ x + b * φ x = φ x := by rw [← add_mul, hab, one_mul]
  linarith [mul_lt_mul_of_pos_left (hmax x₁ hx₁ hne) ha,
    mul_le_mul_of_nonneg_left (hle x₂ hx₂) hb.le]

/-- Strict upper bound `φ y < φ x` on `S \ {x}` lifts to `convexHull ℝ S \ {x}`. -/
theorem forall_mem_convexHull_lt_of_forall_mem_lt {S : Set E} {x : E} (φ : E →ₗ[ℝ] ℝ)
    (hmax : ∀ y ∈ S, y ≠ x → φ y < φ x) : ∀ y ∈ convexHull ℝ S, y ≠ x → φ y < φ x := by
  classical
  intro y hy hne; rw [_root_.convexHull_eq] at hy
  obtain ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩ := hy
  have ⟨i₀, hi₀, hw0', hz0'⟩ : ∃ i ∈ t, w i ≠ 0 ∧ z i ≠ x := by
    by_contra! h; apply hne; rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
    calc ∑ i ∈ t, w i • z i = ∑ i ∈ t, w i • x := Finset.sum_congr rfl fun i hi ↦ by
          by_cases hwi : w i = 0 <;> [simp [hwi]; rw [h i hi hwi]]
      _ = x := by rw [← Finset.sum_smul, hw1, one_smul]
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
  calc ∑ i ∈ t, φ (w i • z i) = ∑ i ∈ t, w i * φ (z i) := by simp [map_smul]
    _ < ∑ i ∈ t, w i * φ x := Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left
        (by by_cases hzx : z i = x <;> [exact hzx ▸ le_rfl; exact (hmax _ (hzS i hi) hzx).le])
        (hw0 i hi)) ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hmax _ (hzS i₀ hi₀) hz0')
          ((hw0 i₀ hi₀).lt_of_ne' hw0')⟩
    _ = φ x := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma notMem_convexHull_sdiff_of_mem_extremePoints {S : Finset E} {x : E}
    (h : x ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ) :
    x ∈ (S : Set E) ∧ x ∉ convexHull ℝ ((S : Set E) \ {x}) :=
  ⟨extremePoints_convexHull_subset h, fun hx_sdiff ↦
    ((convex_convexHull ℝ (S : Set E)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp h).2
      (convexHull_mono (sdiff_subset_sdiff_left (subset_convexHull ℝ (S : Set E))) hx_sdiff)⟩
end FiniteHullLinear

section FiniteHullStrongDual
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

private lemma exists_strongDual_strict_max_of_notMem_convexHull_sdiff {S : Finset E} {x : E}
    (hxnot : x ∉ convexHull ℝ ((S : Set E) \ {x})) :
    ∃ l : StrongDual ℝ E, ∀ y ∈ S, y ≠ x → l y < l x := by
  have hfin : ((S : Set E) \ {x}).Finite := S.finite_toSet.subset Set.sdiff_subset
  obtain ⟨l, u, hlu, hux⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (hfin.isClosed_convexHull ℝ) hxnot
  exact ⟨l, fun y hy hne ↦ (hlu y (subset_convexHull ℝ _ ⟨hy, hne⟩)).trans hux⟩

/-- **Exposed-vertex characterization (continuous dual form)**: in a Hausdorff locally convex real
TVS, `x ∈ convexHull ℝ S` is extreme iff `x ∈ S` and `x ∉ convexHull ℝ (S \ {x})` iff some
`l : StrongDual ℝ E` strictly maximizes on `S` at `x`. -/
theorem tfae_mem_extremePoints_convexHull_finset_strongDual {S : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (S : Set E)) :
    [ x ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ,
      x ∈ (S : Set E) ∧ x ∉ convexHull ℝ ((S : Set E) \ {x}),
      ∃ l : StrongDual ℝ E, ∀ y ∈ S, y ≠ x → l y < l x ].TFAE := by
  tfae_have 1 → 2 := notMem_convexHull_sdiff_of_mem_extremePoints
  tfae_have 2 → 3 := fun h ↦ exists_strongDual_strict_max_of_notMem_convexHull_sdiff h.2
  tfae_have 3 → 1 := fun ⟨l, hl⟩ ↦ mem_extremePoints_of_strict_max l.toLinearMap hx
    (forall_mem_convexHull_lt_of_forall_mem_lt l.toLinearMap hl)
  tfae_finish

/-- Unrestricted continuous-dual characterization of extreme points of `convexHull ℝ S`. -/
theorem mem_extremePoints_convexHull_finset_iff_exists_strongDual {S : Finset E} {x : E} :
    x ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ ↔
      x ∈ convexHull ℝ (S : Set E) ∧ ∃ l : StrongDual ℝ E, ∀ y ∈ S, y ≠ x → l y < l x :=
  ⟨fun h ↦ ⟨extremePoints_subset h, ((tfae_mem_extremePoints_convexHull_finset_strongDual
      (extremePoints_subset h)).out 1 3).mp h⟩,
   fun ⟨hx, h⟩ ↦ ((tfae_mem_extremePoints_convexHull_finset_strongDual hx).out 3 1).mp h⟩

/-- Every extreme point of a convex polytope in a Hausdorff locally convex space is exposed. -/
theorem IsPolytope.exposedPoints_eq_extremePoints {P : Set E} (hP : IsPolytope P) :
    P.exposedPoints ℝ = P.extremePoints ℝ := by
  classical
  obtain ⟨S, rfl⟩ := hP
  refine Subset.antisymm exposedPoints_subset_extremePoints fun x hx ↦ ?_
  obtain ⟨hx_hull, l, hl⟩ := mem_extremePoints_convexHull_finset_iff_exists_strongDual.mp hx
  have hl_hull := forall_mem_convexHull_lt_of_forall_mem_lt l.toLinearMap hl
  exact ⟨hx_hull, l, fun y hy ↦ ⟨if hyx : y = x then hyx ▸ le_rfl else (hl_hull y hy hyx).le,
    fun hge ↦ by_contra fun hne ↦ (hl_hull y hy hne).not_ge hge⟩⟩

/-- A singleton `{x}` is a face of a polytope `P` in a Hausdorff LCTVS iff
`x ∈ P.extremePoints ℝ`. -/
theorem IsPolytope.isFace_singleton_iff_mem_extremePoints {P : Set E} (hP : IsPolytope P) {x : E} :
    IsFace P {x} ↔ x ∈ P.extremePoints ℝ := by
  rw [isFace_iff, ← mem_exposedPoints_iff_exposed_singleton, hP.exposedPoints_eq_extremePoints]

end FiniteHullStrongDual

section FiniteHullAlgebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma exists_linearMap_strict_max_of_notMem_convexHull_sdiff {S : Finset E} {x : E}
    (hxS : x ∈ (S : Set E)) (hxnot : x ∉ convexHull ℝ ((S : Set E) \ {x})) :
    ∃ φ : E →ₗ[ℝ] ℝ, ∀ y ∈ S, y ≠ x → φ y < φ x := by
  classical
  let W := Submodule.span ℝ (S : Set E)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let e : W ≃ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) := (Module.finBasis ℝ W).equivFun
  let S' := S.attach.image fun y ↦ e ⟨y.val, Submodule.subset_span y.property⟩
  let x' := e ⟨x, Submodule.subset_span hxS⟩
  have hx'not : x' ∉ convexHull ℝ ((S' : Set (Fin (Module.finrank ℝ W) → ℝ)) \ {x'}) := by
    intro hx'mem; let g := W.subtype.comp e.symm.toLinearMap
    have hg_sub : g '' ((S' : Set (Fin (Module.finrank ℝ W) → ℝ)) \ {x'}) ⊆ (S : Set E) \ {x} := by
      rintro _ ⟨z, ⟨hzS', hzne⟩, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hzS') with ⟨y, -, rfl⟩
      rw [show g (e ⟨y.val, Submodule.subset_span y.property⟩) = y.val by simp [g]]
      exact ⟨y.property, fun hyx ↦ hzne (congrArg e (Subtype.ext hyx))⟩
    have hx_in := convexHull_mono hg_sub (g.image_convexHull _ ▸ mem_image_of_mem g hx'mem)
    rw [show g x' = x by simp [g, x']] at hx_in; exact hxnot hx_in
  obtain ⟨l, hl⟩ := exists_strongDual_strict_max_of_notMem_convexHull_sdiff hx'not
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (l.toLinearMap.comp e.toLinearMap)
  have hap (z : E) (hz : z ∈ S) : φ z = l (e ⟨z, Submodule.subset_span hz⟩) := by
    simpa using LinearMap.congr_fun hφ ⟨z, Submodule.subset_span hz⟩
  exact ⟨φ, fun y hyS hyx ↦ by
    rw [hap y hyS, hap x hxS]
    exact hl _ (Finset.mem_image.mpr ⟨⟨y, hyS⟩, Finset.mem_attach _ _, rfl⟩)
      fun heq ↦ hyx (congrArg Subtype.val (e.injective heq))⟩

/-- **Exposed-vertex characterization for finite convex hulls**: in any real vector space,
`x ∈ convexHull ℝ S` is extreme iff `x ∈ S` and `x ∉ convexHull ℝ (S \ {x})` iff some
`φ : E →ₗ[ℝ] ℝ` attains a strict maximum on `S` at `x`. -/
theorem tfae_mem_extremePoints_convexHull_finset {S : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (S : Set E)) :
    [ x ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ,
      x ∈ (S : Set E) ∧ x ∉ convexHull ℝ ((S : Set E) \ {x}),
      ∃ φ : E →ₗ[ℝ] ℝ, ∀ y ∈ S, y ≠ x → φ y < φ x ].TFAE := by
  tfae_have 1 → 2 := notMem_convexHull_sdiff_of_mem_extremePoints
  tfae_have 2 → 3 := fun ⟨hxS, hxnot⟩ ↦
    exists_linearMap_strict_max_of_notMem_convexHull_sdiff hxS hxnot
  tfae_have 3 → 1 := fun ⟨φ, hφ⟩ ↦
    mem_extremePoints_of_strict_max φ hx (forall_mem_convexHull_lt_of_forall_mem_lt φ hφ)
  tfae_finish

/-- Unrestricted linear-functional characterization of extreme points of `convexHull ℝ S`. -/
theorem mem_extremePoints_convexHull_finset_iff_exists_linearMap {S : Finset E} {x : E} :
    x ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ ↔
      x ∈ convexHull ℝ (S : Set E) ∧ ∃ φ : E →ₗ[ℝ] ℝ, ∀ y ∈ S, y ≠ x → φ y < φ x :=
  ⟨fun h ↦ ⟨extremePoints_subset h,
      ((tfae_mem_extremePoints_convexHull_finset (extremePoints_subset h)).out 1 3).mp h⟩,
   fun ⟨hx, h⟩ ↦ ((tfae_mem_extremePoints_convexHull_finset hx).out 3 1).mp h⟩

end FiniteHullAlgebraic

section FiniteHullInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_inner_eq_on_finset (S : Finset E) (φ : E →ₗ[ℝ] ℝ) :
    ∃ u : E, ∀ y ∈ Submodule.span ℝ (S : Set E), ⟪y, u⟫ = φ y := by
  let W := Submodule.span ℝ (S : Set E)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let ψ : StrongDual ℝ W := ⟨φ.comp W.subtype, (φ.comp W.subtype).continuous_of_finiteDimensional⟩
  let uW : W := (InnerProductSpace.toDual ℝ W).symm ψ
  exact ⟨(uW : E), fun y hy ↦ calc ⟪y, (uW : E)⟫ = ⟪uW, (⟨y, hy⟩ : W)⟫ := real_inner_comm _ _
    _ = ψ ⟨y, hy⟩ := InnerProductSpace.toDual_symm_apply
    _ = φ y := rfl⟩

private lemma supportFaceSet_eq_singleton_iff {P : Set E} {x u : E} (hx : x ∈ P) :
    supportFaceSet P u = {x} ↔ ∀ y ∈ P, y ≠ x → ⟪y, u⟫ < ⟪x, u⟫ := by
  classical
  refine ⟨fun h y hy hne ↦ ?_, fun h ↦ ?_⟩
  · have hxF : x ∈ supportFaceSet P u := h ▸ mem_singleton x
    refine lt_of_le_of_ne ((mem_supportFaceSet_iff.mp hxF).2 y hy) fun heq ↦ hne ?_
    have hyF : y ∈ supportFaceSet P u :=
      mem_supportFaceSet_iff.mpr ⟨hy, fun z hz ↦ heq.symm ▸ (mem_supportFaceSet_iff.mp hxF).2 z hz⟩
    rw [h, mem_singleton_iff] at hyF; exact hyF
  · ext y; simp only [mem_supportFaceSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨hyP, hmax⟩ ↦ by_contra fun hne ↦ by linarith [h y hyP hne, hmax x hx], ?_⟩
    rintro rfl; exact ⟨hx, fun z hz ↦ if hzx : z = y then hzx ▸ le_rfl else (h z hz hzx).le⟩

/-- Inner-product characterization of extreme points of `convexHull ℝ S` for a `Finset E`. -/
theorem mem_extremePoints_convexHull_finset_iff_exists_inner {S : Finset E} {x : E} :
    x ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ ↔
      x ∈ convexHull ℝ (S : Set E) ∧ ∃ u : E, ∀ y ∈ S, y ≠ x → ⟪y, u⟫ < ⟪x, u⟫ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, u, hu⟩ ↦ mem_extremePoints_convexHull_finset_iff_exists_linearMap.mpr
    ⟨hx, (innerSL ℝ u).toLinearMap, fun y hy hne ↦ by
      simpa [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm u]
        using hu y hy hne⟩⟩
  obtain ⟨φ, hφ⟩ := (mem_extremePoints_convexHull_finset_iff_exists_linearMap.mp h).2
  obtain ⟨u, hu⟩ := exists_inner_eq_on_finset S φ
  exact ⟨extremePoints_subset h, u, fun y hy hne ↦ by
    rw [hu y (Submodule.subset_span hy),
      hu x (Submodule.subset_span (extremePoints_convexHull_subset h))]
    exact hφ y hy hne⟩
end FiniteHullInner

/-! ### 2. Minkowski-sum vertex decomposition and uniqueness -/

section MinkowskiUniqueness

private lemma sum_update_erase {ι E : Type*} [DecidableEq ι] [AddCommMonoid E] (s : Finset ι)
    (x : ι → E) {p₀ : ι} (hp₀ : p₀ ∈ s) (y : E) :
    ∑ p ∈ s, Function.update x p₀ y p = y + ∑ p ∈ s.erase p₀, x p := by
  rw [← Finset.add_sum_erase s (Function.update x p₀ y) hp₀, Function.update_self]
  congr 1; exact Finset.sum_congr rfl fun p hp ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hp) y x

private lemma mem_sum_update {ι E : Type*} [DecidableEq ι] [AddCommMonoid E]
    {s : Finset ι} {P : ι → Set E} {x : ι → E} (hx : ∀ p ∈ s, x p ∈ P p) {p₀ : ι} {y : E}
    (hy : y ∈ P p₀) : ∑ p ∈ s, Function.update x p₀ y p ∈ ∑ p ∈ s, P p :=
  Set.finsetSum_mem_finsetSum s P _ fun p hp ↦ by
    by_cases h : p = p₀
    · subst h; simpa using hy
    · simpa [h] using hx p hp

private lemma coe_finsetSum_finset {ι E : Type*} [DecidableEq E] [AddCommMonoid E] (s : Finset ι)
    (V : ι → Finset E) : ((∑ p ∈ s, V p : Finset E) : Set E) = ∑ p ∈ s, (V p : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih => rw [Finset.sum_insert hps, Finset.sum_insert hps, Finset.coe_add, ih]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Uniqueness of Minkowski-sum decomposition at extreme points**: if `∑ p ∈ s, x p` is extreme
in `∑ p ∈ s, P p` and `x'` with `x' p ∈ P p` has the same sum, then `x' p = x p` for all
`p ∈ s`. -/
theorem eq_of_sum_eq_of_mem_extremePoints_sum {ι : Type*} {s : Finset ι}
    {P : ι → Set E} {x x' : ι → E} (hx : ∀ p ∈ s, x p ∈ P p) (hx' : ∀ p ∈ s, x' p ∈ P p)
    (hsum_ext : ∑ p ∈ s, x p ∈ (∑ p ∈ s, P p).extremePoints ℝ)
    (hsum_eq : ∑ p ∈ s, x' p = ∑ p ∈ s, x p) : ∀ p ∈ s, x' p = x p := by
  classical
  intro p₀ hp₀
  have hsum_add : ∑ p ∈ s, Function.update x p₀ (x' p₀) p +
      ∑ p ∈ s, Function.update x' p₀ (x p₀) p = ∑ p ∈ s, x p + ∑ p ∈ s, x p := by
    rw [sum_update_erase s x hp₀ (x' p₀), sum_update_erase s x' hp₀ (x p₀)]
    calc (x' p₀ + ∑ p ∈ s.erase p₀, x p) + (x p₀ + ∑ p ∈ s.erase p₀, x' p)
        = (x p₀ + ∑ p ∈ s.erase p₀, x p) + (x' p₀ + ∑ p ∈ s.erase p₀, x' p) := by abel
      _ = ∑ p ∈ s, x p + ∑ p ∈ s, x p := by
          rw [Finset.add_sum_erase s x hp₀, Finset.add_sum_erase s x' hp₀, hsum_eq]
  have heq := (mem_extremePoints_iff_left.mp hsum_ext).2 _ (mem_sum_update hx (hx' p₀ hp₀))
    _ (mem_sum_update hx' (hx p₀ hp₀)) ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num,
      by norm_num, by rw [← smul_add, hsum_add, ← two_smul ℝ, smul_smul]; norm_num⟩
  exact add_right_cancel (by
    rwa [sum_update_erase s x hp₀ (x' p₀), ← Finset.add_sum_erase s x hp₀] at heq)

/-- Binary uniqueness of Minkowski-sum decomposition at an extreme point of `P + Q`. -/
theorem eq_of_add_eq_of_mem_extremePoints_add {P Q : Set E} {x₁ x₂ x₁' x₂' : E}
    (hx₁ : x₁ ∈ P) (hx₂ : x₂ ∈ Q) (hx₁' : x₁' ∈ P) (hx₂' : x₂' ∈ Q)
    (hext : x₁ + x₂ ∈ (P + Q).extremePoints ℝ) (heq : x₁' + x₂' = x₁ + x₂) :
    x₁' = x₁ ∧ x₂' = x₂ := by
  have hx1 : x₁' = x₁ := add_right_cancel ((mem_extremePoints_iff_left.mp hext).2 _
    (Set.add_mem_add hx₁' hx₂) _ (Set.add_mem_add hx₁ hx₂') ⟨(1 / 2 : ℝ), (1 / 2 : ℝ),
      by norm_num, by norm_num, by norm_num, by rw [← smul_add, show (x₁' + x₂) + (x₁ + x₂') =
        (x₁' + x₂') + (x₁ + x₂) by abel, heq, ← two_smul ℝ, smul_smul]; norm_num⟩)
  exact ⟨hx1, by rw [hx1] at heq; exact add_left_cancel heq⟩

end MinkowskiUniqueness

section MinkowskiDecompAlgebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma strict_max_summand_of_sum {ι : Type*} {s : Finset ι} {P : ι → Set E}
    {x : ι → E} (hx : ∀ p ∈ s, x p ∈ P p) (φ : E →ₗ[ℝ] ℝ)
    (hφ : ∀ w ∈ ∑ p ∈ s, P p, w ≠ ∑ p ∈ s, x p → φ w < φ (∑ p ∈ s, x p)) :
    ∀ p ∈ s, ∀ y ∈ P p, y ≠ x p → φ y < φ (x p) := by
  classical
  intro p₀ hp₀ y hy hne
  have hsum_ne : ∑ p ∈ s, Function.update x p₀ y p ≠ ∑ p ∈ s, x p := fun heq ↦ hne (add_right_cancel
    (by rwa [sum_update_erase s x hp₀ y, ← Finset.add_sum_erase s x hp₀] at heq))
  have hlt := hφ _ (mem_sum_update hx hy) hsum_ne
  rw [sum_update_erase s x hp₀ y, ← Finset.add_sum_erase s x hp₀, map_add, map_add] at hlt
  exact lt_of_add_lt_add_right hlt

/-- Sufficient strict-maximizer condition for `∑ p ∈ s, x p` to be extreme in `∑ p ∈ s, P p`. -/
theorem sum_mem_extremePoints_sum_of_strict_max {ι : Type*} {s : Finset ι}
    {P : ι → Set E} {x : ι → E} (hx : ∀ p ∈ s, x p ∈ P p) (φ : E →ₗ[ℝ] ℝ)
    (hmax : ∀ p ∈ s, ∀ y ∈ P p, y ≠ x p → φ y < φ (x p)) :
    ∑ p ∈ s, x p ∈ (∑ p ∈ s, P p).extremePoints ℝ := by
  classical
  refine mem_extremePoints_of_strict_max φ (Set.finsetSum_mem_finsetSum s P x hx) fun w hw hne ↦ ?_
  rw [Set.mem_finsetSum] at hw; obtain ⟨y, hy, rfl⟩ := hw
  have ⟨p₀, hp₀, hp₀_ne⟩ : ∃ p ∈ s, y p ≠ x p := by
    by_contra! hall; exact hne (Finset.sum_congr rfl hall)
  rw [map_sum, map_sum]
  exact Finset.sum_lt_sum (fun p hp ↦ if hpeq : y p = x p then hpeq ▸ le_rfl else
    (hmax p hp (y p) (hy hp) hpeq).le) ⟨p₀, hp₀, hmax p₀ hp₀ (y p₀) (hy hp₀) hp₀_ne⟩

/-- **Minkowski-sum extreme-point decomposition** for finite convex hulls `convexHull ℝ (V p)`. -/
theorem tfae_sum_mem_extremePoints_sum {ι : Type*} {s : Finset ι}
    {V : ι → Finset E} {x : ι → E} (hx : ∀ p ∈ s, x p ∈ convexHull ℝ (V p : Set E)) :
    [ ∑ p ∈ s, x p ∈ (∑ p ∈ s, convexHull ℝ (V p : Set E)).extremePoints ℝ,
      ∃ φ : E →ₗ[ℝ] ℝ, ∀ p ∈ s, ∀ y ∈ convexHull ℝ (V p : Set E), y ≠ x p → φ y < φ (x p),
      (∀ p ∈ s, x p ∈ (V p : Set E)) ∧
        ∃ φ : E →ₗ[ℝ] ℝ, ∀ p ∈ s, ∀ y ∈ V p, y ≠ x p → φ y < φ (x p) ].TFAE := by
  classical
  let S : Finset E := ∑ p ∈ s, V p
  have hsum_eq : ∑ p ∈ s, convexHull ℝ (V p : Set E) = convexHull ℝ (S : Set E) := by
    rw [coe_finsetSum_finset, convexHull_sum]
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨φ, hφ⟩ := ((tfae_mem_extremePoints_convexHull_finset
      (hsum_eq ▸ Set.finsetSum_mem_finsetSum s _ x hx)).out 1 3).mp (hsum_eq ▸ h)
    exact ⟨φ, strict_max_summand_of_sum hx φ fun w hw ↦
      forall_mem_convexHull_lt_of_forall_mem_lt φ hφ w (hsum_eq ▸ hw)⟩
  tfae_have 2 → 3 := fun ⟨φ, hφ⟩ ↦ ⟨fun p hp ↦ extremePoints_convexHull_subset
    (mem_extremePoints_of_strict_max φ (hx p hp) (hφ p hp)),
    φ, fun p hp y hy hne ↦ hφ p hp y (subset_convexHull ℝ _ hy) hne⟩
  tfae_have 3 → 1 := fun ⟨_, φ, hφ⟩ ↦ sum_mem_extremePoints_sum_of_strict_max hx φ
    fun p hp ↦ forall_mem_convexHull_lt_of_forall_mem_lt φ (hφ p hp)
  tfae_finish

/-- Extremality in `∑ p ∈ s, convexHull ℝ (V p)` iff a strict maximizer exists on the hulls. -/
theorem sum_mem_extremePoints_sum_iff {ι : Type*} {s : Finset ι}
    {V : ι → Finset E} {x : ι → E} (hx : ∀ p ∈ s, x p ∈ convexHull ℝ (V p : Set E)) :
    ∑ p ∈ s, x p ∈ (∑ p ∈ s, convexHull ℝ (V p : Set E)).extremePoints ℝ ↔
      ∃ φ : E →ₗ[ℝ] ℝ, ∀ p ∈ s, ∀ y ∈ convexHull ℝ (V p : Set E), y ≠ x p → φ y < φ (x p) :=
  (tfae_sum_mem_extremePoints_sum hx).out 1 2

/-- Extremality in `∑ p ∈ s, convexHull ℝ (V p)` iff vertex membership and a strict maximizer on
`V p`. -/
theorem sum_mem_extremePoints_sum_iff_mem_finset {ι : Type*} {s : Finset ι}
    {V : ι → Finset E} {x : ι → E} (hx : ∀ p ∈ s, x p ∈ convexHull ℝ (V p : Set E)) :
    ∑ p ∈ s, x p ∈ (∑ p ∈ s, convexHull ℝ (V p : Set E)).extremePoints ℝ ↔
      (∀ p ∈ s, x p ∈ (V p : Set E)) ∧
        ∃ φ : E →ₗ[ℝ] ℝ, ∀ p ∈ s, ∀ y ∈ V p, y ≠ x p → φ y < φ (x p) :=
  (tfae_sum_mem_extremePoints_sum hx).out 1 3

/-- Binary Minkowski-sum extreme-point characterization for finite convex hulls. -/
theorem add_mem_extremePoints_add_iff {V W : Finset E} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ convexHull ℝ (V : Set E)) (hx₂ : x₂ ∈ convexHull ℝ (W : Set E)) :
    x₁ + x₂ ∈ (convexHull ℝ (V : Set E) + convexHull ℝ (W : Set E)).extremePoints ℝ ↔
      ∃ φ : E →ₗ[ℝ] ℝ, (∀ y ∈ convexHull ℝ (V : Set E), y ≠ x₁ → φ y < φ x₁) ∧
        (∀ z ∈ convexHull ℝ (W : Set E), z ≠ x₂ → φ z < φ x₂) := by
  simpa [Fin.sum_univ_two, Fin.forall_fin_two] using sum_mem_extremePoints_sum_iff
    (s := (Finset.univ : Finset (Fin 2))) (V := ![V, W]) (x := ![x₁, x₂])
    (fun i _ ↦ by fin_cases i <;> assumption)

end MinkowskiDecompAlgebraic

section MinkowskiDecompStrongDual
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- Continuous-dual form of `Convex.sum_mem_extremePoints_sum_iff`. -/
theorem sum_mem_extremePoints_sum_iff_exists_strongDual {ι : Type*} {s : Finset ι}
    {V : ι → Finset E} {x : ι → E} (hx : ∀ p ∈ s, x p ∈ convexHull ℝ (V p : Set E)) :
    ∑ p ∈ s, x p ∈ (∑ p ∈ s, convexHull ℝ (V p : Set E)).extremePoints ℝ ↔
      ∃ l : StrongDual ℝ E, ∀ p ∈ s, ∀ y ∈ convexHull ℝ (V p : Set E), y ≠ x p → l y < l (x p) := by
  classical
  let S : Finset E := ∑ p ∈ s, V p
  have hsum_eq : ∑ p ∈ s, convexHull ℝ (V p : Set E) = convexHull ℝ (S : Set E) := by
    rw [coe_finsetSum_finset, convexHull_sum]
  refine ⟨fun h ↦ ?_, fun ⟨l, hl⟩ ↦ sum_mem_extremePoints_sum_of_strict_max hx l.toLinearMap hl⟩
  obtain ⟨l, hl⟩ := ((tfae_mem_extremePoints_convexHull_finset_strongDual
    (hsum_eq ▸ Set.finsetSum_mem_finsetSum s _ x hx)).out 1 3).mp (hsum_eq ▸ h)
  exact ⟨l, strict_max_summand_of_sum hx l.toLinearMap fun w hw ↦
    forall_mem_convexHull_lt_of_forall_mem_lt l.toLinearMap hl w (hsum_eq ▸ hw)⟩

end MinkowskiDecompStrongDual

section MinkowskiDecompInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normal cone of a finite Minkowski sum at a decomposed singleton equals the intersection of the
summand normal cones. -/
theorem normalCone_sum_singleton {ι : Type*} (s : Finset ι) (P : ι → Set E) (x : ι → E)
    (hx : ∀ p ∈ s, x p ∈ P p) :
    normalCone (∑ p ∈ s, P p) {∑ p ∈ s, x p} = ⋂ p ∈ s, normalCone (P p) {x p} := by
  classical
  ext u
  rw [mem_normalCone_iff_forall (singleton_subset_iff.mpr (Set.finsetSum_mem_finsetSum s P x hx))]
  simp only [mem_singleton_iff, forall_eq, mem_iInter]
  refine ⟨fun h p hp ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [mem_normalCone_iff_forall (singleton_subset_iff.mpr (hx p hp))]
    simp only [mem_singleton_iff, forall_eq]; intro y hy
    have hle := h _ (mem_sum_update hx hy)
    rw [sum_update_erase s x hp y, ← Finset.add_sum_erase s x hp,
      inner_add_left, inner_add_left] at hle; linarith
  · rw [Set.mem_finsetSum] at hz; obtain ⟨y, hy, rfl⟩ := hz; simp only [sum_inner]
    exact Finset.sum_le_sum fun p hp ↦ ((mem_normalCone_iff_forall
      (singleton_subset_iff.mpr (hx p hp))).mp (h p hp) (x p) rfl (y p) (hy hp))

/-- Inner-product form of `Convex.sum_mem_extremePoints_sum_iff`. -/
theorem sum_mem_extremePoints_sum_iff_exists_inner {ι : Type*} {s : Finset ι}
    {V : ι → Finset E} {x : ι → E} (hx : ∀ p ∈ s, x p ∈ convexHull ℝ (V p : Set E)) :
    ∑ p ∈ s, x p ∈ (∑ p ∈ s, convexHull ℝ (V p : Set E)).extremePoints ℝ ↔
      ∃ u : E, ∀ p ∈ s, ∀ y ∈ convexHull ℝ (V p : Set E), y ≠ x p → ⟪y, u⟫ < ⟪x p, u⟫ := by
  classical
  rw [sum_mem_extremePoints_sum_iff hx]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨(innerSL ℝ u).toLinearMap, fun p hp y hy hne ↦ by
    simpa [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm u]
      using hu p hp y hy hne⟩⟩
  obtain ⟨u, hu⟩ := exists_inner_eq_on_finset (s.biUnion V) φ
  have hW (p : ι) (hp : p ∈ s) {y : E} (hy : y ∈ convexHull ℝ (V p : Set E)) : ⟪y, u⟫ = φ y :=
    hu y (convexHull_min (fun z hz ↦ Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨p, hp, hz⟩))) (Submodule.span ℝ (s.biUnion V : Set E)).convex hy)
  exact ⟨u, fun p hp y hy hne ↦ by rw [hW p hp hy, hW p hp (hx p hp)]; exact hφ p hp y hy hne⟩

/-- Binary inner-product Minkowski-sum extreme-point characterization. -/
theorem add_mem_extremePoints_add_iff_exists_inner {V W : Finset E} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ convexHull ℝ (V : Set E)) (hx₂ : x₂ ∈ convexHull ℝ (W : Set E)) :
    x₁ + x₂ ∈ (convexHull ℝ (V : Set E) + convexHull ℝ (W : Set E)).extremePoints ℝ ↔
      ∃ u : E, (∀ y ∈ convexHull ℝ (V : Set E), y ≠ x₁ → ⟪y, u⟫ < ⟪x₁, u⟫) ∧
        (∀ z ∈ convexHull ℝ (W : Set E), z ≠ x₂ → ⟪z, u⟫ < ⟪x₂, u⟫) := by
  simpa [Fin.sum_univ_two, Fin.forall_fin_two] using sum_mem_extremePoints_sum_iff_exists_inner
    (s := (Finset.univ : Finset (Fin 2))) (V := ![V, W]) (x := ![x₁, x₂])
    (fun i _ ↦ by fin_cases i <;> assumption)

variable [FiniteDimensional ℝ E]

/-- In finite dimensions, `∑ p ∈ s, x p` is extreme in `∑ p ∈ s, P p` (for polytopes `P p`) iff
each `x p` is extreme in `P p` and the relative interiors of `normalCone (P p) {x p}` overlap. -/
theorem IsPolytope.sum_mem_extremePoints_sum_iff_intrinsicInterior_normalCone
    {ι : Type*} {s : Finset ι} {P : ι → Set E} (hP : ∀ p ∈ s, IsPolytope (P p))
    {x : ι → E} (hx : ∀ p ∈ s, x p ∈ P p) :
    ∑ p ∈ s, x p ∈ (∑ p ∈ s, P p).extremePoints ℝ ↔
      (∀ p ∈ s, x p ∈ (P p).extremePoints ℝ) ∧
        (⋂ p ∈ s, intrinsicInterior ℝ (normalCone (P p) {x p})).Nonempty := by
  classical
  let V : ι → Finset E := fun p ↦ if hp : p ∈ s then (hP p hp).choose else ∅
  have hV (p : ι) (hp : p ∈ s) : convexHull ℝ (V p : Set E) = P p := by
    simp only [V, hp, ↓reduceDIte]; exact (hP p hp).choose_spec
  rw [Finset.sum_congr rfl (fun p hp ↦ (hV p hp).symm),
    sum_mem_extremePoints_sum_iff_exists_inner fun p hp ↦ (hV p hp).symm ▸ hx p hp,
    show (∃ u, ∀ p ∈ s, ∀ y ∈ convexHull ℝ (V p : Set E), y ≠ x p → ⟪y, u⟫ < ⟪x p, u⟫) ↔
      ∃ u, ∀ p ∈ s, supportFaceSet (P p) u = {x p} from exists_congr fun u ↦
        forall₂_congr fun p hp ↦ by rw [hV p hp, supportFaceSet_eq_singleton_iff (hx p hp)]]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hext, ⟨u, hu⟩⟩ ↦ ⟨u, fun p hp ↦ ?_⟩⟩
  · have hf (p : ι) (hp : p ∈ s) : IsFace (P p) {x p} := hu p hp ▸ isFace_supportFaceSet _ u
    exact ⟨fun p hp ↦ (hP p hp).isFace_singleton_iff_mem_extremePoints.mp (hf p hp),
      ⟨u, mem_iInter₂.mpr fun p hp ↦ ((hP p hp).mem_intrinsicInterior_normalCone_iff (hf p hp)
        (singleton_nonempty (x p))).mpr (hu p hp).symm⟩⟩
  · exact (((hP p hp).mem_intrinsicInterior_normalCone_iff
      ((hP p hp).isFace_singleton_iff_mem_extremePoints.mpr (hext p hp))
      (singleton_nonempty (x p))).mp (mem_iInter₂.mp hu p hp)).symm

/-- Binary normal-cone overlap criterion for extreme points of `P + Q` in finite dimensions. -/
theorem IsPolytope.add_mem_extremePoints_add_iff_intrinsicInterior_normalCone
    {P Q : Set E} (hP : IsPolytope P) (hQ : IsPolytope Q) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ P) (hx₂ : x₂ ∈ Q) :
    x₁ + x₂ ∈ (P + Q).extremePoints ℝ ↔
      (x₁ ∈ P.extremePoints ℝ ∧ x₂ ∈ Q.extremePoints ℝ) ∧
        (intrinsicInterior ℝ (normalCone P {x₁}) ∩
          intrinsicInterior ℝ (normalCone Q {x₂})).Nonempty := by
  have h := IsPolytope.sum_mem_extremePoints_sum_iff_intrinsicInterior_normalCone
    (s := (Finset.univ : Finset (Fin 2))) (P := ![P, Q]) (fun i _ ↦ by fin_cases i <;> assumption)
    (x := ![x₁, x₂]) (fun i _ ↦ by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h; rw [h]
  exact ⟨fun ⟨h1, u, hu⟩ ↦ ⟨⟨h1 0 (mem_univ _), h1 1 (mem_univ _)⟩, u, mem_iInter₂.mp hu 0
      (mem_univ _), mem_iInter₂.mp hu 1 (mem_univ _)⟩, fun ⟨h1, u, hu⟩ ↦ ⟨fun i _ ↦ by
      fin_cases i <;> [exact h1.1; exact h1.2], u, mem_iInter₂.mpr fun i _ ↦ by
      fin_cases i <;> [exact hu.1; exact hu.2]⟩⟩
end MinkowskiDecompInner

/-! ### 3. Concrete positive and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma forall_mem_convexHull_inner_lt_fin_two {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {x₀ u : EuclideanSpace ℝ (Fin 2)} (hmax : ∀ z ∈ S, z ≠ x₀ → ⟪z, u⟫ < ⟪x₀, u⟫) :
    ∀ y ∈ convexHull ℝ (S : Set _), y ≠ x₀ → ⟪y, u⟫ < ⟪x₀, u⟫ := fun y hy hne ↦ by
  simpa [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm u] using
    forall_mem_convexHull_lt_of_forall_mem_lt (innerSL ℝ u).toLinearMap (fun z hz hzn ↦ by
      simpa [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm u] using
        hmax z (Finset.mem_coe.mp hz) hzn) y hy hne

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: on `T + L` (`T = conv{0, e₀, e₁}`,
`L = conv{0, e₀ + e₁}`), `e₀ + (e₀ + e₁)` is an extreme point with unique decomposition. -/
theorem mem_extremePoints_triangle_add_segment_fin_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {0, e₀, e₁}
    let L : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {0, e₀ + e₁}
    e₀ + (e₀ + e₁) ∈ (T + L).extremePoints ℝ ∧
      ∀ a ∈ T, ∀ b ∈ L, a + b = e₀ + (e₀ + e₁) → a = e₀ ∧ b = e₀ + e₁ := by
  intro e₀ e₁ T L
  let u : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + e₁
  have hu (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, u⟫ = 2 * x 0 + x 1 := by
    simp [u, e₀, e₁, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
  have hext : e₀ + (e₀ + e₁) ∈ (T + L).extremePoints ℝ := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      (add_mem_extremePoints_add_iff_exists_inner (V := {0, e₀, e₁}) (W := {0, e₀ + e₁})
        (x₁ := e₀) (x₂ := e₀ + e₁) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))).mpr ⟨u,
        forall_mem_convexHull_inner_lt_fin_two fun z hz hzn ↦ by
          rcases (by simpa using hz : z = 0 ∨ z = e₀ ∨ z = e₁) with rfl | rfl | rfl
          · simp [hu, e₀]
          · exact False.elim (hzn rfl)
          · simp [hu, e₀, e₁],
        forall_mem_convexHull_inner_lt_fin_two fun z hz hzn ↦ by
          rcases (by simpa using hz : z = 0 ∨ z = e₀ + e₁) with rfl | rfl
          · norm_num [hu, e₀, e₁]
          · exact False.elim (hzn rfl)⟩
  exact ⟨hext, fun a ha b hb heq ↦ eq_of_add_eq_of_mem_extremePoints_add
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ha hb hext heq⟩

/-- Negative witness in `EuclideanSpace ℝ (Fin 2)`: `0` and `e₀ + e₁` are extreme in `T` and `L`,
yet `0 + (e₀ + e₁)` is not extreme in `T + L` and admits a distinct decomposition. -/
theorem not_mem_extremePoints_triangle_add_segment_fin_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {0, e₀, e₁}
    let L : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {0, e₀ + e₁}
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ T.extremePoints ℝ ∧
      e₀ + e₁ ∈ L.extremePoints ℝ ∧ 0 + (e₀ + e₁) ∉ (T + L).extremePoints ℝ ∧
      ∃ a ∈ T, ∃ b ∈ L, a + b = 0 + (e₀ + e₁) ∧ a ≠ 0 := by
  intro e₀ e₁ T L
  have h0T : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T.extremePoints ℝ :=
    mem_extremePoints_of_strict_max (innerSL ℝ (-(e₀ + e₁))).toLinearMap
      (subset_convexHull ℝ _ (by simp)) (forall_mem_convexHull_lt_of_forall_mem_lt _ fun y hy h ↦ by
        rcases (by simpa using hy : y = 0 ∨ y = e₀ ∨ y = e₁) with rfl | rfl | rfl
        · exact False.elim (h rfl)
        · simp [e₀, e₁, EuclideanSpace.inner_single_left]
        · simp [e₀, e₁, EuclideanSpace.inner_single_left])
  have hdiagL : e₀ + e₁ ∈ L.extremePoints ℝ :=
    mem_extremePoints_of_strict_max (innerSL ℝ (e₀ + e₁)).toLinearMap
      (subset_convexHull ℝ _ (by simp)) (forall_mem_convexHull_lt_of_forall_mem_lt _ fun y hy h ↦ by
        rcases (by simpa using hy : y = 0 ∨ y = e₀ + e₁) with rfl | rfl
        · simp [e₀, e₁, EuclideanSpace.inner_single_left]
        · exact False.elim (h rfl))
  have ha_mem : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∈ T := (convex_convexHull ℝ _)
    (subset_convexHull ℝ {0, e₀, e₁} (by simp)) (subset_convexHull ℝ {0, e₀, e₁} (by simp))
    (by norm_num) (by norm_num) (by norm_num)
  have hb_mem : (1 / 2 : ℝ) • (e₀ + e₁) ∈ L := by
    simpa only [smul_zero, zero_add] using (convex_convexHull ℝ _)
      (subset_convexHull ℝ {0, e₀ + e₁} (by simp) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ L)
      (subset_convexHull ℝ {0, e₀ + e₁} (by simp) : e₀ + e₁ ∈ L)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hab_eq : ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) + (1 / 2 : ℝ) • (e₀ + e₁) =
      0 + (e₀ + e₁) := by module
  have ha_ne : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [e₀, e₁] at h0
  exact ⟨h0T, hdiagL, fun hext ↦ ha_ne (eq_of_add_eq_of_mem_extremePoints_add
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ {0, e₀ + e₁} (by simp))
    ha_mem hb_mem hext hab_eq).1, _, ha_mem, _, hb_mem, hab_eq, ha_ne⟩

/-- Sharpness witness in `EuclideanSpace ℝ (Fin 2)`: `x = 2 • e₀` strictly maximizes `⟪·, e₀⟫` over
`S = {0, e₀}`, yet `x ∉ (convexHull ℝ S).extremePoints ℝ` because `x ∉ convexHull ℝ S`. -/
theorem exists_strict_max_not_mem_extremePoints_fin_two :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ), (∀ y ∈ S, y ≠ x → φ y < φ x) ∧
      x ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      x ∉ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀}
  let x : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
  let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (innerSL ℝ e₀).toLinearMap
  have hxnot : x ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := fun hx ↦ by
    have hle : φ x ≤ 1 := convexHull_min (fun y hy ↦ by
      rcases (by simpa [S] using hy : y = 0 ∨ y = e₀) with rfl | rfl <;> simp [φ, e₀])
      ((convex_Iic 1).linear_preimage φ) hx
    have hx2 : φ x = 2 := by simp [φ, x, e₀]
    linarith
  exact ⟨S, x, φ, fun y hy _ ↦ by rcases (by simpa [S] using hy : y = 0 ∨ y = e₀) with
    rfl | rfl <;> simp [φ, x, e₀], hxnot, fun hext ↦ hxnot (extremePoints_subset hext)⟩

end Witnesses

end Convex
