module

public import PaperLib.Geometry.Convex.RegularPolytope
public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Compact Convex Polyhedra, Polytopes, and Graded Face Structure

Compact convex polyhedra, Minkowski–Weyl equivalence with polytopes, affine dimension, graded faces
($k$-faces, facets, edges), minimal faces, and upward/downward face chains built on
`TauCeti.IsConvexPolyhedron`, `PointedCone.fg_iff_dualFG`, `Convex.IsPolytope`, `Convex.IsFace`,
and `TauCeti.Analysis.Convex.{Exposed,Extreme,Polyhedron.Boundary}`.

## Main declarations

- `ContinuousLinearMap`: `supportingHalfspace`, `interior_supportingHalfspace`,
  `frontier_supportingHalfspace`, `frontier_zero_supportingHalfspace`.
- `Convex`: `IsCompactPolyhedron`, `isCompactPolyhedron_iff_exists_halfspace`,
  `isCompactPolyhedron_iff_exists_ne_zero_supportingHalfspace`,
  `isCompactPolyhedron_iff_nonempty_and_isPolytope`, `affineDim`, `IsKFace`, `IsFacet`, `IsEdge`,
  `IsPolytope.{extremePoints_finite,convexHull_extremePoints,isFace_iff_convex_and_isExtreme}`,
  `IsPolytope.{isFace_iff_isExtreme,of_isFace,finite_faces}`, `IsCompactPolyhedron.isFace_tfae`,
  `IsFace.{inter,trans,extremePoints_eq,eq_convexHull_extremePoints}`, `minimalFace`,
  `isFace_minimalFace`, `mem_intrinsicInterior_minimalFace`, `exists_isFacet_superset`,
  `exists_isKFace_succ_of_isKFace`, `eq_minimalFace_iff_not_exists_{ssubset,pred}`,
  `existsUnique_minimalFace`, convex-combination rigidity, and `Fin 2 → ℝ` witnesses.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise NNReal

/-! ### Supporting half-spaces -/

namespace ContinuousLinearMap

section Basic
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- Closed supporting half-space `{x | f x ≤ c}` cut out by `f : StrongDual ℝ E`. -/
def supportingHalfspace (f : StrongDual ℝ E) (c : ℝ) : Set E := {x | f x ≤ c}

theorem supportingHalfspace_def (f : StrongDual ℝ E) (c : ℝ) :
    f.supportingHalfspace c = {x | f x ≤ c} := rfl

@[simp, grind =]
theorem mem_supportingHalfspace_iff {f : StrongDual ℝ E} {c : ℝ} {x : E} :
    x ∈ f.supportingHalfspace c ↔ f x ≤ c := Iff.rfl

theorem isClosed_supportingHalfspace (f : StrongDual ℝ E) (c : ℝ) :
    IsClosed (f.supportingHalfspace c) := isClosed_le f.continuous continuous_const

theorem convex_supportingHalfspace (f : StrongDual ℝ E) (c : ℝ) :
    Convex ℝ (f.supportingHalfspace c) := (convex_Iic c).linear_preimage f.toLinearMap

/-- The zero functional yields a clopen supporting half-space, so its frontier is empty. -/
@[simp]
theorem frontier_zero_supportingHalfspace (c : ℝ) :
    frontier ((0 : StrongDual ℝ E).supportingHalfspace c) = ∅ := by
  by_cases hc : 0 ≤ c
  · rw [show (0 : StrongDual ℝ E).supportingHalfspace c = Set.univ from by ext; simp [hc],
      frontier_univ]
  · rw [show (0 : StrongDual ℝ E).supportingHalfspace c = ∅ from by ext; simp [hc], frontier_empty]

end Basic

section Frontier
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- For nonzero `f`, the interior of `f.supportingHalfspace c` is `{x | f x < c}`. -/
theorem interior_supportingHalfspace {f : StrongDual ℝ E} (hf : f ≠ 0) (c : ℝ) :
    interior (f.supportingHalfspace c) = {x | f x < c} := by
  refine Subset.antisymm ?_
    (interior_maximal (fun _ (hx : f _ < c) ↦ hx.le) (isOpen_lt f.continuous continuous_const))
  intro x hx
  refine lt_of_le_of_ne (mem_supportingHalfspace_iff.mp (interior_subset hx)) fun heq ↦ ?_
  have ⟨v, hv⟩ : ∃ v : E, f v ≠ 0 := by
    by_contra hall; push Not at hall; exact hf (ContinuousLinearMap.ext hall)
  let w : E := (f v)⁻¹ • v
  have hfw : f w = 1 := by simp [w, inv_mul_cancel₀ hv]
  have hcont : Continuous (fun t : ℝ ↦ x + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa [zero_smul, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, ht_pos, ht_le⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (htend.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
  have hval : f (x + t • w) = c + t := by simp [map_add, map_smul, heq, hfw]
  linarith

/-- For nonzero `f`, the frontier of `f.supportingHalfspace c` is `{x | f x = c}`. -/
theorem frontier_supportingHalfspace {f : StrongDual ℝ E} (hf : f ≠ 0) (c : ℝ) :
    frontier (f.supportingHalfspace c) = {x | f x = c} := by
  rw [frontier, (isClosed_supportingHalfspace f c).closure_eq, interior_supportingHalfspace hf c]
  ext x; simp only [Set.mem_sdiff, mem_supportingHalfspace_iff, mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ ⟨h.le, h.ge⟩⟩
end Frontier
end ContinuousLinearMap

namespace Convex

/-! ### Compact convex polyhedra -/

section CompactPolyhedron
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A subset `P` of a real topological vector space is a **compact convex polyhedron** if it is
nonempty, compact, and a convex polyhedron (`TauCeti.IsConvexPolyhedron P`). -/
def IsCompactPolyhedron (P : Set E) : Prop :=
  P.Nonempty ∧ IsCompact P ∧ TauCeti.IsConvexPolyhedron P

theorem isCompactPolyhedron_def (P : Set E) :
    IsCompactPolyhedron P = (P.Nonempty ∧ IsCompact P ∧ TauCeti.IsConvexPolyhedron P) := rfl

@[simp, grind =] theorem isCompactPolyhedron_iff {P : Set E} :
    IsCompactPolyhedron P ↔ P.Nonempty ∧ IsCompact P ∧ TauCeti.IsConvexPolyhedron P := Iff.rfl

theorem IsCompactPolyhedron.nonempty {P : Set E} (hP : IsCompactPolyhedron P) : P.Nonempty := hP.1

theorem IsCompactPolyhedron.isCompact {P : Set E} (hP : IsCompactPolyhedron P) : IsCompact P :=
  hP.2.1

theorem IsCompactPolyhedron.isConvexPolyhedron {P : Set E} (hP : IsCompactPolyhedron P) :
    TauCeti.IsConvexPolyhedron P := hP.2.2

theorem IsCompactPolyhedron.convex {P : Set E} (hP : IsCompactPolyhedron P) : Convex ℝ P :=
  hP.2.2.convex

theorem IsCompactPolyhedron.isClosed {P : Set E} (hP : IsCompactPolyhedron P) : IsClosed P :=
  hP.2.2.isClosed

private def affineToStrongDual (g : E →ᴬ[ℝ] ℝ) : StrongDual ℝ E where
  toLinearMap := g.linear
  cont := by
    change Continuous (g.linear : E → ℝ)
    rw [show (g.linear : E → ℝ) = fun x ↦ g x - g 0 from funext fun x ↦ by
      simpa using g.toAffineMap.linear_apply_vsub x 0]
    exact g.continuous.sub continuous_const

private def strongDualSubConst (l : StrongDual ℝ E) (c : ℝ) : E →ᴬ[ℝ] ℝ where
  toFun x := l x - c
  linear := l.toLinearMap
  map_vadd' p v := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := l.continuous.sub continuous_const

/-- `P` is a compact convex polyhedron iff it is nonempty, compact, and a finite intersection of
closed supporting half-spaces. -/
theorem isCompactPolyhedron_iff_exists_halfspace {P : Set E} :
    IsCompactPolyhedron P ↔ P.Nonempty ∧ IsCompact P ∧
      ∃ (r : ℕ) (l : Fin r → StrongDual ℝ E) (c : Fin r → ℝ),
        P = ⋂ i, (l i).supportingHalfspace (c i) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [TauCeti.isConvexPolyhedron_iff]
  refine ⟨fun ⟨r, g, h⟩ ↦ ⟨r, fun i ↦ affineToStrongDual (g i), fun i ↦ -(g i 0), by
      subst h; ext x
      simp only [mem_ofPred_eq, mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff]
      refine forall_congr' fun i ↦ ?_
      rw [show (affineToStrongDual (g i)) x = g i x - g i 0 from by
        simpa [affineToStrongDual] using (g i).toAffineMap.linear_apply_vsub x 0]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩,
    fun ⟨r, l, c, h⟩ ↦ ⟨r, fun i ↦ strongDualSubConst (l i) (c i), by
      subst h; ext x
      simp only [mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff, mem_ofPred_eq]
      exact forall_congr' fun i ↦ sub_nonpos.symm⟩⟩
end CompactPolyhedron

private lemma eq_zero_of_ray_mem_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hb : Bornology.IsBounded P) {x₀ v : E}
    (hray : ∀ t : ℝ, 0 < t → x₀ + t • v ∈ P) : v = 0 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hb
  by_contra hv0
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖v‖
  have htp : 0 < t := div_pos (by positivity) hvp
  have hbd : ‖x₀ + t • v‖ ≤ R := by simpa [dist_zero_right] using hR (hray t htp)
  have htri : ‖t • v‖ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x₀ + t • v) x₀
  have htv : ‖t • v‖ = max R 0 + ‖x₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg htp.le, div_mul_cancel₀ _ hvp.ne']
  linarith [le_max_left R 0]

/-- In a nontrivial real normed space, `P` is a compact convex polyhedron iff it is nonempty,
compact, and a nonempty finite intersection of supporting half-spaces with nonzero functionals. -/
theorem isCompactPolyhedron_iff_exists_ne_zero_supportingHalfspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {P : Set E} :
    IsCompactPolyhedron P ↔ P.Nonempty ∧ IsCompact P ∧
      ∃ (r : ℕ) (l : Fin r → StrongDual ℝ E) (c : Fin r → ℝ),
        0 < r ∧ (∀ i, l i ≠ 0) ∧ P = ⋂ i, (l i).supportingHalfspace (c i) := by
  classical
  rw [isCompactPolyhedron_iff_exists_halfspace]
  refine and_congr_right fun hne ↦ and_congr_right fun hcomp ↦
    ⟨?_, fun ⟨r, l, c, _, _, hP⟩ ↦ ⟨r, l, c, hP⟩⟩
  rintro ⟨r, l, c, hP⟩
  let S : Finset (Fin r) := Finset.univ.filter (fun i ↦ l i ≠ 0)
  have hPS : P = ⋂ i : S, (l i.val).supportingHalfspace (c i.val) := by
    rw [hP]; ext x; simp only [mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff]
    refine ⟨fun hx i ↦ hx i.val, fun hx i ↦ if hi : l i = 0 then by
      obtain ⟨x₀, hx₀⟩ := hne; rw [hP] at hx₀; simpa [hi] using mem_iInter.mp hx₀ i
    else hx ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  have hSne : S.Nonempty := by
    by_contra hS; rw [Finset.not_nonempty_iff_eq_empty] at hS
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (eq_zero_of_ray_mem_isBounded ((show P = Set.univ by rw [hPS]; ext; simp [hS]) ▸
      hcomp.isBounded) (x₀ := 0) fun _ _ ↦ mem_univ _)
  let e := S.equivFin
  refine ⟨S.card, fun j ↦ l (e.symm j).val, fun j ↦ c (e.symm j).val, hSne.card_pos,
    fun j ↦ (Finset.mem_filter.mp (e.symm j).property).2, ?_⟩
  rw [hPS]; ext x; simp only [mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff]
  exact ⟨fun h j ↦ h (e.symm j), fun h i ↦ by simpa using h (e i)⟩

/-! ### Minkowski–Weyl equivalence and extreme points -/

/-- Every convex polytope has finitely many extreme points. -/
theorem IsPolytope.extremePoints_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hP : IsPolytope P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨S, rfl⟩ := hP; exact S.finite_toSet.subset extremePoints_convexHull_subset

/-- In a real normed space, every convex polytope equals the convex hull of its extreme points. -/
theorem IsPolytope.convexHull_extremePoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsPolytope P) : P = convexHull ℝ (P.extremePoints ℝ) := by
  have hcl := closure_convexHull_extremePoints hP.isCompact hP.convex
  rw [(hP.extremePoints_finite.isClosed_convexHull ℝ).closure_eq] at hcl; exact hcl.symm

section MinkowskiWeyl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isPolytope_of_isCompactPolyhedron {P : Set E} (hP : IsCompactPolyhedron P) :
    IsPolytope P := by
  classical
  obtain ⟨⟨x₀, hx₀⟩, hcomp, r, l, c, hPeq⟩ := isCompactPolyhedron_iff_exists_halfspace.mp hP
  let φ : Fin r → Module.Dual ℝ (E × ℝ) := fun i ↦
    c i • LinearMap.snd ℝ E ℝ - (l i).toLinearMap.comp (LinearMap.fst ℝ E ℝ)
  let F : Finset (Module.Dual ℝ (E × ℝ)) := insert (LinearMap.snd ℝ E ℝ) (Finset.univ.image φ)
  let C : PointedCone ℝ (E × ℝ) := PointedCone.dual LinearMap.id (F : Set _)
  have hmemC (p : E × ℝ) : p ∈ C ↔ 0 ≤ p.2 ∧ ∀ i : Fin r, l i p.1 ≤ c i * p.2 := by
    simp only [C, PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, F, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨h (Or.inl rfl), fun i ↦ by
        simpa [φ, smul_eq_mul, sub_nonneg] using h (Or.inr ⟨i, rfl⟩)⟩,
      fun ⟨hp2, hli⟩ f hf ↦ by
        rcases hf with rfl | ⟨i, rfl⟩
        · exact hp2
        · simpa [φ, smul_eq_mul, sub_nonneg] using hli i⟩
  obtain ⟨G, hG⟩ := (PointedCone.fg_iff_dualFG (C := C)).mpr
    (PointedCone.DualFG.dual_of_finset LinearMap.id F)
  have hrec (v : E) (hv : (v, (0 : ℝ)) ∈ C) : v = 0 :=
    eq_zero_of_ray_mem_isBounded hcomp.isBounded (x₀ := x₀) fun t ht ↦ by
      rw [hPeq, mem_iInter]; intro i
      have hx₀i : l i x₀ ≤ c i := by rw [hPeq, mem_iInter] at hx₀; exact hx₀ i
      have hlvi : l i v ≤ 0 := by simpa using ((hmemC (v, 0)).mp hv).2 i
      simp only [ContinuousLinearMap.mem_supportingHalfspace_iff, map_add, map_smul, smul_eq_mul]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hlvi]
  let S : Finset E := (G.filter (fun g ↦ 0 < g.2)).image (fun g ↦ g.2⁻¹ • g.1)
  refine ⟨S, Subset.antisymm (convexHull_min (fun x hx ↦ ?_) hP.convex) fun x hx ↦ ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hgC : g ∈ C := hG ▸ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_filter.mp hg).1)
    rw [hPeq, mem_iInter]; intro i
    simp only [ContinuousLinearMap.mem_supportingHalfspace_iff, map_smul, smul_eq_mul]
    rw [inv_mul_le_iff₀ (Finset.mem_filter.mp hg).2]
    simpa [mul_comm] using ((hmemC g).mp hgC).2 i
  · obtain ⟨w, hsupp, hw_nn, hsum⟩ := PointedCone.mem_hull_set.mp (hG.symm ▸ (hmemC (x, 1)).mpr
      ⟨zero_le_one, fun i ↦ by rw [hPeq, mem_iInter] at hx; simpa using hx i⟩)
    let T : Finset (E × ℝ) := w.support.filter (fun g ↦ 0 < g.2)
    have hsumT : ∑ g ∈ T, w g • g = (x, (1 : ℝ)) := by
      rw [← hsum, Finsupp.sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hgT ↦ ?_
      have hg2 : g.2 = 0 := not_ne_iff.mp fun hne0 ↦ hgT (Finset.mem_filter.mpr
        ⟨hg, lt_of_le_of_ne ((hmemC g).mp (hG ▸ Submodule.subset_span (hsupp hg))).1 hne0.symm⟩)
      have hg0 : g = 0 := Prod.ext (hrec g.1 (by
        rw [← hg2]; exact hG ▸ Submodule.subset_span (hsupp hg))) hg2
      rw [hg0, smul_zero]
    rw [show x = ∑ g ∈ T, (w g * g.2) • (g.2⁻¹ • g.1) from by
      rw [← (by simpa [Prod.fst_sum] using congrArg Prod.fst hsumT : ∑ g ∈ T, w g • g.1 = x)]
      exact Finset.sum_congr rfl fun g hg ↦ by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Finset.mem_filter.mp hg).2.ne', mul_one]]
    exact (convex_convexHull ℝ (S : Set E)).sum_mem
      (fun g hg ↦ mul_nonneg (hw_nn g) (Finset.mem_filter.mp hg).2.le)
      (by simpa [Prod.snd_sum, smul_eq_mul] using congrArg Prod.snd hsumT) fun g hg ↦
      subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hsupp (Finset.mem_filter.mp hg).1),
          (Finset.mem_filter.mp hg).2⟩, rfl⟩))

private lemma isConvexPolyhedron_of_isPolytope {P : Set E} (hP : IsPolytope P) :
    TauCeti.IsConvexPolyhedron P := by
  classical
  obtain ⟨S, rfl⟩ := hP
  let T : Finset (E × ℝ) := S.image (fun s ↦ (s, (1 : ℝ)))
  let C : PointedCone ℝ (E × ℝ) := PointedCone.hull ℝ (T : Set (E × ℝ))
  obtain ⟨F, hF⟩ := (PointedCone.fg_iff_dualFG (C := C)).mp (Submodule.fg_span T.finite_toSet)
  have hmem_iff (x : E) : x ∈ convexHull ℝ (S : Set E) ↔ (x, (1 : ℝ)) ∈ C := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨w, hw_nn, hw_sum, rfl⟩ := Finset.mem_convexHull'.mp hx
      rw [← (Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum, smul_eq_mul] using hw_sum) :
        ∑ s ∈ S, w s • (s, (1 : ℝ)) = (∑ s ∈ S, w s • s, (1 : ℝ)))]
      exact C.sum_mem fun s hs ↦ PointedCone.smul_mem C (hw_nn s hs)
        (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs)))
    · obtain ⟨w, hsupp, hw_nn, hsum⟩ := PointedCone.mem_hull_set.mp hx
      have hsum_eq : ∑ p ∈ w.support, w p * p.2 = ∑ p ∈ w.support, w p :=
        Finset.sum_congr rfl fun p hp ↦ by
          obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hsupp hp))
          rw [congrArg Prod.snd hs.symm, mul_one]
      rw [← (by simpa [Finsupp.sum, Prod.fst_sum] using congrArg Prod.fst hsum :
        ∑ p ∈ w.support, w p • p.1 = x)]
      refine (convex_convexHull ℝ (S : Set E)).sum_mem (fun p _ ↦ hw_nn p)
        (by simpa [Finsupp.sum, Prod.snd_sum, smul_eq_mul, hsum_eq] using congrArg Prod.snd hsum)
        fun p hp ↦ ?_
      obtain ⟨s, hsS, hsp⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hsupp hp))
      rw [show p.1 = s from congrArg Prod.fst hsp.symm]
      exact subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr hsS)
  rw [show convexHull ℝ (S : Set E) = {x : E | ∀ φ : F, strongDualSubConst
      (-(φ.val.comp (LinearMap.inl ℝ E ℝ))).toContinuousLinearMap (φ.val (0, 1)) x ≤ 0} from by
    ext x; rw [hmem_iff, ← hF]
    simp only [PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, mem_ofPred_eq]
    have hdec (φ : Module.Dual ℝ (E × ℝ)) : φ (x, (1 : ℝ)) = φ (x, 0) + φ (0, 1) := by
      rw [← map_add]; simp
    exact ⟨fun hx ⟨φ, hφ⟩ ↦ by
        have h0 := hx hφ; rw [hdec] at h0; change -(φ (x, 0)) - φ (0, 1) ≤ 0; linarith,
      fun hx φ hφ ↦ by have h0 : -(φ (x, 0)) - φ (0, 1) ≤ 0 := hx ⟨φ, hφ⟩; rw [hdec]; linarith⟩]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- **Minkowski–Weyl equivalence**: in a finite-dimensional real normed space, `P` is a compact
convex polyhedron if and only if it is a nonempty convex polytope. -/
theorem isCompactPolyhedron_iff_nonempty_and_isPolytope {P : Set E} :
    IsCompactPolyhedron P ↔ P.Nonempty ∧ IsPolytope P :=
  ⟨fun hP ↦ ⟨hP.nonempty, isPolytope_of_isCompactPolyhedron hP⟩,
   fun ⟨hne, hpoly⟩ ↦ ⟨hne, hpoly.isCompact, isConvexPolyhedron_of_isPolytope hpoly⟩⟩

end MinkowskiWeyl

/-! ### Affine dimension -/

section AffineDim
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Affine dimension** `Module.finrank ℝ (vectorSpan ℝ P)` of a subset `P`. Under
`[FiniteDimensional ℝ E]` this tracks the dimension of `affineSpan ℝ P`. -/
noncomputable def affineDim (P : Set E) : ℕ := Module.finrank ℝ (vectorSpan ℝ P)

theorem affineDim_def (P : Set E) : affineDim P = Module.finrank ℝ (vectorSpan ℝ P) := rfl

theorem affineDim_eq_finrank_span_sub (P : Set E) :
    affineDim P = Module.finrank ℝ (Submodule.span ℝ {x : E | ∃ v ∈ P, ∃ w ∈ P, x = v - w}) := by
  rw [affineDim_def, vectorSpan_def]
  refine congr_arg (fun s : Set E ↦ Module.finrank ℝ (Submodule.span ℝ s)) ?_
  ext x; simp only [Set.mem_vsub, vsub_eq_sub, mem_ofPred_eq, eq_comm]

theorem affineDim_eq_finrank_direction_affineSpan (P : Set E) :
    affineDim P = Module.finrank ℝ (affineSpan ℝ P).direction := by
  rw [affineDim_def, direction_affineSpan]

@[simp] theorem affineDim_empty : affineDim (∅ : Set E) = 0 := by
  rw [affineDim_def, vectorSpan_empty, finrank_bot]

@[simp] theorem affineDim_singleton (x : E) : affineDim ({x} : Set E) = 0 := by simp [affineDim]

theorem affineDim_mono [FiniteDimensional ℝ E] {P Q : Set E} (h : P ⊆ Q) :
    affineDim P ≤ affineDim Q := Submodule.finrank_mono (vectorSpan_mono ℝ h)

theorem affineDim_eq_zero_iff_subsingleton [FiniteDimensional ℝ E] {P : Set E} :
    affineDim P = 0 ↔ P.Subsingleton := by
  rw [affineDim_def, Submodule.finrank_eq_zero]
  refine ⟨fun h x hx y hy ↦ sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp
      (h ▸ vsub_mem_vectorSpan ℝ hx hy)), fun h ↦ ?_⟩
  rw [vectorSpan_def, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, y, hy, rfl⟩; dsimp only; rw [h hx hy, vsub_self]
end AffineDim

/-- Any closed ball of positive radius has affine dimension equal to `Module.finrank ℝ E`. -/
theorem affineDim_closedBall_eq_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {r : ℝ} (hr : 0 < r) : affineDim (Metric.closedBall x r) = Module.finrank ℝ E := by
  have htop : vectorSpan ℝ (Metric.closedBall x r) = ⊤ := by
    rw [eq_top_iff]; intro v _
    let t : ℝ := r / (‖v‖ + 1); have htp : 0 < t := div_pos hr (by positivity)
    have hm : x + t • v ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg htp.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖v‖ + 1)]; nlinarith
    have hsub : t • v ∈ vectorSpan ℝ (Metric.closedBall x r) := by
      simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hm (Metric.mem_closedBall_self hr.le)
    simpa [inv_smul_smul₀ htp.ne'] using (vectorSpan ℝ (Metric.closedBall x r)).smul_mem t⁻¹ hsub
  rw [affineDim_def, htop, finrank_top]

/-! ### Graded faces and convex-combination rigidity -/

section GradedFaces
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- An **`i`-face** (`k`-face) of `P`: a nonempty face of `P` of affine dimension `i`. -/
def IsKFace (P : Set E) (i : ℕ) (Q : Set E) : Prop := IsFace P Q ∧ Q.Nonempty ∧ affineDim Q = i

theorem isKFace_def (P : Set E) (i : ℕ) (Q : Set E) :
    IsKFace P i Q = (IsFace P Q ∧ Q.Nonempty ∧ affineDim Q = i) := rfl

@[simp, grind =] theorem isKFace_iff {P Q : Set E} {i : ℕ} :
    IsKFace P i Q ↔ IsFace P Q ∧ Q.Nonempty ∧ affineDim Q = i := Iff.rfl

/-- A **facet** of `P`: a nonempty proper face with `affineDim Q + 1 = affineDim P`. -/
def IsFacet (P Q : Set E) : Prop :=
  IsFace P Q ∧ Q.Nonempty ∧ Q ≠ P ∧ affineDim Q + 1 = affineDim P

theorem isFacet_def (P Q : Set E) :
    IsFacet P Q = (IsFace P Q ∧ Q.Nonempty ∧ Q ≠ P ∧ affineDim Q + 1 = affineDim P) := rfl

@[simp, grind =] theorem isFacet_iff {P Q : Set E} :
    IsFacet P Q ↔ IsFace P Q ∧ Q.Nonempty ∧ Q ≠ P ∧ affineDim Q + 1 = affineDim P := Iff.rfl

theorem isFacet_iff_isKFace_sub_one {P Q : Set E} (hdim : 1 ≤ affineDim P) :
    IsFacet P Q ↔ IsKFace P (affineDim P - 1) Q :=
  ⟨fun ⟨hF, hne, _, hadd⟩ ↦ ⟨hF, hne, by omega⟩,
   fun ⟨hF, hne, hdimQ⟩ ↦ ⟨hF, hne, (by rintro rfl; omega), by omega⟩⟩

/-- An **edge** of `P`: a `1`-face of `P`. -/
def IsEdge (P Q : Set E) : Prop := IsKFace P 1 Q

theorem isEdge_def (P Q : Set E) : IsEdge P Q = IsKFace P 1 Q := rfl

@[simp, grind =] theorem isEdge_iff {P Q : Set E} : IsEdge P Q ↔ IsKFace P 1 Q := Iff.rfl

theorem IsFace.inter {P Q R : Set E} (hQ : IsFace P Q) (hR : IsFace P R) : IsFace P (Q ∩ R) :=
  IsExposed.inter hQ hR

/-- The extreme points of a face `Q` of `P` are precisely the extreme points of `P` lying in `Q`. -/
theorem IsFace.extremePoints_eq {P Q : Set E} (hQ : IsFace P Q) :
    Q.extremePoints ℝ = P.extremePoints ℝ ∩ Q := by
  rw [hQ.isExtreme.extremePoints_eq, Set.inter_comm]

theorem IsFace.mem_left_of_open_combo {P F : Set E} (hF : IsFace P F)
    {x y : E} (hx : x ∈ P) (hy : y ∈ P) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hmem : (1 - t) • x + t • y ∈ F) : x ∈ F :=
  hF.isExtreme.left_mem_of_mem_openSegment hx hy hmem
    ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩

theorem IsFace.mem_right_of_open_combo {P F : Set E} (hF : IsFace P F)
    {x y : E} (hx : x ∈ P) (hy : y ∈ P) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hmem : (1 - t) • x + t • y ∈ F) : y ∈ F :=
  hF.isExtreme.right_mem_of_mem_openSegment hx hy hmem
    ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩

theorem IsFace.mem_left_of_Ico_combo {P F : Set E} (hF : IsFace P F)
    {x y : E} (hx : x ∈ P) (hy : y ∈ P) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hmem : (1 - t) • x + t • y ∈ F) : x ∈ F :=
  (eq_or_lt_of_le ht.1).elim (fun h ↦ by simpa [← h] using hmem)
    (fun hp ↦ hF.mem_left_of_open_combo hx hy ⟨hp, ht.2⟩ hmem)

theorem IsFace.mem_right_of_Ioc_combo {P F : Set E} (hF : IsFace P F)
    {x y : E} (hx : x ∈ P) (hy : y ∈ P) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hmem : (1 - t) • x + t • y ∈ F) : y ∈ F :=
  (eq_or_lt_of_le ht.2).elim (fun h ↦ by simpa [h] using hmem)
    (fun hl ↦ hF.mem_right_of_open_combo hx hy ⟨ht.1, hl⟩ hmem)

/-- Every face of a convex polytope is again a convex polytope. -/
theorem IsPolytope.of_isFace {P Q : Set E} (hP : IsPolytope P) (hQ : IsFace P Q) :
    IsPolytope Q := by
  classical
  obtain ⟨S, rfl⟩ := hP
  refine ⟨S.filter (· ∈ Q), Subset.antisymm
    (convexHull_min (fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
      (hQ.convex (convex_convexHull ℝ (S : Set E)))) ?_⟩
  rw [show ((S.filter (· ∈ Q) : Finset E) : Set E) = (S : Set E) ∩ Q from by ext; simp]
  exact fun _ hx ↦ hQ.isExtreme.convexHull_inter_subset Subset.rfl ⟨hQ.subset hx, hx⟩

/-- Every nonempty face of a compact convex polyhedron in a Hausdorff space is again a compact
convex polyhedron. -/
theorem IsCompactPolyhedron.of_isFace [T2Space E] {P Q : Set E}
    (hP : IsCompactPolyhedron P) (hQ : IsFace P Q) (hQne : Q.Nonempty) :
    IsCompactPolyhedron Q := by
  refine ⟨hQne, hQ.isCompact hP.isCompact, ?_⟩
  obtain ⟨l, c, rfl⟩ := hQ.eq_inter_halfSpace' hQne
  rw [show {x ∈ P | c ≤ l x} = P ∩ {x | strongDualSubConst (-l) (-c) x ≤ 0} from by
    ext x; exact and_congr_right fun _ ↦ by
      change c ≤ l x ↔ (-l) x - (-c) ≤ 0; simp only [neg_apply]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  exact hP.isConvexPolyhedron.inter (TauCeti.isConvexPolyhedron_setOf_le _)

/-- The **minimal face** of `P` containing `x`: the intersection of all faces containing `x`. -/
def minimalFace (P : Set E) (x : E) : Set E := ⋂₀ {F : Set E | IsFace P F ∧ x ∈ F}

theorem minimalFace_def (P : Set E) (x : E) :
    minimalFace P x = ⋂₀ {F : Set E | IsFace P F ∧ x ∈ F} := rfl

@[simp, grind =] theorem mem_minimalFace_iff {P : Set E} {x y : E} :
    y ∈ minimalFace P x ↔ ∀ F, IsFace P F → x ∈ F → y ∈ F := by simp [minimalFace]

theorem mem_minimalFace (P : Set E) (x : E) : x ∈ minimalFace P x := fun _ h ↦ h.2

theorem minimalFace_nonempty (P : Set E) (x : E) : (minimalFace P x).Nonempty := ⟨x, fun _ h ↦ h.2⟩

theorem minimalFace_subset {P F : Set E} {x : E} (hF : IsFace P F) (hx : x ∈ F) :
    minimalFace P x ⊆ F := fun _ hy ↦ (mem_minimalFace_iff.mp hy) F hF hx

theorem minimalFace_subset_self {P : Set E} {x : E} (hx : x ∈ P) : minimalFace P x ⊆ P :=
  minimalFace_subset (isFace_self P) hx

end GradedFaces

/-! ### Polytope face structure and minimal faces -/

section NormedFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every face `Q` of a convex polytope `P` equals the convex hull of the extreme points of `P`
lying in `Q`. -/
theorem IsFace.eq_convexHull_extremePoints {P Q : Set E}
    (hP : IsPolytope P) (hQ : IsFace P Q) : Q = convexHull ℝ (P.extremePoints ℝ ∩ Q) := by
  rw [← hQ.extremePoints_eq]; exact (hP.of_isFace hQ).convexHull_extremePoints

/-- A convex polytope has only finitely many faces. -/
theorem IsPolytope.finite_faces {P : Set E} (hP : IsPolytope P) : {Q : Set E | IsFace P Q}.Finite :=
  hP.extremePoints_finite.powerset.of_injOn (f := fun Q ↦ P.extremePoints ℝ ∩ Q)
    (fun _ _ ↦ inter_subset_left) fun _ hQ₁ _ hQ₂ heq ↦ by
      rw [IsFace.eq_convexHull_extremePoints hP hQ₁, IsFace.eq_convexHull_extremePoints hP hQ₂]
      exact congrArg (convexHull ℝ) heq

/-- For a convex polytope `P` and `x ∈ P`, `minimalFace P x` is a face of `P`. -/
theorem isFace_minimalFace {P : Set E} (hP : IsPolytope P) {x : E} (hx : x ∈ P) :
    IsFace P (minimalFace P x) := by
  let S : Set (Set E) := {F : Set E | IsFace P F ∧ x ∈ F}
  have hSfin : S.Finite := hP.finite_faces.subset fun _ h ↦ h.1
  change IsFace P (⋂₀ S); rw [← hSfin.coe_toFinset]
  exact IsExposed.sInter ⟨P, hSfin.mem_toFinset.mpr ⟨isFace_self P, hx⟩⟩
    fun _ hF ↦ (hSfin.mem_toFinset.mp hF).1

/-- A face `F` of `P` containing `x` is minimal iff no strictly smaller face contains `x`. -/
theorem eq_minimalFace_iff_not_exists_ssubset {P F : Set E} {x : E}
    (hP : IsPolytope P) (hF : IsFace P F) (hx : x ∈ F) :
    F = minimalFace P x ↔ ¬ ∃ G : Set E, IsFace P G ∧ x ∈ G ∧ G ⊂ F :=
  ⟨fun h ⟨_, hG, hxG, hss⟩ ↦ hss.not_subset (h ▸ minimalFace_subset hG hxG),
   fun hnot ↦ by
    by_contra hne
    exact hnot ⟨minimalFace P x, isFace_minimalFace hP (hF.subset hx), mem_minimalFace P x,
      (minimalFace_subset hF hx).ssubset_of_ne (Ne.symm hne)⟩⟩

/-- Uniqueness of the minimal face containing a point `x ∈ P` of a convex polytope. -/
theorem existsUnique_minimalFace {P : Set E} (hP : IsPolytope P) {x : E} (hx : x ∈ P) :
    ∃! M : Set E, IsFace P M ∧ x ∈ M ∧ ∀ F, IsFace P F → x ∈ F → M ⊆ F :=
  ⟨minimalFace P x,
    ⟨isFace_minimalFace hP hx, mem_minimalFace P x, fun _ hF hxF ↦ minimalFace_subset hF hxF⟩,
    fun _ ⟨hMface, hxM, hMmin⟩ ↦ Subset.antisymm
      (hMmin _ (isFace_minimalFace hP hx) (mem_minimalFace P x)) (minimalFace_subset hMface hxM)⟩

private lemma exists_strict_inactive_point {m : ℕ} (l : Fin m → StrongDual ℝ E) (c : Fin m → ℝ)
    {Q : Set E} (hQconv : Convex ℝ Q) (hQne : Q.Nonempty) (hle : ∀ x ∈ Q, ∀ i, l i x ≤ c i)
    (B : Finset (Fin m)) (hB_lt : ∀ i ∈ B, ∃ x ∈ Q, l i x < c i) :
    ∃ q₀ ∈ Q, ∀ i ∈ B, l i q₀ < c i := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · obtain ⟨q₀, hq₀⟩ := hQne; exact ⟨q₀, hq₀, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  · choose pts hptsQ hpts_lt using hB_lt
    let p : Fin m → E := fun i ↦ if hi : i ∈ B then pts i hi else 0
    have hcard : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
    refine ⟨∑ i ∈ B, (B.card : ℝ)⁻¹ • p i, hQconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
      (fun i hi ↦ by simpa [p, hi] using hptsQ i hi), fun j hj ↦ ?_⟩
    rw [show l j (∑ i ∈ B, (B.card : ℝ)⁻¹ • p i) = (B.card : ℝ)⁻¹ * ∑ i ∈ B, l j (p i) by
        simp [map_sum, map_smul, smul_eq_mul, Finset.mul_sum], inv_mul_lt_iff₀ hcard]
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum (f := fun i ↦ l j (p i))
      (g := fun _ ↦ c j) (fun i hi ↦ by simpa [p, hi] using hle _ (hptsQ i hi) j)
      ⟨j, hj, by simpa [p, hj] using hpts_lt j hj⟩

private theorem isFace_active_row {M : Set E} (g : E →ᴬ[ℝ] ℝ) (hM : ∀ y ∈ M, g y ≤ 0) :
    IsFace M {y ∈ M | g y = 0} := by
  rintro ⟨x₀, hx₀M, hx₀eq⟩; refine ⟨g.contLinear, ?_⟩
  have hval (z : E) : g z = g.contLinear z + g 0 := by
    have := g.contLinear_apply_vsub z 0; simp only [vsub_eq_sub, sub_zero] at this; linarith
  ext y; exact and_congr_right fun hyM ↦
    ⟨fun hgy z hzM ↦ by have := hM z hzM; rw [hval z] at this; rw [hval y] at hgy; linarith,
     fun hmax ↦ by
       have := hM y hyM; have := hmax x₀ hx₀M
       rw [hval x₀] at hx₀eq; rw [hval y] at *; linarith⟩

end NormedFaces

section FiniteDimFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a convex polytope `P` in a finite-dimensional real normed space, `Q` is a face of `P`
(`IsExposed ℝ P Q`) if and only if `Q` is convex and extreme in `P`. -/
theorem IsPolytope.isFace_iff_convex_and_isExtreme {P Q : Set E} (hP : IsPolytope P) :
    IsFace P Q ↔ Convex ℝ Q ∧ IsExtreme ℝ P Q := by
  classical
  refine ⟨fun hQ ↦ ⟨hQ.convex hP.convex, hQ.isExtreme⟩, fun ⟨hQconv, hQext⟩ ↦ ?_⟩
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · exact isFace_empty P
  obtain ⟨-, -, m, l, c, hPeq⟩ := isCompactPolyhedron_iff_exists_halfspace.mp
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hQne.mono hQext.subset, hP⟩)
  have hle_P : ∀ x ∈ P, ∀ i : Fin m, l i x ≤ c i := fun x hx i ↦ by
    rw [hPeq, mem_iInter] at hx; exact hx i
  let A : Finset (Fin m) := Finset.univ.filter (fun i ↦ ∀ x ∈ Q, l i x = c i)
  let B : Finset (Fin m) := Finset.univ.filter (fun i ↦ i ∉ A)
  obtain ⟨q₀, hq₀Q, hq₀_lt⟩ := exists_strict_inactive_point l c hQconv hQne
    (fun x hx ↦ hle_P x (hQext.subset hx)) B fun i hi ↦ by
      have hnot : ¬ ∀ x ∈ Q, l i x = c i := fun h ↦
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      push Not at hnot; obtain ⟨x, hxQ, hne⟩ := hnot
      exact ⟨x, hxQ, lt_of_le_of_ne (hle_P x (hQext.subset hxQ) i) hne⟩
  intro _; refine ⟨∑ i ∈ A, l i, Subset.antisymm ?_ ?_⟩
  · refine fun x hxQ ↦ ⟨hQext.subset hxQ, fun y hyP ↦ ?_⟩
    simp only [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2 x hxQ ▸ hle_P y hyP i
  · rintro p ⟨hpP, hpmax⟩
    have hact_p : ∀ i ∈ A, l i p = c i := by
      have hq₀_le := hpmax q₀ (hQext.subset hq₀Q)
      simp only [FunLike.coe_sum, Finset.sum_apply] at hq₀_le
      have hsum_q₀ : ∑ i ∈ A, l i q₀ = ∑ i ∈ A, c i :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2 q₀ hq₀Q
      exact fun i hi ↦ (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle_P p hpP j).mp
        (le_antisymm (Finset.sum_le_sum fun i _ ↦ hle_P p hpP i) (by linarith)) i hi
    let M : ℝ := 1 + ∑ i ∈ B, |l i (q₀ - p)| / (c i - l i q₀)
    have hterm_nn : ∀ i ∈ B, 0 ≤ |l i (q₀ - p)| / (c i - l i q₀) := fun i hi ↦
      div_nonneg (abs_nonneg _) (sub_pos.mpr (hq₀_lt i hi)).le
    have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
    let ε : ℝ := M⁻¹; let z : E := q₀ + ε • (q₀ - p)
    have hzP : z ∈ P := by
      rw [hPeq, mem_iInter]; intro i
      simp only [ContinuousLinearMap.mem_supportingHalfspace_iff, z, map_add, map_smul, map_sub,
        smul_eq_mul]
      by_cases hi : i ∈ A
      · rw [(Finset.mem_filter.mp hi).2 q₀ hq₀Q, hact_p i hi, sub_self, mul_zero, add_zero]
      · have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hsingle : |l i (q₀ - p)| / (c i - l i q₀) ≤ M := by
          have := Finset.single_le_sum hterm_nn hiB; dsimp [M]; linarith
        have hmul : ε * |l i (q₀ - p)| ≤ c i - l i q₀ := by
          rw [inv_mul_le_iff₀ hM_pos]; rw [div_le_iff₀ (sub_pos.mpr (hq₀_lt i hiB))] at hsingle
          linarith
        have habs : l i q₀ - l i p ≤ |l i (q₀ - p)| := by rw [← map_sub]; exact le_abs_self _
        nlinarith [inv_pos.mpr hM_pos]
    exact hQext.right_mem_of_mem_openSegment hzP hpP hq₀Q ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹,
      inv_pos.mpr (by linarith [inv_pos.mpr hM_pos]),
      mul_pos (inv_pos.mpr hM_pos) (inv_pos.mpr (by linarith [inv_pos.mpr hM_pos])),
      by have hε : 0 < ε := inv_pos.mpr hM_pos; field_simp, by
        have hε : 0 < ε := inv_pos.mpr hM_pos; simp only [z, smul_add, smul_sub, smul_smul]
        rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
          one_smul, mul_comm (1 + ε)⁻¹ ε, sub_add_cancel]⟩

/-- For a convex subset `Q` of a polytope `P`, `IsFace P Q ↔ IsExtreme ℝ P Q`. -/
theorem IsPolytope.isFace_iff_isExtreme {P Q : Set E} (hP : IsPolytope P) (hQ : Convex ℝ Q) :
    IsFace P Q ↔ IsExtreme ℝ P Q := by
  rw [hP.isFace_iff_convex_and_isExtreme]; exact ⟨And.right, fun h ↦ ⟨hQ, h⟩⟩

/-- For a convex polytope in a finite-dimensional space, a face of a face is a face. -/
theorem IsFace.trans {P Q R : Set E} (hP : IsPolytope P) (hPQ : IsFace P Q) (hQR : IsFace Q R) :
    IsFace P R :=
  hP.isFace_iff_convex_and_isExtreme.mpr
    ⟨hQR.convex (hPQ.convex hP.convex), hPQ.isExtreme.trans hQR.isExtreme⟩

/-- Four-way equivalence characterizing nonempty faces of a compact convex polyhedron. -/
theorem IsCompactPolyhedron.isFace_tfae {P Q : Set E}
    (hP : IsCompactPolyhedron P) (hQne : Q.Nonempty) :
    [ IsFace P Q,
      Convex ℝ Q ∧ IsExtreme ℝ P Q,
      Q = P ∨ ∃ (l : StrongDual ℝ E) (c : ℝ), l ≠ 0 ∧ P ⊆ l.supportingHalfspace c ∧
        Q = P ∩ frontier (l.supportingHalfspace c),
      IsCompactPolyhedron Q ∧ (Q = P ∨ ∃ (l : StrongDual ℝ E) (c : ℝ),
        l ≠ 0 ∧ P ⊆ l.supportingHalfspace c ∧
        Q = P ∩ frontier (l.supportingHalfspace c)) ].TFAE := by
  tfae_have 1 ↔ 2 :=
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hP).2.isFace_iff_convex_and_isExtreme
  tfae_have 1 → 4 := fun hF ↦ ⟨hP.of_isFace hF hQne, by
    by_cases hQP : Q = P
    · exact Or.inl hQP
    · obtain ⟨l, hl⟩ := hF hQne; obtain ⟨q₀, hq₀⟩ := hQne
      have hl_ne : l ≠ 0 := by rintro rfl; exact hQP (by rw [hl]; ext; simp)
      rw [hl] at hq₀
      refine Or.inr ⟨l, l q₀, hl_ne, fun y hy ↦ hq₀.2 y hy, ?_⟩
      rw [ContinuousLinearMap.frontier_supportingHalfspace hl_ne, hl]
      ext x; exact and_congr_right fun hxP ↦
        ⟨fun hmax ↦ le_antisymm (hq₀.2 x hxP) (hmax q₀ hq₀.1), fun heq y hy ↦ heq ▸ hq₀.2 y hy⟩⟩
  tfae_have 4 → 3 := And.right
  tfae_have 3 → 1 := by
    rintro (rfl | ⟨l, c, hl_ne, hsub, hQeq⟩)
    · exact isFace_self _
    · rw [hQeq, ContinuousLinearMap.frontier_supportingHalfspace hl_ne]
      obtain ⟨q₀, hq₀P, hq₀eq⟩ : ∃ q₀ ∈ P, l q₀ = c := by
        rwa [hQeq, ContinuousLinearMap.frontier_supportingHalfspace hl_ne] at hQne
      intro _; refine ⟨l, by ext x; exact and_congr_right fun hxP ↦
        ⟨fun heq y hy ↦ heq ▸ hsub hy, fun hmax ↦ le_antisymm (hsub hxP) (hq₀eq ▸ hmax q₀ hq₀P)⟩⟩
  tfae_finish

/-- For a convex polytope `P` and `x ∈ P`, `x` lies in `intrinsicInterior ℝ (minimalFace P x)`. -/
theorem mem_intrinsicInterior_minimalFace {P : Set E} (hP : IsPolytope P) {x : E} (hx : x ∈ P) :
    x ∈ intrinsicInterior ℝ (minimalFace P x) := by
  set M := minimalFace P x; have hMface : IsFace P M := isFace_minimalFace hP hx
  have hMcp : IsCompactPolyhedron M := isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨minimalFace_nonempty P x, hP.of_isFace hMface⟩
  by_contra hxnot
  have hxfr : x ∈ intrinsicFrontier ℝ M :=
    (hMcp.isClosed.sdiff_intrinsicInterior (𝕜 := ℝ)).symm ▸ ⟨mem_minimalFace P x, hxnot⟩
  obtain ⟨F, hF, hxF, hFne⟩ :=
    hMcp.isConvexPolyhedron.exists_isExposed_ne_of_mem_intrinsicFrontier hxfr
  exact hFne (Subset.antisymm hF.subset (minimalFace_subset (hMface.trans hP hF) hxF))

/-- A face `F` of a polytope `P` equals `minimalFace P x` (`x ∈ P`) iff `x` lies in the
intrinsic interior of `F`. -/
theorem eq_minimalFace_iff_mem_intrinsicInterior {P F : Set E}
    (hP : IsPolytope P) (hF : IsFace P F) {x : E} (hx : x ∈ P) :
    F = minimalFace P x ↔ x ∈ intrinsicInterior ℝ F :=
  ⟨fun h ↦ h ▸ mem_intrinsicInterior_minimalFace hP hx, fun hxint ↦
    (((isFace_minimalFace hP hx).mono hF.subset
      (minimalFace_subset hF (intrinsicInterior_subset hxint))).eq_of_mem_intrinsicInterior
        (mem_minimalFace P x) hxint).symm⟩

/-- For `x ∈ P` in a polytope `P`, `minimalFace P x = {x}` iff `x` is an extreme point of `P`. -/
theorem minimalFace_eq_singleton_iff {P : Set E} (hP : IsPolytope P) {x : E} (hx : x ∈ P) :
    minimalFace P x = {x} ↔ x ∈ P.extremePoints ℝ :=
  ⟨fun h ↦ exposedPoints_subset_extremePoints
    (mem_exposedPoints_iff_exposed_singleton.mpr (h ▸ isFace_minimalFace hP hx)),
   fun hext ↦ Subset.antisymm
    (minimalFace_subset ((hP.isFace_iff_isExtreme (convex_singleton x)).mpr
      (isExtreme_singleton.mpr hext)) (mem_singleton x))
    (singleton_subset_iff.mpr (mem_minimalFace P x))⟩

/-- For `x ∈ P` in a polytope `P`, `affineDim (minimalFace P x) = 0` iff `x ∈ P.extremePoints ℝ`. -/
theorem affineDim_minimalFace_eq_zero_iff {P : Set E} (hP : IsPolytope P) {x : E} (hx : x ∈ P) :
    affineDim (minimalFace P x) = 0 ↔ x ∈ P.extremePoints ℝ := by
  rw [affineDim_eq_zero_iff_subsingleton, ← minimalFace_eq_singleton_iff hP hx]
  exact ⟨fun hsub ↦ Subset.antisymm
    (fun _ hy ↦ mem_singleton_iff.mpr (hsub hy (mem_minimalFace P x)))
    (singleton_subset_iff.mpr (mem_minimalFace P x)), fun heq ↦ heq ▸ subsingleton_singleton⟩

private lemma facet_of_irredundant_row {n : ℕ} {g : Fin n → (E →ᴬ[ℝ] ℝ)} {P : Set E}
    {J : Finset (Fin n)} {j₀ : Fin n} (hj₀ : j₀ ∈ J)
    (hPJ : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0})
    (hp₀_int : ∃ p₀ ∈ P, ∀ j ∈ J, g j p₀ < 0)
    (hz_ex : ∃ z ∈ affineSpan ℝ P, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z) :
    IsFacet P {x ∈ P | g j₀ x = 0} := by
  classical
  obtain ⟨p₀, hp₀P, hp₀_lt⟩ := hp₀_int; obtain ⟨z, hzA, hzerase, hgj₀z_pos⟩ := hz_ex
  have hdenom : 0 < g j₀ z - g j₀ p₀ := by linarith [hp₀_lt j₀ hj₀]
  let t : ℝ := (-g j₀ p₀) / (g j₀ z - g j₀ p₀); let y : E := AffineMap.lineMap p₀ z t
  have ht_pos : 0 < t := div_pos (by linarith [hp₀_lt j₀ hj₀]) hdenom
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
  have hyA : y ∈ affineSpan ℝ P := AffineMap.lineMap_mem t (subset_affineSpan ℝ P hp₀P) hzA
  have hgy (j : Fin n) : g j y = (1 - t) * g j p₀ + t * g j z := by
    change (g j).toAffineMap (AffineMap.lineMap p₀ z t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; rfl
  have hgy₀ : g j₀ y = 0 := by rw [hgy j₀]; dsimp [t]; field_simp; ring
  have hgy_erase : ∀ j ∈ J.erase j₀, g j y < 0 := fun j hj ↦ by
    rw [hgy j]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1) (hp₀_lt j (Finset.mem_of_mem_erase hj)),
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hzerase j hj)]
  have hyP : y ∈ P := by
    rw [hPJ]; exact ⟨hyA, fun j hj ↦ if h : j = j₀ then h ▸ hgy₀.le
      else (hgy_erase j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩
  let L : vectorSpan ℝ P →ₗ[ℝ] ℝ := (g j₀).contLinear.toLinearMap.domRestrict (vectorSpan ℝ P)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0 ⟨z - p₀,
      direction_affineSpan ℝ P ▸ AffineSubspace.vsub_mem_direction hzA (subset_affineSpan ℝ P hp₀P)⟩
    have hdiff : (g j₀).contLinear (z - p₀) = g j₀ z - g j₀ p₀ := (g j₀).contLinear_apply_vsub z p₀
    simp only [L, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply] at hev; linarith
  have hspanH :
      vectorSpan ℝ {x ∈ P | g j₀ x = 0} = (LinearMap.ker L).map (vectorSpan ℝ P).subtype := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, haH, b, hbH, rfl⟩
      refine ⟨⟨a - b, vsub_mem_vectorSpan ℝ haH.1 hbH.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change (g j₀).contLinear (a - b) = 0
      rw [← vsub_eq_sub, (g j₀).contLinear_apply_vsub a b, vsub_eq_sub, haH.2, hbH.2, sub_self]
    · rintro v ⟨⟨v', hv'P⟩, hv'ker, rfl⟩
      change (g j₀).contLinear v' = 0 at hv'ker
      have hev_lt : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ J.erase j₀, g j (y + ε • v') < 0 :=
        (Filter.eventually_all_finset (J.erase j₀)).mpr fun j hj ↦
          (((g j).continuous.comp (continuous_const.add
            (continuous_id.smul continuous_const))).continuousAt (x := (0 : ℝ))).eventually_lt
            continuousAt_const (by change g j (y + (0 : ℝ) • v') < 0; rw [zero_smul, add_zero]
                                   exact hgy_erase j hj)
      obtain ⟨ε, hε_pos, hε_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (hev_lt.filter_mono nhdsWithin_le_nhds)).exists
      have hye_A : y + ε • v' ∈ affineSpan ℝ P := by
        rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε (direction_affineSpan ℝ P ▸ hv'P)) hyA
      have hye_eq : g j₀ (y + ε • v') = 0 := by
        have := (g j₀).contLinear_apply_vsub (y + ε • v') y
        simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hv'ker, smul_zero, hgy₀,
          sub_zero] at this; exact this.symm
      have hye_H : y + ε • v' ∈ {x ∈ P | g j₀ x = 0} := ⟨by
        rw [hPJ]; exact ⟨hye_A, fun j hj ↦ if h : j = j₀ then h ▸ hye_eq.le
          else (hε_lt j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩, hye_eq⟩
      simpa [add_sub_cancel_left, inv_smul_smul₀ (mem_Ioi.mp hε_pos).ne'] using
        (vectorSpan ℝ {x ∈ P | g j₀ x = 0}).smul_mem ε⁻¹ (vsub_mem_vectorSpan ℝ hye_H ⟨hyP, hgy₀⟩)
  refine ⟨isFace_active_row (g j₀) (fun y hy ↦ by rw [hPJ] at hy; exact hy.2 j₀ hj₀),
    ⟨y, hyP, hgy₀⟩, fun hHP ↦ (hp₀_lt j₀ hj₀).ne (hHP ▸ hp₀P).2, ?_⟩
  rw [affineDim_def, affineDim_def, hspanH,
    Submodule.finrank_map_subtype_eq (vectorSpan ℝ P) (LinearMap.ker L)]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne

/-- Every nonempty proper face of a convex polytope `P` is contained in a facet of `P`. -/
theorem exists_isFacet_superset {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    ∃ H : Set E, IsFacet P H ∧ F ⊆ H := by
  classical
  have hPne : P.Nonempty := hFne.mono hF.subset
  obtain ⟨n, g, hPeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hPne, hP⟩).isConvexPolyhedron
  let I : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∃ p ∈ P, g j p < 0)
  have hP_I : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ I, g j x ≤ 0} := by
    ext x; simp only [mem_ofPred_eq]
    refine ⟨fun hxP ↦ ⟨subset_affineSpan ℝ P hxP, fun j _ ↦ by rw [hPeq] at hxP; exact hxP j⟩,
      fun ⟨hxA, hI⟩ ↦ ?_⟩
    rw [hPeq]; intro j
    exact if hj : j ∈ I then hI j hj else le_of_eq (AffineMap.eqOn_affineSpan
      (f := (g j).toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ)) (fun p hp ↦
        le_antisymm (by rw [hPeq] at hp; exact hp j) (not_lt.mp fun hlt ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hp, hlt⟩))) hxA)
  let valid := I.powerset.filter (fun J ↦ P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0})
  obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hP_I⟩⟩
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJvalid).1
  have hPJ : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0} := (Finset.mem_filter.mp hJvalid).2
  obtain ⟨x₀, hx₀intF⟩ := hFne.intrinsicInterior (hF.convex hP.convex)
  have hx₀F : x₀ ∈ F := intrinsicInterior_subset hx₀intF
  obtain ⟨j₀, hj₀J, hgj₀x₀⟩ : ∃ j₀ ∈ J, g j₀ x₀ = 0 := by
    by_contra hnone; push Not at hnone
    apply fun h ↦ hFP (hF.eq_of_mem_intrinsicInterior hx₀F h)
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ P (hF.subset hx₀F), ?_⟩
    have hev : ∀ᶠ y in 𝓝 x₀, ∀ j ∈ J, g j y < 0 := (Filter.eventually_all_finset J).mpr fun j hj ↦
      (g j).continuous.continuousAt.eventually_lt continuousAt_const
        (lt_of_le_of_ne (by have h := hF.subset hx₀F; rw [hPeq] at h; exact h j) (hnone j hj))
    filter_upwards [hev] with y hy hyA; rw [hPJ]; exact ⟨hyA, fun j hj ↦ (hy j hj).le⟩
  have hz_ex : ∃ z ∈ affineSpan ℝ P, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z := by
    by_contra hall; push Not at hall
    have hv : J.erase j₀ ∈ valid := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j₀ J).trans hJI),
       Subset.antisymm (fun x hx ↦ by rw [hPJ] at hx; exact ⟨hx.1, fun j hj ↦
         hx.2 j (Finset.mem_of_mem_erase hj)⟩) fun x ⟨hxA, hxJ⟩ ↦ by
         rw [hPJ]; exact ⟨hxA, fun j hj ↦ if h : j = j₀ then h ▸ hall x hxA hxJ
           else hxJ j (Finset.mem_erase.mpr ⟨h, hj⟩)⟩⟩
    linarith [hJmin (J.erase j₀) hv, Finset.card_erase_lt_of_mem hj₀J]
  have hPeq' : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g j x ≤ 0} :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨subset_affineSpan ℝ P hx, by rwa [hPeq] at hx⟩,
      fun ⟨_, hx⟩ ↦ by rwa [hPeq]⟩
  obtain ⟨p₀, hp₀int⟩ := hPne.intrinsicInterior hP.convex
  exact ⟨{x ∈ P | g j₀ x = 0},
    facet_of_irredundant_row hj₀J hPJ ⟨p₀, intrinsicInterior_subset hp₀int, fun j hj ↦
      ((TauCeti.mem_intrinsicInterior_iff_forall_lt g hPeq').mp hp₀int).2 j
        (Finset.mem_filter.mp (hJI hj)).2⟩ hz_ex,
    fun y hy ↦ ⟨hF.subset hy, by
      simpa using TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -(g j₀).toAffineMap)
        (fun z hz ↦ by
          simp only [FunLike.coe_neg, Pi.neg_apply, Left.nonneg_neg_iff]
          have hzP := hF.subset hz; rw [hPeq] at hzP; exact hzP j₀)
        hx₀intF (by simp [hgj₀x₀]) hy⟩⟩

/-- Upward face chain step: if `F` is an `i`-face of a polytope `P` and `i < affineDim P`,
there exists an `(i + 1)`-face `G` of `P` containing `F`. -/
theorem exists_isKFace_succ_of_isKFace {P F : Set E} {i : ℕ}
    (hP : IsPolytope P) (hF : IsKFace P i F) (hi : i < affineDim P) :
    ∃ G : Set E, F ⊆ G ∧ IsKFace P (i + 1) G := by
  suffices h : ∀ d : ℕ, ∀ (P F : Set E), IsPolytope P → IsKFace P i F →
      affineDim P = d → i < d → ∃ G : Set E, F ⊆ G ∧ IsKFace P (i + 1) G from
    h (affineDim P) P F hP hF rfl hi
  intro d; induction d with
  | zero => intro _ _ _ _ _ _; omega
  | succ d ih =>
    intro P F hP hF hd hi_lt
    by_cases htop : i + 1 = d + 1
    · exact ⟨P, hF.1.subset, isFace_self P, hF.2.1.mono hF.1.subset, by omega⟩
    · obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hP hF.1 hF.2.1
        (by rintro rfl; have := hF.2.2; omega)
      obtain ⟨G, hFG, hG⟩ := ih H F (hP.of_isFace hH.1) ⟨hF.1.mono hH.1.subset hFH, hF.2⟩
        (by have := hH.2.2.2; omega) (by have := hH.2.2.2; omega)
      exact ⟨G, hFG, hH.1.trans hP hG.1, hG.2⟩

/-- For an `i`-face `F` (`0 < i`) of a polytope `P` containing `x`, `F = minimalFace P x` iff
no `(i - 1)`-face of `P` contains `x`. -/
theorem eq_minimalFace_iff_not_exists_pred {P F : Set E} {i : ℕ} {x : E}
    (hP : IsPolytope P) (hF : IsKFace P i F) (hx : x ∈ F) (hi : 0 < i) :
    F = minimalFace P x ↔ ¬ ∃ G : Set E, IsKFace P (i - 1) G ∧ x ∈ G :=
  ⟨fun heq ⟨G, hG, hxG⟩ ↦ by
      have := affineDim_mono (heq ▸ minimalFace_subset hG.1 hxG)
      rw [hF.2.2, hG.2.2] at this; omega,
   fun hnot ↦ by_contra fun hne ↦ by
      obtain ⟨G, hG, hMG⟩ := exists_isFacet_superset (hP.of_isFace hF.1)
        ((isFace_minimalFace hP (hF.1.subset hx)).mono hF.1.subset (minimalFace_subset hF.1 hx))
        (minimalFace_nonempty P x) (Ne.symm hne)
      exact hnot ⟨G, ⟨hF.1.trans hP hG.1, hG.2.1,
        by have := hG.2.2.2; rw [hF.2.2] at this; omega⟩, hMG (mem_minimalFace P x)⟩⟩

end FiniteDimFaces

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` -/

section Witnesses

private abbrev unitSquareFinTwo : Set (Fin 2 → ℝ) := Metric.closedBall (0 : Fin 2 → ℝ) 1

private lemma mem_unitSquare_iff {x : Fin 2 → ℝ} :
    x ∈ unitSquareFinTwo ↔ ∀ i : Fin 2, -1 ≤ x i ∧ x i ≤ 1 := by
  simp only [unitSquareFinTwo, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, abs_le]

private lemma isCompactPolyhedron_unitSquareFinTwo : IsCompactPolyhedron unitSquareFinTwo := by
  let e₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 0
  let e₁ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 1
  refine isCompactPolyhedron_iff_exists_halfspace.mpr
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
     4, ![e₀, -e₀, e₁, -e₁], fun _ ↦ 1, ?_⟩
  ext x; rw [mem_unitSquare_iff]
  simp only [Fin.forall_fin_two, mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff]
  refine ⟨fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ i ↦ by fin_cases i <;> simp [e₀, e₁] <;> linarith, fun h ↦ ?_⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ContinuousLinearMap.proj_apply, neg_apply] at h0 h1 h2 h3
  exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h2⟩⟩

private lemma affineDim_unitSquareFinTwo : affineDim unitSquareFinTwo = 2 := by
  rw [unitSquareFinTwo, affineDim_closedBall_eq_finrank (0 : Fin 2 → ℝ) zero_lt_one]; simp

private lemma isFace_unitSquare_vertex :
    IsFace unitSquareFinTwo ({fun _ : Fin 2 ↦ (1 : ℝ)} : Set (Fin 2 → ℝ)) := by
  let v : Fin 2 → ℝ := fun _ ↦ 1
  have hvP : v ∈ unitSquareFinTwo := mem_unitSquare_iff.mpr fun _ ↦ by norm_num [v]
  intro _; refine ⟨(ContinuousLinearMap.proj (0 : Fin 2) : StrongDual ℝ (Fin 2 → ℝ)) +
    ContinuousLinearMap.proj (1 : Fin 2), ?_⟩
  ext x; simp only [mem_singleton_iff, mem_ofPred_eq, add_apply, ContinuousLinearMap.proj_apply]
  refine ⟨fun h ↦ h ▸ ⟨hvP, fun y hyP ↦ by
      have hy := mem_unitSquare_iff.mp hyP; linarith [(hy 0).2, (hy 1).2]⟩, fun ⟨hxP, hmax⟩ ↦ ?_⟩
  have hx := mem_unitSquare_iff.mp hxP; have hv_le : (1 : ℝ) + 1 ≤ x 0 + x 1 := hmax v hvP
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith [(hx 0).2, (hx 1).2]

/-- Positive witness on `Fin 2 → ℝ`: `[-1, 1]²` is a compact convex polyhedron. -/
theorem exists_isCompactPolyhedron_fin_two : ∃ P : Set (Fin 2 → ℝ), IsCompactPolyhedron P :=
  ⟨unitSquareFinTwo, isCompactPolyhedron_unitSquareFinTwo⟩

/-- Negative witness on `Fin 2 → ℝ`: `Set.univ` is not a compact convex polyhedron. -/
theorem exists_not_isCompactPolyhedron_fin_two : ∃ P : Set (Fin 2 → ℝ), ¬ IsCompactPolyhedron P :=
  ⟨Set.univ, fun h ↦ not_isPolytope_univ (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp h).2⟩

/-- Positive witness on `Fin 2 → ℝ`: `[-1, 1]²` admits a face that is both a facet and an edge. -/
theorem exists_isFacet_and_isEdge_fin_two :
    ∃ (P F : Set (Fin 2 → ℝ)), IsCompactPolyhedron P ∧ IsFacet P F ∧ IsEdge P F := by
  have hP := isCompactPolyhedron_unitSquareFinTwo
  have hne : ({fun _ : Fin 2 ↦ (1 : ℝ)} : Set (Fin 2 → ℝ)) ≠ unitSquareFinTwo := fun h ↦ by
    have h0 : (0 : Fin 2 → ℝ) ∈ unitSquareFinTwo := Metric.mem_closedBall_self zero_le_one
    rw [← h, mem_singleton_iff] at h0; have := congrFun h0 0; norm_num at this
  obtain ⟨F, hF, -⟩ := exists_isFacet_superset
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hP).2 isFace_unitSquare_vertex
    (singleton_nonempty _) hne
  exact ⟨unitSquareFinTwo, F, hP, hF, hF.1, hF.2.1,
    by have := hF.2.2.2; rw [affineDim_unitSquareFinTwo] at this; omega⟩

/-- Negative witness on `Fin 2 → ℝ`: vertex `{(1, 1)}` is a face that is neither facet nor edge. -/
theorem exists_isFace_not_isFacet_and_not_isEdge_fin_two :
    ∃ (P F : Set (Fin 2 → ℝ)),
      IsCompactPolyhedron P ∧ IsFace P F ∧ ¬ IsFacet P F ∧ ¬ IsEdge P F :=
  ⟨unitSquareFinTwo, {fun _ ↦ 1}, isCompactPolyhedron_unitSquareFinTwo, isFace_unitSquare_vertex,
    (fun ⟨_, _, _, h⟩ ↦ by rw [affineDim_singleton, affineDim_unitSquareFinTwo] at h; omega),
    (fun ⟨_, _, h⟩ ↦ by rw [affineDim_singleton] at h; omega)⟩

/-- Concrete witnesses for `minimalFace`: vertex `(1, 1)` has singleton minimal face while
interior point `0` has `minimalFace = [-1, 1]²`. -/
theorem exists_minimalFace_eq_singleton_and_ne_singleton_fin_two :
    ∃ (P : Set (Fin 2 → ℝ)) (v c : Fin 2 → ℝ),
      IsCompactPolyhedron P ∧ v ∈ P ∧ c ∈ P ∧
        minimalFace P v = {v} ∧ minimalFace P c = P ∧ minimalFace P c ≠ {c} := by
  let v : Fin 2 → ℝ := fun _ ↦ 1; have hP := isCompactPolyhedron_unitSquareFinTwo
  have hvP : v ∈ unitSquareFinTwo := mem_unitSquare_iff.mpr fun _ ↦ by norm_num [v]
  have h0P : (0 : Fin 2 → ℝ) ∈ unitSquareFinTwo := Metric.mem_closedBall_self zero_le_one
  have hmin_0 : minimalFace unitSquareFinTwo 0 = unitSquareFinTwo :=
    ((eq_minimalFace_iff_mem_intrinsicInterior
      (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hP).2 (isFace_self _) h0P).mpr
      (interior_subset_intrinsicInterior (Metric.ball_subset_interior_closedBall
        (Metric.mem_ball_self zero_lt_one)))).symm
  refine ⟨unitSquareFinTwo, v, 0, hP, hvP, h0P,
    Subset.antisymm (minimalFace_subset isFace_unitSquare_vertex (mem_singleton v))
      (singleton_subset_iff.mpr (mem_minimalFace _ v)), hmin_0, fun heq ↦ ?_⟩
  rw [hmin_0] at heq; rw [heq, mem_singleton_iff] at hvP
  have := congrFun hvP 0; norm_num [v] at this

/-- Sharpness witness: `{(-1, -1), (1, 1)}` is an extreme subset of `[-1, 1]²` that is not convex
and hence not a face, showing convexity cannot be dropped in `IsPolytope.isFace_iff_isExtreme`. -/
theorem exists_isExtreme_not_isFace_fin_two :
    ∃ (P Q : Set (Fin 2 → ℝ)),
      IsCompactPolyhedron P ∧ IsExtreme ℝ P Q ∧ ¬ IsFace P Q := by
  let v₁ : Fin 2 → ℝ := fun _ ↦ 1; let v₂ : Fin 2 → ℝ := fun _ ↦ -1
  have hExt : IsExtreme ℝ unitSquareFinTwo {v₁, v₂} := ⟨by
      rintro x (rfl | rfl) <;> exact mem_unitSquare_iff.mpr fun _ ↦ by norm_num [v₁, v₂],
    fun x hxP y hyP z hz ⟨a, b, ha, hb, hab, hmix⟩ ↦ by
      rcases hz with rfl | rfl
      · left; ext i; have := mem_unitSquare_iff.mp hxP i; have := mem_unitSquare_iff.mp hyP i
        have : a * x i + b * y i = 1 := by simpa [v₁] using congrFun hmix i
        nlinarith
      · right; ext i; have := mem_unitSquare_iff.mp hxP i; have := mem_unitSquare_iff.mp hyP i
        have : a * x i + b * y i = -1 := by simpa [v₂] using congrFun hmix i
        nlinarith⟩
  refine ⟨unitSquareFinTwo, {v₁, v₂}, isCompactPolyhedron_unitSquareFinTwo, hExt, fun hFace ↦ ?_⟩
  have hmid : (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ ∈ ({v₁, v₂} : Set (Fin 2 → ℝ)) :=
    (hFace.convex isCompactPolyhedron_unitSquareFinTwo.convex) (mem_insert _ _)
      (mem_insert_of_mem _ (mem_singleton _)) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ = 0 by ext i; norm_num [v₁, v₂]] at hmid
  rcases hmid with h | h <;> (have := congrFun h 0; norm_num [v₁, v₂] at this)

end Witnesses

end Convex
