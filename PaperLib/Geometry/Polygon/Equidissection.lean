module

public import PaperLib.Geometry.Polygon.OrientedArea

import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

/-!
# Planar Triangle Dissections, Equidissections, and Area-Proportional Refinement

Reusable mathematical infrastructure for finite triangle dissections and equidissections of planar
sets and simple polygons in `EuclideanSpace ℝ (Fin 2)`:

* **Convex & triangle separation and triangle equidissection**: strict affine-functional interior
  bounds (`Convex.lt_of_mem_interior_of_affineMap_le`), hyperplane separation of triangle interiors
  (`Affine.Triangle.disjoint_interior_of_affineMap_le_of_le`), and $k$-piece equidissection of any
  nondegenerate planar triangle (`Affine.Triangle.exists_equidissection_of_pos`).
* **Triangle dissections, equidissections, and refinement**: finite triangle dissections
  (`EuclideanGeometry.IsTriangleDissection`) and equidissections
  (`EuclideanGeometry.IsTriangleEquidissection`), cell injectivity, Lebesgue area additivity,
  subdivision refinement (`IsTriangleDissection.refine`), area-proportional refinement
  (`exists_equidissection_of_volume_prop`, `exists_equidissection_of_fin_prop`,
  `exists_equidissection_of_fin_ratio`), and gluing over region partitions
  (`exists_equidissection_of_region_partition`).
* **Simple-polygon measure coverage, affine invariance, and equidissection spectrum**:
  measure-deficit completeness (`Polygon.IsSimple.isTriangleDissection_of_sum_volume_eq`),
  affine transport of `Polygon.enclosedRegion` and dissections/equidissections,
  `Polygon.equidissectionSpectrum` with positivity, dihedral/affine invariance,
  multiplicative/even closure, non-convexity obstruction at $m = 1$, and unit-square and
  reflex-dart witnesses.

## Main declarations

* `Convex.lt_of_mem_interior_of_affineMap_le`,
  `Affine.Triangle.disjoint_interior_of_affineMap_le_of_le`,
  `Affine.Triangle.exists_equidissection_of_pos`.
* `EuclideanGeometry.IsTriangleDissection`, `EuclideanGeometry.isTriangleDissection_def`,
  `EuclideanGeometry.isTriangleDissection_iff`,
  `EuclideanGeometry.IsTriangleDissection.injOn_closedInterior`,
  `EuclideanGeometry.IsTriangleDissection.subset_of_mem`,
  `EuclideanGeometry.IsTriangleDissection.sum_volume_eq_measureReal`,
  `EuclideanGeometry.IsTriangleEquidissection`, `EuclideanGeometry.isTriangleEquidissection_def`,
  `EuclideanGeometry.isTriangleEquidissection_iff`,
  `EuclideanGeometry.IsTriangleEquidissection.isTriangleDissection`,
  `EuclideanGeometry.isTriangleEquidissection_iff_forall_eq`,
  `EuclideanGeometry.IsTriangleEquidissection.volume_eq_div_card`.
* `EuclideanGeometry.IsTriangleDissection.refine`,
  `EuclideanGeometry.IsTriangleDissection.exists_equidissection_of_volume_prop`,
  `EuclideanGeometry.IsTriangleDissection.exists_equidissection_of_fin_prop`,
  `EuclideanGeometry.IsTriangleDissection.exists_equidissection_of_fin_ratio`,
  `EuclideanGeometry.IsTriangleDissection.exists_equidissection_of_region_partition`,
  `EuclideanGeometry.IsTriangleDissection.image_affineEquiv`,
  `EuclideanGeometry.IsTriangleEquidissection.image_affineEquiv`.
* `Polygon.IsSimple.isTriangleDissection_of_sum_volume_eq`,
  `Polygon.enclosedRegion_map_affineEquiv`, `Polygon.equidissectionSpectrum`,
  `Polygon.equidissectionSpectrum_def`, `Polygon.mem_equidissectionSpectrum_iff`,
  `Polygon.IsSimple.pos_of_mem_equidissectionSpectrum`, `Polygon.equidissectionSpectrum_rotate`,
  `Polygon.equidissectionSpectrum_reverse`, `Polygon.equidissectionSpectrum_map_affineEquiv`,
  `Affine.Triangle.pos_mem_equidissectionSpectrum_toPolygon`,
  `Polygon.mul_mem_equidissectionSpectrum`, `Polygon.even_mem_equidissectionSpectrum_of_two_mem`,
  `Polygon.IsSimple.one_notMem_equidissectionSpectrum_of_not_convex`,
  `Polygon.one_notMem_equidissectionSpectrum_of_not_convex_enclosedRegion`.
* `Polygon.two_mem_equidissectionSpectrum_unitSquarePolygon`,
  `Polygon.even_mem_equidissectionSpectrum_unitSquarePolygon`,
  `Polygon.two_mem_equidissectionSpectrum_dartPolygon`,
  `Polygon.one_notMem_equidissectionSpectrum_dartPolygon`.

## References

* Yusong Deng, Iwan Praton, *Equidissections of darts*, arXiv:2308.06423 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Module Set
open scoped EuclideanGeometry Real

/-! ### Section 1: Planar Triangle Separation and $k$-Piece Equidissection -/

namespace Convex

/-- If an affine functional `L : E →ᵃ[ℝ] ℝ` on a real normed space `E` satisfies `L y ≤ c` for
all `y ∈ S` and `L p < c` for some `p ∈ S`, then `L x < c` for every `x ∈ interior S`. -/
theorem lt_of_mem_interior_of_affineMap_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (L : E →ᵃ[ℝ] ℝ) {c : ℝ} (hle : ∀ y ∈ S, L y ≤ c) (hlt : ∃ p ∈ S, L p < c)
    {x : E} (hx : x ∈ interior S) : L x < c := by
  obtain ⟨p, _, hp⟩ := hlt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  set t : ℝ := r / (2 * (‖x - p‖ + 1))
  have ht : 0 < t := by positivity
  have hy_mem : AffineMap.lineMap p x (1 + t) ∈ S := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, AffineMap.lineMap_apply_module]
    calc ‖(1 - (1 + t)) • p + (1 + t) • x - x‖ = ‖t • (x - p)‖ := by congr 1; module
      _ = t * ‖x - p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ < r := by
        calc t * ‖x - p‖ < t * (‖x - p‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) ht
          _ = r / 2 := by dsimp [t]; field_simp
          _ < r := half_lt_self hr
  have hy_le : L (AffineMap.lineMap p x (1 + t)) ≤ c := hle _ hy_mem
  rw [L.apply_lineMap, AffineMap.lineMap_apply_module] at hy_le
  simp only [smul_eq_mul] at hy_le
  nlinarith

end Convex

namespace Affine.Triangle

private lemma affineMap_le_closedInterior_of_forall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : Affine.Triangle ℝ E) (L : E →ᵃ[ℝ] ℝ) {c : ℝ}
    (h : ∀ i : Fin 3, L (t.points i) ≤ c) : ∀ y ∈ t.closedInterior, L y ≤ c := by
  rw [← t.convexHull_eq_closedInterior]
  exact fun y hy ↦ (convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i)
    ((convex_Iic c).affine_preimage L)) hy

private lemma le_affineMap_closedInterior_of_forall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : Affine.Triangle ℝ E) (L : E →ᵃ[ℝ] ℝ) {c : ℝ}
    (h : ∀ i : Fin 3, c ≤ L (t.points i)) : ∀ y ∈ t.closedInterior, c ≤ L y := by
  rw [← t.convexHull_eq_closedInterior]
  exact fun y hy ↦ (convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i)
    ((convex_Ici c).affine_preimage L)) hy

/-- **Affine-hyperplane separation of triangle interiors**: if an affine functional `L` satisfies
`L ≤ c` on the vertices of `t₁` with strict inequality at some vertex, and `c ≤ L` on the vertices
of `t₂`, then `interior t₁.closedInterior` and `interior t₂.closedInterior` are disjoint. -/
theorem disjoint_interior_of_affineMap_le_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t₁ t₂ : Affine.Triangle ℝ E) (L : E →ᵃ[ℝ] ℝ) (c : ℝ)
    (h₁ : ∀ i : Fin 3, L (t₁.points i) ≤ c) (h₁_lt : ∃ i : Fin 3, L (t₁.points i) < c)
    (h₂ : ∀ j : Fin 3, c ≤ L (t₂.points j)) :
    Disjoint (interior t₁.closedInterior) (interior t₂.closedInterior) := by
  obtain ⟨i, hi⟩ := h₁_lt
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hlt : L x < c := Convex.lt_of_mem_interior_of_affineMap_le L
    (affineMap_le_closedInterior_of_forall t₁ L h₁) ⟨t₁.points i, t₁.point_mem_closedInterior i, hi⟩
    hx₁
  have hge : c ≤ L x := le_affineMap_closedInterior_of_forall t₂ L h₂ x (interior_subset hx₂)
  linarith

private lemma areaForm_lineMap_pairs (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    EuclideanGeometry.stdPlaneOrientation.areaForm
        (AffineMap.lineMap p₁ p₂ s - p₀) (AffineMap.lineMap p₁ p₂ t - p₀) =
      (t - s) * EuclideanGeometry.stdPlaneOrientation.areaForm (p₁ - p₀) (p₂ - p₀) := by
  have hv : ∀ r : ℝ, AffineMap.lineMap p₁ p₂ r - p₀ =
      (1 - r) • (p₁ - p₀) + r • (p₂ - p₀) := fun r ↦ by
    rw [AffineMap.lineMap_apply_module]; module
  rw [hv s, hv t]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Orientation.areaForm_apply_self, smul_eq_mul, mul_zero, zero_add, add_zero,
    EuclideanGeometry.stdPlaneOrientation.areaForm_swap (p₂ - p₀) (p₁ - p₀)]
  ring

private lemma areaForm_tri_ne_zero (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanGeometry.stdPlaneOrientation.areaForm
      (t.points 1 - t.points 0) (t.points 2 - t.points 0) ≠ 0 :=
  (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
    (t.points 0) (t.points 1) (t.points 2)).mpr <|
    (show ![t.points 0, t.points 1, t.points 2] = t.points from
      funext fun i ↦ by fin_cases i <;> rfl) ▸ t.independent

private noncomputable def subdivTri (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) (hk : 0 < k) (j : Fin k) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![t.points 0, AffineMap.lineMap (t.points 1) (t.points 2) ((j.val : ℝ) / k),
      AffineMap.lineMap (t.points 1) (t.points 2) (((j.val + 1 : ℕ) : ℝ) / k)],
    (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp <| by
      change EuclideanGeometry.stdPlaneOrientation.areaForm
        (AffineMap.lineMap (t.points 1) (t.points 2) ((j.val : ℝ) / k) - t.points 0)
        (AffineMap.lineMap (t.points 1) (t.points 2) (((j.val + 1 : ℕ) : ℝ) / k) - t.points 0) ≠ 0
      rw [areaForm_lineMap_pairs, Nat.cast_add, Nat.cast_one,
        show ((j.val : ℝ) + 1) / k - (j.val : ℝ) / k = (k : ℝ)⁻¹ by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'; field_simp; ring]
      exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')) (areaForm_tri_ne_zero t)⟩

private lemma subdivTri_disjoint_interior (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 0 < k) :
    Pairwise fun i j : Fin k ↦
      Disjoint (interior (subdivTri t k hk i).closedInterior)
        (interior (subdivTri t k hk j).closedInterior) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  let p₀ := t.points 0; let p₁ := t.points 1; let p₂ := t.points 2
  let A := EuclideanGeometry.stdPlaneOrientation.areaForm (p₁ - p₀) (p₂ - p₀)
  have hA : A ≠ 0 := areaForm_tri_ne_zero t
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let b := AffineMap.lineMap p₁ p₂ (((i.val + 1 : ℕ) : ℝ) / k)
  let L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    AffineMap.mk' (fun x ↦ A * EuclideanGeometry.stdPlaneOrientation.areaForm (b - p₀) (x - p₀))
      (A • EuclideanGeometry.stdPlaneOrientation.areaForm (b - p₀)) p₀
      (fun x ↦ by simp [smul_eq_mul, vsub_eq_sub])
  have hL_q : ∀ m : ℕ, L (AffineMap.lineMap p₁ p₂ ((m : ℝ) / k)) =
      (((m : ℝ) - (i.val + 1 : ℝ)) / k) * A ^ 2 := fun m ↦ by
    change A * EuclideanGeometry.stdPlaneOrientation.areaForm (b - p₀)
      (AffineMap.lineMap p₁ p₂ ((m : ℝ) / k) - p₀) = _
    dsimp [b]; rw [areaForm_lineMap_pairs, Nat.cast_add, Nat.cast_one]
    change A * (((m : ℝ) / k - (i.val + 1 : ℝ) / k) * A) = _; rw [sub_div]; ring
  have hL_p₀ : L p₀ = 0 := by
    change A * EuclideanGeometry.stdPlaneOrientation.areaForm (b - p₀) (p₀ - p₀) = 0; simp
  refine disjoint_interior_of_affineMap_le_of_le (subdivTri t k hk i) (subdivTri t k hk j) L 0
    ?_ ⟨1, ?_⟩ ?_
  · intro r; fin_cases r
    · exact hL_p₀.le
    · change L (AffineMap.lineMap p₁ p₂ ((i.val : ℝ) / k)) ≤ 0; rw [hL_q]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hk_pos.le) (sq_nonneg A)
    · change L (AffineMap.lineMap p₁ p₂ (((i.val + 1 : ℕ) : ℝ) / k)) ≤ 0
      rw [hL_q, Nat.cast_add, Nat.cast_one, sub_self, zero_div, zero_mul]
  · change L (AffineMap.lineMap p₁ p₂ ((i.val : ℝ) / k)) < 0; rw [hL_q]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hk_pos) (sq_pos_of_ne_zero hA)
  · intro r; have hij_val : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    fin_cases r
    · exact hL_p₀.ge
    · change 0 ≤ L (AffineMap.lineMap p₁ p₂ ((j.val : ℝ) / k)); rw [hL_q]
      exact mul_nonneg (div_nonneg (by linarith) hk_pos.le) (sq_nonneg A)
    · change 0 ≤ L (AffineMap.lineMap p₁ p₂ (((j.val + 1 : ℕ) : ℝ) / k))
      rw [hL_q, Nat.cast_add, Nat.cast_one]
      exact mul_nonneg (div_nonneg (by linarith) hk_pos.le) (sq_nonneg A)

private lemma subdivTri_closedInterior_eq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 0 < k) :
    (⋃ j : Fin k, (subdivTri t k hk j).closedInterior) = t.closedInterior := by
  let p₀ := t.points 0; let p₁ := t.points 1; let p₂ := t.points 2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine Subset.antisymm (iUnion_subset fun j ↦ ?_) fun x hx ↦ ?_
  · rw [← (subdivTri t k hk j).convexHull_eq_closedInterior, ← t.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    have hq_mem : ∀ m : ℕ, m ≤ k →
        AffineMap.lineMap p₁ p₂ ((m : ℝ) / k) ∈ convexHull ℝ (range t.points) := fun m hm ↦
      (convex_convexHull ℝ (range t.points)).segment_subset
        (subset_convexHull ℝ _ ⟨1, rfl⟩) (subset_convexHull ℝ _ ⟨2, rfl⟩)
        ⟨1 - (m : ℝ) / k, (m : ℝ) / k,
          sub_nonneg.mpr ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hm)),
          div_nonneg (Nat.cast_nonneg m) hk_pos.le, by ring,
          (AffineMap.lineMap_apply_module p₁ p₂ ((m : ℝ) / k)).symm⟩
    rintro _ ⟨r, rfl⟩; fin_cases r
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, hq_mem j.val j.isLt.le, hq_mem (j.val + 1) j.isLt]
  · obtain ⟨w, hw_sum, hw_mem, rfl⟩ := hx
    have hw01 : ∀ r : Fin 3, 0 ≤ w r := fun r ↦ (hw_mem r).1
    rcases eq_or_lt_of_le (add_nonneg (hw01 1) (hw01 2)) with h12 | h12_pos
    · have hw1 : w 1 = 0 := by linarith [hw01 1, hw01 2]
      have hw2 : w 2 = 0 := by linarith [hw01 1, hw01 2]
      have hw0 : w 0 = 1 := by
        rw [Fin.sum_univ_three, hw1, hw2, add_zero, add_zero] at hw_sum; exact hw_sum
      have hcomb : Finset.univ.affineCombination ℝ t.points w = p₀ := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three,
          hw0, hw1, hw2, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact hcomb ▸ mem_iUnion.mpr ⟨⟨0, hk⟩, (subdivTri t k hk ⟨0, hk⟩).point_mem_closedInterior 0⟩
    · set α : ℝ := w 2 / (w 1 + w 2)
      have hα0 : 0 ≤ α := div_nonneg (hw01 2) h12_pos.le
      have hα1 : α ≤ 1 := (div_le_one h12_pos).mpr (by linarith [hw01 1])
      let m : ℕ := min (k - 1) ⌊α * (k : ℝ)⌋₊
      let j : Fin k := ⟨m, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hk Nat.one_pos)⟩
      have hm_le : (m : ℝ) / k ≤ α := (div_le_iff₀ hk_pos).mpr <|
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hα0 hk_pos.le))
      have hα_le : α ≤ ((m : ℝ) + 1) / k := (le_div_iff₀ hk_pos).mpr <| by
        by_cases hcap : ⌊α * (k : ℝ)⌋₊ ≤ k - 1
        · rw [show m = ⌊α * (k : ℝ)⌋₊ from min_eq_right hcap]; exact (Nat.lt_floor_add_one _).le
        · rw [show m = k - 1 from min_eq_left (le_of_not_ge hcap), Nat.cast_sub hk, Nat.cast_one]
          linarith [mul_le_of_le_one_left hk_pos.le hα1]
      set β : ℝ := α * (k : ℝ) - m
      have hβ0 : 0 ≤ β := by have := (div_le_iff₀ hk_pos).mp hm_le; linarith
      have hβ1 : β ≤ 1 := by have := (le_div_iff₀ hk_pos).mp hα_le; linarith
      let u : Fin 3 → ℝ := ![w 0, (w 1 + w 2) * (1 - β), (w 1 + w 2) * β]
      have hu_sum : ∑ r : Fin 3, u r = 1 := by
        simp only [Fin.sum_univ_three, u, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [Fin.sum_univ_three] at hw_sum; linarith
      have hcomb : Finset.univ.affineCombination ℝ (subdivTri t k hk j).points u =
          Finset.univ.affineCombination ℝ t.points w := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hu_sum,
          Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
          Fin.sum_univ_three, Fin.sum_univ_three]
        dsimp [u, subdivTri, j]
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, Nat.cast_add,
          Nat.cast_one]
        have hβ_eq : (1 - β) * ((m : ℝ) / k) + β * (((m : ℝ) + 1) / k) = α := by
          dsimp [β]; field_simp; ring
        have hcoeff2 : (w 1 + w 2) * ((1 - β) * ((m : ℝ) / k) + β * (((m : ℝ) + 1) / k)) = w 2 :=
          by rw [hβ_eq]; dsimp [α]; field_simp
        have hcoeff1 : (w 1 + w 2) * ((1 - β) * (1 - (m : ℝ) / k) +
            β * (1 - ((m : ℝ) + 1) / k)) = w 1 := by
          have h12_eq : w 1 + w 2 = 1 - w 0 := by rw [Fin.sum_univ_three] at hw_sum; linarith
          linarith [hcoeff2]
        calc w 0 • p₀ + ((w 1 + w 2) * (1 - β)) • ((1 - (m : ℝ) / k) • p₁ + ((m : ℝ) / k) • p₂) +
              ((w 1 + w 2) * β) • ((1 - ((m : ℝ) + 1) / k) • p₁ + (((m : ℝ) + 1) / k) • p₂)
            = w 0 • p₀ + ((w 1 + w 2) * ((1 - β) * (1 - (m : ℝ) / k) +
                  β * (1 - ((m : ℝ) + 1) / k))) • p₁ +
                ((w 1 + w 2) * ((1 - β) * ((m : ℝ) / k) +
                  β * (((m : ℝ) + 1) / k))) • p₂ := by module
          _ = w 0 • t.points 0 + w 1 • t.points 1 + w 2 • t.points 2 := by rw [hcoeff1, hcoeff2]
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rw [← hcomb, (subdivTri t k hk j).affineCombination_mem_closedInterior_iff hu_sum]
      have hu_nn : ∀ r : Fin 3, 0 ≤ u r := fun r ↦ by
        fin_cases r
        exacts [hw01 0, mul_nonneg h12_pos.le (sub_nonneg.mpr hβ1), mul_nonneg h12_pos.le hβ0]
      exact fun r ↦ ⟨hu_nn r, Finset.single_le_sum (fun r' _ ↦ hu_nn r') (Finset.mem_univ r)
        |>.trans_eq hu_sum⟩

private lemma subdivTri_volume (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 0 < k) (j : Fin k) :
    (subdivTri t k hk j).volume = t.volume / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let A := EuclideanGeometry.stdPlaneOrientation.areaForm
    (t.points 1 - t.points 0) (t.points 2 - t.points 0)
  rw [← (subdivTri t k hk j).abs_signedArea_toPolygon_eq_volume
      EuclideanGeometry.stdPlaneOrientation,
    ← t.abs_signedArea_toPolygon_eq_volume EuclideanGeometry.stdPlaneOrientation,
    Polygon.signedArea_three, Polygon.signedArea_three]
  change |2⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm
      (AffineMap.lineMap (t.points 1) (t.points 2) ((j.val : ℝ) / k) - t.points 0)
      (AffineMap.lineMap (t.points 1) (t.points 2) (((j.val + 1 : ℕ) : ℝ) / k) - t.points 0)| =
    |2⁻¹ * A| / k
  rw [areaForm_lineMap_pairs, Nat.cast_add, Nat.cast_one,
    show ((j.val : ℝ) + 1) / k - (j.val : ℝ) / k = (k : ℝ)⁻¹ by field_simp; ring,
    show 2⁻¹ * ((k : ℝ)⁻¹ * A) = (k : ℝ)⁻¹ * (2⁻¹ * A) by ring,
    abs_mul, abs_of_pos (inv_pos.mpr hk_pos), inv_mul_eq_div]

/-- **Triangle $k$-equidissection**: every nondegenerate triangle `t` in `EuclideanSpace ℝ (Fin 2)`
admits for any `0 < k` a finite dissection into `k` triangles with pairwise disjoint interiors,
covering `t.closedInterior`, each of area `t.volume / (k : ℝ)`. -/
theorem exists_equidissection_of_pos (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 0 < k) :
    ∃ T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      T.card = k ∧
      (T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
        (fun s ↦ interior s.closedInterior) ∧
      (⋃ s ∈ T, s.closedInterior) = t.closedInterior ∧
      ∀ s ∈ T, s.volume = t.volume / (k : ℝ) := by
  classical
  have hdisj := subdivTri_disjoint_interior t hk
  have hinj : Function.Injective (subdivTri t k hk) := fun i j heq ↦ by
    by_contra hne
    have hd : Disjoint (interior (subdivTri t k hk i).closedInterior)
        (interior (subdivTri t k hk j).closedInterior) := hdisj hne
    rw [heq, disjoint_self, ← (subdivTri t k hk j).convexHull_eq_closedInterior] at hd
    exact (subdivTri t k hk j).nonempty_interior_convexHull.ne_empty hd
  refine ⟨Finset.univ.image (subdivTri t k hk),
    by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], fun u hu v hv huv ↦ ?_,
    by rw [← subdivTri_closedInterior_eq t hk]; ext x; simp, fun u hu ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hdisj (fun he ↦ huv (he ▸ rfl))
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact subdivTri_volume t hk j

end Affine.Triangle

/-! ### Section 2: Triangle Dissections, Equidissections, and Refinement -/

namespace EuclideanGeometry

private lemma triangle_volume_inter_eq_zero_of_disjoint_interior
    {t₁ t₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint (interior t₁.closedInterior) (interior t₂.closedInterior)) :
    volume (t₁.closedInterior ∩ t₂.closedInterior) = 0 := by
  have hsub : t₁.closedInterior ∩ t₂.closedInterior ⊆
      frontier t₁.closedInterior ∪ frontier t₂.closedInterior := by
    rintro x ⟨hx₁, hx₂⟩
    by_cases h1 : x ∈ interior t₁.closedInterior
    · by_cases h2 : x ∈ interior t₂.closedInterior
      · exact (disjoint_left.mp hdisj h1 h2).elim
      · exact Or.inr ⟨t₂.isClosed_closedInterior.closure_eq.symm ▸ hx₂, h2⟩
    · exact Or.inl ⟨t₁.isClosed_closedInterior.closure_eq.symm ▸ hx₁, h1⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [← t₁.convexHull_eq_closedInterior]; exact t₁.volume_frontier_convexHull_eq_zero
  · rw [← t₂.convexHull_eq_closedInterior]; exact t₂.volume_frontier_convexHull_eq_zero

private lemma measureReal_biUnion_triangles_eq_sum
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hdisj : (T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun t ↦ interior t.closedInterior)) :
    volume.real (⋃ t ∈ T, t.closedInterior) = ∑ t ∈ T, t.volume := by
  rw [measureReal_biUnion_finset₀
    (fun t₁ ht₁ t₂ ht₂ hne ↦ triangle_volume_inter_eq_zero_of_disjoint_interior (hdisj ht₁ ht₂ hne))
    (fun t _ ↦ t.measurableSet_closedInterior.nullMeasurableSet)
    (fun t _ ↦ t.isCompact_closedInterior.measure_lt_top.ne)]
  exact Finset.sum_congr rfl fun t _ ↦
    (t.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin).symm

/-- A finite set `T` of nondegenerate triangles in `EuclideanSpace ℝ (Fin 2)` is a **triangle
dissection** of `S` if their open interiors are pairwise disjoint and their closed convex hulls
cover `S`. -/
def IsTriangleDissection (S : Set (EuclideanSpace ℝ (Fin 2)))
    (T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  (T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun t ↦ interior t.closedInterior) ∧
    (⋃ t ∈ T, t.closedInterior) = S

/-- Definitional unfolding of `EuclideanGeometry.IsTriangleDissection`. -/
theorem isTriangleDissection_def (S : Set (EuclideanSpace ℝ (Fin 2)))
    (T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) :
    IsTriangleDissection S T =
      ((T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
          (fun t ↦ interior t.closedInterior) ∧
        (⋃ t ∈ T, t.closedInterior) = S) := rfl

/-- Characterization of `EuclideanGeometry.IsTriangleDissection`. -/
@[simp, grind =] theorem isTriangleDissection_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} :
    IsTriangleDissection S T ↔
      (T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
          (fun t ↦ interior t.closedInterior) ∧
        (⋃ t ∈ T, t.closedInterior) = S := Iff.rfl

/-- Distinct triangles in a dissection have distinct closed convex hulls. -/
theorem IsTriangleDissection.injOn_closedInterior {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsTriangleDissection S T) :
    (T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).InjOn (fun t ↦ t.closedInterior) := by
  intro t₁ ht₁ t₂ ht₂ heq; by_contra hne
  have hdisj : Disjoint (interior t₁.closedInterior) (interior t₂.closedInterior) := h.1 ht₁ ht₂ hne
  have heq' : t₁.closedInterior = t₂.closedInterior := heq
  rw [heq', disjoint_self, ← t₂.convexHull_eq_closedInterior] at hdisj
  exact t₂.nonempty_interior_convexHull.ne_empty hdisj

/-- Every triangle in a dissection of `S` has its closed convex hull contained in `S`. -/
theorem IsTriangleDissection.subset_of_mem {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsTriangleDissection S T) {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ht : t ∈ T) : t.closedInterior ⊆ S :=
  h.2 ▸ subset_biUnion_of_mem ht

/-- The sum of the triangle areas in a dissection of `S` equals the planar Lebesgue measure of
`S`. -/
theorem IsTriangleDissection.sum_volume_eq_measureReal {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsTriangleDissection S T) : ∑ t ∈ T, t.volume = volume.real S := by
  rw [← h.2]; exact (measureReal_biUnion_triangles_eq_sum h.1).symm

/-- A finite set `T` of triangles is a **triangle equidissection** of `S` if it is a triangle
dissection of `S` whose triangles all have the same area. -/
def IsTriangleEquidissection (S : Set (EuclideanSpace ℝ (Fin 2)))
    (T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  IsTriangleDissection S T ∧ ∃ A : ℝ, ∀ t ∈ T, t.volume = A

/-- Definitional unfolding of `EuclideanGeometry.IsTriangleEquidissection`. -/
theorem isTriangleEquidissection_def (S : Set (EuclideanSpace ℝ (Fin 2)))
    (T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) :
    IsTriangleEquidissection S T =
      (IsTriangleDissection S T ∧ ∃ A : ℝ, ∀ t ∈ T, t.volume = A) := rfl

/-- Characterization of `EuclideanGeometry.IsTriangleEquidissection`. -/
@[simp, grind =] theorem isTriangleEquidissection_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} :
    IsTriangleEquidissection S T ↔
      IsTriangleDissection S T ∧ ∃ A : ℝ, ∀ t ∈ T, t.volume = A := Iff.rfl

/-- Every triangle equidissection is in particular a triangle dissection. -/
theorem IsTriangleEquidissection.isTriangleDissection {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsTriangleEquidissection S T) : IsTriangleDissection S T := h.1

/-- Characterization of `EuclideanGeometry.IsTriangleEquidissection` via pairwise equal triangle
areas. -/
theorem isTriangleEquidissection_iff_forall_eq {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} :
    IsTriangleEquidissection S T ↔
      IsTriangleDissection S T ∧ ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁.volume = t₂.volume := by
  refine ⟨fun ⟨hT, A, hA⟩ ↦ ⟨hT, fun t₁ ht₁ t₂ ht₂ ↦ (hA t₁ ht₁).trans (hA t₂ ht₂).symm⟩,
    fun ⟨hT, hall⟩ ↦ ⟨hT, ?_⟩⟩
  by_cases hne : T.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne; exact ⟨t₀.volume, fun t ht ↦ hall t ht t₀ ht₀⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, fun t ht ↦ absurd (hne ▸ ht) (Finset.notMem_empty _)⟩

/-- Every triangle `t` in an equidissection `T` of `S` has area `volume.real S / (T.card : ℝ)`. -/
theorem IsTriangleEquidissection.volume_eq_div_card {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsTriangleEquidissection S T) {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ht : t ∈ T) : t.volume = volume.real S / (T.card : ℝ) := by
  obtain ⟨A, hA⟩ := h.2
  have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨t, ht⟩).ne'
  have hsum : volume.real S = (T.card : ℝ) * A := by
    rw [← h.1.sum_volume_eq_measureReal, Finset.sum_congr rfl fun s hs ↦ hA s hs,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hA t ht, mul_div_cancel_left₀ A hcard]

/-- **Subdivision refinement**: replacing every triangle `t ∈ T` of a dissection of `S` by a
dissection `D t` of `t.closedInterior` produces a triangle dissection `T.biUnion D` of `S` of
cardinality `∑ t ∈ T, (D t).card`. -/
theorem IsTriangleDissection.refine
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hT : IsTriangleDissection S T)
    {D : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hD : ∀ t ∈ T, IsTriangleDissection t.closedInterior (D t)) :
    IsTriangleDissection S (@Finset.biUnion _ _ (Classical.decEq _) T D) ∧
      (@Finset.biUnion _ _ (Classical.decEq _) T D).card = ∑ t ∈ T, (D t).card := by
  classical
  have hpair_D : (T : Set _).PairwiseDisjoint D := fun t₁ ht₁ t₂ ht₂ hne ↦
    Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
      obtain ⟨x, hx⟩ : (interior s.closedInterior).Nonempty :=
        s.convexHull_eq_closedInterior ▸ s.nonempty_interior_convexHull
      exact disjoint_left.mp (hT.1 ht₁ ht₂ hne)
        (interior_mono ((hD t₁ ht₁).subset_of_mem hs₁) hx)
        (interior_mono ((hD t₂ ht₂).subset_of_mem hs₂) hx)
  refine ⟨⟨fun s₁ hs₁ s₂ hs₂ hne ↦ ?_, ?_⟩, Finset.card_biUnion hpair_D⟩
  · obtain ⟨t₁, ht₁, hs₁D⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hs₁)
    obtain ⟨t₂, ht₂, hs₂D⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hs₂)
    by_cases hteq : t₁ = t₂
    · subst hteq; exact (hD t₁ ht₁).1 hs₁D hs₂D hne
    · exact (hT.1 ht₁ ht₂ hteq).mono (interior_mono ((hD t₁ ht₁).subset_of_mem hs₁D))
        (interior_mono ((hD t₂ ht₂).subset_of_mem hs₂D))
  · rw [← hT.2]; ext x; simp only [mem_iUnion, Finset.mem_biUnion, exists_prop]
    refine ⟨fun ⟨s, ⟨t, ht, hsD⟩, hxs⟩ ↦ ⟨t, ht, (hD t ht).subset_of_mem hsD hxs⟩,
      fun ⟨t, ht, hxt⟩ ↦ ?_⟩
    rw [← (hD t ht).2] at hxt; obtain ⟨s, hsD, hxs⟩ := mem_iUnion₂.mp hxt
    exact ⟨s, ⟨t, ht, hsD⟩, hxs⟩

/-- **Area-proportional equidissection**: if `T` is a triangle dissection of `S` and `t.volume =
c * (w t : ℝ)` for some `c > 0` and integer weights `w : _ → ℕ`, then `S` admits an equidissection
of cardinality `∑ t ∈ T, w t`. -/
theorem IsTriangleDissection.exists_equidissection_of_volume_prop
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hT : IsTriangleDissection S T)
    (w : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (hprop : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ T, t.volume = c * (w t : ℝ)) :
    ∃ T' : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      IsTriangleEquidissection S T' ∧ T'.card = ∑ t ∈ T, w t := by
  classical
  obtain ⟨c, hc_pos, hc⟩ := hprop
  have hw_pos : ∀ t ∈ T, 0 < w t := fun t ht ↦ by
    by_contra h0; have hv := hc t ht
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, mul_zero] at hv
    exact (Affine.Simplex.volume_pos t).ne' hv
  have hsub : ∀ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      ∃ D : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
        t ∈ T → D.card = w t ∧ IsTriangleDissection t.closedInterior D ∧
          ∀ s ∈ D, s.volume = c := fun t ↦ by
    by_cases ht : t ∈ T
    · obtain ⟨D, hcard, hdisj, hcov, hvol⟩ := t.exists_equidissection_of_pos (hw_pos t ht)
      refine ⟨D, fun _ ↦ ⟨hcard, ⟨hdisj, hcov⟩, fun s hs ↦ ?_⟩⟩
      rw [hvol s hs, hc t ht, mul_div_cancel_right₀ c (Nat.cast_ne_zero.mpr (hw_pos t ht).ne')]
    · exact ⟨∅, fun h ↦ absurd h ht⟩
  choose D hD_spec using hsub
  obtain ⟨href, hcard⟩ := hT.refine (fun t ht ↦ (hD_spec t ht).2.1)
  refine ⟨T.biUnion D, ⟨href, c, fun s hs ↦ ?_⟩, ?_⟩
  · obtain ⟨t, ht, hsD⟩ := Finset.mem_biUnion.mp hs; exact (hD_spec t ht).2.2 s hsD
  · rw [hcard]; exact Finset.sum_congr rfl fun t ht ↦ (hD_spec t ht).1

/-- **Indexed area-proportional equidissection**: given a `Fin m`-indexed family of triangles with
pairwise disjoint interiors covering `S` and areas `c * (t i : ℝ)` for some `c > 0`, `S` admits an
equidissection of cardinality `∑ i, t i`. -/
theorem IsTriangleDissection.exists_equidissection_of_fin_prop {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (tri : Fin m → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hdisj : (univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ interior (tri i).closedInterior))
    (hcov : (⋃ i : Fin m, (tri i).closedInterior) = S)
    (t : Fin m → ℕ) (hprop : ∃ c : ℝ, 0 < c ∧ ∀ i : Fin m, (tri i).volume = c * (t i : ℝ)) :
    ∃ T' : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      IsTriangleEquidissection S T' ∧ T'.card = ∑ i : Fin m, t i := by
  classical
  have hinj : Function.Injective tri := fun i j heq ↦ by
    by_contra hne
    have hd : Disjoint (interior (tri i).closedInterior) (interior (tri j).closedInterior) :=
      hdisj (mem_univ i) (mem_univ j) hne
    rw [heq, disjoint_self, ← (tri j).convexHull_eq_closedInterior] at hd
    exact (tri j).nonempty_interior_convexHull.ne_empty hd
  let T := Finset.univ.image tri
  have hT : IsTriangleDissection S T := by
    refine ⟨fun u hu v hv huv ↦ ?_, by rw [← hcov]; ext x; simp [T]⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hdisj (mem_univ i) (mem_univ j) (fun he ↦ huv (he ▸ rfl))
  let w : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℕ :=
    fun u ↦ if h : ∃ i, tri i = u then t h.choose else 1
  have hw_tri : ∀ i : Fin m, w (tri i) = t i := fun i ↦ by
    dsimp [w]; split_ifs with h; exacts [congrArg t (hinj h.choose_spec), (h ⟨i, rfl⟩).elim]
  obtain ⟨c, hc_pos, hc⟩ := hprop
  obtain ⟨T', hT', hcard⟩ := hT.exists_equidissection_of_volume_prop w ⟨c, hc_pos, fun u hu ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; rw [hw_tri i]; exact hc i⟩
  refine ⟨T', hT', ?_⟩
  rw [hcard, Finset.sum_image (fun i _ j _ he ↦ hinj he)]
  exact Finset.sum_congr rfl fun i _ ↦ hw_tri i

/-- **Cross-ratio indexed equidissection**: given a nonempty `Fin m`-indexed family of triangles
with pairwise disjoint interiors covering `S` and positive integer weights `t : Fin m → ℕ`
satisfying `(tri i).volume * (t j : ℝ) = (tri j).volume * (t i : ℝ)`, `S` admits an
equidissection of cardinality `∑ i, t i`. -/
theorem IsTriangleDissection.exists_equidissection_of_fin_ratio {m : ℕ} (hm : 0 < m)
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (tri : Fin m → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hdisj : (univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ interior (tri i).closedInterior))
    (hcov : (⋃ i : Fin m, (tri i).closedInterior) = S)
    (t : Fin m → ℕ) (ht : ∀ i : Fin m, 0 < t i)
    (hratio : ∀ i j : Fin m, (tri i).volume * (t j : ℝ) = (tri j).volume * (t i : ℝ)) :
    ∃ T' : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      IsTriangleEquidissection S T' ∧ T'.card = ∑ i : Fin m, t i := by
  let i₀ : Fin m := ⟨0, hm⟩; let c : ℝ := (tri i₀).volume / (t i₀ : ℝ)
  have ht0 : (0 : ℝ) < t i₀ := Nat.cast_pos.mpr (ht i₀)
  refine IsTriangleDissection.exists_equidissection_of_fin_prop tri hdisj hcov t
    ⟨c, div_pos (Affine.Simplex.volume_pos (tri i₀)) ht0, fun i ↦ ?_⟩
  dsimp [c]; rw [div_mul_eq_mul_div, eq_div_iff ht0.ne']; exact hratio i i₀

/-- **Region-partition equidissection gluing**: given a finite family of regions `R : ι → Set _`
with pairwise disjoint interiors covering `S` and equidissections `D i` of `R i` sharing a common
triangle area `A`, the union of `D i` yields an equidissection of `S` of cardinality
`∑ i, (D i).card`. -/
theorem IsTriangleDissection.exists_equidissection_of_region_partition {ι : Type*} [Fintype ι]
    {S : Set (EuclideanSpace ℝ (Fin 2))} (R : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hdisj : (univ : Set ι).PairwiseDisjoint (fun i ↦ interior (R i)))
    (hcov : (⋃ i : ι, R i) = S)
    (A : ℝ) (D : ι → Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))))
    (hD : ∀ i : ι, IsTriangleEquidissection (R i) (D i) ∧ ∀ t ∈ D i, t.volume = A) :
    ∃ T' : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      IsTriangleEquidissection S T' ∧ T'.card = ∑ i : ι, (D i).card := by
  classical
  have hpair_D : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint D := fun i _ j _ hne ↦
    Finset.disjoint_left.mpr fun t hti htj ↦ by
      obtain ⟨x, hx⟩ : (interior t.closedInterior).Nonempty :=
        t.convexHull_eq_closedInterior ▸ t.nonempty_interior_convexHull
      exact disjoint_left.mp (hdisj (mem_univ i) (mem_univ j) hne)
        (interior_mono ((hD i).1.1.subset_of_mem hti) hx)
        (interior_mono ((hD j).1.1.subset_of_mem htj) hx)
  refine ⟨Finset.univ.biUnion D, ⟨⟨fun t₁ ht₁ t₂ ht₂ hne ↦ ?_, ?_⟩, A, fun t ht ↦ ?_⟩,
    Finset.card_biUnion hpair_D⟩
  · obtain ⟨i₁, _, ht₁D⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₁)
    obtain ⟨i₂, _, ht₂D⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₂)
    by_cases hieq : i₁ = i₂
    · subst hieq; exact (hD i₁).1.1.1 ht₁D ht₂D hne
    · exact (hdisj (mem_univ i₁) (mem_univ i₂) hieq).mono
        (interior_mono ((hD i₁).1.1.subset_of_mem ht₁D))
        (interior_mono ((hD i₂).1.1.subset_of_mem ht₂D))
  · rw [← hcov]; ext x
    simp only [mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, exists_prop]
    refine ⟨fun ⟨t, ⟨i, htD⟩, hxt⟩ ↦ ⟨i, (hD i).1.1.subset_of_mem htD hxt⟩,
      fun ⟨i, hxi⟩ ↦ ?_⟩
    rw [← (hD i).1.1.2] at hxi; obtain ⟨t, htD, hxt⟩ := mem_iUnion₂.mp hxi
    exact ⟨t, ⟨i, htD⟩, hxt⟩
  · obtain ⟨i, _, htD⟩ := Finset.mem_biUnion.mp ht; exact (hD i).2 t htD

private noncomputable def affineEquivHomeomorph
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  continuous_toFun := by
    have heq : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        fun x ↦ e.linear x + e 0 := funext fun x ↦ by
      simpa [vadd_eq_add, add_comm] using e.map_vadd 0 x
    rw [heq]; exact e.linear.toContinuousLinearEquiv.continuous.add continuous_const
  continuous_invFun := by
    have heq : (e.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        fun x ↦ e.symm.linear x + e.symm 0 := funext fun x ↦ by
      simpa [vadd_eq_add, add_comm] using e.symm.map_vadd 0 x
    rw [heq]; exact e.symm.linear.toContinuousLinearEquiv.continuous.add continuous_const

private lemma triangle_volume_map_affineEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (t.map e.toAffineMap (fun _ _ h ↦ e.injective h)).volume =
      |LinearMap.det (e.linear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| *
        t.volume := by
  let t' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    t.map e.toAffineMap (fun _ _ h ↦ e.injective h)
  rw [← Affine.Triangle.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation t',
    ← Affine.Triangle.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation t]
  have hpoly : t'.toPolygon = t.toPolygon.map e.toAffineMap := by
    apply Polygon.ext; intro i; rw [Polygon.map_apply]; rfl
  rw [hpoly, Polygon.signedArea_map_affineMap, abs_mul]; rfl

/-- Transport of a triangle dissection along an affine equivalence of `EuclideanSpace ℝ (Fin 2)`.
-/
theorem IsTriangleDissection.image_affineEquiv
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsTriangleDissection S T)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsTriangleDissection (e '' S)
      (@Finset.image _ _ (Classical.decEq _)
        (fun t ↦ t.map e.toAffineMap (fun _ _ h ↦ e.injective h)) T) := by
  classical
  let he := affineEquivHomeomorph e
  have hmap_int : ∀ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      interior (t.map e.toAffineMap (fun _ _ h ↦ e.injective h)).closedInterior =
        e '' interior t.closedInterior := fun t ↦ by
    rw [t.closedInterior_map (fun _ _ h ↦ e.injective h)]
    exact (he.image_interior t.closedInterior).symm
  refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
  · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hv
    change Disjoint (interior (t₁.map e.toAffineMap _).closedInterior)
      (interior (t₂.map e.toAffineMap _).closedInterior)
    rw [hmap_int, hmap_int]
    have h12 := h.1 ht₁ ht₂ (fun h12 ↦ huv (h12 ▸ rfl))
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    exact disjoint_left.mp h12 hx (e.injective (hxz.trans hyz.symm) ▸ hy)
  · rw [← h.2]; ext y; refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hy⟩ ↦ ?_⟩
    · obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.mp hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      rw [t.closedInterior_map (fun _ _ h ↦ e.injective h)] at hyu
      obtain ⟨x, hx, hxy⟩ := hyu; exact ⟨x, mem_biUnion ht hx, hxy⟩
    · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
      refine mem_biUnion (Finset.mem_image_of_mem _ ht) ?_
      rw [t.closedInterior_map (fun _ _ h ↦ e.injective h)]; exact ⟨x, hxt, hy⟩

/-- Transport of a triangle equidissection along an affine equivalence of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem IsTriangleEquidissection.image_affineEquiv
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (h : IsTriangleEquidissection S T)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsTriangleEquidissection (e '' S)
      (@Finset.image _ _ (Classical.decEq _)
        (fun t ↦ t.map e.toAffineMap (fun _ _ h ↦ e.injective h)) T) := by
  classical
  obtain ⟨A, hA⟩ := h.2
  refine ⟨h.1.image_affineEquiv e,
    |LinearMap.det (e.linear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| * A,
    fun u hu ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu; rw [triangle_volume_map_affineEquiv, hA t ht]

end EuclideanGeometry

/-! ### Section 3: Simple-Polygon Measure Coverage, Affine Invariance, and Spectrum -/

namespace Polygon

open EuclideanGeometry

private lemma isBounded_enclosedRegion {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    Bornology.IsBounded poly.enclosedRegion := by
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  rw [poly.enclosedRegion_eq_preimage_filledHull, show planeToComplexL2 ⁻¹'
      TauCeti.filledHull (polyC.boundary ℝ) =
      planeToComplexL2.symm '' TauCeti.filledHull (polyC.boundary ℝ) by
    ext x; simp only [mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨planeToComplexL2 x, hx, planeToComplexL2.symm_apply_apply x⟩,
      fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa using hz⟩]
  exact planeToComplexL2.symm.lipschitzWith.isBounded_image
    (TauCeti.isBounded_filledHull.mpr polyC.isBounded_boundary)

/-- **Measure-coverage criterion for simple planar polygons**: if `T` is a finite collection of
triangles inside `poly.enclosedRegion` with pairwise disjoint interiors whose areas sum to
`volume.real poly.enclosedRegion`, then `T` covers `poly.enclosedRegion` and hence forms a triangle
dissection of `poly.enclosedRegion`. -/
theorem IsSimple.isTriangleDissection_of_sum_volume_eq {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    {T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hsub : ∀ t ∈ T, t.closedInterior ⊆ poly.enclosedRegion)
    (hdisj : (T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun t ↦ interior t.closedInterior))
    (hsum : ∑ t ∈ T, t.volume = volume.real poly.enclosedRegion) :
    IsTriangleDissection poly.enclosedRegion T := by
  refine ⟨hdisj, Subset.antisymm (iUnion₂_subset hsub) fun x hx ↦ ?_⟩
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ t ∈ T, t.closedInterior
  have hU_closed : IsClosed U := isClosed_biUnion_finset fun t _ ↦ t.isClosed_closedInterior
  have hU_sub : U ⊆ poly.enclosedRegion := iUnion₂_subset hsub
  by_contra hxU
  rw [← hS.closure_openEnclosedRegion] at hx
  obtain ⟨y, hy_compl, hy_open⟩ := mem_closure_iff.mp hx Uᶜ hU_closed.isOpen_compl hxU
  let V : Set (EuclideanSpace ℝ (Fin 2)) := poly.openEnclosedRegion ∩ Uᶜ
  have hV_open : IsOpen V := poly.isOpen_openEnclosedRegion.inter hU_closed.isOpen_compl
  have hV_sub : V ⊆ poly.enclosedRegion :=
    inter_subset_left.trans (enclosedRegion_def poly ▸ subset_union_left)
  have hfin_enc : volume poly.enclosedRegion ≠ ⊤ :=
    (isBounded_enclosedRegion poly).measure_lt_top.ne
  have hV_pos : 0 < volume.real V := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hV_open.measure_pos volume ⟨y, hy_open, hy_compl⟩).ne'
      (ne_top_of_le_ne_top hfin_enc (measure_mono hV_sub))
  have hUV_disj : Disjoint U V := disjoint_left.mpr fun _ hzU hzV ↦ hzV.2 hzU
  have hUV_meas : volume.real U + volume.real V = volume.real (U ∪ V) :=
    (measureReal_union hUV_disj hV_open.measurableSet
      (ne_top_of_le_ne_top hfin_enc (measure_mono hU_sub))
      (ne_top_of_le_ne_top hfin_enc (measure_mono hV_sub))).symm
  have hUV_le : volume.real (U ∪ V) ≤ volume.real poly.enclosedRegion :=
    measureReal_mono (union_subset hU_sub hV_sub) hfin_enc
  have hU_vol : volume.real U = volume.real poly.enclosedRegion := by
    rw [← hsum]; exact measureReal_biUnion_triangles_eq_sum hdisj
  linarith

private lemma filledHull_image_homeomorph {K : Set ℂ} (Φ : ℂ ≃ₜ ℂ)
    (hbdd : ∀ S : Set ℂ, Bornology.IsBounded S → Bornology.IsBounded (Φ '' S))
    (hbdd_symm : ∀ S : Set ℂ, Bornology.IsBounded S → Bornology.IsBounded (Φ.symm '' S)) :
    TauCeti.filledHull (Φ '' K) = Φ '' TauCeti.filledHull K := by
  have hcomp : ∀ z : ℂ, connectedComponentIn (Φ '' K)ᶜ (Φ z) =
      Φ '' connectedComponentIn Kᶜ z := fun z ↦ by
    refine Subset.antisymm ?_ ?_
    · by_cases hzK : z ∈ K
      · rw [connectedComponentIn_eq_empty (by simpa using mem_image_of_mem Φ hzK),
          connectedComponentIn_eq_empty (by simpa using hzK), image_empty]
      · have hIm_c : Φ z ∈ (Φ '' K)ᶜ := by simpa [Φ.injective.mem_set_image] using hzK
        have hpre : IsPreconnected (Φ.symm '' connectedComponentIn (Φ '' K)ᶜ (Φ z)) :=
          isPreconnected_connectedComponentIn.image Φ.symm Φ.symm.continuous.continuousOn
        have hsub : Φ.symm '' connectedComponentIn (Φ '' K)ᶜ (Φ z) ⊆ Kᶜ := by
          rintro _ ⟨u, hu, rfl⟩ hvK
          exact (connectedComponentIn_subset _ _ hu) ⟨Φ.symm u, hvK, Φ.apply_symm_apply u⟩
        have hsub_c := hpre.subset_connectedComponentIn
          ⟨Φ z, mem_connectedComponentIn hIm_c, Φ.symm_apply_apply z⟩ hsub
        intro u hu; exact ⟨Φ.symm u, hsub_c ⟨u, hu, rfl⟩, Φ.apply_symm_apply u⟩
    · by_cases hzK : z ∈ K
      · rw [connectedComponentIn_eq_empty (by simpa using hzK), image_empty]; exact empty_subset _
      · have hpre : IsPreconnected (Φ '' connectedComponentIn Kᶜ z) :=
          isPreconnected_connectedComponentIn.image Φ Φ.continuous.continuousOn
        have hsub : Φ '' connectedComponentIn Kᶜ z ⊆ (Φ '' K)ᶜ := by
          rintro _ ⟨v, hv, rfl⟩ ⟨u, huK, huv⟩
          exact connectedComponentIn_subset _ _ hv (Φ.injective huv ▸ huK)
        exact hpre.subset_connectedComponentIn ⟨z, mem_connectedComponentIn hzK, rfl⟩ hsub
  ext w; rw [mem_image]
  refine ⟨fun hw ↦ ⟨Φ.symm w, ?_, Φ.apply_symm_apply w⟩, fun ⟨z, hz, hzw⟩ ↦ ?_⟩
  · rw [TauCeti.mem_filledHull_iff] at hw ⊢
    rw [← Φ.apply_symm_apply w, hcomp] at hw
    have hsymm_eq : Φ.symm '' (Φ '' connectedComponentIn Kᶜ (Φ.symm w)) =
        connectedComponentIn Kᶜ (Φ.symm w) := by ext u; simp [Φ.symm_apply_apply]
    exact hsymm_eq ▸ hbdd_symm _ hw
  · rw [← hzw, TauCeti.mem_filledHull_iff, hcomp]
    exact hbdd _ (TauCeti.mem_filledHull_iff.mp hz)

/-- **Affine invariance of `Polygon.enclosedRegion`**: for any affine equivalence `e` of
`EuclideanSpace ℝ (Fin 2)`, `(poly.map e.toAffineMap).enclosedRegion = e '' poly.enclosedRegion`. -/
theorem enclosedRegion_map_affineEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (poly.map e.toAffineMap).enclosedRegion = e '' poly.enclosedRegion := by
  let he := affineEquivHomeomorph e
  let Φ : ℂ ≃ₜ ℂ :=
    (planeToComplexL2.toHomeomorph).symm.trans (he.trans planeToComplexL2.toHomeomorph)
  let Φ_aff : ℂ →ᵃ[ℝ] ℂ :=
    planeToComplexL2.toAffineMap.comp (e.toAffineMap.comp planeToComplexL2.symm.toAffineMap)
  have hbd_eq : ((poly.map e.toAffineMap).map planeToComplexL2).boundary ℝ =
      Φ '' (poly.map planeToComplexL2).boundary ℝ := by
    have hpoly_eq : (poly.map e.toAffineMap).map planeToComplexL2 =
        (poly.map planeToComplexL2).map Φ_aff := by ext i; simp [Φ_aff]
    rw [hpoly_eq, Polygon.boundary_map (R := ℝ) Φ_aff]
    ext z; simp [Φ, he, affineEquivHomeomorph, Φ_aff]
  have he_bdd : ∀ (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (S : Set (EuclideanSpace ℝ (Fin 2))),
      Bornology.IsBounded S → Bornology.IsBounded (f '' S) := fun f S hS ↦ by
    have heq : f '' S = (fun x ↦ x + f 0) '' (f.linear '' S) := by
      ext y; simp only [mem_image]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨f.linear x, ⟨x, hx, rfl⟩, ?_⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, ?_⟩⟩
      · simpa [← hxy, vadd_eq_add, add_comm] using (f.map_vadd 0 x).symm
      · simpa [← hy, vadd_eq_add, add_comm] using f.map_vadd 0 x
    rw [heq]
    exact (isometry_add_right (f 0)).lipschitzWith.isBounded_image
      (f.linear.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith.isBounded_image hS)
  have hΦ_bdd : ∀ S : Set ℂ, Bornology.IsBounded S → Bornology.IsBounded (Φ '' S) := fun S hS ↦ by
    have himg : Φ '' S = planeToComplexL2 '' (e '' (planeToComplexL2.symm '' S)) := by
      ext z; simp [Φ, he, affineEquivHomeomorph, image_image]
    exact himg ▸ planeToComplexL2.lipschitzWith.isBounded_image
      (he_bdd e _ (planeToComplexL2.symm.lipschitzWith.isBounded_image hS))
  have hΦ_symm_bdd : ∀ S : Set ℂ, Bornology.IsBounded S → Bornology.IsBounded (Φ.symm '' S) :=
    fun S hS ↦ by
      have himg : Φ.symm '' S = planeToComplexL2 '' (e.symm '' (planeToComplexL2.symm '' S)) := by
        ext z; simp [Φ, he, affineEquivHomeomorph, image_image]
      exact himg ▸ planeToComplexL2.lipschitzWith.isBounded_image
        (he_bdd e.symm _ (planeToComplexL2.symm.lipschitzWith.isBounded_image hS))
  ext x
  rw [enclosedRegion_eq_preimage_filledHull, mem_preimage, hbd_eq,
    filledHull_image_homeomorph Φ hΦ_bdd hΦ_symm_bdd, mem_image]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩,
    fun ⟨y, hy, hyx⟩ ↦ ⟨planeToComplexL2 y, ?_, ?_⟩⟩
  · rw [enclosedRegion_eq_preimage_filledHull, mem_preimage]
    have hzx' : Φ.symm (planeToComplexL2 x) = z := by rw [← hzx, Φ.symm_apply_apply]
    have hsymm_eq : Φ.symm (planeToComplexL2 x) = planeToComplexL2 (e.symm x) := by
      simp [Φ, he, affineEquivHomeomorph]
    rwa [← hsymm_eq, hzx']
  · rwa [enclosedRegion_eq_preimage_filledHull, mem_preimage] at hy
  · rw [← hyx]; simp [Φ, he, affineEquivHomeomorph]

/-- The **equidissection spectrum** of a planar polygon `poly`: the set of positive integers `m`
for which `poly.enclosedRegion` admits a triangle equidissection into `m` triangles. -/
def equidissectionSpectrum {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : Set ℕ :=
  {m : ℕ | ∃ T, IsTriangleEquidissection poly.enclosedRegion T ∧ T.card = m}

/-- Definitional unfolding of `Polygon.equidissectionSpectrum`. -/
theorem equidissectionSpectrum_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.equidissectionSpectrum =
      {m : ℕ | ∃ T, IsTriangleEquidissection poly.enclosedRegion T ∧ T.card = m} := rfl

/-- Membership criterion for `Polygon.equidissectionSpectrum`. -/
@[simp, grind =] theorem mem_equidissectionSpectrum_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {m : ℕ} :
    m ∈ poly.equidissectionSpectrum ↔
      ∃ T, IsTriangleEquidissection poly.enclosedRegion T ∧ T.card = m := Iff.rfl

/-- Every cardinality in the equidissection spectrum of a nonempty simple polygon is strictly
positive. -/
theorem IsSimple.pos_of_mem_equidissectionSpectrum {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    {m : ℕ} (hm : m ∈ poly.equidissectionSpectrum) : 0 < m := by
  obtain ⟨T, hT, rfl⟩ := hm
  by_contra hm0
  have hsum := hT.1.sum_volume_eq_measureReal
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hm0), Finset.sum_empty] at hsum
  linarith [hS.measureReal_enclosedRegion_pos]

/-- Cyclic vertex relabelling preserves `Polygon.equidissectionSpectrum`. -/
@[simp, grind =] theorem equidissectionSpectrum_rotate {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.rotate.equidissectionSpectrum = poly.equidissectionSpectrum := by
  ext m; simp only [mem_equidissectionSpectrum_iff, enclosedRegion_rotate]

/-- Orientation reversal preserves `Polygon.equidissectionSpectrum`. -/
@[simp, grind =] theorem equidissectionSpectrum_reverse {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.reverse.equidissectionSpectrum = poly.equidissectionSpectrum := by
  ext m; simp only [mem_equidissectionSpectrum_iff, enclosedRegion_reverse]

/-- Affine equivalences of `EuclideanSpace ℝ (Fin 2)` preserve `Polygon.equidissectionSpectrum`. -/
theorem equidissectionSpectrum_map_affineEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (poly.map e.toAffineMap).equidissectionSpectrum = poly.equidissectionSpectrum := by
  classical
  ext m; simp only [mem_equidissectionSpectrum_iff, enclosedRegion_map_affineEquiv]
  refine ⟨fun ⟨T, hT, hcard⟩ ↦ ?_, fun ⟨T, hT, hcard⟩ ↦ ?_⟩
  · have hinj : Function.Injective (fun t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) ↦
        t.map e.symm.toAffineMap (fun _ _ h ↦ e.symm.injective h)) := fun t₁ t₂ heq ↦
      Affine.Simplex.ext fun i ↦ e.symm.injective
        (congrArg (fun t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) ↦ t.points i) heq)
    have himg : e.symm '' (e '' poly.enclosedRegion) = poly.enclosedRegion := by ext x; simp
    refine ⟨T.image (fun t ↦ t.map e.symm.toAffineMap (fun _ _ h ↦ e.symm.injective h)), ?_, ?_⟩
    · simpa [himg] using hT.image_affineEquiv e.symm
    · rw [Finset.card_image_of_injective _ hinj, hcard]
  · have hinj : Function.Injective (fun t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) ↦
        t.map e.toAffineMap (fun _ _ h ↦ e.injective h)) := fun t₁ t₂ heq ↦
      Affine.Simplex.ext fun i ↦ e.injective
        (congrArg (fun t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) ↦ t.points i) heq)
    refine ⟨T.image (fun t ↦ t.map e.toAffineMap (fun _ _ h ↦ e.injective h)),
      hT.image_affineEquiv e, ?_⟩
    rw [Finset.card_image_of_injective _ hinj, hcard]

end Polygon

namespace Affine.Triangle

open EuclideanGeometry

private lemma toPolygon_enclosedRegion_eq_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    t.toPolygon.enclosedRegion = t.closedInterior := by
  rcases (t.signedArea_toPolygon_ne_zero stdPlaneOrientation).lt_or_gt with hneg | hpos
  · have hind : AffineIndependent ℝ ![t.points 0, t.points 2, t.points 1] := by
      rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
        stdPlaneOrientation.areaForm_swap, neg_ne_zero]
      rw [Polygon.signedArea_three] at hneg; exact right_ne_zero_of_mul hneg.ne
    let t' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨![t.points 0, t.points 2, t.points 1], hind⟩
    have hEq : t'.toPolygon = t.toPolygon.reverse := by
      apply Polygon.ext; intro i; rw [Polygon.reverse_apply]; fin_cases i <;> rfl
    have hconv' : t'.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
      (t'.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr
        (by rw [hEq, Polygon.signedArea_reverse]; linarith)
    have hrange : range t'.points = range t.points := by
      ext x; simp only [mem_range]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩ <;> fin_cases i
      exacts [⟨0, hi⟩, ⟨2, hi⟩, ⟨1, hi⟩, ⟨0, hi⟩, ⟨2, hi⟩, ⟨1, hi⟩]
    rw [← Polygon.enclosedRegion_reverse, ← hEq, hconv'.enclosedRegion_eq_hull,
      t'.toPolygon_hull_eq_closedInterior, ← t'.convexHull_eq_closedInterior, hrange,
      t.convexHull_eq_closedInterior]
  · have hconv : t.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
      (t.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr hpos
    rw [hconv.enclosedRegion_eq_hull, t.toPolygon_hull_eq_closedInterior]

/-- Every nondegenerate planar triangle admits a `k`-piece equidissection for every `0 < k`. -/
theorem pos_mem_equidissectionSpectrum_toPolygon
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 0 < k) :
    k ∈ t.toPolygon.equidissectionSpectrum := by
  obtain ⟨T, hcard, hdisj, hcov, hvol⟩ := t.exists_equidissection_of_pos hk
  rw [Polygon.mem_equidissectionSpectrum_iff, toPolygon_enclosedRegion_eq_closedInterior]
  exact ⟨T, ⟨⟨hdisj, hcov⟩, t.volume / (k : ℝ), hvol⟩, hcard⟩

end Affine.Triangle

namespace Polygon

open EuclideanGeometry

/-- Multiplicative refinement closure of `Polygon.equidissectionSpectrum`: if
`m ∈ poly.equidissectionSpectrum` and `0 < k`, then `m * k ∈ poly.equidissectionSpectrum`. -/
theorem mul_mem_equidissectionSpectrum {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {m k : ℕ} (hm : m ∈ poly.equidissectionSpectrum) (hk : 0 < k) :
    m * k ∈ poly.equidissectionSpectrum := by
  classical
  obtain ⟨T, ⟨hT, A, hA⟩, hcard_T⟩ := hm
  have hsub : ∀ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      ∃ D : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
        D.card = k ∧ IsTriangleDissection t.closedInterior D ∧
          ∀ s ∈ D, s.volume = t.volume / (k : ℝ) := fun t ↦ by
    obtain ⟨D, hcard, hdisj, hcov, hvol⟩ := t.exists_equidissection_of_pos hk
    exact ⟨D, hcard, ⟨hdisj, hcov⟩, hvol⟩
  choose D hD_card hD_disj hD_vol using hsub
  obtain ⟨href, hcard_ref⟩ := hT.refine (fun t _ ↦ hD_disj t)
  refine ⟨T.biUnion D, ⟨href, A / (k : ℝ), fun s hs ↦ ?_⟩, ?_⟩
  · obtain ⟨t, ht, hsD⟩ := Finset.mem_biUnion.mp hs; rw [hD_vol t s hsD, hA t ht]
  · rw [hcard_ref, Finset.sum_congr rfl fun t _ ↦ hD_card t, Finset.sum_const, smul_eq_mul,
      hcard_T]

/-- If `2 ∈ poly.equidissectionSpectrum`, then every positive even integer belongs to
`poly.equidissectionSpectrum`. -/
theorem even_mem_equidissectionSpectrum_of_two_mem {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (h2 : 2 ∈ poly.equidissectionSpectrum)
    {m : ℕ} (hm : Even m) (hpos : 0 < m) : m ∈ poly.equidissectionSpectrum := by
  obtain ⟨k, rfl⟩ := hm; rw [← two_mul] at hpos ⊢
  exact mul_mem_equidissectionSpectrum h2 (by omega)

/-- A nonempty simple polygon whose open Jordan enclosed region is not convex cannot be
equidissected into a single triangle. -/
theorem IsSimple.one_notMem_equidissectionSpectrum_of_not_convex {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    (hnc : ¬ Convex ℝ poly.openEnclosedRegion) : 1 ∉ poly.equidissectionSpectrum := by
  rintro ⟨T, hT, hcard⟩
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hcard
  have hconv : Convex ℝ poly.enclosedRegion := by
    rw [show poly.enclosedRegion = t.closedInterior by rw [← hT.1.2]; simp,
      ← t.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  exact hnc (hS.interior_enclosedRegion ▸ hconv.interior)

/-- A polygon whose closed Jordan enclosed region is not convex cannot be equidissected into a
single triangle. -/
theorem one_notMem_equidissectionSpectrum_of_not_convex_enclosedRegion {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hnc : ¬ Convex ℝ poly.enclosedRegion) :
    1 ∉ poly.equidissectionSpectrum := by
  rintro ⟨T, hT, hcard⟩
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hcard
  rw [show poly.enclosedRegion = t.closedInterior by rw [← hT.1.2]; simp,
    ← t.convexHull_eq_closedInterior] at hnc
  exact hnc (convex_convexHull ℝ _)

/-! ### Section 4: Concrete Unit-Square and Reflex-Dart Witnesses -/

section Witnesses

private noncomputable def linProj2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  (a • EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0 +
    b • EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 1).toAffineMap

@[simp] private lemma linProj2_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    linProj2 a b x = a * x 0 + b * x 1 := by
  simp [linProj2]

private noncomputable def unitSquareTri0 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  isStrictlyPosConvex_unitSquarePolygon.fanTriangle 0

private noncomputable def unitSquareTri1 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  isStrictlyPosConvex_unitSquarePolygon.fanTriangle 1

private lemma unitSquareTri_volumes :
    unitSquareTri0.volume = 2⁻¹ ∧ unitSquareTri1.volume = 2⁻¹ := by
  constructor
  · rw [← unitSquareTri0.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation,
      Polygon.signedArea_three]
    simp [unitSquareTri0]
  · rw [← unitSquareTri1.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation,
      Polygon.signedArea_three]
    simp [unitSquareTri1]

/-- Positive witness: `2 ∈ unitSquarePolygon.equidissectionSpectrum`. -/
theorem two_mem_equidissectionSpectrum_unitSquarePolygon :
    2 ∈ unitSquarePolygon.equidissectionSpectrum := by
  classical
  have hdisj01 : Disjoint (interior unitSquareTri0.closedInterior)
      (interior unitSquareTri1.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      unitSquareTri0 unitSquareTri1 (linProj2 (-1) 1) 0
      (fun i ↦ by fin_cases i <;> simp [unitSquareTri0])
      ⟨1, by simp [unitSquareTri0]⟩
      (fun j ↦ by fin_cases j <;> simp [unitSquareTri1])
  have hne : unitSquareTri0 ≠ unitSquareTri1 := fun heq ↦ by
    rw [heq, disjoint_self, ← unitSquareTri1.convexHull_eq_closedInterior] at hdisj01
    exact unitSquareTri1.nonempty_interior_convexHull.ne_empty hdisj01
  let T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := {unitSquareTri0, unitSquareTri1}
  have hcov : (⋃ t ∈ T, t.closedInterior) = unitSquarePolygon.enclosedRegion := by
    rw [isStrictlyPosConvex_unitSquarePolygon.enclosedRegion_eq_hull,
      isStrictlyPosConvex_unitSquarePolygon.hull_eq_iUnion_fanTriangle]
    ext x; simp only [mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop, T]
    refine ⟨?_, fun ⟨k, hx⟩ ↦ by fin_cases k; exacts [⟨_, Or.inl rfl, hx⟩, ⟨_, Or.inr rfl, hx⟩]⟩
    rintro ⟨t, rfl | rfl, hx⟩; exacts [⟨0, hx⟩, ⟨1, hx⟩]
  have hpair : (T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun t ↦ interior t.closedInterior) := fun a ha b hb hab ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      T] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [(hab rfl).elim, hdisj01, hdisj01.symm, (hab rfl).elim]
  refine ⟨T, ⟨⟨hpair, hcov⟩, 2⁻¹, fun t ht ↦ ?_⟩, Finset.card_pair hne⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, T] at ht
  rcases ht with rfl | rfl; exacts [unitSquareTri_volumes.1, unitSquareTri_volumes.2]

/-- Positive witness: every positive even integer belongs to
`unitSquarePolygon.equidissectionSpectrum`. -/
theorem even_mem_equidissectionSpectrum_unitSquarePolygon {m : ℕ} (hm : Even m) (hpos : 0 < m) :
    m ∈ unitSquarePolygon.equidissectionSpectrum :=
  even_mem_equidissectionSpectrum_of_two_mem
    two_mem_equidissectionSpectrum_unitSquarePolygon hm hpos

private noncomputable def dartTri1 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[2, 0], !₂[2⁻¹, 2⁻¹]],
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (by simp only [vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)⟩

private noncomputable def dartTri2 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[2⁻¹, 2⁻¹], !₂[0, 2]],
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (by simp only [vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)⟩

private lemma mem_interior_dartTri1_of_lt {x : EuclideanSpace ℝ (Fin 2)} :
    0 < x 1 ∧ x 0 + 3 * x 1 < 2 ∧ x 1 < x 0 → x ∈ interior dartTri1.closedInterior := by
  rintro h
  let p0 : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hp0 : Continuous p0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have hp1 : Continuous p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < p1 y ∧ p0 y + 3 * p1 y < 2 ∧ p1 y < p0 y}
  have hU_open : IsOpen U := (isOpen_lt continuous_const hp1).inter
    ((isOpen_lt (hp0.add (continuous_const.mul hp1)) continuous_const).inter (isOpen_lt hp1 hp0))
  have hU_sub : U ⊆ dartTri1.closedInterior := by
    rintro y ⟨hy1, hy2, hy3⟩
    have hy1' : 0 < y 1 := by simpa [p1] using hy1
    have hy2' : y 0 + 3 * y 1 < 2 := by simpa [p0, p1] using hy2
    have hy3' : y 1 < y 0 := by simpa [p0, p1] using hy3
    let w : Fin 3 → ℝ := ![1 - (y 0 + 3 * y 1) / 2, (y 0 - y 1) / 2, 2 * y 1]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [Fin.sum_univ_three, w]; ring
    have hcomb : Finset.univ.affineCombination ℝ dartTri1.points w = y := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
      ext c; fin_cases c <;> simp [w, dartTri1] <;> ring
    rw [← hcomb, dartTri1.affineCombination_mem_closedInterior_iff hw_sum]
    intro i; fin_cases i <;> exact ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  exact interior_maximal hU_sub hU_open h

private lemma interior_dartTri1_subset_openEnclosedRegion :
    interior dartTri1.closedInterior ⊆ dartPolygon.openEnclosedRegion := by
  have hineq : ∀ x ∈ interior dartTri1.closedInterior,
      0 < x 1 ∧ x 0 + 3 * x 1 < 2 ∧ x 1 < x 0 := fun x hx ↦ by
    have h1 := Convex.lt_of_mem_interior_of_affineMap_le (linProj2 0 (-1)) (c := 0)
      (Affine.Triangle.affineMap_le_closedInterior_of_forall dartTri1 _
        (fun i ↦ by fin_cases i <;> simp [dartTri1]))
      ⟨dartTri1.points 2, dartTri1.point_mem_closedInterior 2, by simp [dartTri1]⟩ hx
    have h2 := Convex.lt_of_mem_interior_of_affineMap_le (linProj2 1 3) (c := 2)
      (Affine.Triangle.affineMap_le_closedInterior_of_forall dartTri1 _
        (fun i ↦ by fin_cases i <;> simp [dartTri1]; norm_num))
      ⟨dartTri1.points 0, dartTri1.point_mem_closedInterior 0, by simp [dartTri1]⟩ hx
    have h3 := Convex.lt_of_mem_interior_of_affineMap_le (linProj2 (-1) 1) (c := 0)
      (Affine.Triangle.affineMap_le_closedInterior_of_forall dartTri1 _
        (fun i ↦ by fin_cases i <;> simp [dartTri1]))
      ⟨dartTri1.points 1, dartTri1.point_mem_closedInterior 1, by simp [dartTri1]⟩ hx
    simp only [linProj2_apply] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdisj_bd : Disjoint (interior dartTri1.closedInterior) (dartPolygon.boundary ℝ) := by
    rw [disjoint_left]; intro x hx hbd
    obtain ⟨hx1, hx2, hx3⟩ := hineq x hx
    obtain ⟨i, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hbd
    fin_cases i <;>
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, finRotate_apply] at hx1 hx2 hx3 <;>
      linarith [hs.1, hs.2]
  let polyC : Polygon ℂ 4 := dartPolygon.map planeToComplexL2
  have hdisjC : Disjoint (planeToComplexL2 '' interior dartTri1.closedInterior)
      (polyC.boundary ℝ) := by
    rw [← dartPolygon.image_planeToComplexL2_boundary]
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    exact disjoint_left.mp hdisj_bd hx (planeToComplexL2.injective (hxz.trans hyz.symm) ▸ hy)
  have hpre : IsPreconnected (planeToComplexL2 '' interior dartTri1.closedInterior) :=
    (by rw [← dartTri1.convexHull_eq_closedInterior]; exact (convex_convexHull ℝ _).interior :
      Convex ℝ (interior dartTri1.closedInterior)).isPreconnected.image
        planeToComplexL2 planeToComplexL2.continuous.continuousOn
  have hev :=
    isPositivelyOriented_map_planeToComplexL2_dartPolygon.left_eventually_mem_interiorRegion
      0 (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨ε, hε_int, hε_pos, hε_lt⟩ :=
    (hev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6))).exists
  let p_ε : EuclideanSpace ℝ (Fin 2) := !₂[1, 2 * ε]
  have hpε_int : p_ε ∈ interior dartTri1.closedInterior :=
    mem_interior_dartTri1_of_lt ⟨by simp [p_ε]; linarith, by simp [p_ε]; linarith,
      by simp [p_ε]; linarith⟩
  have hpε_C : planeToComplexL2 p_ε ∈ polyC.interiorRegion := by
    have heq : planeToComplexL2 p_ε =
        polyC.edgePath ℝ 0 (1 / 2) + ε • (Complex.I * polyC.outVec 0) := by
      apply Complex.ext
      · simp [p_ε, polyC, Polygon.edgePath, Polygon.outVec_def, finRotate_apply,
          AffineMap.lineMap_apply_module, Complex.real_smul]
      · simp [p_ε, polyC, Polygon.edgePath, Polygon.outVec_def, finRotate_apply,
          AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    rwa [heq]
  have hsub_fh : planeToComplexL2 '' interior dartTri1.closedInterior ⊆
      TauCeti.filledHull (polyC.boundary ℝ) :=
    hpre.subset_filledHull hdisjC ⟨planeToComplexL2 p_ε, mem_image_of_mem _ hpε_int,
      (Polygon.mem_interiorRegion_iff.mp hpε_C).1⟩
  intro x hx
  rw [Polygon.mem_openEnclosedRegion_iff, Polygon.mem_interiorRegion_iff]
  refine ⟨hsub_fh (mem_image_of_mem _ hx), fun hbd ↦ ?_⟩
  rw [← dartPolygon.image_planeToComplexL2_boundary,
    planeToComplexL2.injective.mem_set_image] at hbd
  exact disjoint_left.mp hdisj_bd hx hbd

private noncomputable def swapCoordsEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 1, x 0]
  invFun x := !₂[x 1, x 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  linear :=
    { toFun := fun x ↦ !₂[x 1, x 0]
      invFun := fun x ↦ !₂[x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
  map_vadd' := fun p v ↦ by ext i; fin_cases i <;> simp

private lemma dartTri2_eq_swap_dartTri1 :
    dartTri2.closedInterior = swapCoordsEquiv '' dartTri1.closedInterior := by
  have hpts : range dartTri2.points = swapCoordsEquiv.toAffineMap '' range dartTri1.points := by
    ext x; simp only [mem_range, mem_image]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨y, ⟨i, hi⟩, hy⟩ ↦ ?_⟩ <;> fin_cases i
    · exact ⟨dartTri1.points 0, ⟨0, rfl⟩, by ext c; fin_cases c <;> simp [dartTri1, dartTri2,
        swapCoordsEquiv, ← hi]⟩
    · exact ⟨dartTri1.points 2, ⟨2, rfl⟩, by ext c; fin_cases c <;> simp [dartTri1, dartTri2,
        swapCoordsEquiv, ← hi]⟩
    · exact ⟨dartTri1.points 1, ⟨1, rfl⟩, by ext c; fin_cases c <;> simp [dartTri1, dartTri2,
        swapCoordsEquiv, ← hi]⟩
    · exact ⟨0, by ext c; fin_cases c <;> simp [dartTri1, dartTri2, swapCoordsEquiv, ← hy, ← hi]⟩
    · exact ⟨2, by ext c; fin_cases c <;> simp [dartTri1, dartTri2, swapCoordsEquiv, ← hy, ← hi]⟩
    · exact ⟨1, by ext c; fin_cases c <;> simp [dartTri1, dartTri2, swapCoordsEquiv, ← hy, ← hi]⟩
  rw [← dartTri2.convexHull_eq_closedInterior, ← dartTri1.convexHull_eq_closedInterior, hpts,
    ← swapCoordsEquiv.toAffineMap.image_convexHull]
  rfl

private lemma dartPolygon_map_swap :
    dartPolygon.map swapCoordsEquiv.toAffineMap = dartPolygon.reverse := by
  apply Polygon.ext; intro i
  fin_cases i <;> ext c <;> fin_cases c <;>
    simp [swapCoordsEquiv, Polygon.reverse_apply, Fin.neg_def]

private lemma dartTri1_subset_enclosedRegion :
    dartTri1.closedInterior ⊆ dartPolygon.enclosedRegion := by
  have hcl : closure (interior dartTri1.closedInterior) = dartTri1.closedInterior := by
    rw [← dartTri1.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
      dartTri1.nonempty_interior_convexHull |>.trans
        (dartTri1.convexHull_eq_closedInterior ▸ dartTri1.isClosed_closedInterior.closure_eq)
  rw [← hcl]
  exact closure_minimal
    (interior_dartTri1_subset_openEnclosedRegion.trans
      (dartPolygon.enclosedRegion_def ▸ subset_union_left))
    dartPolygon.isClosed_enclosedRegion

private lemma dartTri_volumes : dartTri1.volume = 2⁻¹ ∧ dartTri2.volume = 2⁻¹ := by
  constructor
  · rw [← dartTri1.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation, Polygon.signedArea_three]
    simp [dartTri1]
  · rw [← dartTri2.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation, Polygon.signedArea_three]
    simp [dartTri2]

/-- Positive witness: `2 ∈ dartPolygon.equidissectionSpectrum`. -/
theorem two_mem_equidissectionSpectrum_dartPolygon :
    2 ∈ dartPolygon.equidissectionSpectrum := by
  classical
  have hsub2 : dartTri2.closedInterior ⊆ dartPolygon.enclosedRegion := by
    rw [dartTri2_eq_swap_dartTri1, ← dartPolygon.enclosedRegion_reverse, ← dartPolygon_map_swap,
      Polygon.enclosedRegion_map_affineEquiv]
    exact image_mono dartTri1_subset_enclosedRegion
  have hdisj12 : Disjoint (interior dartTri1.closedInterior) (interior dartTri2.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le dartTri1 dartTri2 (linProj2 (-1) 1) 0
      (fun i ↦ by fin_cases i <;> simp [dartTri1]) ⟨1, by simp [dartTri1]⟩
      (fun j ↦ by fin_cases j <;> simp [dartTri2])
  have hne : dartTri1 ≠ dartTri2 := fun heq ↦ by
    rw [heq, disjoint_self, ← dartTri2.convexHull_eq_closedInterior] at hdisj12
    exact dartTri2.nonempty_interior_convexHull.ne_empty hdisj12
  let T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := {dartTri1, dartTri2}
  have hpair : (T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun t ↦ interior t.closedInterior) := fun a ha b hb hab ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      T] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [(hab rfl).elim, hdisj12, hdisj12.symm, (hab rfl).elim]
  have hsum : ∑ t ∈ T, t.volume = volume.real dartPolygon.enclosedRegion := by
    rw [Finset.sum_pair hne, dartTri_volumes.1, dartTri_volumes.2,
      measureReal_enclosedRegion_dartPolygon]
    norm_num
  have hdis : IsTriangleDissection dartPolygon.enclosedRegion T :=
    isSimple_dartPolygon.isTriangleDissection_of_sum_volume_eq (fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, T] at ht
      rcases ht with rfl | rfl; exacts [dartTri1_subset_enclosedRegion, hsub2]) hpair hsum
  refine ⟨T, ⟨hdis, 2⁻¹, fun t ht ↦ ?_⟩, Finset.card_pair hne⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, T] at ht
  rcases ht with rfl | rfl; exacts [dartTri_volumes.1, dartTri_volumes.2]

/-- Negative witness: the non-convex reflex dart `dartPolygon` cannot be equidissected into a
single triangle. -/
theorem one_notMem_equidissectionSpectrum_dartPolygon :
    1 ∉ dartPolygon.equidissectionSpectrum := by
  refine isSimple_dartPolygon.one_notMem_equidissectionSpectrum_of_not_convex ?_
  intro hconv
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 4⁻¹]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[4⁻¹, 1]
  have hp1_int : p₁ ∈ interior dartTri1.closedInterior :=
    mem_interior_dartTri1_of_lt ⟨by simp [p₁], by simp [p₁]; norm_num, by simp [p₁]; norm_num⟩
  have hp1_open : p₁ ∈ dartPolygon.openEnclosedRegion :=
    interior_dartTri1_subset_openEnclosedRegion hp1_int
  have hp2_open : p₂ ∈ dartPolygon.openEnclosedRegion := by
    have hsub2 : interior dartTri2.closedInterior ⊆ dartPolygon.openEnclosedRegion := by
      rw [← isSimple_dartPolygon.interior_enclosedRegion]
      refine interior_mono ?_
      rw [dartTri2_eq_swap_dartTri1, ← dartPolygon.enclosedRegion_reverse, ← dartPolygon_map_swap,
        Polygon.enclosedRegion_map_affineEquiv]
      exact image_mono dartTri1_subset_enclosedRegion
    refine hsub2 ?_
    have hswap : interior dartTri2.closedInterior =
        (affineEquivHomeomorph swapCoordsEquiv) '' interior dartTri1.closedInterior := by
      rw [dartTri2_eq_swap_dartTri1]
      exact ((affineEquivHomeomorph swapCoordsEquiv).image_interior dartTri1.closedInterior).symm
    rw [hswap]
    exact ⟨p₁, hp1_int, by ext c; fin_cases c <;> simp [p₁, p₂, affineEquivHomeomorph,
      swapCoordsEquiv]⟩
  have hmid : !₂[(5 / 8 : ℝ), (5 / 8 : ℝ)] ∈ dartPolygon.openEnclosedRegion := by
    have heq : (2⁻¹ : ℝ) • p₁ + (2⁻¹ : ℝ) • p₂ = !₂[(5 / 8 : ℝ), (5 / 8 : ℝ)] := by
      ext c; fin_cases c <;> simp [p₁, p₂] <;> norm_num
    exact heq ▸ hconv hp1_open hp2_open (by norm_num) (by norm_num) (by norm_num)
  let ray : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun s : ℝ ↦ !₂[5 / 8 + s, 5 / 8 + s]) '' Ici 0
  let polyC : Polygon ℂ 4 := dartPolygon.map planeToComplexL2
  have hray_disj : Disjoint (planeToComplexL2 '' ray) (polyC.boundary ℝ) := by
    rw [← dartPolygon.image_planeToComplexL2_boundary]
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    obtain rfl : x = y := planeToComplexL2.injective (hxz.trans hyz.symm)
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨i, t, _, heq'⟩ := Polygon.mem_boundary_iff.mp hy
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq'
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq'
    fin_cases i <;>
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, finRotate_apply] at h0 h1 <;>
      linarith [mem_Ici.mp hs]
  have hray_pre : IsPreconnected (planeToComplexL2 '' ray) :=
    (isPreconnected_Ici.image _ (by fun_prop)).image planeToComplexL2
      planeToComplexL2.continuous.continuousOn
  have hray_sub : planeToComplexL2 '' ray ⊆
      connectedComponentIn (polyC.boundary ℝ)ᶜ (planeToComplexL2 !₂[(5 / 8 : ℝ), (5 / 8 : ℝ)]) :=
    hray_pre.subset_connectedComponentIn
      ⟨!₂[5 / 8, 5 / 8], ⟨0, self_mem_Ici, by simp⟩, rfl⟩
      fun z hz hbd ↦ disjoint_left.mp hray_disj hz hbd
  have hbdd : Bornology.IsBounded (planeToComplexL2 '' ray) :=
    ((TauCeti.mem_filledHull_iff.mp (Polygon.mem_interiorRegion_iff.mp
      (Polygon.mem_openEnclosedRegion_iff.mp hmid)).1)).subset hray_sub
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let s₀ : ℝ := max 0 (|R| + 1)
  have hmem_ball := Metric.mem_closedBall.mp
    (hR ⟨!₂[5 / 8 + s₀, 5 / 8 + s₀], ⟨s₀, le_max_left _ _, rfl⟩, rfl⟩)
  have hnorm_ge : 5 / 8 + s₀ ≤ ‖planeToComplexL2 !₂[5 / 8 + s₀, 5 / 8 + s₀]‖ := by
    simpa [planeToComplexL2_re] using
      Complex.re_le_norm (planeToComplexL2 !₂[5 / 8 + s₀, 5 / 8 + s₀])
  rw [dist_zero_right] at hmem_ball
  linarith [le_max_right (0 : ℝ) (|R| + 1), le_abs_self R]

end Witnesses

end Polygon
