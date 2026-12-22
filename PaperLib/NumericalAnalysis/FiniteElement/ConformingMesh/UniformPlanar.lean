module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation

/-!
# Uniform Planar Triangulation Conformity and Courant Hat Non-Vacuity

This module proves that the structured $N \times N$ uniform diagonal-split triangulation
`TaylorHood.uniformTriMesh N hN` of the open unit square `(0, 1)^2 ⊂ ℝ^2` (`N ≥ 1`) satisfies the
full `(σ, Q)`-conforming simplicial mesh predicate `IsConformingMesh` with explicit parameters
`σ = 2 + 2 * Real.sqrt 2` and `Q = 1`, and constructs genuine non-degenerate finite element
non-vacuity witnesses on `(0, 1)^2` for every polynomial degree `k ≥ 1`:

1. **Simplicial reindexing invariance & unit-square geometry**: `isPreconnected_unitSquareOpen`,
   `interior_closure_unitSquareOpen`, vertex-permutation invariance of `IsShapeRegularSimplex`,
   and explicit 2-simplex facet characterization `simplexFace_triangle_eq_segment`.
2. **Uniform planar mesh conformity**: similarity invariance from `refTriangle2D` yields
   `IsShapeRegularSimplex` with constant `σ = 2 + 2 * Real.sqrt 2`, `simplexMeshDiam_uniformTriMesh`
   equals `Real.sqrt 2 / N`, and explicit boundary/interior edge pairing proves
   `isConformingMesh_uniformTriMesh`.
3. **Non-degenerate conforming FE witnesses on `(0, 1)^2`**: for every degree `k ≥ 1`, the central
   `N = 2` Courant nodal hat field `courantHatVec2Zero k hk` lies in the homogeneous-Dirichlet space
   with `‖u‖ > 0`, `divNorm > 0`, `gradNorm > 0`, while `unitSquareZeroMeanLinearPressure` provides
   a non-constant zero-mean pressure with `pressureGradNorm = 1 > 0`.

## Main declarations

* `FiniteElement.convex_unitSquareOpen`, `FiniteElement.isPreconnected_unitSquareOpen`,
  `FiniteElement.interior_closure_unitSquareOpen`.
* `FiniteElement.simplexMeshDiam_uniformTriMesh`, `FiniteElement.isConformingMesh_uniformTriMesh`.
* `FiniteElement.courantHatUnitSquare2Fun`, `FiniteElement.courantHatScalarFE`,
  `FiniteElement.courantHatVec2Zero`, `FiniteElement.courantHatVec2Zero_mem_zeroOnFacets`,
  `FiniteElement.norm_courantHatVec2Zero_pos`, `FiniteElement.divNorm_courantHatVec2Zero_pos`,
  `FiniteElement.gradNorm_courantHatVec2Zero_pos`.
* `FiniteElement.unitSquareZeroMeanLinearPressure`,
  `FiniteElement.unitSquareZeroMeanLinearPressure_mem_zeroMean`,
  `FiniteElement.pressureGradNormSq_unitSquareZeroMeanLinearPressure`,
  `FiniteElement.pressureGradNorm_unitSquareZeroMeanLinearPressure_pos`.

## References

* Douglas R. Q. Pacheco, *Consistent splitting SAV schemes for finite element approximations of
  incompressible flows*, arXiv:2503.20474 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Unit-Square Topology and Simplicial Permutation/Facet Helpers -/

section GeometryAndSimplexHelpers

/-- The open unit square `(0, 1)² ⊂ Vec2` is convex. -/
theorem convex_unitSquareOpen : Convex ℝ unitSquareOpen := by
  intro x hx y hy a b ha hb hab
  have h0 := (convex_Ioo (0 : ℝ) 1) hx.1 hy.1 ha hb hab
  have h1 := (convex_Ioo (0 : ℝ) 1) hx.2 hy.2 ha hb hab
  exact ⟨by simpa [smul_eq_mul] using h0, by simpa [smul_eq_mul] using h1⟩

/-- The open unit square `(0, 1)² ⊂ Vec2` is preconnected. -/
theorem isPreconnected_unitSquareOpen : IsPreconnected unitSquareOpen :=
  convex_unitSquareOpen.isPreconnected

/-- Regular openness of `(0, 1)²`: `interior (closure unitSquareOpen) = unitSquareOpen`. -/
theorem interior_closure_unitSquareOpen : interior (closure unitSquareOpen) = unitSquareOpen := by
  rw [closure_unitSquareOpen]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hmem : ∀ δ : Vec2, ‖δ‖ < r → x + δ ∈ unitSquareClosed := fun δ hδ ↦
      interior_subset (hball (by simpa [Metric.mem_ball, dist_eq_norm]))
    have hnorm : ∀ a b : ℝ, a ^ 2 + b ^ 2 < r ^ 2 → ‖vec2 a b‖ < r := fun a b h ↦ by
      have hsq : ‖vec2 a b‖ ^ 2 < r ^ 2 := by rwa [norm_vec2_sq]
      nlinarith [norm_nonneg (vec2 a b)]
    have hp0 := hmem _ (hnorm (r / 2) 0 (by nlinarith))
    have hm0 := hmem _ (hnorm (-(r / 2)) 0 (by nlinarith))
    have hp1 := hmem _ (hnorm 0 (r / 2) (by nlinarith))
    have hm1 := hmem _ (hnorm 0 (-(r / 2)) (by nlinarith))
    simp only [mem_unitSquareClosed_iff, mem_Icc, PiLp.add_apply, vec2_zero, vec2_one,
      add_zero] at hp0 hm0 hp1 hm1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact interior_maximal (fun _ hx ↦ ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)
      isOpen_unitSquareOpen

private def reindexSimplex {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : Fin (d + 1) ≃ Fin (d + 1)) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d where
  points := T.points ∘ e
  independent := T.independent.comp_embedding e.toEmbedding

private lemma closedInterior_reindexSimplex {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (e : Fin (d + 1) ≃ Fin (d + 1)) :
    (reindexSimplex T e).closedInterior = T.closedInterior := by
  rw [← (reindexSimplex T e).convexHull_eq_closedInterior, ← T.convexHull_eq_closedInterior]
  exact congrArg (convexHull ℝ) (e.surjective.range_comp T.points)

private lemma isShapeRegularSimplex_iff_of_reindex {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (e : Fin (d + 1) ≃ Fin (d + 1)) {σ : ℝ} :
    IsShapeRegularSimplex (reindexSimplex T e) σ ↔ IsShapeRegularSimplex T σ := by
  have hcl := closedInterior_reindexSimplex T e
  have hin : simplexInradius (reindexSimplex T e) = simplexInradius T := le_antisymm
    (le_simplexInradius_of_closedBall_subset T
      (hcl ▸ closedBall_simplexIncenter_subset_closedInterior (reindexSimplex T e)))
    (le_simplexInradius_of_closedBall_subset (reindexSimplex T e)
      (hcl.symm ▸ closedBall_simplexIncenter_subset_closedInterior T))
  rw [isShapeRegularSimplex_iff, isShapeRegularSimplex_iff, hcl, hin]

private lemma affineCombination_fin3_eq_sum {p : Fin 3 → Vec2} {w : Fin 3 → ℝ}
    (hw : ∑ k : Fin 3, w k = 1) :
    Finset.univ.affineCombination ℝ p w = w 0 • p 0 + w 1 • p 1 + w 2 • p 2 := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]

private lemma segment_mem_simplexFace_of_ne {T : Affine.Triangle ℝ Vec2} {k i j : Fin 3}
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) {x : Vec2}
    (hx : x ∈ segment ℝ (T.points i) (T.points j)) : x ∈ simplexFace T k := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  let w : Fin 3 → ℝ := fun m ↦ if m = i then 1 - t else if m = j then t else 0
  have hw_nn : ∀ m : Fin 3, 0 ≤ w m := fun m ↦ by
    dsimp only [w]; split_ifs <;> linarith
  have hw_sum : ∑ m : Fin 3, w m = 1 := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {k, i, j} := by
      ext m; fin_cases m <;> fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
    rw [huniv, Finset.sum_insert (by simp [hki, hkj]),
      Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
    simp [w, hki, hkj, hij.symm]
  have hcomb : Finset.univ.affineCombination ℝ T.points w =
      (1 - t) • T.points i + t • T.points j := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    have huniv : (Finset.univ : Finset (Fin 3)) = {k, i, j} := by
      ext m; fin_cases m <;> fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
    rw [huniv, Finset.sum_insert (by simp [hki, hkj]),
      Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
    simp [w, hki, hkj, hij.symm]
  have hbar : ∀ m : Fin 3, barycentricCoord T m ((1 - t) • T.points i + t • T.points j) = w m :=
    fun m ↦ by
      rw [← hcomb, barycentricCoord_def]
      exact (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ m) hw_sum
  refine ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun m ↦ ?_, ?_⟩
  · rw [hbar m]; exact hw_nn m
  · dsimp only [mem_ofPred_eq]; rw [hbar k]; simp [w, hki, hkj]

private lemma simplexFace_triangle_eq_segment (T : Affine.Triangle ℝ Vec2) :
    simplexFace T 0 = segment ℝ (T.points 1) (T.points 2) ∧
    simplexFace T 1 = segment ℝ (T.points 0) (T.points 2) ∧
    simplexFace T 2 = segment ℝ (T.points 0) (T.points 1) := by
  have hbary : ∀ x : Vec2,
      barycentricCoord T 0 x • T.points 0 + barycentricCoord T 1 x • T.points 1 +
        barycentricCoord T 2 x • T.points 2 = x := fun x ↦ by
    have hc := (simplexAffineBasis T).affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((simplexAffineBasis T).sum_coord_apply_eq_one x), Fin.sum_univ_three] at hc
    simpa only [barycentricCoord_def, simplexAffineBasis_apply] using hc
  refine ⟨Subset.antisymm (fun x hx ↦ ?_) (fun _ ↦ segment_mem_simplexFace_of_ne (T := T)
        (k := 0) (i := 1) (j := 2) (by decide) (by decide) (by decide)),
      Subset.antisymm (fun x hx ↦ ?_) (fun _ ↦ segment_mem_simplexFace_of_ne (T := T)
        (k := 1) (i := 0) (j := 2) (by decide) (by decide) (by decide)),
      Subset.antisymm (fun x hx ↦ ?_) (fun _ ↦ segment_mem_simplexFace_of_ne (T := T)
        (k := 2) (i := 0) (j := 1) (by decide) (by decide) (by decide))⟩
  · have hn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx.1
    have hx0 : barycentricCoord T 0 x = 0 := hx.2
    have hs := sum_barycentricCoord T x; rw [Fin.sum_univ_three, hx0, zero_add] at hs
    rw [segment_eq_image]
    refine ⟨barycentricCoord T 2 x, ⟨hn 2, by linarith [hn 1]⟩, ?_⟩
    dsimp only
    rw [show (1 - barycentricCoord T 2 x) = barycentricCoord T 1 x by linarith]
    simpa [hx0] using hbary x
  · have hn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx.1
    have hx1 : barycentricCoord T 1 x = 0 := hx.2
    have hs := sum_barycentricCoord T x; rw [Fin.sum_univ_three, hx1, add_zero] at hs
    rw [segment_eq_image]
    refine ⟨barycentricCoord T 2 x, ⟨hn 2, by linarith [hn 0]⟩, ?_⟩
    dsimp only
    rw [show (1 - barycentricCoord T 2 x) = barycentricCoord T 0 x by linarith]
    simpa [hx1] using hbary x
  · have hn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx.1
    have hx2 : barycentricCoord T 2 x = 0 := hx.2
    have hs := sum_barycentricCoord T x; rw [Fin.sum_univ_three, hx2, add_zero] at hs
    rw [segment_eq_image]
    refine ⟨barycentricCoord T 1 x, ⟨hn 1, by linarith [hn 0]⟩, ?_⟩
    dsimp only
    rw [show (1 - barycentricCoord T 1 x) = barycentricCoord T 0 x by linarith]
    simpa [hx2] using hbary x

private lemma openSimplexFace_triangle_exists_param (T : Affine.Triangle ℝ Vec2)
    (k : Fin 3) {x : Vec2} (hx : x ∈ openSimplexFace T k) :
    match k with
    | 0 => ∃ t ∈ Ioo (0 : ℝ) 1, x = (1 - t) • T.points 1 + t • T.points 2
    | 1 => ∃ t ∈ Ioo (0 : ℝ) 1, x = (1 - t) • T.points 0 + t • T.points 2
    | 2 => ∃ t ∈ Ioo (0 : ℝ) 1, x = (1 - t) • T.points 0 + t • T.points 1 := by
  have hbary : barycentricCoord T 0 x • T.points 0 + barycentricCoord T 1 x • T.points 1 +
      barycentricCoord T 2 x • T.points 2 = x := by
    have hc := (simplexAffineBasis T).affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((simplexAffineBasis T).sum_coord_apply_eq_one x), Fin.sum_univ_three] at hc
    simpa only [barycentricCoord_def, simplexAffineBasis_apply] using hc
  have hs := sum_barycentricCoord T x; rw [Fin.sum_univ_three] at hs
  fin_cases k
  · have h0 : barycentricCoord T 0 x = 0 := hx.1
    have h1 := hx.2 1 (by decide); have h2 := hx.2 2 (by decide)
    refine ⟨barycentricCoord T 2 x, ⟨h2, by linarith⟩, ?_⟩
    rw [show 1 - barycentricCoord T 2 x = barycentricCoord T 1 x by linarith]
    conv_lhs => rw [← hbary]
    rw [h0, zero_smul, zero_add]
  · have h1 : barycentricCoord T 1 x = 0 := hx.1
    have h0 := hx.2 0 (by decide); have h2 := hx.2 2 (by decide)
    refine ⟨barycentricCoord T 2 x, ⟨h2, by linarith⟩, ?_⟩
    rw [show 1 - barycentricCoord T 2 x = barycentricCoord T 0 x by linarith]
    conv_lhs => rw [← hbary]
    rw [h1, zero_smul, add_zero]
  · have h2 : barycentricCoord T 2 x = 0 := hx.1
    have h0 := hx.2 0 (by decide); have h1 := hx.2 1 (by decide)
    refine ⟨barycentricCoord T 1 x, ⟨h1, by linarith⟩, ?_⟩
    rw [show 1 - barycentricCoord T 1 x = barycentricCoord T 0 x by linarith]
    conv_lhs => rw [← hbary]
    rw [h2, zero_smul, add_zero]

private lemma mem_Icc_cell_index {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin N, (i : ℝ) / N ≤ t ∧ t ≤ ((i : ℝ) + 1) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases h1 : t = 1
  · refine ⟨⟨N - 1, Nat.sub_lt hN one_pos⟩,
      by rw [h1, div_le_one hNpos]; exact_mod_cast Nat.sub_le N 1, ?_⟩
    have hval : (((⟨N - 1, Nat.sub_lt hN one_pos⟩ : Fin N) : ℕ) : ℝ) + 1 = N := by
      change ((N - 1 : ℕ) : ℝ) + 1 = N; rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
    rw [h1, hval, div_self hNpos.ne']
  · have hmul_nn : 0 ≤ t * N := mul_nonneg ht.1 hNpos.le
    have hmul_lt : t * N < N := by nlinarith [lt_of_le_of_ne ht.2 h1]
    exact ⟨⟨Nat.floor (t * N), by exact_mod_cast (Nat.floor_le hmul_nn).trans_lt hmul_lt⟩,
      (div_le_iff₀ hNpos).mpr (Nat.floor_le hmul_nn),
      (le_div_iff₀ hNpos).mpr (Nat.lt_floor_add_one (t * N)).le⟩

end GeometryAndSimplexHelpers

/-! ### 2. Conformity, Shape Regularity, and Quasi-Uniformity of `uniformTriMesh N hN` -/

section UniformTriMeshConforming

private def flipCoord0Equiv : Vec2 ≃ₗᵢ[ℝ] Vec2 where
  toLinearEquiv :=
    { toFun := fun x ↦ vec2 (-x 0) (x 1)
      invFun := fun x ↦ vec2 (-x 0) (x 1)
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, vec2_add, neg_add]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
  norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [norm_sq_eq_coord_sum]

private def flipCoord1Equiv : Vec2 ≃ₗᵢ[ℝ] Vec2 where
  toLinearEquiv :=
    { toFun := fun x ↦ vec2 (x 0) (-x 1)
      invFun := fun x ↦ vec2 (x 0) (-x 1)
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, vec2_add, neg_add]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
  norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [norm_sq_eq_coord_sum]

@[simp] private lemma flipCoord0_toLp (a b : ℝ) :
    flipCoord0Equiv (WithLp.toLp 2 ![a, b]) = vec2 (-a) b := rfl

@[simp] private lemma flipCoord1_toLp (a b : ℝ) :
    flipCoord1Equiv (WithLp.toLp 2 ![a, b]) = vec2 a (-b) := rfl

private lemma isShapeRegularSimplex_lowerTri {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    IsShapeRegularSimplex (lowerTri N hN i j) (2 + 2 * Real.sqrt 2) := by
  have hc : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hinv : (N : ℝ)⁻¹ = 1 / N := inv_eq_one_div (N : ℝ)
  have h0 : (reindexSimplex (lowerTri N hN i j) (Equiv.swap 0 1)).points 0 =
      gridPoint N (i + 1) j + (N : ℝ)⁻¹ • flipCoord0Equiv (refTriangle2D.points 0) := by
    change (lowerTri N hN i j).points 1 =
      gridPoint N (i + 1) j + (N : ℝ)⁻¹ • flipCoord0Equiv (refTriangle2D.points 0)
    rw [lowerTri_points_one, refTriangle2D_points_zero, flipCoord0_toLp, vec2_smul,
      gridPoint_def, vec2_add]
    congr 1 <;> simp
  have h1 : (reindexSimplex (lowerTri N hN i j) (Equiv.swap 0 1)).points 1 =
      gridPoint N (i + 1) j + (N : ℝ)⁻¹ • flipCoord0Equiv (refTriangle2D.points 1) := by
    change (lowerTri N hN i j).points 0 =
      gridPoint N (i + 1) j + (N : ℝ)⁻¹ • flipCoord0Equiv (refTriangle2D.points 1)
    rw [lowerTri_points_zero, refTriangle2D_points_one, flipCoord0_toLp, vec2_smul,
      gridPoint_def, gridPoint_def, vec2_add, hinv]
    congr 1
    · push_cast; ring
    · ring
  have h2 : (reindexSimplex (lowerTri N hN i j) (Equiv.swap 0 1)).points 2 =
      gridPoint N (i + 1) j + (N : ℝ)⁻¹ • flipCoord0Equiv (refTriangle2D.points 2) := by
    change (lowerTri N hN i j).points 2 =
      gridPoint N (i + 1) j + (N : ℝ)⁻¹ • flipCoord0Equiv (refTriangle2D.points 2)
    rw [lowerTri_points_two, refTriangle2D_points_two, flipCoord0_toLp, vec2_smul,
      gridPoint_def, gridPoint_def, vec2_add, hinv]
    congr 1
    · ring
    · push_cast; ring
  have hpts : ∀ k : Fin 3, (reindexSimplex (lowerTri N hN i j) (Equiv.swap 0 1)).points k =
      gridPoint N (i + 1) j + (N : ℝ)⁻¹ • flipCoord0Equiv (refTriangle2D.points k) :=
    fun k ↦ match k with | 0 => h0 | 1 => h1 | 2 => h2
  exact (isShapeRegularSimplex_iff_of_reindex (lowerTri N hN i j) (Equiv.swap 0 1)).mp
    ((isShapeRegularSimplex_iff_of_similarity hc hpts).mpr isShapeRegularSimplex_refTriangle2D)

private lemma isShapeRegularSimplex_upperTri {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    IsShapeRegularSimplex (upperTri N hN i j) (2 + 2 * Real.sqrt 2) := by
  have hc : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hinv : (N : ℝ)⁻¹ = 1 / N := inv_eq_one_div (N : ℝ)
  have h0 : (reindexSimplex (upperTri N hN i j) (Equiv.swap 0 2)).points 0 =
      gridPoint N i (j + 1) + (N : ℝ)⁻¹ • flipCoord1Equiv (refTriangle2D.points 0) := by
    change (upperTri N hN i j).points 2 =
      gridPoint N i (j + 1) + (N : ℝ)⁻¹ • flipCoord1Equiv (refTriangle2D.points 0)
    rw [upperTri_points_two, refTriangle2D_points_zero, flipCoord1_toLp, vec2_smul,
      gridPoint_def, vec2_add]
    congr 1 <;> simp
  have h1 : (reindexSimplex (upperTri N hN i j) (Equiv.swap 0 2)).points 1 =
      gridPoint N i (j + 1) + (N : ℝ)⁻¹ • flipCoord1Equiv (refTriangle2D.points 1) := by
    change (upperTri N hN i j).points 1 =
      gridPoint N i (j + 1) + (N : ℝ)⁻¹ • flipCoord1Equiv (refTriangle2D.points 1)
    rw [upperTri_points_one, refTriangle2D_points_one, flipCoord1_toLp, vec2_smul,
      gridPoint_def, gridPoint_def, vec2_add, hinv]
    congr 1
    · push_cast; ring
    · ring
  have h2 : (reindexSimplex (upperTri N hN i j) (Equiv.swap 0 2)).points 2 =
      gridPoint N i (j + 1) + (N : ℝ)⁻¹ • flipCoord1Equiv (refTriangle2D.points 2) := by
    change (upperTri N hN i j).points 0 =
      gridPoint N i (j + 1) + (N : ℝ)⁻¹ • flipCoord1Equiv (refTriangle2D.points 2)
    rw [upperTri_points_zero, refTriangle2D_points_two, flipCoord1_toLp, vec2_smul,
      gridPoint_def, gridPoint_def, vec2_add, hinv]
    congr 1
    · ring
    · push_cast; ring
  have hpts : ∀ k : Fin 3, (reindexSimplex (upperTri N hN i j) (Equiv.swap 0 2)).points k =
      gridPoint N i (j + 1) + (N : ℝ)⁻¹ • flipCoord1Equiv (refTriangle2D.points k) :=
    fun k ↦ match k with | 0 => h0 | 1 => h1 | 2 => h2
  exact (isShapeRegularSimplex_iff_of_reindex (upperTri N hN i j) (Equiv.swap 0 2)).mp
    ((isShapeRegularSimplex_iff_of_similarity hc hpts).mpr isShapeRegularSimplex_refTriangle2D)

/-- Exact mesh size `simplexMeshDiam (uniformTriMesh N hN) = Real.sqrt 2 / N` (`N ≥ 1`). -/
theorem simplexMeshDiam_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    simplexMeshDiam (uniformTriMesh N hN) = Real.sqrt 2 / N := by
  refine le_antisymm ?_ ?_
  · rw [simplexMeshDiam_le_iff (uniformTriMesh_nonempty N hN)]
    intro T hT
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
    · exact (diam_lowerTri_closedInterior N hN i j).le
    · exact (diam_upperTri_closedInterior N hN i j).le
  · rw [← diam_lowerTri_closedInterior N hN ⟨0, hN⟩ ⟨0, hN⟩]
    exact le_simplexMeshDiam (lowerTri_mem_uniformTriMesh hN ⟨0, hN⟩ ⟨0, hN⟩)

private lemma gridPoint_sub {N : ℕ} {a b : ℕ} :
    ((a : ℝ) / N) ≤ ((a : ℝ) + 1) / N ∧ ((b : ℝ) / N) ≤ ((b : ℝ) + 1) / N :=
  ⟨div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N),
   div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)⟩

private lemma segment_gridPoint_horiz_subset_edge {N : ℕ} (hN : 0 < N) (i : Fin N) (y : ℕ)
    (hy : y = 0 ∨ y = N) :
    segment ℝ (gridPoint N i y) (gridPoint N (i + 1) y) ⊆ unitSquareBoundary := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro x hx
  rw [segment_eq_image] at hx; rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have h0l : (0 : ℝ) ≤ (1 - t) * ((i : ℝ) / N) + t * (((i : ℝ) + 1) / N) := by
    have : 0 ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have : 0 ≤ ((i : ℝ) + 1) / N := div_nonneg (by positivity) hNpos.le
    nlinarith
  have h0u : (1 - t) * ((i : ℝ) / N) + t * (((i : ℝ) + 1) / N) ≤ 1 := by
    have hi1 : ((i : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast i.isLt)
    have hi0 : (i : ℝ) / N ≤ 1 :=
      (div_le_div_of_nonneg_right (by linarith) hNpos.le).trans hi1
    nlinarith
  have hx0 : ((1 - t) • gridPoint N i y + t • gridPoint N (i + 1) y) 0 =
      (1 - t) * ((i : ℝ) / N) + t * (((i : ℝ) + 1) / N) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_zero,
      Nat.cast_add, Nat.cast_one]
  have hx1 : ((1 - t) • gridPoint N i y + t • gridPoint N (i + 1) y) 1 = (y : ℝ) / N := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_one]; ring
  rw [unitSquareBoundary_eq_union]
  rcases hy with rfl | rfl
  · exact Or.inl (Or.inl (Or.inl ⟨⟨hx0 ▸ h0l, hx0 ▸ h0u⟩, by simp [hx1]⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨⟨hx0 ▸ h0l, hx0 ▸ h0u⟩,
      by simp [hx1, div_self hNpos.ne']⟩))

private lemma segment_gridPoint_vert_subset_edge {N : ℕ} (hN : 0 < N) (xCoord : ℕ)
    (hxC : xCoord = 0 ∨ xCoord = N) (j : Fin N) :
    segment ℝ (gridPoint N xCoord j) (gridPoint N xCoord (j + 1)) ⊆ unitSquareBoundary := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro x hx
  rw [segment_eq_image] at hx; rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have h1l : (0 : ℝ) ≤ (1 - t) * ((j : ℝ) / N) + t * (((j : ℝ) + 1) / N) := by
    have : 0 ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have : 0 ≤ ((j : ℝ) + 1) / N := div_nonneg (by positivity) hNpos.le
    nlinarith
  have h1u : (1 - t) * ((j : ℝ) / N) + t * (((j : ℝ) + 1) / N) ≤ 1 := by
    have hj1 : ((j : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast j.isLt)
    have hj0 : (j : ℝ) / N ≤ 1 :=
      (div_le_div_of_nonneg_right (by linarith) hNpos.le).trans hj1
    nlinarith
  have hx0 : ((1 - t) • gridPoint N xCoord j + t • gridPoint N xCoord (j + 1)) 0 =
      (xCoord : ℝ) / N := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_zero]; ring
  have hx1 : ((1 - t) • gridPoint N xCoord j + t • gridPoint N xCoord (j + 1)) 1 =
      (1 - t) * ((j : ℝ) / N) + t * (((j : ℝ) + 1) / N) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_one,
      Nat.cast_add, Nat.cast_one]
  rw [unitSquareBoundary_eq_union]
  rcases hxC with rfl | rfl
  · exact Or.inl (Or.inr ⟨by simp [hx0], ⟨hx1 ▸ h1l, hx1 ▸ h1u⟩⟩)
  · exact Or.inr ⟨by simp [hx0, div_self hNpos.ne'], ⟨hx1 ▸ h1l, hx1 ▸ h1u⟩⟩

private lemma openSegment_coords_mem_unitSquareOpen {a₀ b₀ a₁ b₁ t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hx0l : 0 < a₀ ∨ 0 < b₀) (hx0nn : 0 ≤ a₀ ∧ 0 ≤ b₀)
    (hx0u : a₀ < 1 ∨ b₀ < 1) (hx0le : a₀ ≤ 1 ∧ b₀ ≤ 1)
    (hx1l : 0 < a₁ ∨ 0 < b₁) (hx1nn : 0 ≤ a₁ ∧ 0 ≤ b₁)
    (hx1u : a₁ < 1 ∨ b₁ < 1) (hx1le : a₁ ≤ 1 ∧ b₁ ≤ 1)
    {x : Vec2} (hx : x = (1 - t) • vec2 a₀ a₁ + t • vec2 b₀ b₁) :
    x ∈ unitSquareOpen := by
  rw [hx, mem_unitSquareOpen_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases hx0l with ha | hb <;> nlinarith
  · rcases hx0u with ha | hb <;> nlinarith
  · rcases hx1l with ha | hb <;> nlinarith
  · rcases hx1u with ha | hb <;> nlinarith

private lemma grid_openSegment_bounds {N : ℕ} (hN : 0 < N) (k : Fin N) :
    (0 ≤ (k : ℝ) / N ∧ 0 ≤ ((k : ℝ) + 1) / N) ∧
    (0 < ((k : ℝ) + 1) / N) ∧
    ((k : ℝ) / N ≤ 1 ∧ ((k : ℝ) + 1) / N ≤ 1) ∧
    ((k : ℝ) / N < 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle : (k : ℝ) < N := by exact_mod_cast k.isLt
  have hk1 : ((k : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast k.isLt)
  exact ⟨⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, by positivity⟩,
    by positivity,
    ⟨(div_le_div_of_nonneg_right (by linarith) hNpos.le).trans hk1, hk1⟩,
    (div_lt_one hNpos).mpr hle⟩

private lemma grid_interior_coord_bounds {N : ℕ} (hN : 0 < N) {m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    0 < (m : ℝ) / N ∧ (m : ℝ) / N < 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨div_pos (Nat.cast_pos.mpr hm0) hNpos,
    (div_lt_one hNpos).mpr (by exact_mod_cast hmN)⟩

private lemma mem_segment_horiz_Icc {N : ℕ} (hN : 0 < N) (i : Fin N) (y : ℕ) {x : Vec2}
    (h0l : (i : ℝ) / N ≤ x 0) (h0u : x 0 ≤ ((i : ℝ) + 1) / N) (h1 : x 1 = (y : ℝ) / N) :
    x ∈ segment ℝ (gridPoint N i y) (gridPoint N (i + 1) y) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let t : ℝ := N * (x 0 - (i : ℝ) / N)
  have ht0 : 0 ≤ t := mul_nonneg hNpos.le (by linarith)
  have ht1 : t ≤ 1 := by
    have : x 0 - (i : ℝ) / N ≤ 1 / N := by linarith [add_div (i : ℝ) 1 N]
    exact (mul_le_mul_of_nonneg_left this hNpos.le).trans (by rw [mul_one_div_cancel hNpos.ne'])
  rw [segment_eq_image]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_zero,
      Nat.cast_add, Nat.cast_one, t]
    field_simp [hNpos.ne']; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_one, h1]; ring

private lemma mem_segment_vert_Icc {N : ℕ} (hN : 0 < N) (xCoord : ℕ) (j : Fin N) {x : Vec2}
    (h0 : x 0 = (xCoord : ℝ) / N) (h1l : (j : ℝ) / N ≤ x 1) (h1u : x 1 ≤ ((j : ℝ) + 1) / N) :
    x ∈ segment ℝ (gridPoint N xCoord j) (gridPoint N xCoord (j + 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let t : ℝ := N * (x 1 - (j : ℝ) / N)
  have ht0 : 0 ≤ t := mul_nonneg hNpos.le (by linarith)
  have ht1 : t ≤ 1 := by
    have : x 1 - (j : ℝ) / N ≤ 1 / N := by linarith [add_div (j : ℝ) 1 N]
    exact (mul_le_mul_of_nonneg_left this hNpos.le).trans (by rw [mul_one_div_cancel hNpos.ne'])
  rw [segment_eq_image]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_zero, h0]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_one,
      Nat.cast_add, Nat.cast_one, t]
    field_simp [hNpos.ne']; ring

/-- **Conformity theorem**: for every `N ≥ 1`, `uniformTriMesh N hN` is a
`(2 + 2 * √2, 1)`-conforming, shape-regular, quasi-uniform simplicial mesh of `(0, 1)²`. -/
theorem isConformingMesh_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    IsConformingMesh unitSquareOpen (uniformTriMesh N hN) (2 + 2 * Real.sqrt 2) 1 where
  isOpen := isOpen_unitSquareOpen
  nonempty := uniformTriMesh_nonempty N hN
  one_le_Q := le_rfl
  iUnion_closedInterior := (isConformingTriangulation2D_uniformTriMesh N hN).1
  interior_subset := @fun T hT ↦ by
    rw [← interior_closure_unitSquareOpen]
    exact interior_mono fun _ hx ↦
      (isConformingTriangulation2D_uniformTriMesh N hN).1 ▸ mem_biUnion hT hx
  interior_closure := interior_closure_unitSquareOpen
  disjoint_interior := @fun T₁ h₁ T₂ h₂ hne ↦
    (isConformingTriangulation2D_uniformTriMesh N hN).2.1 T₁ h₁ T₂ h₂ hne
  isShapeRegularSimplex hT := by
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
    · exact isShapeRegularSimplex_lowerTri hN i j
    · exact isShapeRegularSimplex_upperTri hN i j
  simplexMeshDiam_le_mul_diam hT := by
    rw [one_mul, simplexMeshDiam_uniformTriMesh N hN]
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
    · rw [diam_lowerTri_closedInterior]
    · rw [diam_upperTri_closedInterior]
  frontier_eq := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    change unitSquareBoundary = _
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [unitSquareBoundary_eq_union] at hx
      rcases hx with ((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩
      · obtain ⟨i, hi0, hi1⟩ := mem_Icc_cell_index hN h0
        refine mem_iUnion₂.mpr ⟨lowerTri N hN i ⟨0, hN⟩,
          lowerTri_mem_uniformTriMesh hN i ⟨0, hN⟩, mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩
        · rw [(simplexFace_triangle_eq_segment _).2.2]
          exact segment_gridPoint_horiz_subset_edge hN i 0 (Or.inl rfl)
        · rw [(simplexFace_triangle_eq_segment _).2.2]
          exact mem_segment_horiz_Icc hN i 0 hi0 hi1 (by simp [h1])
      · obtain ⟨i, hi0, hi1⟩ := mem_Icc_cell_index hN h0
        let jlast : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩
        have hjval : (jlast : ℕ) + 1 = N := Nat.sub_add_cancel hN
        have hjdiv : (((jlast : ℕ) : ℝ) + 1) / N = 1 := by
          have : ((jlast : ℕ) : ℝ) + 1 = N := by exact_mod_cast hjval
          rw [this, div_self hNpos.ne']
        refine mem_iUnion₂.mpr ⟨upperTri N hN i jlast,
          upperTri_mem_uniformTriMesh hN i jlast, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩
        · rw [(simplexFace_triangle_eq_segment _).1]
          simp only [upperTri_points_one, upperTri_points_two, hjval, segment_symm]
          exact segment_gridPoint_horiz_subset_edge hN i N (Or.inr rfl)
        · rw [(simplexFace_triangle_eq_segment _).1]
          simp only [upperTri_points_one, upperTri_points_two, hjval, segment_symm]
          exact mem_segment_horiz_Icc hN i N hi0 hi1 (by rw [h1, div_self hNpos.ne'])
      · obtain ⟨j, hj0, hj1⟩ := mem_Icc_cell_index hN h1
        refine mem_iUnion₂.mpr ⟨upperTri N hN ⟨0, hN⟩ j,
          upperTri_mem_uniformTriMesh hN ⟨0, hN⟩ j, mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩
        · rw [(simplexFace_triangle_eq_segment _).2.1]
          exact segment_gridPoint_vert_subset_edge hN 0 (Or.inl rfl) j
        · rw [(simplexFace_triangle_eq_segment _).2.1]
          exact mem_segment_vert_Icc hN 0 j (by simp [h0]) hj0 hj1
      · obtain ⟨j, hj0, hj1⟩ := mem_Icc_cell_index hN h1
        let ilast : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩
        have hival : (ilast : ℕ) + 1 = N := Nat.sub_add_cancel hN
        refine mem_iUnion₂.mpr ⟨lowerTri N hN ilast j,
          lowerTri_mem_uniformTriMesh hN ilast j, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩
        · rw [(simplexFace_triangle_eq_segment _).1]
          simp only [lowerTri_points_one, lowerTri_points_two, hival]
          exact segment_gridPoint_vert_subset_edge hN N (Or.inr rfl) j
        · rw [(simplexFace_triangle_eq_segment _).1]
          simp only [lowerTri_points_one, lowerTri_points_two, hival]
          exact mem_segment_vert_Icc hN N j (by rw [h0, div_self hNpos.ne']) hj0 hj1
    · simp only [mem_iUnion, exists_prop] at hx
      rcases hx with ⟨_, _, _, hsub, hmem⟩
      exact hsub hmem
  facet_dichotomy hT k := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hdisj := (isConformingTriangulation2D_uniformTriMesh N hN).2.1
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
    · rcases hk_cases with rfl | rfl | rfl
      · by_cases hi : i.val + 1 = N
        · refine Or.inl ?_
          rw [(simplexFace_triangle_eq_segment _).1]
          simp only [lowerTri_points_one, lowerTri_points_two, hi]
          exact segment_gridPoint_vert_subset_edge hN N (Or.inr rfl) j
        · have hi_lt : i.val + 1 < N := lt_of_le_of_ne i.isLt hi
          let i' : Fin N := ⟨i.val + 1, hi_lt⟩
          have hT' : upperTri N hN i' j ∈ uniformTriMesh N hN :=
            upperTri_mem_uniformTriMesh hN i' j
          have hface : simplexFace (lowerTri N hN i j) 0 = simplexFace (upperTri N hN i' j) 1 := by
            rw [(simplexFace_triangle_eq_segment _).1, (simplexFace_triangle_eq_segment _).2.1]
            rfl
          have hne : lowerTri N hN i j ≠ upperTri N hN i' j := fun h ↦ by
            have h0 := congrArg (fun S : Affine.Triangle ℝ Vec2 ↦ (S.points 0) 0) h
            simp only [lowerTri_points_zero, upperTri_points_zero, gridPoint_zero] at h0
            have := (div_left_inj₀ hNpos.ne').mp h0
            have hnat : (i : ℕ) = i' := Nat.cast_injective this
            simp [i'] at hnat
          refine Or.inr ⟨fun x hx ↦ ?_, upperTri N hN i' j, hT', 1, hface,
            simplexOutwardNormal_eq_neg_of_simplexFace_eq
              (hdisj _ hT' _ (lowerTri_mem_uniformTriMesh hN i j) hne.symm) hface.symm⟩
          obtain ⟨t, ht, hxt⟩ := openSimplexFace_triangle_exists_param _ 0 hx
          have hjb := grid_openSegment_bounds hN j
          have hib := grid_interior_coord_bounds hN (by omega : 0 < i.val + 1) hi_lt
          exact openSegment_coords_mem_unitSquareOpen ht.1 ht.2
            (Or.inl (by simpa using hib.1)) ⟨by simpa using hib.1.le, by simpa using hib.1.le⟩
            (Or.inl (by simpa using hib.2)) ⟨by simpa using hib.2.le, by simpa using hib.2.le⟩
            (Or.inr hjb.2.1) hjb.1 (Or.inl hjb.2.2.2) hjb.2.2.1 (by
              simpa [lowerTri_points_one, lowerTri_points_two, gridPoint_def] using hxt)
      · have hT' : upperTri N hN i j ∈ uniformTriMesh N hN :=
          upperTri_mem_uniformTriMesh hN i j
        have hface : simplexFace (lowerTri N hN i j) 1 = simplexFace (upperTri N hN i j) 2 := by
          rw [(simplexFace_triangle_eq_segment _).2.1, (simplexFace_triangle_eq_segment _).2.2]
          rfl
        have hne : lowerTri N hN i j ≠ upperTri N hN i j := fun h ↦ by
          have h1 := congrArg (fun S : Affine.Triangle ℝ Vec2 ↦ (S.points 1) 1) h
          simp only [lowerTri_points_one, upperTri_points_one, gridPoint_one, Nat.cast_add,
            Nat.cast_one] at h1
          linarith [(div_left_inj₀ hNpos.ne').mp h1]
        refine Or.inr ⟨fun x hx ↦ ?_, upperTri N hN i j, hT', 2, hface,
          simplexOutwardNormal_eq_neg_of_simplexFace_eq
            (hdisj _ hT' _ (lowerTri_mem_uniformTriMesh hN i j) hne.symm) hface.symm⟩
        obtain ⟨t, ht, hxt⟩ := openSimplexFace_triangle_exists_param _ 1 hx
        have hib := grid_openSegment_bounds hN i; have hjb := grid_openSegment_bounds hN j
        exact openSegment_coords_mem_unitSquareOpen ht.1 ht.2
          (Or.inr hib.2.1) hib.1 (Or.inl hib.2.2.2) hib.2.2.1
          (Or.inr hjb.2.1) hjb.1 (Or.inl hjb.2.2.2) hjb.2.2.1 (by
            simpa [lowerTri_points_zero, lowerTri_points_two, gridPoint_def] using hxt)
      · by_cases hj : j.val = 0
        · refine Or.inl ?_
          rw [(simplexFace_triangle_eq_segment _).2.2]
          simp only [lowerTri_points_zero, lowerTri_points_one, hj]
          exact segment_gridPoint_horiz_subset_edge hN i 0 (Or.inl rfl)
        · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
          let j' : Fin N := ⟨j.val - 1, by omega⟩
          have hj' : j'.val + 1 = j.val := Nat.sub_add_cancel hj_pos
          have hT' : upperTri N hN i j' ∈ uniformTriMesh N hN :=
            upperTri_mem_uniformTriMesh hN i j'
          have hface : simplexFace (lowerTri N hN i j) 2 = simplexFace (upperTri N hN i j') 0 := by
            rw [(simplexFace_triangle_eq_segment _).2.2, (simplexFace_triangle_eq_segment _).1]
            simp only [lowerTri_points_zero, lowerTri_points_one, upperTri_points_one,
              upperTri_points_two, hj', segment_symm]
          have hne : lowerTri N hN i j ≠ upperTri N hN i j' := fun h ↦ by
            have h0 := congrArg (fun S : Affine.Triangle ℝ Vec2 ↦ (S.points 0) 1) h
            simp only [lowerTri_points_zero, upperTri_points_zero, gridPoint_one] at h0
            have : (j : ℕ) = j' := Nat.cast_injective ((div_left_inj₀ hNpos.ne').mp h0)
            omega
          refine Or.inr ⟨fun x hx ↦ ?_, upperTri N hN i j', hT', 0, hface,
            simplexOutwardNormal_eq_neg_of_simplexFace_eq
              (hdisj _ hT' _ (lowerTri_mem_uniformTriMesh hN i j) hne.symm) hface.symm⟩
          obtain ⟨t, ht, hxt⟩ := openSimplexFace_triangle_exists_param _ 2 hx
          have hib := grid_openSegment_bounds hN i
          have hjb := grid_interior_coord_bounds hN hj_pos j.isLt
          exact openSegment_coords_mem_unitSquareOpen ht.1 ht.2
            (Or.inr hib.2.1) hib.1 (Or.inl hib.2.2.2) hib.2.2.1
            (Or.inl hjb.1) ⟨hjb.1.le, hjb.1.le⟩ (Or.inl hjb.2) ⟨hjb.2.le, hjb.2.le⟩ (by
              simpa [lowerTri_points_zero, lowerTri_points_one, gridPoint_def] using hxt)
    · rcases hk_cases with rfl | rfl | rfl
      · by_cases hj : j.val + 1 = N
        · refine Or.inl ?_
          rw [(simplexFace_triangle_eq_segment _).1]
          simp only [upperTri_points_one, upperTri_points_two, hj, segment_symm]
          exact segment_gridPoint_horiz_subset_edge hN i N (Or.inr rfl)
        · have hj_lt : j.val + 1 < N := lt_of_le_of_ne j.isLt hj
          let j' : Fin N := ⟨j.val + 1, hj_lt⟩
          have hT' : lowerTri N hN i j' ∈ uniformTriMesh N hN :=
            lowerTri_mem_uniformTriMesh hN i j'
          have hface : simplexFace (upperTri N hN i j) 0 = simplexFace (lowerTri N hN i j') 2 := by
            rw [(simplexFace_triangle_eq_segment _).1, (simplexFace_triangle_eq_segment _).2.2]
            simp only [upperTri_points_one, upperTri_points_two, lowerTri_points_zero,
              lowerTri_points_one, j', segment_symm]
          have hne : upperTri N hN i j ≠ lowerTri N hN i j' := fun h ↦ by
            have h0 := congrArg (fun S : Affine.Triangle ℝ Vec2 ↦ (S.points 0) 1) h
            simp only [upperTri_points_zero, lowerTri_points_zero, gridPoint_one] at h0
            have : (j : ℕ) = j' := Nat.cast_injective ((div_left_inj₀ hNpos.ne').mp h0)
            simp [j'] at this
          refine Or.inr ⟨fun x hx ↦ ?_, lowerTri N hN i j', hT', 2, hface,
            simplexOutwardNormal_eq_neg_of_simplexFace_eq
              (hdisj _ hT' _ (upperTri_mem_uniformTriMesh hN i j) hne.symm) hface.symm⟩
          obtain ⟨t, ht, hxt⟩ := openSimplexFace_triangle_exists_param _ 0 hx
          have hib := grid_openSegment_bounds hN i
          have hjb := grid_interior_coord_bounds hN (by omega : 0 < j.val + 1) hj_lt
          exact openSegment_coords_mem_unitSquareOpen ht.1 ht.2
            (Or.inl hib.2.1) ⟨hib.1.2, hib.1.1⟩ (Or.inr hib.2.2.2) ⟨hib.2.2.1.2, hib.2.2.1.1⟩
            (Or.inl (by simpa using hjb.1)) ⟨by simpa using hjb.1.le, by simpa using hjb.1.le⟩
            (Or.inl (by simpa using hjb.2)) ⟨by simpa using hjb.2.le, by simpa using hjb.2.le⟩ (by
              simpa [upperTri_points_one, upperTri_points_two, gridPoint_def,
                Nat.cast_add, Nat.cast_one] using hxt)
      · by_cases hi : i.val = 0
        · refine Or.inl ?_
          rw [(simplexFace_triangle_eq_segment _).2.1]
          simp only [upperTri_points_zero, upperTri_points_two, hi]
          exact segment_gridPoint_vert_subset_edge hN 0 (Or.inl rfl) j
        · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi
          let i' : Fin N := ⟨i.val - 1, by omega⟩
          have hi' : i'.val + 1 = i.val := Nat.sub_add_cancel hi_pos
          have hT' : lowerTri N hN i' j ∈ uniformTriMesh N hN :=
            lowerTri_mem_uniformTriMesh hN i' j
          have hface : simplexFace (upperTri N hN i j) 1 = simplexFace (lowerTri N hN i' j) 0 := by
            rw [(simplexFace_triangle_eq_segment _).2.1, (simplexFace_triangle_eq_segment _).1]
            simp only [upperTri_points_zero, upperTri_points_two, lowerTri_points_one,
              lowerTri_points_two, hi']
          have hne : upperTri N hN i j ≠ lowerTri N hN i' j := fun h ↦ by
            have h0 := congrArg (fun S : Affine.Triangle ℝ Vec2 ↦ (S.points 0) 0) h
            simp only [upperTri_points_zero, lowerTri_points_zero, gridPoint_zero] at h0
            have : (i : ℕ) = i' := Nat.cast_injective ((div_left_inj₀ hNpos.ne').mp h0)
            omega
          refine Or.inr ⟨fun x hx ↦ ?_, lowerTri N hN i' j, hT', 0, hface,
            simplexOutwardNormal_eq_neg_of_simplexFace_eq
              (hdisj _ hT' _ (upperTri_mem_uniformTriMesh hN i j) hne.symm) hface.symm⟩
          obtain ⟨t, ht, hxt⟩ := openSimplexFace_triangle_exists_param _ 1 hx
          have hjb := grid_openSegment_bounds hN j
          have hib := grid_interior_coord_bounds hN hi_pos i.isLt
          exact openSegment_coords_mem_unitSquareOpen ht.1 ht.2
            (Or.inl hib.1) ⟨hib.1.le, hib.1.le⟩ (Or.inl hib.2) ⟨hib.2.le, hib.2.le⟩
            (Or.inr hjb.2.1) hjb.1 (Or.inl hjb.2.2.2) hjb.2.2.1 (by
              simpa [upperTri_points_zero, upperTri_points_two, gridPoint_def] using hxt)
      · have hT' : lowerTri N hN i j ∈ uniformTriMesh N hN :=
          lowerTri_mem_uniformTriMesh hN i j
        have hface : simplexFace (upperTri N hN i j) 2 = simplexFace (lowerTri N hN i j) 1 := by
          rw [(simplexFace_triangle_eq_segment _).2.2, (simplexFace_triangle_eq_segment _).2.1]
          rfl
        have hne : upperTri N hN i j ≠ lowerTri N hN i j := fun h ↦ by
          have h1 := congrArg (fun S : Affine.Triangle ℝ Vec2 ↦ (S.points 1) 1) h
          simp only [upperTri_points_one, lowerTri_points_one, gridPoint_one, Nat.cast_add,
            Nat.cast_one] at h1
          linarith [(div_left_inj₀ hNpos.ne').mp h1]
        refine Or.inr ⟨fun x hx ↦ ?_, lowerTri N hN i j, hT', 1, hface,
          simplexOutwardNormal_eq_neg_of_simplexFace_eq
            (hdisj _ hT' _ (upperTri_mem_uniformTriMesh hN i j) hne.symm) hface.symm⟩
        obtain ⟨t, ht, hxt⟩ := openSimplexFace_triangle_exists_param _ 2 hx
        have hib := grid_openSegment_bounds hN i; have hjb := grid_openSegment_bounds hN j
        exact openSegment_coords_mem_unitSquareOpen ht.1 ht.2
          (Or.inr hib.2.1) hib.1 (Or.inl hib.2.2.2) hib.2.2.1
          (Or.inr hjb.2.1) hjb.1 (Or.inl hjb.2.2.2) hjb.2.2.1 (by
            simpa [upperTri_points_zero, upperTri_points_one, gridPoint_def] using hxt)

end UniformTriMeshConforming

/-! ### 3. Concrete Non-Degenerate Courant Hat and Zero-Mean Pressure Witnesses -/

section UnitSquareWitnesses

private lemma affineFun_mem_polyFunSubmodule {k : ℕ} (hk : 1 ≤ k) (a b c : ℝ) :
    (fun x : Vec2 ↦ a + b * x 0 + c * x 1) ∈ Module.polyFunSubmodule Vec2 k := by
  let P : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨P, ?_, fun x ↦ by simp [P]⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  have h1 : MvPolynomial.totalDegree
      (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ≤
      max (MvPolynomial.totalDegree (MvPolynomial.C a : MvPolynomial (Fin 2) ℝ))
        (MvPolynomial.totalDegree
          (MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)) :=
    MvPolynomial.totalDegree_add _ _
  have h2 : MvPolynomial.totalDegree
      (MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ≤
      MvPolynomial.totalDegree (MvPolynomial.C b : MvPolynomial (Fin 2) ℝ) +
        MvPolynomial.totalDegree (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) :=
    MvPolynomial.totalDegree_mul _ _
  have h3 : MvPolynomial.totalDegree
      (MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ≤
      MvPolynomial.totalDegree (MvPolynomial.C c : MvPolynomial (Fin 2) ℝ) +
        MvPolynomial.totalDegree (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) :=
    MvPolynomial.totalDegree_mul _ _
  have h4 := MvPolynomial.totalDegree_add
    (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)
    (MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ)
  have hx0 : MvPolynomial.totalDegree (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ≤ 1 :=
    (MvPolynomial.totalDegree_X (0 : Fin 2)).le
  have hx1 : MvPolynomial.totalDegree (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ≤ 1 :=
    (MvPolynomial.totalDegree_X (1 : Fin 2)).le
  simp only [MvPolynomial.totalDegree_C, zero_add] at h1 h2 h3
  exact h4.trans (max_le (h1.trans (max_le (Nat.zero_le _) (h2.trans hx0))) (h3.trans hx1)) |>.trans
    hk

/-- Central Courant nodal hat function `φ_{(1/2, 1/2)}` on the `2 × 2` uniform unit-square mesh
. -/
def courantHatUnitSquare2Fun (x : Vec2) : ℝ :=
  max 0 (min (min (2 * x 0) (2 * x 1))
    (min (min (2 - 2 * x 0) (2 - 2 * x 1))
      (min (1 - 2 * x 0 + 2 * x 1) (1 + 2 * x 0 - 2 * x 1))))

theorem courantHatUnitSquare2Fun_def (x : Vec2) :
    courantHatUnitSquare2Fun x =
      max 0 (min (min (2 * x 0) (2 * x 1))
        (min (min (2 - 2 * x 0) (2 - 2 * x 1))
          (min (1 - 2 * x 0 + 2 * x 1) (1 + 2 * x 0 - 2 * x 1)))) := rfl

theorem continuous_courantHatUnitSquare2Fun : Continuous courantHatUnitSquare2Fun := by
  have c0 : Continuous (fun x : Vec2 ↦ x 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
  have c1 : Continuous (fun x : Vec2 ↦ x 1) := PiLp.continuous_apply 2 _ (1 : Fin 2)
  refine continuous_const.max ?_
  refine ((continuous_const.mul c0).min (continuous_const.mul c1)).min ?_
  refine ((continuous_const.sub (continuous_const.mul c0)).min
      (continuous_const.sub (continuous_const.mul c1))).min ?_
  exact (((continuous_const.sub (continuous_const.mul c0)).add (continuous_const.mul c1)).min
    ((continuous_const.add (continuous_const.mul c0)).sub (continuous_const.mul c1)))

private lemma courantHat_lower00
    {x : Vec2} (hx : x ∈ (lowerTri 2 (by norm_num) 0 0).closedInterior) :
    courantHatUnitSquare2Fun x = 2 * x 1 := by
  obtain ⟨hx0l, hx0u, hx1l, hx1u, hdiag⟩ :=
    (mem_lowerTri_closedInterior_iff (by norm_num) 0 0 x).mp hx
  norm_num at hx0l hx0u hx1l hx1u hdiag
  rw [courantHatUnitSquare2Fun_def]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma courantHat_upper00
    {x : Vec2} (hx : x ∈ (upperTri 2 (by norm_num) 0 0).closedInterior) :
    courantHatUnitSquare2Fun x = 2 * x 0 := by
  obtain ⟨hx0l, hx0u, hx1l, hx1u, hdiag⟩ :=
    (mem_upperTri_closedInterior_iff (by norm_num) 0 0 x).mp hx
  norm_num at hx0l hx0u hx1l hx1u hdiag
  rw [courantHatUnitSquare2Fun_def]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma courantHat_lower10
    {x : Vec2} (hx : x ∈ (lowerTri 2 (by norm_num) 1 0).closedInterior) :
    courantHatUnitSquare2Fun x = 0 := by
  obtain ⟨hx0l, hx0u, hx1l, hx1u, hdiag⟩ :=
    (mem_lowerTri_closedInterior_iff (by norm_num) 1 0 x).mp hx
  norm_num at hx0l hx0u hx1l hx1u hdiag
  rw [courantHatUnitSquare2Fun_def]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma courantHat_upper10
    {x : Vec2} (hx : x ∈ (upperTri 2 (by norm_num) 1 0).closedInterior) :
    courantHatUnitSquare2Fun x = 1 - 2 * x 0 + 2 * x 1 := by
  obtain ⟨hx0l, hx0u, hx1l, hx1u, hdiag⟩ :=
    (mem_upperTri_closedInterior_iff (by norm_num) 1 0 x).mp hx
  norm_num at hx0l hx0u hx1l hx1u hdiag
  rw [courantHatUnitSquare2Fun_def]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma courantHat_lower01
    {x : Vec2} (hx : x ∈ (lowerTri 2 (by norm_num) 0 1).closedInterior) :
    courantHatUnitSquare2Fun x = 1 + 2 * x 0 - 2 * x 1 := by
  obtain ⟨hx0l, hx0u, hx1l, hx1u, hdiag⟩ :=
    (mem_lowerTri_closedInterior_iff (by norm_num) 0 1 x).mp hx
  norm_num at hx0l hx0u hx1l hx1u hdiag
  rw [courantHatUnitSquare2Fun_def]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma courantHat_upper01
    {x : Vec2} (hx : x ∈ (upperTri 2 (by norm_num) 0 1).closedInterior) :
    courantHatUnitSquare2Fun x = 0 := by
  obtain ⟨hx0l, hx0u, hx1l, hx1u, hdiag⟩ :=
    (mem_upperTri_closedInterior_iff (by norm_num) 0 1 x).mp hx
  norm_num at hx0l hx0u hx1l hx1u hdiag
  rw [courantHatUnitSquare2Fun_def]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma courantHat_lower11
    {x : Vec2} (hx : x ∈ (lowerTri 2 (by norm_num) 1 1).closedInterior) :
    courantHatUnitSquare2Fun x = 2 - 2 * x 0 := by
  obtain ⟨hx0l, hx0u, hx1l, hx1u, hdiag⟩ :=
    (mem_lowerTri_closedInterior_iff (by norm_num) 1 1 x).mp hx
  norm_num at hx0l hx0u hx1l hx1u hdiag
  rw [courantHatUnitSquare2Fun_def]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma courantHat_upper11
    {x : Vec2} (hx : x ∈ (upperTri 2 (by norm_num) 1 1).closedInterior) :
    courantHatUnitSquare2Fun x = 2 - 2 * x 1 := by
  obtain ⟨hx0l, hx0u, hx1l, hx1u, hdiag⟩ :=
    (mem_upperTri_closedInterior_iff (by norm_num) 1 1 x).mp hx
  norm_num at hx0l hx0u hx1l hx1u hdiag
  rw [courantHatUnitSquare2Fun_def]
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Membership of `courantHatUnitSquare2Fun` in `lagrangeSimplexSubmodule` of any degree `k ≥ 1`. -/
theorem courantHatUnitSquare2_mem_lagrange (k : ℕ) (hk : 1 ≤ k) :
    courantHatUnitSquare2Fun ∈
      lagrangeSimplexSubmodule unitSquareOpen (uniformTriMesh 2 (by norm_num)) k := by
  refine ⟨continuous_courantHatUnitSquare2Fun.continuousOn, fun T hT ↦ ?_⟩
  obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff (by norm_num)).mp hT
  · fin_cases i <;> fin_cases j
    · exact ⟨fun x ↦ 0 + 0 * x 0 + 2 * x 1, affineFun_mem_polyFunSubmodule hk 0 0 2,
        fun x hx ↦ (courantHat_lower00 hx).trans (by ring)⟩
    · exact ⟨fun x ↦ 1 + 2 * x 0 + (-2) * x 1, affineFun_mem_polyFunSubmodule hk 1 2 (-2),
        fun x hx ↦ (courantHat_lower01 hx).trans (by ring)⟩
    · exact ⟨fun x ↦ 0 + 0 * x 0 + 0 * x 1, affineFun_mem_polyFunSubmodule hk 0 0 0,
        fun x hx ↦ (courantHat_lower10 hx).trans (by ring)⟩
    · exact ⟨fun x ↦ 2 + (-2) * x 0 + 0 * x 1, affineFun_mem_polyFunSubmodule hk 2 (-2) 0,
        fun x hx ↦ (courantHat_lower11 hx).trans (by ring)⟩
  · fin_cases i <;> fin_cases j
    · exact ⟨fun x ↦ 0 + 2 * x 0 + 0 * x 1, affineFun_mem_polyFunSubmodule hk 0 2 0,
        fun x hx ↦ (courantHat_upper00 hx).trans (by ring)⟩
    · exact ⟨fun x ↦ 0 + 0 * x 0 + 0 * x 1, affineFun_mem_polyFunSubmodule hk 0 0 0,
        fun x hx ↦ (courantHat_upper01 hx).trans (by ring)⟩
    · exact ⟨fun x ↦ 1 + (-2) * x 0 + 2 * x 1, affineFun_mem_polyFunSubmodule hk 1 (-2) 2,
        fun x hx ↦ (courantHat_upper10 hx).trans (by ring)⟩
    · exact ⟨fun x ↦ 2 + 0 * x 0 + (-2) * x 1, affineFun_mem_polyFunSubmodule hk 2 0 (-2),
        fun x hx ↦ (courantHat_upper11 hx).trans (by ring)⟩

/-- Scalar Courant nodal hat finite element function on `(unitSquareOpen, uniformTriMesh 2)` for
every polynomial degree `k ≥ 1`. -/
def courantHatScalarFE (k : ℕ) (hk : 1 ≤ k) :
    ConformingScalarFE (isConformingMesh_uniformTriMesh 2 (by norm_num)) k :=
  toConformingScalarFE (isConformingMesh_uniformTriMesh 2 (by norm_num))
    ⟨courantHatUnitSquare2Fun, courantHatUnitSquare2_mem_lagrange k hk⟩

theorem courantHatScalarFE_apply_of_mem_closure (k : ℕ) (hk : 1 ≤ k) {x : Vec2}
    (hx : x ∈ closure unitSquareOpen) :
    courantHatScalarFE k hk x = courantHatUnitSquare2Fun x :=
  toConformingScalarFE_apply_of_mem_closure _ _ hx

theorem courantHatScalarFE_one_half (k : ℕ) (hk : 1 ≤ k) :
    courantHatScalarFE k hk (vec2 (1 / 2) (1 / 2)) = 1 := by
  have hmem : vec2 (1 / 2 : ℝ) (1 / 2) ∈ closure unitSquareOpen := by
    rw [closure_unitSquareOpen, mem_unitSquareClosed_iff]
    norm_num
  rw [courantHatScalarFE_apply_of_mem_closure k hk hmem]
  simp only [courantHatUnitSquare2Fun_def, vec2_zero, vec2_one]
  norm_num

theorem courantHatScalarFE_eq_zero_on_frontier (k : ℕ) (hk : 1 ≤ k) {x : Vec2}
    (hx : x ∈ frontier unitSquareOpen) : courantHatScalarFE k hk x = 0 := by
  have hcl : x ∈ closure unitSquareOpen := frontier_subset_closure hx
  rw [courantHatScalarFE, toConformingScalarFE_apply_of_mem_closure _ _ hcl]
  change x ∈ unitSquareBoundary at hx
  rw [mem_unitSquareBoundary_iff] at hx
  dsimp only
  rw [courantHatUnitSquare2Fun_def, max_eq_left]
  rcases hx.2 with hx0 | hx0 | hx1 | hx1
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans
      (by linarith)))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (by linarith)))

/-- Homogeneous-Dirichlet Courant velocity field `u_h = (φ_{(1/2, 1/2)}, 0)` in
`ConformingVecFE (isConformingMesh_uniformTriMesh 2) k` (`k ≥ 1`). -/
def courantHatVec2Zero (k : ℕ) (hk : 1 ≤ k) :
    ConformingVecFE (isConformingMesh_uniformTriMesh 2 (by norm_num)) k :=
  ConformingFE.coordEquiv.symm ![courantHatScalarFE k hk, 0]

@[simp]
theorem courantHatVec2Zero_coord_zero (k : ℕ) (hk : 1 ≤ k) :
    (courantHatVec2Zero k hk).coord 0 = courantHatScalarFE k hk := by
  ext x; rfl

@[simp]
theorem courantHatVec2Zero_coord_one (k : ℕ) (hk : 1 ≤ k) :
    (courantHatVec2Zero k hk).coord 1 = 0 := by
  ext x; rfl

/-- `courantHatVec2Zero` vanishes on every boundary facet of `(unitSquareOpen, uniformTriMesh 2)`.
-/
theorem courantHatVec2Zero_mem_zeroOnFacets (k : ℕ) (hk : 1 ≤ k) :
    courantHatVec2Zero k hk ∈
      zeroOnFacetsVecSubmodule (isConformingMesh_uniformTriMesh 2 (by norm_num)) k
        (boundaryMeshFacets unitSquareOpen (uniformTriMesh 2 (by norm_num))) := by
  rw [mem_zeroOnFacetsVecSubmodule_allDirichlet_iff]
  intro x hx
  ext c
  fin_cases c
  · simpa [← ConformingFE.coord_apply] using courantHatScalarFE_eq_zero_on_frontier k hk hx
  · simp [← ConformingFE.coord_apply]

theorem courantHatVec2Zero_ne_zero (k : ℕ) (hk : 1 ≤ k) : courantHatVec2Zero k hk ≠ 0 := fun h ↦ by
  have hval := congrArg (fun u : ConformingVecFE _ k ↦ (u.coord 0) (vec2 (1 / 2) (1 / 2))) h
  simp only [courantHatVec2Zero_coord_zero, courantHatScalarFE_one_half] at hval
  exact one_ne_zero hval

/-- Positive `L^2` norm witness `0 < ‖courantHatVec2Zero k hk‖`. -/
theorem norm_courantHatVec2Zero_pos (k : ℕ) (hk : 1 ≤ k) :
    0 < ‖courantHatVec2Zero k hk‖ :=
  norm_pos_iff.mpr (courantHatVec2Zero_ne_zero k hk)

/-- Positive divergence seminorm witness `0 < divNorm _ k (courantHatVec2Zero k hk)`. -/
theorem divNorm_courantHatVec2Zero_pos (k : ℕ) (hk : 1 ≤ k) :
    0 < divNorm (isConformingMesh_uniformTriMesh 2 (by norm_num)) k (courantHatVec2Zero k hk) := by
  let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
  let T0 : Affine.Triangle ℝ Vec2 := upperTri 2 (by norm_num) 0 0
  have hT0 : T0 ∈ uniformTriMesh 2 (by norm_num) := upperTri_mem_uniformTriMesh (by norm_num) 0 0
  let p0 : Module.polyFunSubmodule Vec2 k := ⟨fun x ↦ 2 * x 0, by
    have := affineFun_mem_polyFunSubmodule hk 0 2 0
    simpa only [zero_add, zero_mul, add_zero] using this⟩
  let p1 : Module.polyFunSubmodule Vec2 k := ⟨0, Submodule.zero_mem _⟩
  have hrep0 :
      localPolyRep hT0 (ConformingFE.toSubmoduleLM ((courantHatVec2Zero k hk).coord 0)) = p0 := by
    refine localPolyRep_eq_of_eqOn hT0 fun x hx ↦ ?_
    change ((courantHatVec2Zero k hk).coord 0) x = (p0 : Vec2 → ℝ) x
    rw [courantHatVec2Zero_coord_zero, courantHatScalarFE,
      toConformingScalarFE_apply_of_mem_closure hmesh _
        (hmesh.closedInterior_subset_closure hT0 hx)]
    exact courantHat_upper00 hx
  have hrep1 :
      localPolyRep hT0 (ConformingFE.toSubmoduleLM ((courantHatVec2Zero k hk).coord 1)) = p1 := by
    refine localPolyRep_eq_of_eqOn hT0 fun x _ ↦ ?_
    change ((courantHatVec2Zero k hk).coord 1) x = (p1 : Vec2 → ℝ) x
    rw [courantHatVec2Zero_coord_one]; rfl
  have hgrad_p0 : ∀ x : Vec2, (gradient (p0 : Vec2 → ℝ) x).ofLp 0 = 2 := fun x ↦ by
    have hp :
        (p0 : Vec2 → ℝ) = ⇑(innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (2 : ℝ))) :=
      funext fun y ↦ by simp [p0, EuclideanSpace.inner_single_left]
    have hg : gradient (p0 : Vec2 → ℝ) x = EuclideanSpace.single (0 : Fin 2) (2 : ℝ) := by
      rw [hp]
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left, ContinuousLinearMap.fderiv, innerSL_apply_apply]
    rw [hg]
    rfl
  have hdiv_eq : ∀ x ∈ interior T0.closedInterior, (courantHatVec2Zero k hk).div x = 2 := by
    intro x hx
    rw [ConformingFE.div_apply, Fin.sum_univ_two]
    change (piecewiseGrad
        (ConformingFE.toSubmoduleLM ((courantHatVec2Zero k hk).coord 0)) x).ofLp 0 +
      (piecewiseGrad
        (ConformingFE.toSubmoduleLM ((courantHatVec2Zero k hk).coord 1)) x).ofLp 1 = 2
    rw [hmesh.piecewiseGrad_eq_of_mem_interior hT0 _ hx,
      hmesh.piecewiseGrad_eq_of_mem_interior hT0 _ hx, hrep0, hrep1, hgrad_p0 x]
    simp [p1]
  have hvol_pos : 0 < volume.real (interior T0.closedInterior) :=
    ENNReal.toReal_pos
      (isOpen_interior.measure_pos volume (nonempty_interior_closedInterior T0)).ne'
      (isBounded_interior_closedInterior T0).measure_lt_top.ne
  have hint_sub : (4 : ℝ) * volume.real (interior T0.closedInterior) ≤
      divNormSq hmesh k (courantHatVec2Zero k hk) := by
    rw [divNormSq_def, divInner_def]
    calc (4 : ℝ) * volume.real (interior T0.closedInterior)
        = ∫ _ in interior T0.closedInterior, (4 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ x in interior T0.closedInterior, (courantHatVec2Zero k hk).div x *
            (courantHatVec2Zero k hk).div x := by
          refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
          rw [hdiv_eq x hx]; norm_num
      _ ≤ ∫ x in unitSquareOpen, (courantHatVec2Zero k hk).div x *
            (courantHatVec2Zero k hk).div x := by
          refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ ↦ mul_self_nonneg _)
            (hmesh.interior_subset hT0).eventuallySubset
          exact integrableOn_mul_of_memLp (memLp_vecFE_div hmesh _) (memLp_vecFE_div hmesh _)
  have hsq_pos : 0 < divNormSq hmesh k (courantHatVec2Zero k hk) := by
    nlinarith
  exact Real.sqrt_pos.mpr hsq_pos

/-- Positive gradient norm witness `0 < gradNorm _ k (courantHatVec2Zero k hk)`. -/
theorem gradNorm_courantHatVec2Zero_pos (k : ℕ) (hk : 1 ≤ k) :
    0 < gradNorm (isConformingMesh_uniformTriMesh 2 (by norm_num)) k (courantHatVec2Zero k hk) :=
  (divNorm_courantHatVec2Zero_pos k hk).trans_le
    (divNorm_le_gradNorm_of_zeroOnFrontier (isConformingMesh_uniformTriMesh 2 (by norm_num))
      (courantHatVec2Zero_mem_zeroOnFacets k hk))

/-- Membership of `x ↦ x 0 - 1 / 2` in `lagrangeSimplexSubmodule` of any degree `k ≥ 1`. -/
theorem linearPressure_mem_lagrange (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : 1 ≤ k) :
    (fun x : Vec2 ↦ x 0 - 1 / 2) ∈
      lagrangeSimplexSubmodule unitSquareOpen (uniformTriMesh N hN) k := by
  have hc0 : Continuous (fun x : Vec2 ↦ x 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
  refine ⟨(hc0.sub continuous_const).continuousOn, fun _ _ ↦
    ⟨fun x ↦ (-1 / 2) + 1 * x 0 + 0 * x 1, affineFun_mem_polyFunSubmodule hk (-1 / 2) 1 0,
      fun x _ ↦ by ring⟩⟩

/-- Zero-mean linear pressure witness `q(x) = x 0 - 1/2` in
`ConformingScalarFE (isConformingMesh_uniformTriMesh N hN) k` (`k ≥ 1`, `N ≥ 1`). -/
def unitSquareZeroMeanLinearPressure (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : 1 ≤ k) :
    ConformingScalarFE (isConformingMesh_uniformTriMesh N hN) k :=
  toConformingScalarFE (isConformingMesh_uniformTriMesh N hN)
    ⟨fun x ↦ x 0 - 1 / 2, linearPressure_mem_lagrange N hN k hk⟩

/-- `unitSquareZeroMeanLinearPressure` has zero mean on `(0, 1)²`. -/
theorem unitSquareZeroMeanLinearPressure_mem_zeroMean (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : 1 ≤ k) :
    unitSquareZeroMeanLinearPressure N hN k hk ∈
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh N hN) k := by
  let hmesh := isConformingMesh_uniformTriMesh N hN
  rw [mem_zeroMeanScalarSubmodule_iff]
  have hcongr : ∫ x in unitSquareOpen, unitSquareZeroMeanLinearPressure N hN k hk x =
      ∫ x in unitSquareOpen, (x 0 - 1 / 2) := by
    refine setIntegral_congr_fun isOpen_unitSquareOpen.measurableSet fun x hx ↦ ?_
    exact toConformingScalarFE_apply_of_mem_closure hmesh _ (subset_closure hx)
  rw [hcongr]
  exact (centeredCoordZero_mem_taylorHoodZeroMeanPressureSubmodule N hN).2.2

theorem unitSquareZeroMeanLinearPressure_ne_zero (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : 1 ≤ k) :
    unitSquareZeroMeanLinearPressure N hN k hk ≠ 0 := fun h ↦ by
  let hmesh := isConformingMesh_uniformTriMesh N hN
  have hmem : vec2 1 (1 / 2 : ℝ) ∈ closure unitSquareOpen := by
    rw [closure_unitSquareOpen, mem_unitSquareClosed_iff]; norm_num
  have hval := congrArg (fun q : ConformingScalarFE hmesh k ↦ q (vec2 1 (1 / 2))) h
  rw [unitSquareZeroMeanLinearPressure, toConformingScalarFE_apply_of_mem_closure hmesh _ hmem]
    at hval
  norm_num at hval

/-- Exact squared gradient norm `pressureGradNormSq = 1` for
`unitSquareZeroMeanLinearPressure`. -/
@[simp]
theorem pressureGradNormSq_unitSquareZeroMeanLinearPressure (N : ℕ) (hN : 0 < N) (k : ℕ)
    (hk : 1 ≤ k) :
    pressureGradNormSq (isConformingMesh_uniformTriMesh N hN) k
      (unitSquareZeroMeanLinearPressure N hN k hk) = 1 := by
  let hmesh := isConformingMesh_uniformTriMesh N hN
  let p0 : Module.polyFunSubmodule Vec2 k := ⟨fun x ↦ (-1 / 2) + 1 * x 0 + 0 * x 1,
    affineFun_mem_polyFunSubmodule hk (-1 / 2) 1 0⟩
  have hgrad_p0 : ∀ x : Vec2, gradient (p0 : Vec2 → ℝ) x = EuclideanSpace.single 0 1 := fun x ↦ by
    have hp : (p0 : Vec2 → ℝ) = fun y : Vec2 ↦
        (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) y + (-1 / 2) :=
      funext fun y ↦ by simp [p0, EuclideanSpace.inner_single_left]; ring
    rw [hp]
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left,
      ((innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).hasFDerivAt.add_const
        (-1 / 2)).fderiv,
      innerSL_apply_apply]
  have hint_eq : ∀ T ∈ uniformTriMesh N hN,
      ∫ x in T.closedInterior,
        ‖(unitSquareZeroMeanLinearPressure N hN k hk).grad x‖ ^ 2 =
      volume.real T.closedInterior := fun T hT ↦ by
    have hrep : localPolyRep hT (ConformingFE.toSubmoduleLM
        (unitSquareZeroMeanLinearPressure N hN k hk)) = p0 := by
      refine localPolyRep_eq_of_eqOn hT fun x hx ↦ ?_
      change (unitSquareZeroMeanLinearPressure N hN k hk) x = (p0 : Vec2 → ℝ) x
      rw [unitSquareZeroMeanLinearPressure,
        toConformingScalarFE_apply_of_mem_closure hmesh _
          (hmesh.closedInterior_subset_closure hT hx)]
      simp [p0]; ring
    have hae : (fun x ↦ ‖(unitSquareZeroMeanLinearPressure N hN k hk).grad x‖ ^ 2)
        =ᵐ[volume.restrict T.closedInterior] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hmesh.piecewiseGrad_ae_eq_on_closedInterior hT
        (ConformingFE.toSubmoduleLM (unitSquareZeroMeanLinearPressure N hN k hk))] with x hx
      have hgx : (unitSquareZeroMeanLinearPressure N hN k hk).grad x =
          gradient (p0 : Vec2 → ℝ) x := by
        change piecewiseGrad (ConformingFE.toSubmoduleLM
            (unitSquareZeroMeanLinearPressure N hN k hk)) x = _
        rw [hx, hrep]
      rw [hgx, hgrad_p0, PiLp.norm_single, norm_one, one_pow]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
  have hint_q : IntegrableOn (fun x ↦ ‖(unitSquareZeroMeanLinearPressure N hN k hk).grad x‖ ^ 2)
      unitSquareOpen volume :=
    (memLp_piecewiseGrad hmesh
      (ConformingFE.toSubmoduleLM (unitSquareZeroMeanLinearPressure N hN k hk))).norm.integrable_sq
  have hint_one : IntegrableOn (fun _ : Vec2 ↦ (1 : ℝ)) unitSquareOpen volume :=
    integrableOn_const (by rw [volume_unitSquareOpen]; exact ENNReal.one_ne_top)
  rw [pressureGradNormSq_eq_w1p, norm_gradient_scalarFEToW1p_sq,
    hmesh.setIntegral_eq_sum_closedInterior hint_q, Finset.sum_congr rfl hint_eq,
    ← show ∫ _ in unitSquareOpen, (1 : ℝ) = ∑ T ∈ uniformTriMesh N hN, volume.real T.closedInterior
      by rw [hmesh.setIntegral_eq_sum_closedInterior hint_one]
         exact Finset.sum_congr rfl fun T _ ↦ by
           rw [setIntegral_const, smul_eq_mul, mul_one],
    setIntegral_const, smul_eq_mul, mul_one]
  change (volume : Measure Vec2).real unitSquareOpen = 1
  rw [Measure.real, volume_unitSquareOpen, ENNReal.toReal_one]

/-- Positive pressure gradient seminorm witness `pressureGradNorm = 1 > 0`. -/
theorem pressureGradNorm_unitSquareZeroMeanLinearPressure_pos (N : ℕ) (hN : 0 < N) (k : ℕ)
    (hk : 1 ≤ k) :
    0 < pressureGradNorm (isConformingMesh_uniformTriMesh N hN) k
      (unitSquareZeroMeanLinearPressure N hN k hk) := by
  rw [pressureGradNorm_def, pressureGradNormSq_unitSquareZeroMeanLinearPressure]
  simp

end UnitSquareWitnesses

end FiniteElement

end
