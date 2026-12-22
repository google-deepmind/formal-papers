module

public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Barycentric Coordinate Integrals and Simplicial Affine Quadrature

Reusable finite-element quadrature theory on nondegenerate $d$-simplices in
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **Barycentric characterization and volume identity**: for every nondegenerate $d$-simplex `T`,
   membership `x ∈ T.closedInterior` is equivalent to `0 ≤ barycentricCoord T i x` for all `i`
   (equivalently `barycentricCoord T i x ∈ Set.Icc 0 1` for all `i`), and integrating any single
   barycentric coordinate over `T.closedInterior` yields
   `∫ x in T.closedInterior, barycentricCoord T i x ∂volume =`
   `volume.real T.closedInterior / (d + 1)`,
   with nonnegativity, upper-bound, vertex-symmetry, and partition-of-unity sum corollaries.
2. **Exact vertex-average and centroid quadrature for affine functions**: every affine map
   `ε : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ` expands in the barycentric basis as
   `ε x = ∑ l, ε (T.points l) * barycentricCoord T l x`, evaluates at `T.centroid` to the uniform
   vertex average `(d + 1)⁻¹ * ∑ l, ε (T.points l)`, and satisfies both the vertex-average rule
   `∫ x in T.closedInterior, ε x ∂volume = (d + 1)⁻¹ * (∑ l, ε (T.points l)) * |T|` and the exact
   midpoint/centroid quadrature rule
   `∫ x in T.closedInterior, ε x ∂volume = ε T.centroid * volume.real T.closedInterior`.
3. **Unconditional 1D and 2D canonical reference witnesses**: exact closed-interior volumes and
   barycentric/affine integrals (with zero auxiliary hypotheses) on the 1D unit-interval simplex
   `unitIntervalSimplex1D` (`|T| = 1`, barycentric integral `1 / 2`) and the 2D reference right
   triangle `refTriangle2D` (`|T| = 1 / 2`, barycentric integral `1 / 6`).

## Main declarations

* `FiniteElement.mem_closedInterior_iff_barycentricCoord_mem_Icc`,
  `FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg`,
  `FiniteElement.barycentricCoord_nonneg_of_mem_closedInterior`,
  `FiniteElement.barycentricCoord_le_one_of_mem_closedInterior`.
* `FiniteElement.setIntegral_barycentricCoord_eq_volume_div`,
  `FiniteElement.setIntegral_barycentricCoord_eq`,
  `FiniteElement.setIntegral_barycentricCoord_nonneg`,
  `FiniteElement.setIntegral_barycentricCoord_le_volume`,
  `FiniteElement.sum_setIntegral_barycentricCoord`.
* `FiniteElement.affineMap_eq_sum_barycentricCoord`,
  `FiniteElement.affineMap_apply_centroid`,
  `FiniteElement.setIntegral_affineMap_eq_sum_vertices`,
  `FiniteElement.setIntegral_affineMap_eq_eval_centroid`.
* `FiniteElement.unitIntervalSimplex1DPoints`, `FiniteElement.unitIntervalSimplex1D`,
  `FiniteElement.centroid_unitIntervalSimplex1D`,
  `FiniteElement.barycentricCoord_unitIntervalSimplex1D`,
  `FiniteElement.mem_closedInterior_unitIntervalSimplex1D_iff`,
  `FiniteElement.volume_closedInterior_unitIntervalSimplex1D`,
  `FiniteElement.volume_real_closedInterior_unitIntervalSimplex1D`,
  `FiniteElement.setIntegral_barycentricCoord_unitIntervalSimplex1D`,
  `FiniteElement.setIntegral_affineMap_unitIntervalSimplex1D`.
* `FiniteElement.mem_closedInterior_refTriangle2D_iff`,
  `FiniteElement.volume_real_closedInterior_refTriangle2D`,
  `FiniteElement.setIntegral_barycentricCoord_refTriangle2D`,
  `FiniteElement.setIntegral_affineMap_refTriangle2D`.

## References

* Tuan Anh Dao, Murtazo Nazarov, *A nodal based high order nonlinear stabilization for finite
  element approximation of Magnetohydrodynamics*, arXiv:2404.09311 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace FiniteElement

open MeasureTheory Set

/-! ### 1. Barycentric Coordinate Volume and Partition-of-Unity Integrals -/

section BarycentricVolume

private lemma affineMap_ext_on_simplex {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E}
    (h : ∀ i : Fin (d + 1), f (T.points i) = g (T.points i)) : f = g := by
  ext x
  have hx := (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i x) hw f
  have hg := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i x) hw g
  rw [hx] at hf hg
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [Function.comp_apply, simplexAffineBasis_apply]
  congr 1; ext i; rw [h i]

private lemma affineMap_sum_apply {ι : Type*} {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (f : ι → (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E))
    (x : EuclideanSpace ℝ (Fin d)) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_inv_succ (d : ℕ) : ∑ _i : Fin (d + 1), ((d : ℝ) + 1)⁻¹ = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

/-- Pointwise characterization of the closed simplex `T.closedInterior` by barycentric coordinates
lying in `[0, 1]`. -/
theorem mem_closedInterior_iff_barycentricCoord_mem_Icc {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ T.closedInterior ↔ ∀ i : Fin (d + 1), barycentricCoord T i x ∈ Icc (0 : ℝ) 1 := by
  have hx : Finset.univ.affineCombination ℝ T.points (fun i ↦ barycentricCoord T i x) = x := by
    simpa only [simplexAffineBasis_def, ← barycentricCoord_def] using
      (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw : ∑ i : Fin (d + 1), barycentricCoord T i x = 1 := sum_barycentricCoord T x
  conv_lhs => rw [← hx]
  exact T.affineCombination_mem_closedInterior_iff hw

/-- Pointwise characterization of the closed simplex `T.closedInterior` by nonnegativity of all
barycentric coordinates. -/
private theorem mem_closedInterior_iff_barycentricCoord_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ T.closedInterior ↔ ∀ i : Fin (d + 1), 0 ≤ barycentricCoord T i x := by
  rw [mem_closedInterior_iff_barycentricCoord_mem_Icc]
  refine ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, ?_⟩⟩
  calc
    barycentricCoord T i x ≤ ∑ j : Fin (d + 1), barycentricCoord T j x :=
      Finset.single_le_sum (fun j _ ↦ h j) (Finset.mem_univ i)
    _ = 1 := sum_barycentricCoord T x

/-- Every barycentric coordinate is nonnegative on `T.closedInterior`. -/
theorem barycentricCoord_nonneg_of_mem_closedInterior {d : ℕ}
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ T.closedInterior) (i : Fin (d + 1)) :
    0 ≤ barycentricCoord T i x :=
  (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx i

/-- Every barycentric coordinate is bounded above by `1` on `T.closedInterior`. -/
theorem barycentricCoord_le_one_of_mem_closedInterior {d : ℕ}
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ T.closedInterior) (i : Fin (d + 1)) :
    barycentricCoord T i x ≤ 1 :=
  ((mem_closedInterior_iff_barycentricCoord_mem_Icc T x).mp hx i).2

private noncomputable def simplexSwapEquiv {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (T.refAffineEquiv finrank_euclideanSpace_fin).symm.trans
    ((T.reindex (Equiv.swap i j)).refAffineEquiv finrank_euclideanSpace_fin)

private lemma simplexSwapEquiv_points {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j k : Fin (d + 1)) :
    simplexSwapEquiv T i j (T.points k) = T.points (Equiv.swap i j k) := by
  rw [simplexSwapEquiv, AffineEquiv.trans_apply]
  refine Fin.lastCases ?_ (fun m ↦ ?_) k
  · rw [show T.points (Fin.last d) = T.refAffineEquiv finrank_euclideanSpace_fin 0 from
      (T.refAffineEquiv_zero finrank_euclideanSpace_fin).symm,
      AffineEquiv.symm_apply_apply,
      (T.reindex (Equiv.swap i j)).refAffineEquiv_zero finrank_euclideanSpace_fin]
    rfl
  · rw [show T.points (Fin.castSucc m) =
      T.refAffineEquiv finrank_euclideanSpace_fin (Pi.single m 1) from
        (T.refAffineEquiv_single finrank_euclideanSpace_fin m).symm,
      AffineEquiv.symm_apply_apply,
      (T.reindex (Equiv.swap i j)).refAffineEquiv_single finrank_euclideanSpace_fin m]
    rfl

private lemma simplexSwapEquiv_involutive {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexSwapEquiv T i j (simplexSwapEquiv T i j x) = x := by
  let ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (simplexSwapEquiv T i j).toAffineMap.comp (simplexSwapEquiv T i j).toAffineMap
  have hid : ψ = AffineMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    refine affineMap_ext_on_simplex T fun k ↦ ?_
    change simplexSwapEquiv T i j (simplexSwapEquiv T i j (T.points k)) = T.points k
    rw [simplexSwapEquiv_points, simplexSwapEquiv_points, Equiv.swap_apply_self]
  exact congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) ↦ f x) hid

private lemma simplexSwapEquiv_image_closedInterior {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1)) :
    simplexSwapEquiv T i j '' T.closedInterior = T.closedInterior := by
  rw [← T.convexHull_eq_closedInterior]
  change (simplexSwapEquiv T i j).toAffineMap '' convexHull ℝ (range T.points) =
    convexHull ℝ (range T.points)
  rw [AffineMap.image_convexHull]
  congr 1
  ext y
  simp only [mem_image, mem_range, AffineEquiv.coe_toAffineMap]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨Equiv.swap i j k, (simplexSwapEquiv_points T i j k).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨T.points (Equiv.swap i j k), ⟨Equiv.swap i j k, rfl⟩, ?_⟩
    rw [simplexSwapEquiv_points, Equiv.swap_apply_self]

private lemma abs_det_contLinear_simplexSwapEquiv {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1)) :
    |(simplexSwapEquiv T i j).toContinuousAffineEquiv.toContinuousAffineMap.contLinear.det| =
      1 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (simplexSwapEquiv T i j).toContinuousAffineEquiv.toContinuousAffineMap.contLinear
  have hcomp : (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
      (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = LinearMap.id := by
    ext x
    have h0 := (simplexSwapEquiv T i j).map_vadd 0 x
    rw [vadd_eq_add, add_zero] at h0
    have h00 : simplexSwapEquiv T i j (simplexSwapEquiv T i j 0) = 0 :=
      simplexSwapEquiv_involutive T i j 0
    have hlin0 : (simplexSwapEquiv T i j).linear ((simplexSwapEquiv T i j).linear x) =
        simplexSwapEquiv T i j ((simplexSwapEquiv T i j).linear x +ᵥ simplexSwapEquiv T i j 0) -
          simplexSwapEquiv T i j (simplexSwapEquiv T i j 0) := by
      have hm := (simplexSwapEquiv T i j).map_vadd (simplexSwapEquiv T i j 0)
        ((simplexSwapEquiv T i j).linear x)
      simp only [vadd_eq_add] at hm ⊢
      rw [hm, add_sub_cancel_right]
    have hstep : ((L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
        (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) x =
        (simplexSwapEquiv T i j).linear ((simplexSwapEquiv T i j).linear x) := rfl
    rw [hstep, hlin0, ← h0, simplexSwapEquiv_involutive, h00, sub_zero]
    rfl
  have hdet_sq : (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hdet_eq := sq_eq_one_iff.mp hdet_sq
  change |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| = 1
  rcases hdet_eq with h1 | h1
  · rw [h1]; norm_num
  · rw [h1]; norm_num

private lemma barycentricCoord_comp_simplexSwapEquiv {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    barycentricCoord T j (simplexSwapEquiv T i j x) = barycentricCoord T i x := by
  let ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    (barycentricCoord T j).comp (simplexSwapEquiv T i j).toAffineMap
  have heq : ψ = barycentricCoord T i := by
    refine affineMap_ext_on_simplex T fun k ↦ ?_
    change barycentricCoord T j (simplexSwapEquiv T i j (T.points k)) =
      barycentricCoord T i (T.points k)
    rw [simplexSwapEquiv_points, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex]
    by_cases hkj : k = j
    · subst hkj; simp [Equiv.swap_apply_right, eq_comm]
    · by_cases hki : k = i
      · subst hki; simp [Equiv.swap_apply_left]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Ne.symm hkj, Ne.symm hki]
  exact congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ ↦ f x) heq

private lemma closedInterior_isCompact {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsCompact T.closedInterior := by
  rw [← T.convexHull_eq_closedInterior]
  exact (Set.finite_range T.points).isCompact_convexHull ℝ

private lemma closedInterior_measurableSet {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    MeasurableSet T.closedInterior :=
  (closedInterior_isCompact T).measurableSet

/-- **Barycentric coordinate volume identity**: on any nondegenerate `d`-simplex `T` in
`EuclideanSpace ℝ (Fin d)`, integrating the `i`-th barycentric coordinate over `T.closedInterior`
yields `volume.real T.closedInterior / (d + 1)`. -/
theorem setIntegral_barycentricCoord_eq_volume_div {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    ∫ x in T.closedInterior, barycentricCoord T i x ∂volume =
      volume.real T.closedInterior / ((d : ℝ) + 1) := by
  have heq_ij : ∀ j : Fin (d + 1),
      ∫ x in T.closedInterior, barycentricCoord T j x ∂volume =
        ∫ x in T.closedInterior, barycentricCoord T i x ∂volume := fun j ↦ by
    let A := simplexSwapEquiv T i j
    have hderiv : ∀ x ∈ T.closedInterior,
        HasFDerivWithinAt A A.toContinuousAffineEquiv.toContinuousAffineMap.contLinear
          T.closedInterior x := fun x _ ↦
      A.toContinuousAffineEquiv.toContinuousAffineMap.hasFDerivAt.hasFDerivWithinAt
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (closedInterior_measurableSet T) hderiv A.injective.injOn (fun x ↦ barycentricCoord T j x)
    rw [simplexSwapEquiv_image_closedInterior] at hcov
    rw [hcov]
    refine setIntegral_congr_fun (closedInterior_measurableSet T) fun x _ ↦ ?_
    rw [abs_det_contLinear_simplexSwapEquiv, one_smul, barycentricCoord_comp_simplexSwapEquiv]
  have hint : ∀ j : Fin (d + 1),
      IntegrableOn (fun x ↦ barycentricCoord T j x) T.closedInterior volume := fun j ↦
    (barycentricCoord T j).continuous_of_finiteDimensional.continuousOn.integrableOn_compact
      (closedInterior_isCompact T)
  have hsum :
      ∑ j : Fin (d + 1), ∫ x in T.closedInterior, barycentricCoord T j x ∂volume =
        volume.real T.closedInterior := by
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j]
    have h1 : (fun x ↦ ∑ j : Fin (d + 1), barycentricCoord T j x) = fun _ ↦ (1 : ℝ) := by
      ext x; exact sum_barycentricCoord T x
    simp_rw [h1]
    rw [setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [heq_ij] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  exact eq_div_of_mul_eq hd1 (by linarith)

/-- Any two barycentric coordinates of `T` have equal integrals over `T.closedInterior`. -/
theorem setIntegral_barycentricCoord_eq {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1)) :
    ∫ x in T.closedInterior, barycentricCoord T i x ∂volume =
      ∫ x in T.closedInterior, barycentricCoord T j x ∂volume := by
  rw [setIntegral_barycentricCoord_eq_volume_div, setIntegral_barycentricCoord_eq_volume_div]

/-- The integral of each barycentric coordinate over `T.closedInterior` is nonnegative. -/
theorem setIntegral_barycentricCoord_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    0 ≤ ∫ x in T.closedInterior, barycentricCoord T i x ∂volume := by
  rw [setIntegral_barycentricCoord_eq_volume_div]
  exact div_nonneg measureReal_nonneg (by positivity)

/-- The integral of each barycentric coordinate over `T.closedInterior` is bounded above by the
Euclidean volume `volume.real T.closedInterior`. -/
theorem setIntegral_barycentricCoord_le_volume {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    ∫ x in T.closedInterior, barycentricCoord T i x ∂volume ≤ volume.real T.closedInterior := by
  rw [setIntegral_barycentricCoord_eq_volume_div]
  exact div_le_self measureReal_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])

/-- **Partition-of-unity integral identity**: the sum of the integrals of all `d + 1` barycentric
coordinates over `T.closedInterior` equals `volume.real T.closedInterior`. -/
theorem sum_setIntegral_barycentricCoord {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∑ i : Fin (d + 1), ∫ x in T.closedInterior, barycentricCoord T i x ∂volume =
      volume.real T.closedInterior := by
  simp_rw [setIntegral_barycentricCoord_eq_volume_div]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  exact mul_div_cancel₀ (volume.real T.closedInterior) hd1

end BarycentricVolume

/-! ### 2. Simplicial Affine Vertex-Average and Centroid Quadrature -/

section AffineQuadrature

/-- Every scalar affine map `ε : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ` expands uniquely in the
barycentric Lagrange basis of `T` via its vertex values `ε (T.points l)`. -/
theorem affineMap_eq_sum_barycentricCoord {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (ε : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ε x = ∑ l : Fin (d + 1), ε (T.points l) * barycentricCoord T l x := by
  have hexp : ε = ∑ l : Fin (d + 1), ε (T.points l) • barycentricCoord T l := by
    refine affineMap_ext_on_simplex T fun k ↦ ?_
    change ε (T.points k) =
      (∑ l : Fin (d + 1), ε (T.points l) • barycentricCoord T l) (T.points k)
    rw [affineMap_sum_apply]
    simp [barycentricCoord_apply_vertex]
  conv_lhs => rw [hexp]
  rw [affineMap_sum_apply]
  simp

/-- Every scalar affine map evaluates at the centroid `T.centroid` to the uniform average of its
values at the `d + 1` vertices of `T`. -/
theorem affineMap_apply_centroid {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (ε : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    ε T.centroid = ((d : ℝ) + 1)⁻¹ * ∑ l : Fin (d + 1), ε (T.points l) := by
  rw [← simplexBarycenter_def, simplexBarycenter_eq_affineCombination,
    Finset.univ.map_affineCombination T.points (fun _ ↦ ((d : ℝ) + 1)⁻¹) (sum_inv_succ d) ε,
    Finset.affineCombination_eq_linear_combination _ _ _ (sum_inv_succ d)]
  simp only [Function.comp_apply, smul_eq_mul, ← Finset.mul_sum]

/-- **Simplicial vertex-average quadrature identity**: for any scalar affine map
`ε : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ` and nondegenerate `d`-simplex `T`, the integral of `ε` over
`T.closedInterior` equals the arithmetic mean of its vertex values multiplied by the volume of `T`.
-/
theorem setIntegral_affineMap_eq_sum_vertices {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (ε : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    ∫ x in T.closedInterior, ε x ∂volume =
      ((d : ℝ) + 1)⁻¹ * (∑ l : Fin (d + 1), ε (T.points l)) * volume.real T.closedInterior := by
  have hint : ∀ l : Fin (d + 1),
      IntegrableOn (fun x ↦ ε (T.points l) * barycentricCoord T l x) T.closedInterior volume :=
    fun l ↦ ((barycentricCoord T l).continuous_of_finiteDimensional.const_mul
      (ε (T.points l))).continuousOn.integrableOn_compact (closedInterior_isCompact T)
  have hfun : (fun x ↦ ε x) =
      fun x ↦ ∑ l : Fin (d + 1), ε (T.points l) * barycentricCoord T l x := by
    ext x
    exact affineMap_eq_sum_barycentricCoord T ε x
  rw [hfun, MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ hint l]
  simp_rw [integral_const_mul, setIntegral_barycentricCoord_eq_volume_div]
  rw [← Finset.sum_mul, div_eq_inv_mul]
  ring

/-- **Simplicial centroid quadrature rule**: for any scalar affine map
`ε : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ` and nondegenerate `d`-simplex `T`, the one-point centroid
rule `ε T.centroid * volume.real T.closedInterior` integrates `ε` over `T.closedInterior`
exactly. -/
theorem setIntegral_affineMap_eq_eval_centroid {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (ε : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    ∫ x in T.closedInterior, ε x ∂volume = ε T.centroid * volume.real T.closedInterior := by
  rw [setIntegral_affineMap_eq_sum_vertices, affineMap_apply_centroid]

end AffineQuadrature

/-! ### 3. Unconditional 1D Unit-Interval and 2D Reference-Triangle Quadrature Witnesses -/

section ReferenceWitnesses

private lemma volume_euclidean_unitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x.ofLp j ∈ Icc (0 : ℝ) 1} = 1 := by
  let cube : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' cube =
      {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x.ofLp j ∈ Icc (0 : ℝ) 1} := by
    ext x
    simp [cube, Pi.le_def, forall_and]
  have hm : MeasurableSet cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) cube = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

/-- Endpoints `0` and `1` of the canonical 1D unit-interval simplex in
`EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalSimplex1DPoints : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![(0 : ℝ)], WithLp.toLp 2 ![(1 : ℝ)]]

theorem unitIntervalSimplex1DPoints_def :
    unitIntervalSimplex1DPoints = ![WithLp.toLp 2 ![(0 : ℝ)], WithLp.toLp 2 ![(1 : ℝ)]] := by
  rfl

@[simp, grind =]
theorem unitIntervalSimplex1DPoints_zero :
    unitIntervalSimplex1DPoints 0 = WithLp.toLp 2 ![(0 : ℝ)] := by
  rfl

@[simp, grind =]
theorem unitIntervalSimplex1DPoints_one :
    unitIntervalSimplex1DPoints 1 = WithLp.toLp 2 ![(1 : ℝ)] := by
  rfl

/-- The canonical 1D unit-interval simplex `conv{0, 1}` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unitIntervalSimplex1D : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 where
  points := unitIntervalSimplex1DPoints
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ unitIntervalSimplex1DPoints 0,
      Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hc
    let i1 : {x : Fin 2 // x ≠ 0} := ⟨1, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 2 // x ≠ 0}) = {i1} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1] at hx ⊢
    rw [huniv, Finset.sum_singleton] at h0
    simp only [WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.ofLp_sub, Pi.smul_apply, Pi.zero_apply,
      Pi.sub_apply, smul_eq_mul, vsub_eq_sub, unitIntervalSimplex1DPoints, i1,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_one] at h0
    rcases i with ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · exact h0

@[simp, grind =]
theorem unitIntervalSimplex1D_points_zero :
    unitIntervalSimplex1D.points 0 = WithLp.toLp 2 ![(0 : ℝ)] := by
  rfl

@[simp, grind =]
theorem unitIntervalSimplex1D_points_one :
    unitIntervalSimplex1D.points 1 = WithLp.toLp 2 ![(1 : ℝ)] := by
  rfl

/-- Explicit centroid `1 / 2` of `unitIntervalSimplex1D`. -/
theorem centroid_unitIntervalSimplex1D :
    unitIntervalSimplex1D.centroid = WithLp.toLp 2 ![(1 / 2 : ℝ)] := by
  rw [← simplexBarycenter_def, simplexBarycenter_eq_sum, Fin.sum_univ_two]
  ext j; fin_cases j
  simp [unitIntervalSimplex1D_points_zero, unitIntervalSimplex1D_points_one]
  norm_num

/-- Explicit barycentric coordinates `1 - x₀` and `x₀` on `unitIntervalSimplex1D`. -/
theorem barycentricCoord_unitIntervalSimplex1D (x : EuclideanSpace ℝ (Fin 1)) :
    barycentricCoord unitIntervalSimplex1D 0 x = 1 - x.ofLp 0 ∧
      barycentricCoord unitIntervalSimplex1D 1 x = x.ofLp 0 := by
  have h1 : barycentricCoord unitIntervalSimplex1D 1 =
      (EuclideanSpace.projₗ (0 : Fin 1)).toAffineMap := by
    refine affineMap_ext_on_simplex unitIntervalSimplex1D fun j ↦ ?_
    rw [barycentricCoord_apply_vertex]
    fin_cases j <;> simp [unitIntervalSimplex1D_points_zero, unitIntervalSimplex1D_points_one]
  have hx1 : barycentricCoord unitIntervalSimplex1D 1 x = x.ofLp 0 := by
    rw [h1]; rfl
  have hsum := sum_barycentricCoord unitIntervalSimplex1D x
  rw [Fin.sum_univ_two, hx1] at hsum
  exact ⟨by linarith, hx1⟩

/-- Pointwise coordinate characterization of `unitIntervalSimplex1D.closedInterior` as `[0, 1]`. -/
theorem mem_closedInterior_unitIntervalSimplex1D_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ unitIntervalSimplex1D.closedInterior ↔ 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 := by
  rw [mem_closedInterior_iff_barycentricCoord_nonneg, Fin.forall_fin_two]
  obtain ⟨h0, h1⟩ := barycentricCoord_unitIntervalSimplex1D x
  rw [h0, h1]
  constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The 1D unit-interval simplex `unitIntervalSimplex1D` has Lebesgue measure `1`. -/
theorem volume_closedInterior_unitIntervalSimplex1D :
    volume unitIntervalSimplex1D.closedInterior = 1 := by
  have heq : unitIntervalSimplex1D.closedInterior =
      {x : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, x.ofLp j ∈ Icc (0 : ℝ) 1} := by
    ext x
    rw [mem_closedInterior_unitIntervalSimplex1D_iff]
    simp [Fin.forall_fin_one, mem_Icc]
  rw [heq]
  exact volume_euclidean_unitCube 1

/-- Unconditional real volume `|unitIntervalSimplex1D| = 1`. -/
theorem volume_real_closedInterior_unitIntervalSimplex1D :
    volume.real unitIntervalSimplex1D.closedInterior = 1 := by
  rw [Measure.real, volume_closedInterior_unitIntervalSimplex1D, ENNReal.toReal_one]

/-- Unconditional 1D witness: each barycentric coordinate on `unitIntervalSimplex1D` integrates to
`1 / 2`. -/
theorem setIntegral_barycentricCoord_unitIntervalSimplex1D (i : Fin 2) :
    ∫ x in unitIntervalSimplex1D.closedInterior,
      barycentricCoord unitIntervalSimplex1D i x ∂volume = 1 / 2 := by
  rw [setIntegral_barycentricCoord_eq_volume_div,
    volume_real_closedInterior_unitIntervalSimplex1D]
  norm_num

/-- Exact 1D trapezoidal quadrature witness on `unitIntervalSimplex1D`. -/
theorem setIntegral_affineMap_unitIntervalSimplex1D (ε : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] ℝ) :
    ∫ x in unitIntervalSimplex1D.closedInterior, ε x ∂volume =
      (ε (WithLp.toLp 2 ![(0 : ℝ)]) + ε (WithLp.toLp 2 ![(1 : ℝ)])) / 2 := by
  rw [setIntegral_affineMap_eq_sum_vertices, volume_real_closedInterior_unitIntervalSimplex1D,
    Fin.sum_univ_two, unitIntervalSimplex1D_points_zero, unitIntervalSimplex1D_points_one]
  ring

/-- Pointwise coordinate characterization of `refTriangle2D.closedInterior` as
`{(x₀, x₁) | 0 ≤ x₀ ∧ 0 ≤ x₁ ∧ x₀ + x₁ ≤ 1}`. -/
theorem mem_closedInterior_refTriangle2D_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ refTriangle2D.closedInterior ↔
      0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 0 + x.ofLp 1 ≤ 1 := by
  rw [mem_closedInterior_iff_barycentricCoord_nonneg]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_refTriangle2D x
  constructor
  · intro h
    have ha := h 0; have hb := h 1; have hc := h 2
    rw [h0] at ha; rw [h1] at hb; rw [h2] at hc
    exact ⟨hb, hc, by linarith⟩
  · rintro ⟨hb, hc, ha⟩ i
    fin_cases i
    · change 0 ≤ barycentricCoord refTriangle2D 0 x; rw [h0]; linarith
    · change 0 ≤ barycentricCoord refTriangle2D 1 x; rw [h1]; exact hb
    · change 0 ≤ barycentricCoord refTriangle2D 2 x; rw [h2]; exact hc

/-- Unconditional planar area `|refTriangle2D| = 1 / 2` of the 2D reference right triangle. -/
theorem volume_real_closedInterior_refTriangle2D :
    volume.real refTriangle2D.closedInterior = 1 / 2 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := refTriangle2D.closedInterior
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ c - x
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, x.ofLp j ∈ Icc (0 : ℝ) 1}
  have hQ_vol : volume Q = 1 := volume_euclidean_unitCube 2
  have hR_hom : R = AffineMap.homothety m (-1 : ℝ) := by
    ext x j
    fin_cases j <;> simp [R, c, m, AffineMap.homothety_apply] <;> ring
  have hR_vol : volume (R '' S) = volume S := by
    rw [hR_hom, Measure.addHaar_image_homothety volume m (-1 : ℝ) S, finrank_euclideanSpace_fin]
    norm_num
  have hunion : S ∪ R '' S = Q := by
    ext x
    simp only [Q, S, mem_union, mem_image, mem_ofPred_eq, Fin.forall_fin_two, mem_Icc,
      mem_closedInterior_refTriangle2D_iff]
    constructor
    · rintro (⟨hx0, hx1, hsum⟩ | ⟨y, ⟨hy0, hy1, hysum⟩, rfl⟩)
      · exact ⟨⟨hx0, by linarith⟩, ⟨hx1, by linarith⟩⟩
      · simp only [R, c, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hx0, hx01⟩, ⟨hx1, hx11⟩⟩
      by_cases hle : x.ofLp 0 + x.ofLp 1 ≤ 1
      · exact Or.inl ⟨hx0, hx1, hle⟩
      · right
        refine ⟨c - x, ?_, sub_sub_cancel c x⟩
        simp only [c, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith, by linarith, by linarith⟩
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    EuclideanSpace.projₗ (0 : Fin 2) + EuclideanSpace.projₗ (1 : Fin 2)
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    AffineSubspace.mk' (WithLp.toLp 2 ![(1 : ℝ), 0]) (LinearMap.ker L)
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ H := htop ▸ AffineSubspace.mem_top _ _ _
    rw [AffineSubspace.mem_mk', vsub_eq_sub, zero_sub, LinearMap.mem_ker] at h0
    have hval : L (-WithLp.toLp 2 ![(1 : ℝ), 0]) = -1 := by
      simp [L, EuclideanSpace.projₗ]
    linarith
  have hH_null : volume (H : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    Measure.addHaar_affineSubspace volume H hH_ne_top
  have hinter_sub : S ∩ R '' S ⊆ (H : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro x ⟨hxS, y, hyS, rfl⟩
    rw [mem_closedInterior_refTriangle2D_iff] at hxS hyS
    simp only [R, c, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hxS
    change c - y ∈ H
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
    change (c - y - WithLp.toLp 2 ![(1 : ℝ), 0]).ofLp 0 +
      (c - y - WithLp.toLp 2 ![(1 : ℝ), 0]).ofLp 1 = 0
    simp only [c, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hinter_null : volume (S ∩ R '' S) = 0 := measure_mono_null hinter_sub hH_null
  have hadd := measure_union_add_inter' (closedInterior_measurableSet refTriangle2D) (R '' S)
    (μ := volume)
  rw [hunion, hQ_vol, hinter_null, add_zero, hR_vol] at hadd
  have hfin : volume S ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← hQ_vol, ← hunion]
    exact measure_mono subset_union_left
  have hreal : (volume S).toReal + (volume S).toReal = 1 := by
    rw [← ENNReal.toReal_add hfin hfin, ← hadd, ENNReal.toReal_one]
  change (volume S).toReal = 1 / 2
  linarith

/-- Unconditional planar witness on `refTriangle2D`: each barycentric coordinate integrates to
`1 / 6`. -/
theorem setIntegral_barycentricCoord_refTriangle2D (i : Fin 3) :
    ∫ x in refTriangle2D.closedInterior, barycentricCoord refTriangle2D i x ∂volume = 1 / 6 := by
  rw [setIntegral_barycentricCoord_eq_volume_div, volume_real_closedInterior_refTriangle2D]
  norm_num

/-- Unconditional planar vertex-average quadrature witness on `refTriangle2D`. -/
theorem setIntegral_affineMap_refTriangle2D (ε : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    ∫ x in refTriangle2D.closedInterior, ε x ∂volume =
      (ε (WithLp.toLp 2 ![(0 : ℝ), 0]) + ε (WithLp.toLp 2 ![(1 : ℝ), 0]) +
        ε (WithLp.toLp 2 ![(0 : ℝ), 1])) / 6 := by
  rw [setIntegral_affineMap_eq_sum_vertices, volume_real_closedInterior_refTriangle2D,
    Fin.sum_univ_three, refTriangle2D_points_zero, refTriangle2D_points_one,
    refTriangle2D_points_two]
  ring

end ReferenceWitnesses

end FiniteElement
