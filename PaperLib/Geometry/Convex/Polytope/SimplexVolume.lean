module

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Euclidean.SimplexMetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Measure

/-!
# Simplex Determinant Volume Formula, Cone-Pulling Decomposition, and Facet Criteria

Euclidean volume theory for $d$-simplices, convex polytopes, and determinant facet tests in
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), built on `Affine.Simplex.{volume,
stdEuclideanSimplex, orientationDet}` and `Convex.{IsPolytope, IsFacet, normalCone}`:

- **Determinant volume**: `s.volume = vol(s.closedSimplex)`, `stdEuclideanSimplex d` volume
  $(d!)^{-1}$, $(d!)^{-1}|\det(x_{j+1}-x_0)|$, bordered $(d+1)\times(d+1)$ vertex matrix
  `borderedVertexMatrix`, affine independence iff $\det \neq 0$, and `borderedDetAffineMap`.
- **Hyperplane measure and cone pulling**: proper affine subspaces are Lebesgue null, `μ.real`
  is additive over null-overlap finite unions, and $\mathrm{vol}(P) = \sum_k \mathrm{vol}(C_k)$
  for cones from $x_0 \in P$ over facets avoiding $x_0$.
- **Facet determinant criterion**: simplicial facets of $P = \mathrm{conv}(V)$ characterized by
  constant strict sign of $\det(\widehat{V}(x_0, \dots, x_{d-1}, y))$ for $y \in V \setminus F$.

## Main declarations

- `Affine.Simplex.{volume_eq_volume_real_closedSimplex, volume_stdEuclideanSimplex,
  orientationDet_eq_det_sub, volume_eq_factorial_inv_abs_det, borderedVertexMatrix,
  det_borderedVertexMatrix_eq_det_sub, volume_eq_factorial_inv_abs_det_bordered,
  det_borderedVertexMatrix_ne_zero_iff, borderedDetAffineMap,
  volume_proper_affineSubspace_eq_zero, volume_real_iUnion_eq_sum_of_null_inter}`
- `Convex.{coneVertexPoints, coneSimplex, iUnion_coneSimplex_eq, volume_inter_coneSimplex_eq_zero,
  volume_real_cone_pulling, volume_real_cone_pulling_det, volume_real_eq_sum_cone_facets,
  strictHalfspace_convexHull_iff_det_sign, isFacet_convexHull_iff_det_sign,
  isFacet_convexHull_iff_det_sign_of_extremePoints, isFacet_convexHull_finset_iff_det_sign,
  isFacet_convexHull_range_iff_det_sign}`

## References

* Felix Lotter, Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals*,
  arXiv:2412.11283 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Standard Euclidean simplex volume and determinant formulas -/

namespace Affine.Simplex

section DeterminantVolume

/-- For an `n`-simplex `s` in a finite-dimensional real inner product space `V` of dimension `n`,
`s.volume` equals the real Lebesgue measure of `s.closedSimplex`. -/
theorem volume_eq_volume_real_closedSimplex {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ} (hn : Module.finrank ℝ V = n) (s : Affine.Simplex ℝ V n) :
    s.volume = MeasureTheory.MeasureSpace.volume.real s.closedSimplex := by
  rw [s.closedSimplex_eq_closedInterior]; exact volume_eq_volume_real_closedInterior hn s

/-- For a `d`-simplex `s` in `EuclideanSpace ℝ (Fin d)`, the real Lebesgue measure of
`s.closedSimplex` equals `s.volume`. -/
theorem volume_real_closedSimplex_eq_volume {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    MeasureTheory.MeasureSpace.volume.real s.closedSimplex = s.volume :=
  (volume_eq_volume_real_closedSimplex finrank_euclideanSpace_fin s).symm

/-- The canonical Euclidean `d`-simplex `stdEuclideanSimplex d` has volume `(d!)⁻¹`. -/
theorem volume_stdEuclideanSimplex (d : ℕ) :
    (stdEuclideanSimplex d).volume = (Nat.factorial d : ℝ)⁻¹ := by
  rw [volume_eq_volume_real_closedSimplex finrank_euclideanSpace_fin,
    stdEuclideanSimplex_closedSimplex, TauCeti.volume_real_fullSimplex]

private lemma toMatrix_coordLinear {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis s.coordLinear =
      Matrix.of fun i j : Fin d ↦ (s.points j.succ - s.points 0) i := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    s.coordLinear_single, one_smul, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.of_apply]

/-- The orientation determinant `s.orientationDet` equals the determinant of the `d × d` edge
matrix with columns `s.points j.succ - s.points 0`. -/
theorem orientationDet_eq_det_sub {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.orientationDet =
      (Matrix.of fun i j : Fin d ↦ (s.points j.succ - s.points 0) i).det := by
  rw [orientationDet_def, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    toMatrix_coordLinear]

/-- For any `d`-simplex `s` in `EuclideanSpace ℝ (Fin d)`,
`s.volume = (d!)⁻¹ * |s.orientationDet|`. -/
theorem volume_eq_factorial_inv_abs_orientationDet {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.volume = (Nat.factorial d : ℝ)⁻¹ * |s.orientationDet| := by
  rw [volume_eq_volume_real_closedSimplex finrank_euclideanSpace_fin]
  have himg : s.closedSimplex = (fun v : EuclideanSpace ℝ (Fin d) ↦ s.points 0 + v) ''
      (s.coordLinear '' TauCeti.fullSimplex d) := by
    rw [← s.image_coordMap_fullSimplex, Set.image_image]; congr 1
  have hvol : MeasureTheory.MeasureSpace.volume s.closedSimplex =
      ENNReal.ofReal |s.orientationDet| *
        MeasureTheory.MeasureSpace.volume (TauCeti.fullSimplex d) := by
    rw [himg, Set.image_add_left, MeasureTheory.measure_preimage_add,
      MeasureTheory.Measure.addHaar_image_linearMap, orientationDet_def]
  rw [MeasureTheory.Measure.real, hvol, TauCeti.volume_fullSimplex, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- **Determinant formula for simplex volume**: for any `d`-simplex `s` in
`EuclideanSpace ℝ (Fin d)`,
`s.volume = (d!)⁻¹ * |(Matrix.of fun i j : Fin d ↦ (s.points j.succ - s.points 0) i).det|`. -/
theorem volume_eq_factorial_inv_abs_det {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.volume = (Nat.factorial d : ℝ)⁻¹ *
      |(Matrix.of fun i j : Fin d ↦ (s.points j.succ - s.points 0) i).det| := by
  rw [s.volume_eq_factorial_inv_abs_orientationDet, s.orientationDet_eq_det_sub]

end DeterminantVolume

section BorderedMatrix

/-- The bordered `(d + 1) × n` vertex matrix of `n` points `x : Fin n → EuclideanSpace ℝ (Fin d)`,
whose zeroth row is identically `1` and whose `(i + 1)`-st row records the `i`-th coordinates. -/
def borderedVertexMatrix {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin n) ℝ :=
  Matrix.of fun r c ↦ Fin.cases (1 : ℝ) (fun i ↦ x c i) r

/-- Definitional unfolding of `Affine.Simplex.borderedVertexMatrix`. -/
theorem borderedVertexMatrix_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    borderedVertexMatrix x = Matrix.of fun r c ↦ Fin.cases (1 : ℝ) (fun i ↦ x c i) r := by
  rfl

/-- Entry evaluation of `Affine.Simplex.borderedVertexMatrix`. -/
theorem borderedVertexMatrix_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin (d + 1)) (c : Fin n) :
    borderedVertexMatrix x r c = Fin.cases (1 : ℝ) (fun i ↦ x c i) r := by rfl

/-- Every entry in row `0` of `Affine.Simplex.borderedVertexMatrix` equals `1`. -/
@[simp, grind =]
theorem borderedVertexMatrix_zero_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin n) : borderedVertexMatrix x 0 c = 1 := by rfl

/-- Entry `(i + 1, c)` of `Affine.Simplex.borderedVertexMatrix` equals `(x c) i`. -/
@[simp, grind =]
theorem borderedVertexMatrix_succ_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (c : Fin n) : borderedVertexMatrix x i.succ c = x c i := by rfl

private def subColZeroShear (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ -1) c) (fun i ↦ if i.succ = c then 1 else 0) r

private lemma det_subColZeroShear (d : ℕ) : (subColZeroShear d).det = 1 := by
  let e : Fin 1 ⊕ Fin d ≃ Fin (d + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun s ↦ by
        rcases s with a | j
        · fin_cases a; rfl
        · simp
      right_inv := fun r ↦ Fin.cases (by simp) (fun i ↦ by simp) r }
  have hblk : (subColZeroShear d).submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ ↦ -1)
        (0 : Matrix (Fin d) (Fin 1) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext r c; rcases r with a | i <;> rcases c with b | j
    · fin_cases a; fin_cases b; simp [subColZeroShear, e]
    · fin_cases a; simp [subColZeroShear, e]
    · fin_cases b; simp [subColZeroShear, e]
    · simp [subColZeroShear, e, Matrix.one_apply, eq_comm]
  rw [← Matrix.det_submatrix_equiv_self e (subColZeroShear d), hblk,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

/-- **Bordered determinant identity**: subtracting column `0` from the remaining columns reduces
`(borderedVertexMatrix x).det` to the `d × d` edge-difference determinant. -/
theorem det_borderedVertexMatrix_eq_det_sub {d : ℕ}
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (borderedVertexMatrix x).det =
      (Matrix.of fun i j : Fin d ↦ (x j.succ - x 0) i).det := by
  let M := borderedVertexMatrix x * subColZeroShear d
  have hMdet : M.det = (borderedVertexMatrix x).det := by
    rw [Matrix.det_mul, det_subColZeroShear, mul_one]
  have hM00 : M 0 0 = 1 := by
    simp only [M, Matrix.mul_apply, Fin.sum_univ_succ, borderedVertexMatrix_zero_apply,
      subColZeroShear, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero,
      ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
  have hM0s (j : Fin d) : M 0 j.succ = 0 := by
    simp only [M, Matrix.mul_apply, Fin.sum_univ_succ, borderedVertexMatrix_zero_apply,
      subColZeroShear, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, one_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [(Fin.succ_injective _).ne hk]
    · simp
  have hMss (i j : Fin d) : M i.succ j.succ = (x j.succ - x 0) i := by
    simp only [M, Matrix.mul_apply, Fin.sum_univ_succ, borderedVertexMatrix_succ_apply,
      subColZeroShear, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_neg, mul_one]
    rw [Finset.sum_eq_single j]
    · simp [PiLp.sub_apply]; ring
    · intro k _ hk; simp [(Fin.succ_injective _).ne hk]
    · simp
  rw [← hMdet, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, hM00, Fin.val_succ, hM0s, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  congr 1; ext i j; exact hMss i j

/-- **Bordered determinant formula for simplex volume**: for any `d`-simplex `s` in
`EuclideanSpace ℝ (Fin d)`, `s.volume = (d!)⁻¹ * |(borderedVertexMatrix s.points).det|`. -/
theorem volume_eq_factorial_inv_abs_det_bordered {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.volume = (Nat.factorial d : ℝ)⁻¹ * |(borderedVertexMatrix s.points).det| := by
  rw [s.volume_eq_factorial_inv_abs_det, det_borderedVertexMatrix_eq_det_sub]

/-- A `(d + 1)`-tuple of points in `EuclideanSpace ℝ (Fin d)` has nonzero bordered determinant if
and only if it is affinely independent over `ℝ`. -/
theorem det_borderedVertexMatrix_ne_zero_iff {d : ℕ}
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (borderedVertexMatrix x).det ≠ 0 ↔ AffineIndependent ℝ x := by
  rw [det_borderedVertexMatrix_eq_det_sub, affineIndependent_iff_linearIndependent_sub_zero]
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ x j.succ - x 0
  have hmat : b.toMatrix v = Matrix.of fun i j : Fin d ↦ (x j.succ - x 0) i := by
    ext i j; rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, Matrix.of_apply]
  rw [← hmat, ← Module.Basis.det_apply, ← isUnit_iff_ne_zero, ← Module.Basis.is_basis_iff_det]
  refine ⟨fun h ↦ h.1, fun hli ↦ ⟨hli, ?_⟩⟩
  exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

/-- A `(d + 1)`-tuple of points in `EuclideanSpace ℝ (Fin d)` has bordered determinant zero if and
only if it is not affinely independent over `ℝ`. -/
theorem det_borderedVertexMatrix_eq_zero_iff {d : ℕ}
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (borderedVertexMatrix x).det = 0 ↔ ¬ AffineIndependent ℝ x :=
  not_iff_not.mp (by simpa using det_borderedVertexMatrix_ne_zero_iff x)

private lemma affineIndependent_snoc_iff {d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin d)} (hx : AffineIndependent ℝ x)
    (y : EuclideanSpace ℝ (Fin d)) :
    AffineIndependent ℝ (Fin.snoc x y) ↔ y ∉ affineSpan ℝ (Set.range x) := by
  have himg : (Fin.snoc x y) '' {j : Fin (d + 1) | j ≠ Fin.last d} = Set.range x := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]; constructor
    · rintro ⟨j, hj, rfl⟩; obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      exact ⟨k, by simp⟩
    · rintro ⟨k, rfl⟩; exact ⟨k.castSucc, Fin.castSucc_ne_last k, by simp⟩
  refine ⟨fun h hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have hnot := h.notMem_affineSpan_sdiff (Fin.last d) Set.univ
    have hsdiff : (Fin.snoc x y) '' (Set.univ \ {Fin.last d}) = Set.range x := by
      rw [show (Set.univ \ {Fin.last d} : Set (Fin (d + 1))) = {j | j ≠ Fin.last d} from by
        ext; simp]; exact himg
    rw [hsdiff, Fin.snoc_last] at hnot; exact hnot hmem
  · refine AffineIndependent.affineIndependent_of_notMem_span (i := Fin.last d) ?_ ?_
    · let e : Fin d ≃ {j : Fin (d + 1) // j ≠ Fin.last d} :=
        { toFun := fun k ↦ ⟨k.castSucc, Fin.castSucc_ne_last k⟩
          invFun := fun j ↦ j.val.castPred j.property
          left_inv := fun k ↦ by simp
          right_inv := fun j ↦ Subtype.ext (by simp) }
      have hcomp : (fun k : Fin d ↦
          (Fin.snoc x y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (e k).val) = x := by
        funext k; change (Fin.snoc x y : Fin (d + 1) → _) k.castSucc = x k
        exact Fin.snoc_castSucc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) y x k
      rw [← affineIndependent_equiv e]; simpa [Function.comp_def, hcomp] using hx
    · simpa [himg] using hnot

/-- When `x : Fin d → EuclideanSpace ℝ (Fin d)` is affinely independent, the bordered determinant
of `Fin.snoc x y` vanishes if and only if `y ∈ affineSpan ℝ (Set.range x)`. -/
theorem det_borderedVertexMatrix_snoc_eq_zero_iff {d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin d)} (hx : AffineIndependent ℝ x)
    (y : EuclideanSpace ℝ (Fin d)) :
    (borderedVertexMatrix (Fin.snoc x y)).det = 0 ↔ y ∈ affineSpan ℝ (Set.range x) := by
  rw [det_borderedVertexMatrix_eq_zero_iff, affineIndependent_snoc_iff hx, not_not]

private noncomputable def borderedDetCofactor {d : ℕ}
    (x : Fin d → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1)) : ℝ :=
  (-1 : ℝ) ^ ((r : ℕ) + d) * ((borderedVertexMatrix x).submatrix r.succAbove id).det

private lemma det_borderedVertexMatrix_snoc_eq {d : ℕ}
    (x : Fin d → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    (borderedVertexMatrix (Fin.snoc x y)).det =
      borderedDetCofactor x 0 + ∑ i : Fin d, borderedDetCofactor x i.succ * y i := by
  rw [Matrix.det_succ_column (borderedVertexMatrix (Fin.snoc x y)) (Fin.last d),
    Fin.sum_univ_succ]
  have hsub (r : Fin (d + 1)) :
      ((borderedVertexMatrix (Fin.snoc x y)).submatrix r.succAbove (Fin.last d).succAbove).det =
        ((borderedVertexMatrix x).submatrix r.succAbove id).det := by
    congr 1; ext a b; simp [borderedVertexMatrix_apply, Fin.succAbove_last]
  simp_rw [hsub]
  simp only [Fin.val_zero, Fin.val_last, borderedVertexMatrix_zero_apply, Fin.snoc_last, mul_one,
    Fin.val_succ, borderedVertexMatrix_succ_apply, borderedDetCofactor]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- The continuous affine functional `y ↦ (borderedVertexMatrix (Fin.snoc x y)).det` on
`EuclideanSpace ℝ (Fin d)` induced by `d` points `x : Fin d → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def borderedDetAffineMap {d : ℕ}
    (x : Fin d → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ where
  toFun y := (borderedVertexMatrix (Fin.snoc x y)).det
  linear := ∑ i : Fin d, borderedDetCofactor x i.succ •
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).toLinearMap
  map_vadd' p v := by
    simp only [vadd_eq_add, det_borderedVertexMatrix_snoc_eq, LinearMap.sum_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
      PiLp.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]; ring
  cont := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (borderedVertexMatrix (Fin.snoc x y)).det) =
        fun y ↦ borderedDetCofactor x 0 + ∑ i : Fin d, borderedDetCofactor x i.succ * y i :=
      funext (det_borderedVertexMatrix_snoc_eq x)
    have hcoord (i : Fin d) : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ y i := by
      have h : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) =
          innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) :=
        funext fun y ↦ by simp [EuclideanSpace.inner_single_left]
      rw [h]; fun_prop
    rw [heq]; fun_prop

/-- Definitional unfolding of `Affine.Simplex.borderedDetAffineMap`. -/
theorem borderedDetAffineMap_def {d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin d)) :
    ⇑(borderedDetAffineMap x) = fun y ↦ (borderedVertexMatrix (Fin.snoc x y)).det := by rfl

/-- Pointwise evaluation of `Affine.Simplex.borderedDetAffineMap`. -/
@[simp, grind =]
theorem borderedDetAffineMap_apply {d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    borderedDetAffineMap x y = (borderedVertexMatrix (Fin.snoc x y)).det := by rfl

/-- `borderedDetAffineMap x` vanishes at each vertex `x k`. -/
theorem borderedDetAffineMap_apply_vertex {d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin d))
    (k : Fin d) : borderedDetAffineMap x (x k) = 0 := by
  rw [borderedDetAffineMap_apply]
  refine Matrix.det_zero_of_column_eq (i := k.castSucc) (j := Fin.last d)
    (Fin.castSucc_ne_last k) fun r ↦ Fin.cases (by simp) (fun i ↦ by simp) r

/-- When `1 ≤ d` and `x : Fin d → EuclideanSpace ℝ (Fin d)` is affinely independent, the linear
part of `borderedDetAffineMap x` is nonzero. -/
theorem borderedDetAffineMap_contLinear_ne_zero {d : ℕ} (hd : 1 ≤ d)
    {x : Fin d → EuclideanSpace ℝ (Fin d)} (hx : AffineIndependent ℝ x) :
    (borderedDetAffineMap x).contLinear ≠ 0 := by
  intro h0; obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); subst hk
  have hlt : affineSpan ℝ (Set.range x) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) = k + 1 := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
        finrank_euclideanSpace_fin]
    have hle := finrank_vectorSpan_range_le ℝ x (Fintype.card_fin (k + 1)); omega
  obtain ⟨z, hznot⟩ : ∃ z : EuclideanSpace ℝ (Fin (k + 1)), z ∉ affineSpan ℝ (Set.range x) := by
    by_contra hall; push Not at hall; exact hlt.ne (eq_top_iff.mpr fun z _ ↦ hall z)
  have hne0 : borderedDetAffineMap x z ≠ 0 :=
    (borderedDetAffineMap_apply x z).symm ▸
      (det_borderedVertexMatrix_snoc_eq_zero_iff hx z).not.mpr hznot
  have hdiff := (borderedDetAffineMap x).contLinear_apply_vsub z (x 0)
  rw [h0, zero_apply, borderedDetAffineMap_apply_vertex, vsub_eq_sub, sub_zero] at hdiff
  exact hne0 hdiff.symm

end BorderedMatrix

/-! ### 2. Hyperplane null measure and finite additivity -/

section MeasureLemmas

/-- Any proper affine subspace `S < ⊤` of `EuclideanSpace ℝ (Fin d)` has Lebesgue measure zero. -/
theorem volume_proper_affineSubspace_eq_zero {d : ℕ}
    (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (hS : S < ⊤) :
    MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume S hS.ne

/-- Finite additivity of `μ.real` over a finite family of measurable sets of finite measure with
pairwise measure-zero intersections. -/
theorem volume_real_iUnion_eq_sum_of_null_inter {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) {ι : Type*} [Fintype ι] (S : ι → Set E)
    (hmeas : ∀ i, MeasurableSet (S i)) (hfin : ∀ i, μ (S i) ≠ ⊤)
    (hdisj : ∀ i j, i ≠ j → μ (S i ∩ S j) = 0) :
    μ.real (⋃ i, S i) = ∑ i, μ.real (S i) := by
  have hbi : (⋃ i, S i) = ⋃ i ∈ Finset.univ, S i := by simp
  rw [hbi]; exact MeasureTheory.measureReal_biUnion_finset₀ (fun i _ j _ hij ↦ hdisj i j hij)
    (fun i _ ↦ (hmeas i).nullMeasurableSet) fun i _ ↦ hfin i

end MeasureLemmas

end Affine.Simplex

/-! ### 3. Cone-pulling simplex decomposition and volume formula -/

namespace Convex
open _root_.PaperLib.Convex

section ConePulling

private lemma vectorSpan_eq_top_of_nonempty_interior {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hPint : (interior P).Nonempty) :
    vectorSpan ℝ P = ⊤ := by
  obtain ⟨p, hp⟩ := hPint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  rw [eq_top_iff]; intro v _
  let t : ℝ := r / (2 * (‖v‖ + 1)); have ht : 0 < t := div_pos hr (by positivity)
  have hmem : p + t • v ∈ P := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith [norm_nonneg v]
  have hsub : t • v ∈ vectorSpan ℝ P := by
    simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
  simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ P).smul_mem t⁻¹ hsub

private lemma affineDim_eq_of_nonempty_interior {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hPint : (interior P).Nonempty) : affineDim P = d := by
  rw [affineDim_def, vectorSpan_eq_top_of_nonempty_interior hPint, finrank_top,
    finrank_euclideanSpace_fin]

private lemma facet_normal_halfspace {d : ℕ}
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) (hQ : IsFacet P Q) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖u‖ = 1 ∧ u ∈ normalCone P Q ∧ Q = supportFaceSet P u ∧
      (∀ z ∈ P, ⟪z, u⟫ ≤ c) ∧ (∀ z ∈ Q, ⟪z, u⟫ = c) ∧
      (∀ z ∈ P, z ∉ Q → ⟪z, u⟫ < c) ∧ (∀ z ∈ affineSpan ℝ Q, ⟪z, u⟫ = c) := by
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hQ
  obtain ⟨y₀, hy₀⟩ := hQ.nonempty; let c : ℝ := ⟪y₀, u⟫
  have hsupp : Q = supportFaceSet P u :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hQ hu_norm hu_mem).1
  have hle : ∀ z ∈ P, ⟪z, u⟫ ≤ c := fun z hz ↦ (hu_mem hy₀).2 z hz
  have heq : ∀ z ∈ Q, ⟪z, u⟫ = c := fun z hz ↦
    le_antisymm (hle z (hQ.isFace.subset hz)) ((hu_mem hz).2 y₀ (hQ.isFace.subset hy₀))
  have hlt : ∀ z ∈ P, z ∉ Q → ⟪z, u⟫ < c := fun z hzP hzQ ↦
    lt_of_le_of_ne (hle z hzP) fun hzc ↦ hzQ (hsupp ▸ ⟨hzP, fun y hyP ↦ hzc ▸ hle y hyP⟩)
  have haff : ∀ z ∈ affineSpan ℝ Q, ⟪z, u⟫ = c := fun z hz ↦ by
    have hvsub : z - y₀ ∈ vectorSpan ℝ Q := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ Q hy₀)
    have horth : ⟪z - y₀, u⟫ = 0 :=
      (Submodule.mem_orthogonal (vectorSpan ℝ Q) u).mp
        (normalCone_subset_orthogonal_vectorSpan P Q hu_mem) (z - y₀) hvsub
    rw [inner_sub_left] at horth; linarith
  exact ⟨u, c, hu_norm, hu_mem, hsupp, hle, heq, hlt, haff⟩

/-- Vertex tuple `Fin (d + 1) → EuclideanSpace ℝ (Fin d)` forming the cone from `x₀` over a
`(d - 1)`-simplex `f` (when `1 ≤ d`). -/
def coneVertexPoints {d : ℕ} (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    (f : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1)) :
    Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases x₀ (fun j : Fin d ↦ f.points (Fin.cast (by omega) j))

/-- Definitional unfolding of `Convex.coneVertexPoints`. -/
theorem coneVertexPoints_def {d : ℕ} (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    (f : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1)) :
    coneVertexPoints hd x₀ f =
      Fin.cases x₀ (fun j : Fin d ↦ f.points (Fin.cast (by omega) j)) := by rfl

/-- The apex vertex of `Convex.coneVertexPoints` is `x₀`. -/
@[simp, grind =]
theorem coneVertexPoints_zero {d : ℕ} (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    (f : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1)) :
    coneVertexPoints hd x₀ f 0 = x₀ := by rfl

/-- The `(j + 1)`-st vertex of `Convex.coneVertexPoints` is `f.points (Fin.cast _ j)`. -/
@[simp, grind =]
theorem coneVertexPoints_succ {d : ℕ} (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    (f : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1)) (j : Fin d) :
    coneVertexPoints hd x₀ f j.succ = f.points (Fin.cast (by omega) j) := by rfl

/-- If `P ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) is a polytope with nonempty interior, `x₀ ∈ P`,
and `f` is a `(d - 1)`-simplex whose closed simplex is a facet of `P` not containing `x₀`, then
`coneVertexPoints hd x₀ f` is affinely independent. -/
theorem affineIndependent_coneVertexPoints {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    (f : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1))
    (hf_facet : IsFacet P f.closedSimplex) (hf_not : x₀ ∉ f.closedSimplex) :
    AffineIndependent ℝ (coneVertexPoints hd x₀ f) := by
  obtain ⟨u, c, -, -, -, -, -, hlt, haff⟩ := facet_normal_halfspace hP hPint hf_facet
  have hx₀_lt : ⟪x₀, u⟫ < c := hlt x₀ hx₀ hf_not
  have hx₀_notMem : x₀ ∉ affineSpan ℝ (Set.range f.points) := fun hmem ↦ by
    rw [← affineSpan_convexHull (Set.range f.points), ← f.closedSimplex_def] at hmem
    linarith [haff x₀ hmem]
  have himg : coneVertexPoints hd x₀ f '' {j : Fin (d + 1) | j ≠ 0} = Set.range f.points := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]; constructor
    · rintro ⟨j, hj, rfl⟩; obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
      exact ⟨Fin.cast (by omega) k, by simp⟩
    · rintro ⟨k, rfl⟩; exact ⟨(Fin.cast (by omega) k).succ, Fin.succ_ne_zero _, by simp⟩
  refine AffineIndependent.affineIndependent_of_notMem_span (i := (0 : Fin (d + 1))) ?_ ?_
  · let e : Fin (d - 1 + 1) ≃ {j : Fin (d + 1) // j ≠ 0} :=
      { toFun := fun k ↦ ⟨(Fin.cast (by omega) k).succ, Fin.succ_ne_zero _⟩
        invFun := fun j ↦ Fin.cast (by omega) (j.val.pred j.property)
        left_inv := fun k ↦ by ext; simp
        right_inv := fun j ↦ Subtype.ext (by simp) }
    rw [← affineIndependent_equiv e]
    have hcomp : (fun k : Fin (d - 1 + 1) ↦ coneVertexPoints hd x₀ f (e k).val) = f.points := by
      ext k; simp [e]
    simpa [Function.comp_def, hcomp] using f.independent
  · simpa [himg] using hx₀_notMem

/-- The cone `d`-simplex formed by joining `x₀ ∈ P` to a `(d - 1)`-simplex facet `f` of `P`
avoiding `x₀`. -/
noncomputable def coneSimplex {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    (f : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1))
    (hf_facet : IsFacet P f.closedSimplex) (hf_not : x₀ ∉ f.closedSimplex) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  ⟨coneVertexPoints hd x₀ f, affineIndependent_coneVertexPoints hd hP hPint hx₀ f hf_facet hf_not⟩

/-- Definitional unfolding of `Convex.coneSimplex`. -/
theorem coneSimplex_def {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    (f : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1))
    (hf_facet : IsFacet P f.closedSimplex) (hf_not : x₀ ∉ f.closedSimplex) :
    coneSimplex hd hP hPint hx₀ f hf_facet hf_not =
      ⟨coneVertexPoints hd x₀ f,
        affineIndependent_coneVertexPoints hd hP hPint hx₀ f hf_facet hf_not⟩ := by rfl

/-- Vertex map of `Convex.coneSimplex`. -/
@[simp, grind =]
theorem coneSimplex_points {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    (f : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1))
    (hf_facet : IsFacet P f.closedSimplex) (hf_not : x₀ ∉ f.closedSimplex) :
    (coneSimplex hd hP hPint hx₀ f hf_facet hf_not).points =
      coneVertexPoints hd x₀ f := by rfl

private lemma exists_facet_cone_mem {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ y : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ P) (hy : y ∈ P) (hyx₀ : y ≠ x₀) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin d)), IsFacet P Q ∧ x₀ ∉ Q ∧
      ∃ t : ℝ, 1 ≤ t ∧ x₀ + t • (y - x₀) ∈ Q := by
  classical
  obtain ⟨u, c, huc, hPeq⟩ := hP.eq_iInter_facet_halfspace hPint
  let : Fintype {Q : Set (EuclideanSpace ℝ (Fin d)) // IsFacet P Q} := hP.finite_facets.fintype
  let posFacets : Finset {Q : Set (EuclideanSpace ℝ (Fin d)) // IsFacet P Q} :=
    Finset.univ.filter fun Q ↦ 0 < ⟪y - x₀, u Q⟫
  have hmem_le (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ P)
      (Q : {Q : Set (EuclideanSpace ℝ (Fin d)) // IsFacet P Q}) : ⟪z, u Q⟫ ≤ c Q :=
    Set.mem_iInter.mp (hPeq ▸ hz) Q
  have hpos_ne : posFacets.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hray : ∀ t : ℝ, 0 < t → x₀ + t • (y - x₀) ∈ P := fun t ht ↦ by
      rw [hPeq, Set.mem_iInter]; intro Q
      have hQle : ⟪y - x₀, u Q⟫ ≤ 0 := by
        by_contra hlt; push Not at hlt
        exact Finset.notMem_empty Q (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hlt⟩)
      rw [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left]; nlinarith [hmem_le x₀ hx₀ Q]
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall
      (c := (0 : EuclideanSpace ℝ (Fin d))).mp hP.isCompact.isBounded
    have hvp : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx₀)
    let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖y - x₀‖; have htp : 0 < t := div_pos (by positivity) hvp
    have hm : ‖x₀ + t • (y - x₀)‖ ≤ R := by simpa [dist_zero_right] using hR (hray t htp)
    have htri : ‖t • (y - x₀)‖ ≤ ‖x₀ + t • (y - x₀)‖ + ‖x₀‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (x₀ + t • (y - x₀)) x₀
    have htv : ‖t • (y - x₀)‖ = max R 0 + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg htp.le, div_mul_cancel₀ _ hvp.ne']
    linarith [le_max_left R 0]
  let tRatio : {Q : Set (EuclideanSpace ℝ (Fin d)) // IsFacet P Q} → ℝ :=
    fun Q ↦ (c Q - ⟪x₀, u Q⟫) / ⟪y - x₀, u Q⟫
  obtain ⟨Q₀, hQ₀pos, hQ₀min⟩ := Finset.exists_min_image posFacets tRatio hpos_ne
  have hQ₀_dir : 0 < ⟪y - x₀, u Q₀⟫ := (Finset.mem_filter.mp hQ₀pos).2
  have ht₀_ge : 1 ≤ tRatio Q₀ := by
    rw [one_le_div hQ₀_dir, inner_sub_left]; linarith [hmem_le y hy Q₀]
  let t₀ : ℝ := tRatio Q₀; let q : EuclideanSpace ℝ (Fin d) := x₀ + t₀ • (y - x₀)
  have hqP : q ∈ P := by
    rw [hPeq, Set.mem_iInter]; intro Q
    rw [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left]
    by_cases hQ : Q ∈ posFacets
    · have hmul := (le_div_iff₀ (Finset.mem_filter.mp hQ).2).mp (hQ₀min Q hQ); linarith
    · have hdir_le : ⟪y - x₀, u Q⟫ ≤ 0 := by
        by_contra hlt; push Not at hlt; exact hQ (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hlt⟩)
      nlinarith [hmem_le x₀ hx₀ Q]
  have hq_eq : ⟪q, u Q₀⟫ = c Q₀ := by
    dsimp [q, t₀, tRatio]
    rw [inner_add_left, real_inner_smul_left, div_mul_cancel₀ _ hQ₀_dir.ne']; ring
  have hqQ₀ : q ∈ Q₀.val := by
    rw [(huc Q₀).2.2.1, mem_supportFaceSet_iff]
    exact ⟨hqP, fun z hzP ↦ by linarith [hmem_le z hzP Q₀]⟩
  have hx₀_not_Q₀ : x₀ ∉ Q₀.val := fun hx₀Q₀ ↦ by
    have hx₀_eq : ⟪x₀, u Q₀⟫ = c Q₀ := (huc Q₀).2.2.2 x₀ hx₀Q₀
    have hmul : t₀ * ⟪y - x₀, u Q₀⟫ = c Q₀ - ⟪x₀, u Q₀⟫ := by
      dsimp [t₀, tRatio]; rw [div_mul_cancel₀ _ hQ₀_dir.ne']
    linarith [mul_pos (by linarith : 0 < t₀) hQ₀_dir]
  exact ⟨Q₀.val, Q₀.property, hx₀_not_Q₀, t₀, ht₀_ge, hqQ₀⟩

/-- **Cone-pulling cover**: the closed cone simplices `(coneSimplex ... k).closedSimplex`
cover `P`. -/
theorem iUnion_coneSimplex_eq {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    {ι : Type*} (F : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1))
    (hF : ∀ k, IsFacet P (F k).closedSimplex ∧ x₀ ∉ (F k).closedSimplex)
    (hF_surj : ∀ Q, IsFacet P Q → x₀ ∉ Q → ∃ k, Q = (F k).closedSimplex) :
    P = ⋃ k : ι, (coneSimplex hd hP hPint hx₀ (F k) (hF k).1 (hF k).2).closedSimplex := by
  refine Subset.antisymm (fun y hyP ↦ ?_) (Set.iUnion_subset fun k ↦ ?_)
  · by_cases hyx₀ : y = x₀
    · subst hyx₀; have ⟨p₀, hp₀⟩ := hPint
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
      let p₁ : EuclideanSpace ℝ (Fin d) := p₀ + (r / 2) • e₀
      have hp₁P : p₁ ∈ P := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), show ‖e₀‖ = 1 from by simp [e₀], mul_one]; linarith
      have hp₀₁ : p₁ ≠ p₀ := fun heq ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) heq
        simp [p₁, e₀] at h0; linarith
      obtain ⟨y', hy'P, hy'ne⟩ : ∃ y' ∈ P, y' ≠ y :=
        if h0 : p₀ = y then ⟨p₁, hp₁P, h0 ▸ hp₀₁⟩ else ⟨p₀, interior_subset hp₀, h0⟩
      obtain ⟨Q, hQ, hx₀Q, -, -, -⟩ := exists_facet_cone_mem hP hPint hyP hy'P hy'ne
      obtain ⟨k, -⟩ := hF_surj Q hQ hx₀Q; refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simpa only [coneSimplex_points, coneVertexPoints_zero] using
        (coneSimplex hd hP hPint hx₀ (F k) (hF k).1 (hF k).2).point_mem_closedSimplex 0
    · obtain ⟨Q, hQ, hx₀Q, t, ht, hqQ⟩ := exists_facet_cone_mem hP hPint hx₀ hyP hyx₀
      obtain ⟨k, rfl⟩ := hF_surj Q hQ hx₀Q
      let s := coneSimplex hd hP hPint hx₀ (F k) (hF k).1 (hF k).2
      have hsub_F : (F k).closedSimplex ⊆ s.closedSimplex := by
        rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def]
        exact convexHull_mono
          (by rintro _ ⟨i, rfl⟩; exact ⟨(Fin.cast (by omega) i).succ, by simp [s]⟩)
      have hx₀s : x₀ ∈ s.closedSimplex := by
        have h0 : s.points 0 = x₀ := by simp [s]
        rw [← h0]; exact s.point_mem_closedSimplex 0
      have hy_combo : (1 - t⁻¹) • x₀ + t⁻¹ • (x₀ + t • (y - x₀)) = y := by
        have htpos : 0 < t := by linarith
        rw [smul_add, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul, sub_smul, one_smul]; abel
      exact Set.mem_iUnion.mpr ⟨k, hy_combo ▸ s.convex_closedSimplex hx₀s (hsub_F hqQ)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)) (inv_nonneg.mpr (by linarith))
        (sub_add_cancel 1 t⁻¹)⟩
  · rw [Affine.Simplex.closedSimplex_def]; refine convexHull_min ?_ hP.convex
    rintro _ ⟨i, rfl⟩; refine Fin.cases (by simpa using hx₀) (fun j ↦ ?_) i
    simp only [coneSimplex_points, coneVertexPoints_succ]
    exact (hF k).1.isFace.subset ((F k).point_mem_closedSimplex _)

private lemma cone_ray_from_openSimplex {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    (f : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1))
    (hf_facet : IsFacet P f.closedSimplex) (hf_not : x₀ ∉ f.closedSimplex)
    {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ (coneSimplex hd hP hPint hx₀ f hf_facet hf_not).openSimplex) :
    ∃ (a : ℝ) (w : Fin (d - 1 + 1) → ℝ) (q : EuclideanSpace ℝ (Fin d)),
      0 < a ∧ (∀ r, 0 < w r) ∧ ∑ r, w r = 1 ∧
      q = ∑ r, w r • f.points r ∧ q ∈ f.closedSimplex ∧ z - x₀ = a • (q - x₀) := by
  let s := coneSimplex hd hP hPint hx₀ f hf_facet hf_not
  obtain ⟨α, hα_pos, _, hαz⟩ := s.mem_openSimplex_iff.mp hz
  let a : ℝ := ∑ i : Fin d, α i; let i₀ : Fin d := ⟨0, hd⟩
  have ha_pos : 0 < a := Finset.sum_pos (fun i _ ↦ hα_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  let e : Fin (d - 1 + 1) ≃ Fin d := finCongr (by omega)
  let w : Fin (d - 1 + 1) → ℝ := fun r ↦ α (e r) / a
  have hw_pos : ∀ r, 0 < w r := fun r ↦ div_pos (hα_pos _) ha_pos
  have hw_sum : ∑ r, w r = 1 := by
    rw [← Finset.sum_div, Equiv.sum_comp e]; exact div_self ha_pos.ne'
  let q : EuclideanSpace ℝ (Fin d) := ∑ r, w r • f.points r
  have hsum_cast : (∑ i : Fin d, α i • f.points (Fin.cast (by omega) i)) = a • q := by
    dsimp [q, w]; rw [Finset.smul_sum, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he1 : e.symm i = Fin.cast (by omega) i := Fin.ext (by simp [e])
    rw [e.apply_symm_apply, he1, smul_smul, mul_div_cancel₀ _ ha_pos.ne']
  have hz_eq : z - x₀ = a • (q - x₀) := by
    rw [← hαz, Affine.Simplex.coordMap_apply]
    simp only [s, coneSimplex_points, coneVertexPoints_zero, coneVertexPoints_succ,
      add_sub_cancel_left]
    rw [smul_sub, ← hsum_cast]; simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
  exact ⟨a, w, q, ha_pos, hw_pos, hw_sum, rfl,
    f.mem_closedSimplex_iff.mpr ⟨w, fun r ↦ (hw_pos r).le, hw_sum, rfl⟩, hz_eq⟩

private lemma cone_ray_coeff_le {d : ℕ}
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ q₁ q₂ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    (hQ : IsFacet P Q) (hx₀Q : x₀ ∉ Q) (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ P) {a b : ℝ} (hb : 0 ≤ b)
    (hray : a • (q₁ - x₀) = b • (q₂ - x₀)) : a ≤ b := by
  obtain ⟨u, c, -, -, -, hle, heq, hlt, -⟩ := facet_normal_halfspace hP hPint hQ
  have h1 : a * (c - ⟪x₀, u⟫) = b * (⟪q₂, u⟫ - ⟪x₀, u⟫) := by
    simpa [real_inner_smul_left, inner_sub_left, heq q₁ hq₁] using congrArg (fun v ↦ ⟪v, u⟫) hray
  exact le_of_mul_le_mul_right
    (h1 ▸ mul_le_mul_of_nonneg_left (sub_le_sub_right (hle q₂ hq₂) _) hb)
    (sub_pos.mpr (hlt x₀ hx₀ hx₀Q))

/-- Distinct cone simplices `(coneSimplex ... k)` and `(coneSimplex ... l)` (`k ≠ l`) have
intersection of Lebesgue measure zero. -/
theorem volume_inter_coneSimplex_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    {ι : Type*} (F : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1))
    (hF : ∀ k, IsFacet P (F k).closedSimplex ∧ x₀ ∉ (F k).closedSimplex)
    (hF_inj : Pairwise (fun k l ↦ (F k).closedSimplex ≠ (F l).closedSimplex))
    {k l : ι} (hkl : k ≠ l) :
    MeasureTheory.volume
      ((coneSimplex hd hP hPint hx₀ (F k) (hF k).1 (hF k).2).closedSimplex ∩
        (coneSimplex hd hP hPint hx₀ (F l) (hF l).1 (hF l).2).closedSimplex) = 0 := by
  let sk := coneSimplex hd hP hPint hx₀ (F k) (hF k).1 (hF k).2
  let sl := coneSimplex hd hP hPint hx₀ (F l) (hF l).1 (hF l).2
  refine Convex.aedisjoint_of_disjoint_interior sk.convex_closedSimplex sl.convex_closedSimplex ?_
  rw [← Affine.Simplex.openSimplex_def, ← Affine.Simplex.openSimplex_def, Set.disjoint_left]
  intro z hzk hzl
  obtain ⟨a, wk, qk, ha_pos, hwk_pos, hwk_sum, hqk_eq, hqk_mem, hzk_eq⟩ :=
    cone_ray_from_openSimplex hd hP hPint hx₀ (F k) (hF k).1 (hF k).2 hzk
  obtain ⟨b, -, ql, hb_pos, -, -, -, hql_mem, hzl_eq⟩ :=
    cone_ray_from_openSimplex hd hP hPint hx₀ (F l) (hF l).1 (hF l).2 hzl
  have hray : a • (qk - x₀) = b • (ql - x₀) := hzk_eq.symm.trans hzl_eq
  have haeq : a = b := le_antisymm
    (cone_ray_coeff_le hP hPint hx₀ (hF k).1 (hF k).2 hqk_mem
      ((hF l).1.isFace.subset hql_mem) hb_pos.le hray)
    (cone_ray_coeff_le hP hPint hx₀ (hF l).1 (hF l).2 hql_mem
      ((hF k).1.isFace.subset hqk_mem) ha_pos.le hray.symm)
  have hqeq : qk = ql := by
    have h1 : a • qk - a • x₀ = a • ql - a • x₀ := by simpa [smul_sub, haeq] using hray
    have h2 : a • qk = a • ql := sub_left_inj.mp h1
    have hdiff : a • (qk - ql) = 0 := by rw [smul_sub, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left ha_pos.ne')
  have hFk_sub : (F k).closedSimplex ⊆ (F l).closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def]
    refine convexHull_min ?_ ((hF l).1.isFace.convex hP.convex); rintro _ ⟨r, rfl⟩
    have hcm : Finset.univ.centerMass wk (F k).points = qk := by
      rw [Finset.centerMass, hwk_sum, inv_one, one_smul, hqk_eq]
    have hzP : convexHull ℝ ((F k).points '' (Finset.univ : Finset (Fin (d - 1 + 1)))) ⊆ P := by
      simpa [Affine.Simplex.closedSimplex_def] using (hF k).1.isFace.subset
    exact (hF l).1.isFace.isExtreme.mem_of_centerMass_mem (fun r _ ↦ (hwk_pos r).le) hzP
      (hcm ▸ hqeq ▸ hql_mem) (Finset.mem_univ r) (hwk_pos r)
  obtain ⟨ul, -, hul_norm, hul_mem, hul_supp, -⟩ := facet_normal_halfspace hP hPint (hF l).1
  have hsupp_k := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint (hF k).1 hul_norm
    (normalCone_antitone P hFk_sub hul_mem)).1
  exact hF_inj hkl (hsupp_k.trans hul_supp.symm)

/-- **Cone-pulling volume formula**: for a full-dimensional polytope `P` in
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), a point `x₀ ∈ P`, and a finite family `F` of
`(d - 1)`-simplices enumerating the facets of `P` avoiding `x₀`, the volume of `P` equals the sum
of the volumes of the cone simplices `(coneSimplex ... k)`. -/
theorem volume_real_cone_pulling {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    {ι : Type*} [Fintype ι] (F : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1))
    (hF : ∀ k, IsFacet P (F k).closedSimplex ∧ x₀ ∉ (F k).closedSimplex)
    (hF_inj : Pairwise (fun k l ↦ (F k).closedSimplex ≠ (F l).closedSimplex))
    (hF_surj : ∀ Q, IsFacet P Q → x₀ ∉ Q → ∃ k, Q = (F k).closedSimplex) :
    MeasureTheory.volume.real P =
      ∑ k : ι, (coneSimplex hd hP hPint hx₀ (F k) (hF k).1 (hF k).2).volume := by
  let s : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    fun k ↦ coneSimplex hd hP hPint hx₀ (F k) (hF k).1 (hF k).2
  conv_lhs => rw [iUnion_coneSimplex_eq hd hP hPint hx₀ F hF hF_surj]
  rw [Affine.Simplex.volume_real_iUnion_eq_sum_of_null_inter MeasureTheory.volume
    (fun k ↦ (s k).closedSimplex) (fun k ↦ (s k).measurableSet_closedSimplex)
    (fun k ↦ (s k).isCompact_closedSimplex.measure_lt_top.ne)
    (fun k l hkl ↦ volume_inter_coneSimplex_eq_zero hd hP hPint hx₀ F hF hF_inj hkl)]
  exact Finset.sum_congr rfl fun k _ ↦ Affine.Simplex.volume_real_closedSimplex_eq_volume (s k)

/-- **Bordered-determinant cone-pulling volume formula**: expresses the cone-pulling volume sum of
a full-dimensional polytope directly via `(d!)⁻¹ * |det (1 :: x₀, F k)|`. -/
theorem volume_real_cone_pulling_det {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    {ι : Type*} [Fintype ι] (F : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1))
    (hF : ∀ k, IsFacet P (F k).closedSimplex ∧ x₀ ∉ (F k).closedSimplex)
    (hF_inj : Pairwise (fun k l ↦ (F k).closedSimplex ≠ (F l).closedSimplex))
    (hF_surj : ∀ Q, IsFacet P Q → x₀ ∉ Q → ∃ k, Q = (F k).closedSimplex) :
    MeasureTheory.volume.real P =
      ∑ k : ι, (Nat.factorial d : ℝ)⁻¹ *
        |(Affine.Simplex.borderedVertexMatrix (coneVertexPoints hd x₀ (F k))).det| := by
  rw [volume_real_cone_pulling hd hP hPint hx₀ F hF hF_inj hF_surj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Affine.Simplex.volume_eq_factorial_inv_abs_det_bordered, coneSimplex_points]

/-- Cast-free `(n + 1)`-dimensional cone-pulling volume formula using `Fin.cases x₀ (F k).points`
directly. -/
theorem volume_real_eq_sum_cone_facets {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ P)
    {ι : Type*} [Fintype ι] (F : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) n)
    (hF : ∀ k, IsFacet P (F k).closedSimplex ∧ x₀ ∉ (F k).closedSimplex)
    (hF_inj : Pairwise (fun k l ↦ (F k).closedSimplex ≠ (F l).closedSimplex))
    (hF_surj : ∀ Q, IsFacet P Q → x₀ ∉ Q → ∃ k, Q = (F k).closedSimplex) :
    MeasureTheory.volume.real P =
      ∑ k : ι, (Nat.factorial (n + 1) : ℝ)⁻¹ *
        |(Affine.Simplex.borderedVertexMatrix (Fin.cases x₀ (F k).points)).det| := by
  rw [volume_real_cone_pulling_det (Nat.succ_pos n) hP hPint hx₀ F hF hF_inj hF_surj]
  exact Finset.sum_congr rfl fun k _ ↦ rfl

end ConePulling

/-! ### 4. Hyperplane determinant facet criterion -/

section FacetCriterion

private lemma extremePoints_convexHull_range_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Set E} {P : Set E} (hP : P = convexHull ℝ V) (hV_ext : V ⊆ P.extremePoints ℝ)
    {S : Set E} (hSV : S ⊆ V) : (convexHull ℝ S).extremePoints ℝ = S := by
  refine Subset.antisymm extremePoints_convexHull_subset fun s hsS ↦ ?_
  have hsP : s ∈ P.extremePoints ℝ := hV_ext (hSV hsS)
  have hsub : convexHull ℝ S ⊆ P := hP ▸ convexHull_mono hSV
  exact ⟨subset_convexHull ℝ S hsS, fun x hx y hy hxy ↦ hsP.2 (hsub hx) (hsub hy) hxy⟩

private lemma orthogonal_vectorSpan_of_const_inner {d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hxeq : ∀ i : Fin d, ⟪x i, u⟫ = c) : u ∈ (vectorSpan ℝ (Set.range x))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro w hw; rw [vectorSpan_def] at hw
  refine Submodule.span_induction (p := fun w _ ↦ ⟪w, u⟫ = 0) ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
  rintro _ ⟨p, ⟨i, rfl⟩, q, ⟨j, rfl⟩, rfl⟩
  dsimp only; rw [vsub_eq_sub, inner_sub_left, hxeq i, hxeq j, sub_self]

/-- **Halfspace determinant sign criterion**: for an affinely independent `d`-tuple
`x : Fin d → EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) inside `V : Finset (EuclideanSpace ℝ (Fin d))`,
all remaining points `y ∈ V` outside `Set.range x` give the same strict sign of
`(borderedVertexMatrix (Fin.snoc x y)).det` if and only if `x` spans a supporting hyperplane of
`convexHull ℝ (V : Set _)` placing every `y ∈ V \ Set.range x` in the strict open halfspace. -/
theorem strictHalfspace_convexHull_iff_det_sign {d : ℕ} (hd : 1 ≤ d)
    {V : Finset (EuclideanSpace ℝ (Fin d))} {x : Fin d → EuclideanSpace ℝ (Fin d)}
    (hx_aff : AffineIndependent ℝ x) (hxV : Set.range x ⊆ (V : Set (EuclideanSpace ℝ (Fin d)))) :
    ((∀ y ∈ V, y ∉ Set.range x →
        0 < (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det) ∨
      (∀ y ∈ V, y ∉ Set.range x →
        (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det < 0)) ↔
      ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 ∧
        (∀ z ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))), ⟪z, u⟫ ≤ c) ∧
        (∀ i : Fin d, ⟪x i, u⟫ = c) ∧
        (∀ y ∈ V, y ∉ Set.range x → ⟪y, u⟫ < c) := by
  let f := Affine.Simplex.borderedDetAffineMap x
  let u₀ : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f.contLinear
  have hu₀_apply (z : EuclideanSpace ℝ (Fin d)) : ⟪z, u₀⟫ = f.contLinear z := by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  have hu₀_ne : u₀ ≠ 0 :=
    fun h0 ↦ Affine.Simplex.borderedDetAffineMap_contLinear_ne_zero hd hx_aff
      (ContinuousLinearMap.ext fun z ↦ by rw [← hu₀_apply, h0, inner_zero_right]; rfl)
  let i₀ : Fin d := ⟨0, hd⟩
  have hf_eq (z : EuclideanSpace ℝ (Fin d)) : f z = ⟪z, u₀⟫ - ⟪x i₀, u₀⟫ := by
    have hdiff := f.contLinear_apply_vsub z (x i₀)
    rw [vsub_eq_sub, vsub_eq_sub, Affine.Simplex.borderedDetAffineMap_apply_vertex,
      sub_zero] at hdiff
    rw [← inner_sub_left, hu₀_apply, hdiff]
  have hx_inner (i : Fin d) : ⟪x i, u₀⟫ = ⟪x i₀, u₀⟫ := by
    have hi := (hf_eq (x i)).symm; dsimp only [f] at hi
    rw [Affine.Simplex.borderedDetAffineMap_apply_vertex] at hi; exact sub_eq_zero.mp hi
  have hhalf (s : ℝ) (hs : s ≠ 0) (hsgn : ∀ y ∈ V, y ∉ Set.range x → s * f y < 0) :
      ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 ∧
        (∀ z ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))), ⟪z, u⟫ ≤ c) ∧
        (∀ i : Fin d, ⟪x i, u⟫ = c) ∧ (∀ y ∈ V, y ∉ Set.range x → ⟪y, u⟫ < c) := by
    refine ⟨s • u₀, s * ⟪x i₀, u₀⟫, smul_ne_zero hs hu₀_ne, ?_, fun i ↦ ?_, fun y hyV hyF ↦ ?_⟩
    · intro z hz; change z ∈ {w : EuclideanSpace ℝ (Fin d) | ⟪w, s • u₀⟫ ≤ s * ⟪x i₀, u₀⟫}
      refine convexHull_min (fun v hvV ↦ ?_) ?_ hz
      · rw [Set.mem_ofPred_eq, real_inner_smul_right]
        by_cases hv : v ∈ Set.range x
        · obtain ⟨i, rfl⟩ := hv; rw [hx_inner i]
        · have hlt := hsgn v (Finset.mem_coe.mp hvV) hv; rw [hf_eq, mul_sub] at hlt; linarith
      · have hset : {w : EuclideanSpace ℝ (Fin d) | ⟪w, s • u₀⟫ ≤ s * ⟪x i₀, u₀⟫} =
            (innerSL ℝ (s • u₀)).supportingHalfspace (s * ⟪x i₀, u₀⟫) := by
          ext w; simp [real_inner_comm, real_inner_smul_right]
        rw [hset]; exact (innerSL ℝ (s • u₀)).convex_supportingHalfspace _
    · rw [real_inner_smul_right, hx_inner i]
    · have hlt := hsgn y hyV hyF; rw [hf_eq, mul_sub] at hlt
      rw [real_inner_smul_right]; linarith
  constructor
  · rintro (hpos | hneg)
    · exact hhalf (-1) (by norm_num) fun y hyV hyF ↦ by
        have := hpos y hyV hyF; rw [← Affine.Simplex.borderedDetAffineMap_apply] at this; linarith
    · exact hhalf 1 one_ne_zero fun y hyV hyF ↦ by
        have := hneg y hyV hyF; rw [← Affine.Simplex.borderedDetAffineMap_apply] at this; linarith
  · rintro ⟨u, c, hu_ne, -, hxeq, hylt⟩
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := vectorSpan ℝ (Set.range x)
    have hK_dim : Module.finrank ℝ K = d - 1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); subst hk
      simpa [K] using hx_aff.finrank_vectorSpan (Fintype.card_fin (k + 1))
    have hKorth_dim : Module.finrank ℝ Kᗮ = 1 := by
      have hadd := K.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin, hK_dim] at hadd; omega
    have hspan_eq : Submodule.span ℝ {u} = Kᗮ := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (orthogonal_vectorSpan_of_const_inner hxeq)))
      (by rw [finrank_span_singleton hu_ne, hKorth_dim])
    obtain ⟨lam, hlam_eq⟩ := Submodule.mem_span_singleton.mp
      (hspan_eq.symm ▸ orthogonal_vectorSpan_of_const_inner hx_inner)
    have hlam_ne : lam ≠ 0 := fun h0 ↦ hu₀_ne (by rw [← hlam_eq, h0, zero_smul])
    have hf_lam (z : EuclideanSpace ℝ (Fin d)) : f z = lam * (⟪z, u⟫ - c) := by
      rw [hf_eq, ← hlam_eq, real_inner_smul_right, real_inner_smul_right, hxeq i₀]; ring
    rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
    · left; intro y hyV hyF; rw [← Affine.Simplex.borderedDetAffineMap_apply, hf_lam]
      exact mul_pos_of_neg_of_neg hlam_neg (sub_neg.mpr (hylt y hyV hyF))
    · right; intro y hyV hyF; rw [← Affine.Simplex.borderedDetAffineMap_apply, hf_lam]
      exact mul_neg_of_pos_of_neg hlam_pos (sub_neg.mpr (hylt y hyV hyF))

private lemma affineIndependent_of_finrank_vectorSpan_eq_sub_one {d : ℕ} (hd : 1 ≤ d)
    {x : Fin d → EuclideanSpace ℝ (Fin d)}
    (hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) = d - 1) :
    AffineIndependent ℝ x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); subst hk
  let i₀ : Fin (k + 1) := 0
  let v : Fin k → EuclideanSpace ℝ (Fin (k + 1)) := fun j ↦ x j.succ - x i₀
  have hspan : Submodule.span ℝ (Set.range v) = vectorSpan ℝ (Set.range x) := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ x i₀]
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le]
    · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.succ, rfl⟩
    · rintro _ ⟨j, rfl⟩; exact Fin.cases (by simp [i₀]) (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) j
  have hli : LinearIndependent ℝ v := by
    let v' : Fin k → vectorSpan ℝ (Set.range x) :=
      fun j ↦ ⟨v j, hspan ▸ Submodule.subset_span ⟨j, rfl⟩⟩
    have htop : ⊤ ≤ Submodule.span ℝ (Set.range v') := by
      rintro ⟨w, hw⟩ -; rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨c, hc⟩ := hw; rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, Subtype.ext (by simpa [v'] using hc)⟩
    have hli' := linearIndependent_of_top_le_span_of_card_eq_finrank htop
      (by rw [Fintype.card_fin]; omega)
    exact hli'.map' (vectorSpan ℝ (Set.range x)).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  exact (affineIndependent_iff_linearIndependent_sub_zero x).mpr hli

/-- **Hyperplane determinant facet criterion**: let `1 ≤ d`, let
`V : Finset (EuclideanSpace ℝ (Fin d))` span full affine dimension `d` with
`P = convexHull ℝ (V : Set _)` and `(V : Set _) ⊆ P.extremePoints ℝ`, and let
`x : Fin d → EuclideanSpace ℝ (Fin d)` be an injective enumeration of `d` vertices in `V`.
Then `Q = convexHull ℝ (Set.range x)` is a facet of `P` (with `Q.extremePoints ℝ = Set.range x`)
if and only if `(borderedVertexMatrix (Fin.snoc x y)).det` has constant strict sign across all
`y ∈ V` outside `Set.range x`. -/
theorem isFacet_convexHull_iff_det_sign {d : ℕ} (hd : 1 ≤ d)
    {V : Finset (EuclideanSpace ℝ (Fin d))}
    (hdim : affineDim (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) = d)
    (hV_ext : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ)
    {x : Fin d → EuclideanSpace ℝ (Fin d)} (hx_inj : Function.Injective x)
    (hxV : Set.range x ⊆ (V : Set (EuclideanSpace ℝ (Fin d)))) :
    (IsFacet (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) (convexHull ℝ (Set.range x)) ∧
      (convexHull ℝ (Set.range x)).extremePoints ℝ = Set.range x) ↔
      ((∀ y ∈ V, y ∉ Set.range x →
          0 < (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det) ∨
        (∀ y ∈ V, y ∉ Set.range x →
          (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det < 0)) := by
  let P := convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))
  let Q := convexHull ℝ (Set.range x)
  have hQext : Q.extremePoints ℝ = Set.range x :=
    extremePoints_convexHull_range_eq rfl hV_ext hxV
  constructor
  · rintro ⟨hQ, -⟩; change IsFacet P Q at hQ
    have hQdim : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) = d - 1 := by
      have hfac := hQ.finrank_vectorSpan; have hdimP : affineDim P = d := hdim
      rw [affineDim_def] at hdimP
      have hspan : vectorSpan ℝ Q = vectorSpan ℝ (Set.range x) := by
        rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]
      rw [hspan, hdimP] at hfac; omega
    have hx_aff : AffineIndependent ℝ x :=
      affineIndependent_of_finrank_vectorSpan_eq_sub_one hd hQdim
    refine (strictHalfspace_convexHull_iff_det_sign hd hx_aff hxV).mpr ?_
    obtain ⟨l, hl⟩ := hQ.isFace hQ.nonempty
    let u : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm l
    have hu_apply (z : EuclideanSpace ℝ (Fin d)) : ⟪z, u⟫ = l z := by
      rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hl0 : l = 0 := ContinuousLinearMap.ext fun z ↦ by
        rw [← hu_apply, hu0, inner_zero_right, zero_apply]
      apply hQ.ne; rw [hl, hl0]; ext z; simp
    let i₀ : Fin d := ⟨0, hd⟩; let c : ℝ := ⟪x i₀, u⟫
    have hx₀Q : x i₀ ∈ Q := subset_convexHull ℝ (Set.range x) ⟨i₀, rfl⟩
    have hle : ∀ z ∈ P, ⟪z, u⟫ ≤ c := fun z hzP ↦ by
      rw [hu_apply]; dsimp only [c]; rw [hu_apply]; rw [hl] at hx₀Q; exact hx₀Q.2 z hzP
    have hxeq : ∀ i : Fin d, ⟪x i, u⟫ = c := fun i ↦ by
      have hiQ : x i ∈ Q := subset_convexHull ℝ (Set.range x) ⟨i, rfl⟩; rw [hl] at hiQ hx₀Q
      exact le_antisymm
        (hle (x i) (subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) (hxV ⟨i, rfl⟩)))
        (by rw [hu_apply]; dsimp only [c]; rw [hu_apply]; exact hiQ.2 (x i₀) hx₀Q.1)
    have hylt : ∀ y ∈ V, y ∉ Set.range x → ⟪y, u⟫ < c := fun y hyV hyF ↦ by
      have hyP : y ∈ P := subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) hyV
      refine lt_of_le_of_ne (hle y hyP) fun heq ↦ hyF ?_
      have hyQ : y ∈ Q := by
        rw [hl]; refine ⟨hyP, fun z hzP ↦ ?_⟩
        rw [← hu_apply, ← hu_apply, heq]; exact hle z hzP
      rw [← hQext, hQ.isFace.extremePoints_eq]; exact ⟨hV_ext hyV, hyQ⟩
    exact ⟨u, c, hu_ne, hle, hxeq, hylt⟩
  · intro hsign
    have hex_y₀ : ∃ y₀ ∈ V, y₀ ∉ Set.range x := by
      by_contra hnone; push Not at hnone
      have hPsub : P ⊆ Q := convexHull_mono fun y hy ↦ hnone y hy
      have hQle : affineDim Q ≤ d - 1 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); subst hk
        rw [affineDim_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
        simpa using finrank_vectorSpan_range_le ℝ x (Fintype.card_fin (k + 1))
      have hmono := affineDim_mono hPsub; have hdimP : affineDim P = d := hdim; omega
    obtain ⟨y₀, hy₀V, hy₀_not⟩ := hex_y₀
    have hdet₀ : (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y₀)).det ≠ 0 := by
      rcases hsign with hpos | hneg
      · exact (hpos y₀ hy₀V hy₀_not).ne'
      · exact (hneg y₀ hy₀V hy₀_not).ne
    have hx_aff : AffineIndependent ℝ x := by
      have hsnoc := (Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff _).mp hdet₀
      have hcomp : x = Fin.snoc x y₀ ∘ Fin.castSucc := by ext i; simp
      rw [hcomp]; exact hsnoc.comp_embedding Fin.castSuccEmb
    obtain ⟨u, c, hu_ne, hle, hxeq, hylt⟩ :=
      (strictHalfspace_convexHull_iff_det_sign hd hx_aff hxV).mp hsign
    have hQ_supp : Q = supportFaceSet P u := by
      refine Subset.antisymm (fun z hzQ ↦ ?_) (fun z ⟨hzP, hzmax⟩ ↦ ?_)
      · have hzc : z ∈ {w : EuclideanSpace ℝ (Fin d) | ⟪w, u⟫ = c} :=
          convexHull_min (by rintro _ ⟨i, rfl⟩; exact hxeq i)
            (fun a ha b hb s t _ _ hst ↦ by
              simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
              rw [ha, hb, ← add_mul, hst, one_mul]) hzQ
        exact ⟨convexHull_mono hxV hzQ, fun y hyP ↦ hzc.symm ▸ hle y hyP⟩
      · obtain ⟨w, hw_nn, hw_sum, rfl⟩ := Finset.mem_convexHull'.mp hzP
        let i₀ : Fin d := ⟨0, hd⟩
        have hx₀P : x i₀ ∈ P :=
          subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) (hxV ⟨i₀, rfl⟩)
        have hzc : ⟪∑ v ∈ V, w v • v, u⟫ = c :=
          le_antisymm (hle _ hzP) (by simpa [hxeq i₀] using hzmax (x i₀) hx₀P)
        have hsum_gap : ∑ v ∈ V, w v * (c - ⟪v, u⟫) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
          have hs : ∑ v ∈ V, w v * ⟪v, u⟫ = c := by
            simpa [sum_inner, real_inner_smul_left] using hzc
          linarith
        have hzero_out : ∀ v ∈ V, v ∉ Set.range x → w v = 0 := fun v hvV hvF ↦ by
          have hterm_nn : ∀ y ∈ V, 0 ≤ w y * (c - ⟪y, u⟫) := fun y hyV ↦
            mul_nonneg (hw_nn y hyV) (sub_nonneg.mpr (hle y (subset_convexHull ℝ _ hyV)))
          have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_gap v hvV
          exact (mul_eq_zero.mp hterm0).resolve_right (sub_pos.mpr (hylt v hvV hvF)).ne'
        classical
        let F : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image x
        have hFV : F ⊆ V := fun v hv ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_coe.mp (hxV ⟨i, rfl⟩)
        have hv_out : ∀ v ∈ V, v ∉ F → w v = 0 := fun v hvV hvF ↦
          hzero_out v hvV fun ⟨i, hi⟩ ↦ hvF (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        have hsum_F : ∑ v ∈ V, w v • v = ∑ v ∈ F, w v • v := by
          rw [← Finset.sum_subset hFV]; intro v hvV hvF; rw [hv_out v hvV hvF, zero_smul]
        have hsum_wF : ∑ v ∈ F, w v = 1 := by
          rw [← hw_sum]; symm; rw [← Finset.sum_subset hFV]; exact hv_out
        have hcoeF : (F : Set (EuclideanSpace ℝ (Fin d))) = Set.range x := by ext z; simp [F]
        dsimp only [Q]; rw [hsum_F, ← hcoeF]
        exact Finset.mem_convexHull'.mpr ⟨w, fun v hv ↦ hw_nn v (hFV hv), hsum_wF, rfl⟩
    have hQface : IsFace P Q := by rw [hQ_supp]; exact isFace_supportFaceSet P u
    have hQne : Q.Nonempty := ⟨x ⟨0, hd⟩, subset_convexHull ℝ _ ⟨⟨0, hd⟩, rfl⟩⟩
    have hQdim : affineDim Q = d - 1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); subst hk
      rw [affineDim_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      simpa using hx_aff.finrank_vectorSpan (Fintype.card_fin (k + 1))
    have hQneP : Q ≠ P := fun hQP ↦ by
      have hy₀Q : y₀ ∈ Q :=
        hQP ▸ subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) hy₀V
      have hy₀_supp := hQ_supp ▸ hy₀Q
      have hmax := hy₀_supp.2 (x ⟨0, hd⟩)
        (convexHull_mono hxV (subset_convexHull ℝ (Set.range x) ⟨⟨0, hd⟩, rfl⟩))
      linarith [hxeq ⟨0, hd⟩, hylt y₀ hy₀V hy₀_not]
    have hdimP : affineDim P = d := hdim; dsimp only [P, Q] at hQdim hdimP
    exact ⟨⟨hQface, hQne, hQneP, by rw [hQdim, hdimP]; omega⟩, hQext⟩

/-- Facet criterion without the redundant `extremePoints` conjunct on the left-hand side. -/
theorem isFacet_convexHull_iff_det_sign_of_extremePoints {d : ℕ} (hd : 1 ≤ d)
    {V : Finset (EuclideanSpace ℝ (Fin d))}
    (hdim : affineDim (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) = d)
    (hV_ext : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ)
    {x : Fin d → EuclideanSpace ℝ (Fin d)} (hx_inj : Function.Injective x)
    (hxV : Set.range x ⊆ (V : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFacet (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) (convexHull ℝ (Set.range x)) ↔
      ((∀ y ∈ V, y ∉ Set.range x →
          0 < (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det) ∨
        (∀ y ∈ V, y ∉ Set.range x →
          (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det < 0)) := by
  have hQext : (convexHull ℝ (Set.range x)).extremePoints ℝ = Set.range x :=
    extremePoints_convexHull_range_eq rfl hV_ext hxV
  rw [← isFacet_convexHull_iff_det_sign hd hdim hV_ext hx_inj hxV]
  exact ⟨fun h ↦ ⟨h, hQext⟩, And.left⟩

/-- `Finset` form of `Convex.isFacet_convexHull_iff_det_sign` with explicit
`F := Finset.univ.image x` and `y ∈ V \ F`. -/
theorem isFacet_convexHull_finset_iff_det_sign {d : ℕ} (hd : 1 ≤ d)
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {V : Finset (EuclideanSpace ℝ (Fin d))}
    (hdim : affineDim (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) = d)
    (hV_ext : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ)
    {x : Fin d → EuclideanSpace ℝ (Fin d)} (hx_inj : Function.Injective x)
    (hxV : Finset.univ.image x ⊆ V) :
    (IsFacet (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))))
        (convexHull ℝ ((Finset.univ.image x : Finset (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d)))) ∧
      (convexHull ℝ ((Finset.univ.image x : Finset (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ =
        (Finset.univ.image x : Finset (EuclideanSpace ℝ (Fin d)))) ↔
      ((∀ y ∈ V \ Finset.univ.image x,
          0 < (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det) ∨
        (∀ y ∈ V \ Finset.univ.image x,
          (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det < 0)) := by
  have hFcoe : ((Finset.univ.image x : Finset (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) = Set.range x := by ext z; simp
  have hmem (y : EuclideanSpace ℝ (Fin d)) :
      y ∈ V \ Finset.univ.image x ↔ y ∈ V ∧ y ∉ Set.range x := by simp [Finset.mem_sdiff]
  simp_rw [hFcoe, hmem, and_imp]
  exact isFacet_convexHull_iff_det_sign hd hdim hV_ext hx_inj (hFcoe ▸ Finset.coe_subset.mpr hxV)

/-- Indexed-vertex form of `Convex.isFacet_convexHull_iff_det_sign` for a polytope
`P = convexHull ℝ (Set.range v)` with extreme vertices `v : Fin n → EuclideanSpace ℝ (Fin d)`
and an injective index map `ι : Fin d → Fin n`. -/
theorem isFacet_convexHull_range_iff_det_sign {d n : ℕ} (hd : 1 ≤ d)
    {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdim : affineDim (convexHull ℝ (Set.range v)) = d)
    (hv_inj : Function.Injective v)
    (hv_ext : Set.range v ⊆ (convexHull ℝ (Set.range v)).extremePoints ℝ)
    {ι : Fin d → Fin n} (hι_inj : Function.Injective ι) :
    IsFacet (convexHull ℝ (Set.range v)) (convexHull ℝ (Set.range (v ∘ ι))) ↔
      ((∀ j : Fin n, j ∉ Set.range ι →
          0 < (Affine.Simplex.borderedVertexMatrix (Fin.snoc (v ∘ ι) (v j))).det) ∨
        (∀ j : Fin n, j ∉ Set.range ι →
          (Affine.Simplex.borderedVertexMatrix (Fin.snoc (v ∘ ι) (v j))).det < 0)) := by
  classical
  let V : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image v
  have hVcoe : (V : Set (EuclideanSpace ℝ (Fin d))) = Set.range v := by ext z; simp [V]
  have hmain := isFacet_convexHull_iff_det_sign_of_extremePoints hd
    (by rwa [hVcoe]) (by rwa [hVcoe]) (hv_inj.comp hι_inj)
    (hVcoe ▸ Set.range_comp_subset_range ι v)
  rw [hVcoe] at hmain; refine hmain.trans ?_
  have hq (P : EuclideanSpace ℝ (Fin d) → Prop) :
      (∀ y ∈ V, y ∉ Set.range (v ∘ ι) → P y) ↔ (∀ j : Fin n, j ∉ Set.range ι → P (v j)) :=
    ⟨fun h j hj ↦ h (v j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        fun ⟨k, hk⟩ ↦ hj ⟨k, hv_inj hk⟩,
      fun h y hy hyr ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact h j fun ⟨k, hk⟩ ↦ hyr ⟨k, congrArg v hk⟩⟩
  simp_rw [hq]

end FacetCriterion

/-! ### 5. Non-vacuity and sharpness witnesses in `ℝ²` -/

section Witnesses

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma mem_fullSimplex_two_single (i : Fin 2) :
    EuclideanSpace.single i (1 : ℝ) ∈ TauCeti.fullSimplex 2 := by
  rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two]
  refine ⟨fun j ↦ by fin_cases i <;> fin_cases j <;> simp, by fin_cases i <;> simp⟩

private lemma inner_single_left_one {d : ℕ} (i : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single i (1 : ℝ), u⟫ = u i := by simp [EuclideanSpace.inner_single_left]

private lemma inner_single_right_one {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪z, EuclideanSpace.single i (1 : ℝ)⟫ = z i := by simp [EuclideanSpace.inner_single_right]

private lemma affineIndependent_zero_e₀ :
    AffineIndependent ℝ (fun i : Fin 2 ↦
      if i = 0 then (0 : EuclideanSpace ℝ (Fin 2))
      else EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [_root_.affineIndependent_iff_linearIndependent_sub_zero, linearIndependent_unique_iff]
  intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at this

/-- Positive cone-pulling and determinant volume witness on `TauCeti.fullSimplex 2` in `ℝ²`
from base point `0`, using the unique facet opposite `0` (edge from `e₀` to `e₁`). -/
theorem exists_cone_pulling_fullSimplex_two :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (x₀ : EuclideanSpace ℝ (Fin 2))
      (F : Fin 1 → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 1),
      IsPolytope P ∧ (interior P).Nonempty ∧ x₀ ∈ P ∧
      (∀ k, IsFacet P (F k).closedSimplex ∧ x₀ ∉ (F k).closedSimplex) ∧
      Pairwise (fun k l ↦ (F k).closedSimplex ≠ (F l).closedSimplex) ∧
      (∀ Q, IsFacet P Q → x₀ ∉ Q → ∃ k, Q = (F k).closedSimplex) ∧
      MeasureTheory.volume.real P =
        ∑ k : Fin 1, (Nat.factorial 2 : ℝ)⁻¹ *
          |(Affine.Simplex.borderedVertexMatrix (Fin.cases x₀ (F k).points)).det| ∧
      MeasureTheory.volume.real P = 1 / 2 := by
  let s := Affine.Simplex.stdEuclideanSimplex 2
  let P : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
  let f : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 1 := s.faceOpposite 0
  let F : Fin 1 → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 1 := fun _ ↦ f
  have hS : IsSimplex P := by simpa [P] using isSimplex_stdEuclideanSimplex 2
  have hPpoly : IsPolytope P := IsSimplex.isPolytope hS
  have hPint : (interior P).Nonempty := hS.nonempty_interior
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P := TauCeti.zero_mem_fullSimplex 2
  have hf_closed : f.closedSimplex = {x ∈ P | x 0 + x 1 = 1} := by
    rw [show f = s.faceOpposite 0 from rfl, Affine.Simplex.faceOpposite_closedSimplex,
      Affine.Simplex.faceSet_def]
    have hpts : s.points '' (({0}ᶜ : Finset (Fin 3)) : Set (Fin 3)) =
        {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)} := by
      ext z; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_compl, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, s]; constructor
      · rintro ⟨i, hi, rfl⟩; fin_cases i
        · exact absurd rfl hi
        · exact Or.inl (Affine.Simplex.stdEuclideanSimplex_points_succ 2 0)
        · exact Or.inr (Affine.Simplex.stdEuclideanSimplex_points_succ 2 1)
      · rintro (rfl | rfl)
        · exact ⟨1, by decide, Affine.Simplex.stdEuclideanSimplex_points_succ 2 0⟩
        · exact ⟨2, by decide, Affine.Simplex.stdEuclideanSimplex_points_succ 2 1⟩
    rw [hpts, convexHull_pair, segment_eq_image₂]; ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, P, TauCeti.mem_fullSimplex_iff]; constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      refine ⟨⟨fun i ↦ by fin_cases i <;> simp [ha, hb], ?_⟩, ?_⟩ <;>
        simp [Fin.sum_univ_two, hab]
    · rintro ⟨⟨hz_nn, -⟩, hz1⟩
      exact ⟨(z 0, z 1), ⟨hz_nn 0, hz_nn 1, hz1⟩, by ext i; fin_cases i <;> simp⟩
  have hf_facet : IsFacet P f.closedSimplex := by
    rw [isFacet_iff_finrank_vectorSpan]
    have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = 2 := by
      rw [vectorSpan_eq_top_of_nonempty_interior hPint, finrank_top, finrank_euclideanSpace_fin]
    have hdimf : Module.finrank ℝ (vectorSpan ℝ f.closedSimplex) = 1 := by
      rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
        direction_affineSpan]; exact f.independent.finrank_vectorSpan (by decide)
    let u : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
    have hsupp : f.closedSimplex = supportFaceSet P u := by
      rw [hf_closed]; ext z; simp only [Set.mem_ofPred_eq, mem_supportFaceSet_iff, u,
        inner_add_right, inner_single_right_one]
      refine and_congr_right fun hzP ↦ ⟨fun hz1 y hyP ↦ ?_, fun hmax ↦ ?_⟩
      · rw [hz1]; simpa [Fin.sum_univ_two] using (TauCeti.mem_fullSimplex_iff.mp hyP).2
      · have hm := hmax _ (mem_fullSimplex_two_single 0); simp only [PiLp.single_apply] at hm
        norm_num at hm
        have hle : z 0 + z 1 ≤ 1 := by
          simpa [Fin.sum_univ_two] using (TauCeti.mem_fullSimplex_iff.mp hzP).2
        linarith
    exact ⟨hsupp ▸ isFace_supportFaceSet P u, f.closedSimplex_nonempty, by omega⟩
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ f.closedSimplex := by rw [hf_closed]; simp
  have hF_surj : ∀ Q, IsFacet P Q → (0 : EuclideanSpace ℝ (Fin 2)) ∉ Q →
      ∃ k, Q = (F k).closedSimplex := by
    intro Q hQ h0Q; refine ⟨0, ?_⟩
    obtain ⟨u, c, -, -, hu_supp, hu_le, hu_eq, hu_lt, -⟩ :=
      facet_normal_halfspace hPpoly hPint hQ
    have h0_lt : 0 < c := by simpa using hu_lt 0 h0P h0Q
    have hv_eq (i : Fin 2) : u i = c := by
      have hle : u i ≤ c := by
        simpa [inner_single_left_one] using hu_le _ (mem_fullSimplex_two_single i)
      refine le_antisymm hle (not_lt.mp fun hlt ↦ h0Q ?_)
      have hzero : ∀ z ∈ Q, z i = 0 := fun z hzQ ↦ by
        have hzP := TauCeti.mem_fullSimplex_iff.mp (hQ.isFace.subset hzQ)
        have hzeq : z 0 * u 0 + z 1 * u 1 = c := by
          simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
            mul_comm] using hu_eq z hzQ
        have hsum_z : z 0 + z 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hzP.2
        have h0nn := hzP.1 0; have h1nn := hzP.1 1
        have h0le : u 0 ≤ c := by
          simpa [inner_single_left_one] using hu_le _ (mem_fullSimplex_two_single 0)
        have h1le : u 1 ≤ c := by
          simpa [inner_single_left_one] using hu_le _ (mem_fullSimplex_two_single 1)
        rcases fin2_cases i with rfl | rfl <;> nlinarith
      let v : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single i (1 : ℝ)
      have hv_mem : v ∈ normalCone P Q := fun z hzQ ↦ ⟨hQ.isFace.subset hzQ, fun y hyP ↦ by
        simp only [v, inner_neg_right, inner_single_right_one, neg_le_neg_iff]
        rw [hzero z hzQ]; exact (TauCeti.mem_fullSimplex_iff.mp hyP).1 i⟩
      have hQeq :=
        (hPpoly.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hQ (by simp [v]) hv_mem).1
      rw [hQeq, mem_supportFaceSet_iff]; refine ⟨h0P, fun y hyP ↦ ?_⟩
      simpa [v, inner_neg_right, inner_single_right_one] using
        (TauCeti.mem_fullSimplex_iff.mp hyP).1 i
    have hu_eq' : u = c • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
      ext i; fin_cases i <;> simp [hv_eq 0, hv_eq 1]
    rw [hu_supp, hf_closed]; ext z; simp only [mem_supportFaceSet_iff, Set.mem_ofPred_eq,
      hu_eq', real_inner_smul_right, inner_add_right, inner_single_right_one]
    refine and_congr_right fun hzP ↦ ⟨fun hmax ↦ ?_, fun hz1 y hyP ↦ ?_⟩
    · have h1 := hmax _ (mem_fullSimplex_two_single 0); simp only [PiLp.single_apply] at h1
      have hle : z 0 + z 1 ≤ 1 := by
        simpa [Fin.sum_univ_two] using (TauCeti.mem_fullSimplex_iff.mp hzP).2
      norm_num at h1; nlinarith
    · rw [hz1]
      have hle : y 0 + y 1 ≤ 1 := by
        simpa [Fin.sum_univ_two] using (TauCeti.mem_fullSimplex_iff.mp hyP).2
      exact mul_le_mul_of_nonneg_left hle h0_lt.le
  have hpair : Pairwise (fun k l : Fin 1 ↦ (F k).closedSimplex ≠ (F l).closedSimplex) :=
    fun k l hkl ↦ by fin_cases k; fin_cases l; exact absurd rfl hkl
  refine ⟨P, 0, F, hPpoly, hPint, h0P, fun _ ↦ ⟨hf_facet, h0_not⟩, hpair, hF_surj,
    volume_real_eq_sum_cone_facets hPpoly hPint h0P F (fun _ ↦ ⟨hf_facet, h0_not⟩)
      hpair hF_surj, ?_⟩
  rw [show P = TauCeti.fullSimplex 2 from rfl, TauCeti.volume_real_fullSimplex]; norm_num

/-- Sharpness witness in `ℝ²`: dropping `(V : Set _) ⊆ (convexHull ℝ (V : Set _)).extremePoints ℝ`
from `Convex.isFacet_convexHull_iff_det_sign` fails when `V` includes a midpoint on a facet. -/
theorem exists_isFacet_not_det_sign_without_extremePoints :
    ∃ (V : Finset (EuclideanSpace ℝ (Fin 2))) (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      affineDim (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) = 2 ∧
      Function.Injective x ∧ Set.range x ⊆ (V : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsFacet (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))))
        (convexHull ℝ (Set.range x)) ∧
      (convexHull ℝ (Set.range x)).extremePoints ℝ = Set.range x ∧
      ¬ ((∀ y ∈ V, y ∉ Set.range x →
            0 < (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det) ∨
          (∀ y ∈ V, y ∉ Set.range x →
            (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det < 0)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
  let V : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀, e₁, m}
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then 0 else e₀
  have hm_mem : m ∈ TauCeti.fullSimplex 2 := by
    rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> simp [m, e₀], by simp [m, e₀]; norm_num⟩
  have hPV : convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) = TauCeti.fullSimplex 2 := by
    refine Subset.antisymm (convexHull_min ?_
      (by simpa using isSimplex_stdEuclideanSimplex 2 :
        IsSimplex (TauCeti.fullSimplex 2)).convex) ?_
    · intro z hz; simp only [V, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [TauCeti.zero_mem_fullSimplex 2, mem_fullSimplex_two_single 0,
        mem_fullSimplex_two_single 1, hm_mem]
    · rw [← Affine.Simplex.stdEuclideanSimplex_closedSimplex, Affine.Simplex.closedSimplex_def]
      refine convexHull_mono ?_; rintro _ ⟨i, rfl⟩
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp [V, Affine.Simplex.stdEuclideanSimplex_points_zero]
      · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
          Affine.Simplex.stdEuclideanSimplex_points_succ]; simp [V, e₀]
      · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
          Affine.Simplex.stdEuclideanSimplex_points_succ]; simp [V, e₁]
  have hdim : affineDim (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) = 2 := by
    rw [hPV]
    exact affineDim_eq_of_nonempty_interior
      (by simpa using isSimplex_stdEuclideanSimplex 2 :
        IsSimplex (TauCeti.fullSimplex 2)).nonempty_interior
  have hx_aff : AffineIndependent ℝ x := affineIndependent_zero_e₀
  have hxV : Set.range x ⊆ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨i, rfl⟩; rcases fin2_cases i with rfl | rfl <;> simp [x, V]
  have hQ_eq : convexHull ℝ (Set.range x) = {z ∈ TauCeti.fullSimplex 2 | z 1 = 0} := by
    have hrange : Set.range x = {0, e₀} := by
      ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨i, rfl⟩; rcases fin2_cases i with rfl | rfl <;> simp [x],
        by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, by simp [x]⟩]⟩
    rw [hrange, convexHull_pair, segment_eq_image₂]; ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, TauCeti.mem_fullSimplex_iff]; constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      refine ⟨⟨fun i ↦ by fin_cases i <;> simp [e₀, hb], ?_⟩, by simp [e₀]⟩
      simp [e₀]; linarith
    · rintro ⟨⟨hz_nn, hz_sum⟩, hz1⟩
      exact ⟨(1 - z 0, z 0), ⟨by simp [Fin.sum_univ_two] at hz_sum; linarith, hz_nn 0,
        by ring⟩, by ext i; fin_cases i <;> simp [e₀, hz1]⟩
  have hQ_supp : convexHull ℝ (Set.range x) = supportFaceSet (TauCeti.fullSimplex 2) (-e₁) := by
    rw [hQ_eq]; ext z; simp only [Set.mem_ofPred_eq, mem_supportFaceSet_iff, e₁, inner_neg_right,
      inner_single_right_one, neg_le_neg_iff]
    refine and_congr_right fun hzP ↦ ⟨fun hz1 y hyP ↦ ?_, fun hmax ↦ ?_⟩
    · rw [hz1]; exact (TauCeti.mem_fullSimplex_iff.mp hyP).1 1
    · have h0 := hmax 0 (TauCeti.zero_mem_fullSimplex 2); simp only [PiLp.zero_apply] at h0
      exact le_antisymm h0 ((TauCeti.mem_fullSimplex_iff.mp hzP).1 1)
  have hQ_facet : IsFacet (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))))
      (convexHull ℝ (Set.range x)) := by
    rw [isFacet_iff, hdim]; refine ⟨by rw [hPV, hQ_supp]; exact isFace_supportFaceSet _ _,
      ⟨0, subset_convexHull _ _ ⟨0, rfl⟩⟩, fun heq ↦ ?_, ?_⟩
    · have he₁Q : e₁ ∈ convexHull ℝ (Set.range x) := heq ▸ hPV ▸ mem_fullSimplex_two_single 1
      rw [hQ_eq] at he₁Q; have : e₁ 1 = 0 := he₁Q.2; simp [e₁] at this
    · rw [affineDim_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
        hx_aff.finrank_vectorSpan (n := 1) (Fintype.card_fin 2)]
  have hQ_ext : (convexHull ℝ (Set.range x)).extremePoints ℝ = Set.range x := by
    let sx : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 1 := ⟨x, hx_aff⟩
    simpa [sx, Affine.Simplex.closedSimplex_def] using extremePoints_closedSimplex sx
  refine ⟨V, x, hdim, hx_aff.injective, hxV, hQ_facet, hQ_ext, fun hsign ↦ ?_⟩
  have hmV : m ∈ V := by simp [V]
  have hm_not : m ∉ Set.range x := by
    rintro ⟨i, hi⟩; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
    rcases fin2_cases i with rfl | rfl <;> simp [x, m, e₀] at h0
  have hm_span : m ∈ affineSpan ℝ (Set.range x) := by
    have hline : AffineMap.lineMap (x 0) (x 1) (1 / 2 : ℝ) = m := by
      ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module, x, m, e₀]
    have hpair : AffineMap.lineMap (x 0) (x 1) (1 / 2 : ℝ) ∈ line[ℝ, x 0, x 1] :=
      AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) (x 0) (x 1)
    exact (affineSpan_mono ℝ (by rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩)) (hline ▸ hpair)
  have hdet0 : (Affine.Simplex.borderedVertexMatrix (Fin.snoc x m)).det = 0 :=
    (Affine.Simplex.det_borderedVertexMatrix_snoc_eq_zero_iff hx_aff m).mpr hm_span
  rcases hsign with hpos | hneg
  · exact (lt_irrefl (0 : ℝ)) (hdet0 ▸ hpos m hmV hm_not)
  · exact (lt_irrefl (0 : ℝ)) (hdet0 ▸ hneg m hmV hm_not)

/-- Sharpness witness in `ℝ²`: dropping `affineDim (convexHull ℝ (V : Set _)) = d` from
`Convex.isFacet_convexHull_iff_det_sign` fails when `V` spans only a `1`-dimensional segment. -/
theorem exists_det_sign_not_isFacet_without_full_dim :
    ∃ (V : Finset (EuclideanSpace ℝ (Fin 2))) (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      affineDim (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) ≠ 2 ∧
      (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ ∧
      Function.Injective x ∧ Set.range x ⊆ (V : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ((∀ y ∈ V, y ∉ Set.range x →
          0 < (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det) ∨
        (∀ y ∈ V, y ∉ Set.range x →
          (Affine.Simplex.borderedVertexMatrix (Fin.snoc x y)).det < 0)) ∧
      ¬ (IsFacet (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))))
            (convexHull ℝ (Set.range x)) ∧
          (convexHull ℝ (Set.range x)).extremePoints ℝ = Set.range x) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then 0 else e₀
  let V : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀}
  have hx_aff : AffineIndependent ℝ x := affineIndependent_zero_e₀
  have hV_eq : (V : Set (EuclideanSpace ℝ (Fin 2))) = Set.range x := by
    ext z; simp only [V, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, by simp [x]⟩],
      by rintro ⟨i, rfl⟩; rcases fin2_cases i with rfl | rfl <;> simp [x]⟩
  have hdim_ne : affineDim (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) ≠ 2 := by
    rw [hV_eq, affineDim_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
      hx_aff.finrank_vectorSpan (n := 1) (Fintype.card_fin 2)]; decide
  have hV_ext : (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ := by
    let sx : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 1 := ⟨x, hx_aff⟩
    have hext := extremePoints_closedSimplex sx
    rw [Affine.Simplex.closedSimplex_def] at hext; rw [hV_eq, hext]
  refine ⟨V, x, hdim_ne, hV_ext, hx_aff.injective, by rw [hV_eq],
    Or.inl fun y hyV hyr ↦ absurd (hV_eq ▸ Finset.mem_coe.mp hyV) hyr, ?_⟩
  rintro ⟨hfac, -⟩; exact hfac.ne (by rw [hV_eq])

end Witnesses

end Convex
