module

public import PaperLib.Geometry.SpherePacking.ClosePackingLattice
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Covering Radius, Quotient Torus, and Subdivisions of the Planar Hexagonal Lattice

Scaled planar hexagonal lattices $A_2(d)$ of minimal vector length $d$, their $\mathbb{Z}$-basis
and additive subgroup structure, exact covering radius $d / \sqrt{3}$ with sharp deep-hole witness,
the quotient torus $\mathbb{R}^2 / A_2(2)$ equipped with pushforward Lebesgue measure and exact
closed-ball torus measures, and homothetic $k$-subdivision coset lattices.

## Main declarations

- **Scaled planar hexagonal lattice & basis**: `scaledPlanarHexMatrix`,
  `scaledPlanarHexMatrix_two`, `det_scaledPlanarHexMatrix`, `det_scaledPlanarHexMatrix_ne_zero`,
  `scaledPlanarHexLattice`, `scaledPlanarHexLattice_two`, `isSpherePacking_scaledPlanarHexLattice`,
  `planarHexAddSubgroup`, `planarHexBasis`, `span_int_range_planarHexBasis_toAddSubgroup`.
- **Covering radius and deep-hole sharpness**: `planarHexDeepHole`,
  `exists_mem_scaledPlanarHexLattice_dist_le`, `exists_mem_ball_scaledPlanarHexLattice_of_lt`,
  `div_sqrt_three_le_dist_planarHexDeepHole`, `dist_planarHexDeepHole_zero`.
- **Quotient torus and pushforward Lebesgue measure**: `PlanarHexTorus`, `planarHexQuotMk`,
  `planarHexFundamentalDomain`, `isAddFundamentalDomain_planarHexFundamentalDomain`,
  `volume_planarHexFundamentalDomain`, `planarHexTorusMeasure`,
  `measurableSet_image_planarHexQuotMk`, `planarHexTorusMeasure_univ`,
  `planarHexTorusMeasure_preimage_add_left`, `planarHexTorusMeasure_image_eq_volume`,
  `planarHexTorusMeasure_image_closedBall`, `planarHexTorusMeasure_compl_image_closedBall`.
- **Homothetic $k$-subdivision cosets & witnesses**: `planarHexSubdivVec`,
  `planarHexQuotMk_comp_planarHexSubdivVec_injective`, `planarHexSubdivCosets`,
  `card_planarHexSubdivCosets`, `image_planarHexQuotMk_scaledPlanarHexLattice`,
  `zero_mem_planarHexLattice`, `planarHexDeepHole_two_notMem_planarHexLattice`,
  `planarHexQuotMk_planarHexDeepHole_two_ne_zero`.
-/

@[expose] public section

namespace EuclideanGeometry

open scoped Matrix Pointwise

/-! ### Scaled planar hexagonal lattice, subgroup, and basis -/

section ScaledPlanarHex

/-- Basis matrix of the planar hexagonal lattice scaled to minimal distance `d`, with columns
`(d, 0)` and `(d / 2, √3 / 2 * d)`. -/
noncomputable def scaledPlanarHexMatrix (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d | 0, 1 => d / 2 | 1, 0 => 0 | 1, 1 => Real.sqrt 3 / 2 * d

theorem scaledPlanarHexMatrix_def (d : ℝ) :
    scaledPlanarHexMatrix d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => d | 0, 1 => d / 2 | 1, 0 => 0 | 1, 1 => Real.sqrt 3 / 2 * d := rfl

@[simp, grind =]
theorem scaledPlanarHexMatrix_apply_zero_zero (d : ℝ) : scaledPlanarHexMatrix d 0 0 = d := rfl

@[simp, grind =]
theorem scaledPlanarHexMatrix_apply_zero_one (d : ℝ) : scaledPlanarHexMatrix d 0 1 = d / 2 := rfl

@[simp, grind =]
theorem scaledPlanarHexMatrix_apply_one_zero (d : ℝ) : scaledPlanarHexMatrix d 1 0 = 0 := rfl

@[simp, grind =]
theorem scaledPlanarHexMatrix_apply_one_one (d : ℝ) :
    scaledPlanarHexMatrix d 1 1 = Real.sqrt 3 / 2 * d := rfl

/-- The scaled planar hexagonal basis matrix is `(d / 2)` times `planarHexMatrix`. -/
theorem scaledPlanarHexMatrix_eq_smul (d : ℝ) :
    scaledPlanarHexMatrix d = (d / 2) • planarHexMatrix := by
  ext i j
  rw [planarHexMatrix_def]
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- At scale `d = 2`, `scaledPlanarHexMatrix` coincides with `planarHexMatrix`. -/
theorem scaledPlanarHexMatrix_two : scaledPlanarHexMatrix 2 = planarHexMatrix := by
  rw [scaledPlanarHexMatrix_eq_smul]; norm_num

/-- Determinant of the scaled planar hexagonal basis matrix. -/
theorem det_scaledPlanarHexMatrix (d : ℝ) :
    (scaledPlanarHexMatrix d).det = Real.sqrt 3 / 2 * d ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [scaledPlanarHexMatrix_apply_zero_zero, scaledPlanarHexMatrix_apply_zero_one,
    scaledPlanarHexMatrix_apply_one_zero, scaledPlanarHexMatrix_apply_one_one]
  ring

/-- For nonzero scale `d`, `scaledPlanarHexMatrix d` has nonzero determinant. -/
theorem det_scaledPlanarHexMatrix_ne_zero {d : ℝ} (hd : d ≠ 0) :
    (scaledPlanarHexMatrix d).det ≠ 0 := by
  rw [det_scaledPlanarHexMatrix]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  positivity

/-- Scaling relation between integer lattice points of `scaledPlanarHexMatrix d` and
`planarHexMatrix`. -/
theorem euclideanLatticePoint_scaledPlanarHexMatrix (d : ℝ) (z : Fin 2 → ℤ) :
    euclideanLatticePoint (scaledPlanarHexMatrix d) z =
      (d / 2) • euclideanLatticePoint planarHexMatrix z := by
  ext i
  simp only [euclideanLatticePoint_apply, scaledPlanarHexMatrix_eq_smul, PiLp.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply]
  ring

/-- First coordinate of a lattice point of `scaledPlanarHexMatrix d`. -/
theorem euclideanLatticePoint_scaledPlanarHexMatrix_apply_zero (d : ℝ) (z : Fin 2 → ℤ) :
    euclideanLatticePoint (scaledPlanarHexMatrix d) z 0 =
      d * (z 0 : ℝ) + d / 2 * (z 1 : ℝ) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second coordinate of a lattice point of `scaledPlanarHexMatrix d`. -/
theorem euclideanLatticePoint_scaledPlanarHexMatrix_apply_one (d : ℝ) (z : Fin 2 → ℤ) :
    euclideanLatticePoint (scaledPlanarHexMatrix d) z 1 =
      Real.sqrt 3 / 2 * d * (z 1 : ℝ) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The planar hexagonal lattice scaled to minimal distance `d`. -/
noncomputable def scaledPlanarHexLattice (d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  euclideanLatticeOfMatrix (scaledPlanarHexMatrix d)

theorem scaledPlanarHexLattice_def (d : ℝ) :
    scaledPlanarHexLattice d = euclideanLatticeOfMatrix (scaledPlanarHexMatrix d) := rfl

@[simp, grind =]
theorem mem_scaledPlanarHexLattice_iff {d : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ scaledPlanarHexLattice d ↔
      ∃ z : Fin 2 → ℤ, euclideanLatticePoint (scaledPlanarHexMatrix d) z = x := Iff.rfl

/-- At scale `d = 2`, `scaledPlanarHexLattice` coincides with `planarHexLattice`. -/
theorem scaledPlanarHexLattice_two : scaledPlanarHexLattice 2 = planarHexLattice := by
  rw [scaledPlanarHexLattice_def, scaledPlanarHexMatrix_two, ← planarHexLattice_def]

/-- The origin belongs to `scaledPlanarHexLattice d` for every `d`. -/
theorem zero_mem_scaledPlanarHexLattice (d : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ scaledPlanarHexLattice d :=
  zero_mem_euclideanLatticeOfMatrix (scaledPlanarHexMatrix d)

/-- `scaledPlanarHexLattice d` is closed under addition. -/
theorem add_mem_scaledPlanarHexLattice {d : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ scaledPlanarHexLattice d) (hy : y ∈ scaledPlanarHexLattice d) :
    x + y ∈ scaledPlanarHexLattice d :=
  add_mem_euclideanLatticeOfMatrix hx hy

/-- `scaledPlanarHexLattice d` is closed under negation. -/
theorem neg_mem_scaledPlanarHexLattice {d : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ scaledPlanarHexLattice d) : -x ∈ scaledPlanarHexLattice d :=
  neg_mem_euclideanLatticeOfMatrix hx

/-- `scaledPlanarHexLattice d` is closed under subtraction. -/
theorem sub_mem_scaledPlanarHexLattice {d : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ scaledPlanarHexLattice d) (hy : y ∈ scaledPlanarHexLattice d) :
    x - y ∈ scaledPlanarHexLattice d :=
  sub_mem_euclideanLatticeOfMatrix hx hy

/-- `scaledPlanarHexLattice d` is the `(d / 2)`-dilation of `planarHexLattice`. -/
theorem scaledPlanarHexLattice_eq_smul (d : ℝ) :
    scaledPlanarHexLattice d = (d / 2) • planarHexLattice := by
  ext x
  simp only [mem_scaledPlanarHexLattice_iff, Set.mem_smul_set, mem_planarHexLattice_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨euclideanLatticePoint planarHexMatrix z, ⟨z, rfl⟩,
      (euclideanLatticePoint_scaledPlanarHexMatrix d z).symm⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, euclideanLatticePoint_scaledPlanarHexMatrix d z⟩

/-- Scaling a point of `scaledPlanarHexLattice d` by `c` lies in `scaledPlanarHexLattice (c * d)`.
-/
theorem smul_mem_scaledPlanarHexLattice {d c : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ scaledPlanarHexLattice d) : c • x ∈ scaledPlanarHexLattice (c * d) := by
  rw [scaledPlanarHexLattice_eq_smul] at hx ⊢
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨u, hu, by rw [smul_smul, show c * (d / 2) = c * d / 2 by ring]⟩

/-- Pointwise dilation identity `c • scaledPlanarHexLattice d = scaledPlanarHexLattice (c * d)`. -/
theorem smul_scaledPlanarHexLattice (c d : ℝ) :
    c • scaledPlanarHexLattice d = scaledPlanarHexLattice (c * d) := by
  rw [scaledPlanarHexLattice_eq_smul, scaledPlanarHexLattice_eq_smul, smul_smul,
    show c * (d / 2) = c * d / 2 by ring]

/-- For `0 < d`, `scaledPlanarHexLattice d` is a sphere packing of radius `d / 2`. -/
theorem isSpherePacking_scaledPlanarHexLattice {d : ℝ} (hd : 0 < d) :
    IsSpherePacking (d / 2) (scaledPlanarHexLattice d) := by
  rw [scaledPlanarHexLattice_eq_smul]
  have h := isSpherePacking_planarHexLattice.image_smul (half_pos hd)
  rwa [mul_one] at h

/-- The planar hexagonal lattice `planarHexLattice` as an additive subgroup of `ℝ²`. -/
noncomputable def planarHexAddSubgroup : AddSubgroup (EuclideanSpace ℝ (Fin 2)) where
  carrier := planarHexLattice
  zero_mem' := zero_mem_euclideanLatticeOfMatrix planarHexMatrix
  add_mem' := add_mem_euclideanLatticeOfMatrix
  neg_mem' := neg_mem_euclideanLatticeOfMatrix

@[simp, grind =]
theorem coe_planarHexAddSubgroup :
    (planarHexAddSubgroup : Set (EuclideanSpace ℝ (Fin 2))) = planarHexLattice := rfl

@[simp, grind =]
theorem mem_planarHexAddSubgroup_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarHexAddSubgroup ↔ x ∈ planarHexLattice := Iff.rfl

/-- `planarHexAddSubgroup` is countable, being parameterized by `Fin 2 → ℤ`. -/
instance instCountablePlanarHexAddSubgroup : Countable planarHexAddSubgroup :=
  Function.Surjective.countable
    (f := fun z : Fin 2 → ℤ ↦ (⟨euclideanLatticePoint planarHexMatrix z, ⟨z, rfl⟩⟩ :
      planarHexAddSubgroup))
    fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩

/-- The real basis of `ℝ²` formed by the columns `(2, 0)` and `(1, √3)` of `planarHexMatrix`. -/
noncomputable def planarHexBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (Pi.basisFun ℝ (Fin 2)).map
    { toFun := fun c ↦ WithLp.toLp 2 ![2 * c 0 + c 1, Real.sqrt 3 * c 1]
      invFun := fun x ↦ ![(x 0 - x 1 / Real.sqrt 3) / 2, x 1 / Real.sqrt 3]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun c ↦ by
        have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ h3]
      right_inv := fun x ↦ by
        have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        ext i; fin_cases i <;> simp [mul_div_cancel₀ _ h3]
        ring }

@[simp, grind =]
theorem planarHexBasis_zero : planarHexBasis 0 = WithLp.toLp 2 ![2, 0] := by
  ext i; fin_cases i <;> simp [planarHexBasis]

@[simp, grind =]
theorem planarHexBasis_one : planarHexBasis 1 = WithLp.toLp 2 ![1, Real.sqrt 3] := by
  ext i; fin_cases i <;> simp [planarHexBasis]

@[simp, grind =]
theorem planarHexBasis_repr_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarHexBasis.repr x 0 = (x 0 - x 1 / Real.sqrt 3) / 2 := by
  simp [planarHexBasis]

@[simp, grind =]
theorem planarHexBasis_repr_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarHexBasis.repr x 1 = x 1 / Real.sqrt 3 := by
  simp [planarHexBasis]

/-- Expressing a vector in `planarHexBasis` coordinates yields an explicit `euclideanLatticePoint`
when the coordinates are integers. -/
theorem sum_zsmul_planarHexBasis (z : Fin 2 → ℤ) :
    ∑ i : Fin 2, z i • planarHexBasis i = euclideanLatticePoint planarHexMatrix z := by
  ext j
  rw [Fin.sum_univ_two, planarHexBasis_zero, planarHexBasis_one]
  fin_cases j <;>
    simp [planarHexMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Membership in the `ℤ`-span of `planarHexBasis` coincides with membership in
`planarHexLattice`. -/
theorem mem_span_int_range_planarHexBasis_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Submodule.span ℤ (Set.range planarHexBasis) ↔ x ∈ planarHexLattice := by
  rw [Submodule.mem_span_range_iff_exists_fun, mem_planarHexLattice_iff]
  exact exists_congr fun z ↦ by rw [sum_zsmul_planarHexBasis]

/-- As a set, the `ℤ`-span of `planarHexBasis` equals `planarHexLattice`. -/
theorem coe_span_int_range_planarHexBasis :
    (Submodule.span ℤ (Set.range planarHexBasis) : Set (EuclideanSpace ℝ (Fin 2))) =
      planarHexLattice :=
  Set.ext fun _ ↦ mem_span_int_range_planarHexBasis_iff

/-- The `ℤ`-span of `planarHexBasis` has the same underlying additive subgroup as
`planarHexAddSubgroup`. -/
theorem span_int_range_planarHexBasis_toAddSubgroup :
    (Submodule.span ℤ (Set.range planarHexBasis)).toAddSubgroup = planarHexAddSubgroup := by
  ext x; exact mem_span_int_range_planarHexBasis_iff

end ScaledPlanarHex

/-! ### Covering radius and deep-hole sharpness -/

section CoveringRadius

/-- The deep hole `(d / 2, d / (2 * √3))` of `scaledPlanarHexLattice d`, equidistant from the
three vertices `0`, `(d, 0)`, and `(d / 2, √3 / 2 * d)` at distance `d / √3`. -/
noncomputable def planarHexDeepHole (d : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![d / 2, d / (2 * Real.sqrt 3)]

theorem planarHexDeepHole_def (d : ℝ) :
    planarHexDeepHole d = WithLp.toLp 2 ![d / 2, d / (2 * Real.sqrt 3)] := rfl

@[simp, grind =]
theorem planarHexDeepHole_apply_zero (d : ℝ) : planarHexDeepHole d 0 = d / 2 := rfl

@[simp, grind =]
theorem planarHexDeepHole_apply_one (d : ℝ) :
    planarHexDeepHole d 1 = d / (2 * Real.sqrt 3) := rfl

private theorem hexQuad_lower_triangle {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    u ^ 2 + u * v + v ^ 2 ≤ 1 / 3 ∨
      (u - 1) ^ 2 + (u - 1) * v + v ^ 2 ≤ 1 / 3 ∨
      u ^ 2 + u * (v - 1) + (v - 1) ^ 2 ≤ 1 / 3 := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h2⟩
  have hcomb : (1 - u - v) * (u ^ 2 + u * v + v ^ 2) +
      u * ((u - 1) ^ 2 + (u - 1) * v + v ^ 2) +
      v * (u ^ 2 + u * (v - 1) + (v - 1) ^ 2) ≤ 1 / 3 := by
    have hsq : 0 ≤ (u - 1 / 3 + (v - 1 / 3) / 2) ^ 2 + 3 / 4 * (v - 1 / 3) ^ 2 := by positivity
    linarith
  have hstrict : 1 / 3 < (1 - u - v) * (u ^ 2 + u * v + v ^ 2) +
      u * ((u - 1) ^ 2 + (u - 1) * v + v ^ 2) +
      v * (u ^ 2 + u * (v - 1) + (v - 1) ^ 2) := by
    nlinarith
  linarith

private theorem hexQuad_unit_square {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∃ a b : ℤ, (u - a) ^ 2 + (u - a) * (v - b) + (v - b) ^ 2 ≤ 1 / 3 := by
  by_cases huv : u + v ≤ 1
  · rcases hexQuad_lower_triangle hu0 hv0 huv with h | h | h
    · exact ⟨0, 0, by simpa using h⟩
    · exact ⟨1, 0, by simpa using h⟩
    · exact ⟨0, 1, by simpa using h⟩
  · rcases hexQuad_lower_triangle (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1) (by linarith) with
      h | h | h
    · exact ⟨1, 1, by push_cast; linarith⟩
    · exact ⟨0, 1, by push_cast; linarith⟩
    · exact ⟨1, 0, by push_cast; linarith⟩

private theorem norm_sq_planarHexBasis_combo (p q : ℝ) :
    ‖p • planarHexBasis 0 + q • planarHexBasis 1‖ ^ 2 = 4 * (p ^ 2 + p * q + q ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarHexBasis_zero, planarHexBasis_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private theorem exists_mem_planarHexLattice_dist_le (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ v ∈ planarHexLattice, dist x v ≤ 2 / Real.sqrt 3 := by
  set a := planarHexBasis.repr x 0
  set b := planarHexBasis.repr x 1
  set m : ℤ := ⌊a⌋
  set n : ℤ := ⌊b⌋
  have hu0 : 0 ≤ a - m := sub_nonneg.mpr (Int.floor_le a)
  have hu1 : a - m ≤ 1 := by linarith [Int.lt_floor_add_one a]
  have hv0 : 0 ≤ b - n := sub_nonneg.mpr (Int.floor_le b)
  have hv1 : b - n ≤ 1 := by linarith [Int.lt_floor_add_one b]
  rcases hexQuad_unit_square hu0 hu1 hv0 hv1 with ⟨i, j, hq⟩
  refine ⟨euclideanLatticePoint planarHexMatrix ![m + i, n + j], ⟨![m + i, n + j], rfl⟩, ?_⟩
  have hx : x = a • planarHexBasis 0 + b • planarHexBasis 1 := by
    have hsum := planarHexBasis.sum_repr x
    rw [Fin.sum_univ_two] at hsum
    exact hsum.symm
  have hsub : x - euclideanLatticePoint planarHexMatrix ![m + i, n + j] =
      (a - m - i) • planarHexBasis 0 + (b - n - j) • planarHexBasis 1 := by
    rw [hx, ← sum_zsmul_planarHexBasis ![m + i, n + j], Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_add]
    module
  have hsq : dist x (euclideanLatticePoint planarHexMatrix ![m + i, n + j]) ^ 2 ≤
      (2 / Real.sqrt 3) ^ 2 := by
    rw [dist_eq_norm, hsub, norm_sq_planarHexBasis_combo, div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hpos : 0 ≤ 2 / Real.sqrt 3 := by positivity
  nlinarith [dist_nonneg (x := x) (y := euclideanLatticePoint planarHexMatrix ![m + i, n + j])]

/-- Every point of `ℝ²` lies within distance `d / √3` of some lattice point in
`scaledPlanarHexLattice d` for `0 < d`. -/
theorem exists_mem_scaledPlanarHexLattice_dist_le {d : ℝ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ v ∈ scaledPlanarHexLattice d, dist x v ≤ d / Real.sqrt 3 := by
  rcases exists_mem_planarHexLattice_dist_le ((2 / d) • x) with ⟨w, hw, hle⟩
  refine ⟨(d / 2) • w, ?_, ?_⟩
  · rw [scaledPlanarHexLattice_eq_smul]; exact ⟨w, hw, rfl⟩
  · have hx : x = (d / 2) • ((2 / d) • x) := by
      rw [smul_smul]; field_simp [hd.ne']; simp
    conv_lhs => rw [hx]
    rw [dist_smul₀, Real.norm_of_nonneg (half_pos hd).le]
    have hmul := mul_le_mul_of_nonneg_left hle (half_pos hd).le
    have heq : d / 2 * (2 / Real.sqrt 3) = d / Real.sqrt 3 := by ring
    linarith

/-- Whenever `0 < d` and `d < √3 * r`, every open ball of radius `r` in `ℝ²` contains a point of
`scaledPlanarHexLattice d`. -/
theorem exists_mem_ball_scaledPlanarHexLattice_of_lt {d r : ℝ} (hd : 0 < d)
    (hlt : d < Real.sqrt 3 * r) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ v ∈ scaledPlanarHexLattice d, v ∈ Metric.ball x r := by
  rcases exists_mem_scaledPlanarHexLattice_dist_le hd x with ⟨v, hv, hle⟩
  refine ⟨v, hv, ?_⟩
  rw [Metric.mem_ball, dist_comm]
  have hlt' : d / Real.sqrt 3 < r :=
    (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
  exact hle.trans_lt hlt'

/-- Sharpness of the covering radius: every lattice point of `scaledPlanarHexLattice d` lies at
distance at least `d / √3` from the deep hole `planarHexDeepHole d` for `0 ≤ d`. -/
theorem div_sqrt_three_le_dist_planarHexDeepHole {d : ℝ} (hd : 0 ≤ d)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ scaledPlanarHexLattice d) :
    d / Real.sqrt 3 ≤ dist (planarHexDeepHole d) v := by
  rcases mem_scaledPlanarHexLattice_iff.mp hv with ⟨z, rfl⟩
  set m : ℤ := z 0
  set n : ℤ := z 1
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h3_sq]; norm_num
  have hK : (0 : ℤ) ≤ m ^ 2 + m * n + n ^ 2 - m - n := by
    by_cases hmn : m = 0 ∧ n = 0
    · rw [hmn.1, hmn.2]; norm_num
    · have hpos : (1 : ℤ) ≤ m ^ 2 + n ^ 2 := by
        by_contra hle
        have hm0 : m = 0 := by nlinarith [sq_nonneg n]
        have hn0 : n = 0 := by nlinarith [sq_nonneg m]
        exact hmn ⟨hm0, hn0⟩
      nlinarith [sq_nonneg (m + n - 1)]
  have hK_real : (0 : ℝ) ≤ (m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 - (m : ℝ) - (n : ℝ) := by
    exact_mod_cast hK
  have hsq : (d / Real.sqrt 3) ^ 2 ≤
      dist (planarHexDeepHole d) (euclideanLatticePoint (scaledPlanarHexMatrix d) z) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, planarHexDeepHole_apply_zero, planarHexDeepHole_apply_one,
      euclideanLatticePoint_scaledPlanarHexMatrix_apply_zero,
      euclideanLatticePoint_scaledPlanarHexMatrix_apply_one, Real.norm_eq_abs, sq_abs]
    have hdiff :
        (d / 2 - (d * (m : ℝ) + d / 2 * (n : ℝ))) ^ 2 +
          (d / (2 * Real.sqrt 3) - Real.sqrt 3 / 2 * d * (n : ℝ)) ^ 2 - (d / Real.sqrt 3) ^ 2 =
        d ^ 2 * ((m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 - (m : ℝ) - (n : ℝ)) := by
      field_simp [h3_pos.ne']
      ring_nf
      rw [h3_sq, h3_4]
      ring
    nlinarith [sq_nonneg d]
  have hnonneg : 0 ≤ d / Real.sqrt 3 := div_nonneg hd h3_pos.le
  nlinarith [dist_nonneg (x := planarHexDeepHole d)
    (y := euclideanLatticePoint (scaledPlanarHexMatrix d) z)]

/-- The deep hole `planarHexDeepHole d` lies at exact distance `d / √3` from the origin for
`0 ≤ d`. -/
theorem dist_planarHexDeepHole_zero {d : ℝ} (hd : 0 ≤ d) :
    dist (planarHexDeepHole d) 0 = d / Real.sqrt 3 := by
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (planarHexDeepHole d) 0 ^ 2 = (d / Real.sqrt 3) ^ 2 := by
    rw [dist_zero_right, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [planarHexDeepHole_apply_zero, planarHexDeepHole_apply_one, Real.norm_eq_abs, sq_abs]
    field_simp [h3_pos.ne']
    ring_nf
    rw [h3_sq]
    ring
  have hnonneg : 0 ≤ d / Real.sqrt 3 := div_nonneg hd h3_pos.le
  nlinarith [dist_nonneg (x := planarHexDeepHole d) (y := 0)]

end CoveringRadius

/-! ### Quotient torus and pushforward Lebesgue measure -/

section QuotientTorus

/-- The planar hexagonal quotient torus `ℝ² / A₂(2)`. -/
abbrev PlanarHexTorus : Type := EuclideanSpace ℝ (Fin 2) ⧸ planarHexAddSubgroup

/-- The canonical additive quotient homomorphism `ℝ² →+ PlanarHexTorus`. -/
noncomputable def planarHexQuotMk : EuclideanSpace ℝ (Fin 2) →+ PlanarHexTorus :=
  QuotientAddGroup.mk' planarHexAddSubgroup

theorem planarHexQuotMk_def :
    planarHexQuotMk = QuotientAddGroup.mk' planarHexAddSubgroup := rfl

/-- The quotient map `planarHexQuotMk` is surjective. -/
theorem planarHexQuotMk_surjective : Function.Surjective planarHexQuotMk :=
  QuotientAddGroup.mk'_surjective planarHexAddSubgroup

/-- Two points of `ℝ²` have the same image in `PlanarHexTorus` iff their difference lies in
`planarHexLattice`. -/
theorem planarHexQuotMk_eq_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    planarHexQuotMk x = planarHexQuotMk y ↔ x - y ∈ planarHexLattice := by
  rw [planarHexQuotMk_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq, mem_planarHexAddSubgroup_iff]
  constructor
  · intro h; have hneg := neg_mem_euclideanLatticeOfMatrix (B := planarHexMatrix) h
    have heq : -(-x + y) = x - y := by abel
    rwa [heq] at hneg
  · intro h; have hneg := neg_mem_euclideanLatticeOfMatrix (B := planarHexMatrix) h
    have heq : -(x - y) = -x + y := by abel
    rwa [heq] at hneg

/-- A point maps to `0` in `PlanarHexTorus` iff it belongs to `planarHexLattice`. -/
theorem planarHexQuotMk_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    planarHexQuotMk x = 0 ↔ x ∈ planarHexLattice := by
  rw [← map_zero planarHexQuotMk, planarHexQuotMk_eq_iff, sub_zero]

/-- The quotient map `planarHexQuotMk` is measurable. -/
theorem measurable_planarHexQuotMk : Measurable planarHexQuotMk :=
  QuotientAddGroup.measurable_coe

/-- The half-open fundamental parallelogram of `planarHexBasis` in `ℝ²`. -/
noncomputable def planarHexFundamentalDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  ZSpan.fundamentalDomain planarHexBasis

theorem planarHexFundamentalDomain_def :
    planarHexFundamentalDomain = ZSpan.fundamentalDomain planarHexBasis := rfl

@[simp, grind =]
theorem mem_planarHexFundamentalDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarHexFundamentalDomain ↔ ∀ i : Fin 2, planarHexBasis.repr x i ∈ Set.Ico (0 : ℝ) 1 :=
  Iff.rfl

/-- `planarHexFundamentalDomain` is a measurable subset of `ℝ²`. -/
theorem measurableSet_planarHexFundamentalDomain : MeasurableSet planarHexFundamentalDomain :=
  ZSpan.fundamentalDomain_measurableSet planarHexBasis

/-- The quotient map `planarHexQuotMk` is injective on `planarHexFundamentalDomain`. -/
theorem injOn_planarHexQuotMk_planarHexFundamentalDomain :
    Set.InjOn planarHexQuotMk planarHexFundamentalDomain := by
  intro x hx y hy hxy
  rcases mem_planarHexLattice_iff.mp (planarHexQuotMk_eq_iff.mp hxy) with ⟨z, hz⟩
  have hrepr : ∀ i : Fin 2, planarHexBasis.repr x i - planarHexBasis.repr y i = (z i : ℝ) := by
    intro i
    rw [← sub_apply, ← map_sub, ← hz, ← sum_zsmul_planarHexBasis z, map_sum]
    simp only [Fin.sum_univ_two, ← Int.cast_smul_eq_zsmul ℝ, map_smul, Module.Basis.repr_self,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp
  have hz0 : z = 0 := by
    ext i
    have hxi := (mem_planarHexFundamentalDomain_iff.mp hx) i
    have hyi := (mem_planarHexFundamentalDomain_iff.mp hy) i
    have hi := hrepr i
    have hlt1 : z i < 1 := by exact_mod_cast (by linarith [hxi.2, hyi.1] : (z i : ℝ) < 1)
    have hgt1 : -1 < z i := by exact_mod_cast (by linarith [hxi.1, hyi.2] : (-1 : ℝ) < (z i : ℝ))
    simp only [Pi.zero_apply]; omega
  rw [hz0, euclideanLatticePoint_zero] at hz
  exact sub_eq_zero.mp hz.symm

/-- `planarHexFundamentalDomain` is an additive fundamental domain for `planarHexAddSubgroup`
with respect to Lebesgue measure `volume`. -/
theorem isAddFundamentalDomain_planarHexFundamentalDomain :
    MeasureTheory.IsAddFundamentalDomain planarHexAddSubgroup planarHexFundamentalDomain
      MeasureTheory.volume := by
  rw [← span_int_range_planarHexBasis_toAddSubgroup]
  exact ZSpan.isAddFundamentalDomain' planarHexBasis MeasureTheory.volume

/-- The Lebesgue measure of `planarHexFundamentalDomain` is `2 * √3`. -/
theorem volume_planarHexFundamentalDomain :
    MeasureTheory.volume planarHexFundamentalDomain = ENNReal.ofReal (2 * Real.sqrt 3) := by
  let bPi : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
    planarHexBasis.map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
  have hpre : WithLp.toLp 2 ⁻¹' planarHexFundamentalDomain = ZSpan.fundamentalDomain bPi := by
    ext c
    simp only [Set.mem_preimage, mem_planarHexFundamentalDomain_iff, ZSpan.mem_fundamentalDomain,
      bPi, Module.Basis.map_repr, LinearEquiv.trans_apply, WithLp.linearEquiv_symm_apply]
    rfl
  have hvol : MeasureTheory.volume planarHexFundamentalDomain =
      MeasureTheory.volume (ZSpan.fundamentalDomain bPi) := by
    rw [← hpre]
    exact ((PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      measurableSet_planarHexFundamentalDomain.nullMeasurableSet).symm
  rw [hvol, ZSpan.volume_fundamentalDomain bPi]
  have hdet : (Matrix.of bPi).det = 2 * Real.sqrt 3 := by
    rw [Matrix.det_fin_two]; simp [bPi, planarHexBasis_zero, planarHexBasis_one]
  rw [hdet, abs_of_nonneg (by positivity)]

/-- The pushforward Lebesgue measure on `PlanarHexTorus` induced by `planarHexFundamentalDomain`.
-/
noncomputable def planarHexTorusMeasure : MeasureTheory.Measure PlanarHexTorus :=
  (MeasureTheory.volume.restrict planarHexFundamentalDomain).map planarHexQuotMk

theorem planarHexTorusMeasure_def :
    planarHexTorusMeasure =
      (MeasureTheory.volume.restrict planarHexFundamentalDomain).map planarHexQuotMk := rfl

/-- Evaluation of `planarHexTorusMeasure` on a measurable set `s` in `PlanarHexTorus`. -/
theorem planarHexTorusMeasure_apply {s : Set PlanarHexTorus} (hs : MeasurableSet s) :
    planarHexTorusMeasure s =
      MeasureTheory.volume (planarHexQuotMk ⁻¹' s ∩ planarHexFundamentalDomain) := by
  rw [planarHexTorusMeasure_def, MeasureTheory.Measure.map_apply measurable_planarHexQuotMk hs,
    MeasureTheory.Measure.restrict_apply (measurable_planarHexQuotMk hs)]

private theorem preimage_planarHexQuotMk_image (s : Set (EuclideanSpace ℝ (Fin 2))) :
    planarHexQuotMk ⁻¹' (planarHexQuotMk '' s) = ⋃ g : planarHexAddSubgroup, g +ᵥ s := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_vadd_set,
    AddSubgroup.vadd_def, vadd_eq_add, planarHexQuotMk_eq_iff]
  constructor
  · rintro ⟨y, hy, hdiff⟩
    have hxy : x - y ∈ planarHexLattice := by
      have hneg := neg_mem_euclideanLatticeOfMatrix (B := planarHexMatrix) hdiff
      rwa [neg_sub] at hneg
    exact ⟨⟨x - y, hxy⟩, y, hy, sub_add_cancel x y⟩
  · rintro ⟨g, y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [show y - ((g : EuclideanSpace ℝ (Fin 2)) + y) = -(g : EuclideanSpace ℝ (Fin 2)) by abel]
    exact neg_mem_euclideanLatticeOfMatrix (B := planarHexMatrix) g.property

/-- The image under `planarHexQuotMk` of any measurable subset of `ℝ²` is measurable in
`PlanarHexTorus`. -/
theorem measurableSet_image_planarHexQuotMk {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s) : MeasurableSet (planarHexQuotMk '' s) := by
  change MeasurableSet (planarHexQuotMk ⁻¹' (planarHexQuotMk '' s))
  rw [preimage_planarHexQuotMk_image]
  exact MeasurableSet.iUnion fun g ↦ hs.const_vadd g

/-- The total torus measure of `PlanarHexTorus` is `2 * √3`. -/
theorem planarHexTorusMeasure_univ :
    planarHexTorusMeasure Set.univ = ENNReal.ofReal (2 * Real.sqrt 3) := by
  rw [planarHexTorusMeasure_apply MeasurableSet.univ, Set.preimage_univ, Set.univ_inter,
    volume_planarHexFundamentalDomain]

/-- `planarHexTorusMeasure` is a finite measure on `PlanarHexTorus`. -/
instance instIsFiniteMeasurePlanarHexTorusMeasure :
    MeasureTheory.IsFiniteMeasure planarHexTorusMeasure where
  measure_univ_lt_top := by rw [planarHexTorusMeasure_univ]; exact ENNReal.ofReal_lt_top

/-- Left translation invariance of `planarHexTorusMeasure` on `PlanarHexTorus`. -/
theorem planarHexTorusMeasure_preimage_add_left (a : PlanarHexTorus)
    {s : Set PlanarHexTorus} (hs : MeasurableSet s) :
    planarHexTorusMeasure ((a + ·) ⁻¹' s) = planarHexTorusMeasure s := by
  rcases planarHexQuotMk_surjective a with ⟨t, rfl⟩
  have hmeas_add : Measurable (fun u : PlanarHexTorus ↦ planarHexQuotMk t + u) := by
    change Measurable ((fun u : PlanarHexTorus ↦ planarHexQuotMk t + u) ∘ planarHexQuotMk)
    have hcomp : ((fun u : PlanarHexTorus ↦ planarHexQuotMk t + u) ∘ planarHexQuotMk) =
        planarHexQuotMk ∘ (fun x : EuclideanSpace ℝ (Fin 2) ↦ t + x) := by ext x; simp
    rw [hcomp]
    exact measurable_planarHexQuotMk.comp (measurable_const.add measurable_id)
  rw [planarHexTorusMeasure_apply (hmeas_add hs), planarHexTorusMeasure_apply hs]
  have hpre : planarHexQuotMk ⁻¹' ((planarHexQuotMk t + ·) ⁻¹' s) =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ t + x) ⁻¹' (planarHexQuotMk ⁻¹' s) := by
    ext x; simp [map_add]
  rw [hpre]
  have hmp := MeasureTheory.measurePreserving_add_left MeasureTheory.volume t
  have hmeas_s : MeasurableSet (planarHexQuotMk ⁻¹' s) := measurable_planarHexQuotMk hs
  have hshift : MeasureTheory.volume
      (((fun x ↦ t + x) ⁻¹' (planarHexQuotMk ⁻¹' s)) ∩ planarHexFundamentalDomain) =
      MeasureTheory.volume ((planarHexQuotMk ⁻¹' s) ∩ (t +ᵥ planarHexFundamentalDomain)) := by
    have hset : ((fun x ↦ t + x) ⁻¹' (planarHexQuotMk ⁻¹' s)) ∩ planarHexFundamentalDomain =
        (fun x ↦ t + x) ⁻¹' ((planarHexQuotMk ⁻¹' s) ∩ (t +ᵥ planarHexFundamentalDomain)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, x, h2, rfl⟩,
        fun ⟨h1, y, hy, heq⟩ ↦ ⟨h1, (add_left_cancel heq) ▸ hy⟩⟩
    rw [hset]
    exact hmp.measure_preimage
      (hmeas_s.inter (measurableSet_planarHexFundamentalDomain.const_vadd t)).nullMeasurableSet
  rw [hshift]
  have hdom : MeasureTheory.IsAddFundamentalDomain planarHexAddSubgroup
      (t +ᵥ planarHexFundamentalDomain) MeasureTheory.volume :=
    isAddFundamentalDomain_planarHexFundamentalDomain.vadd_of_comm t
  exact hdom.measure_set_eq isAddFundamentalDomain_planarHexFundamentalDomain hmeas_s fun g ↦ by
    ext x; simp only [Set.mem_preimage, AddSubgroup.vadd_def, vadd_eq_add, map_add,
      planarHexQuotMk_eq_zero_iff.mpr g.property, zero_add]

/-- If the lattice translates of a measurable set `s` in `ℝ²` are pairwise a.e.-disjoint, then its
image in `PlanarHexTorus` has torus measure equal to its Lebesgue measure. -/
theorem planarHexTorusMeasure_image_eq_volume {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s)
    (hdisj : Pairwise (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume)
      fun g : planarHexAddSubgroup ↦ g +ᵥ s)) :
    planarHexTorusMeasure (planarHexQuotMk '' s) = MeasureTheory.volume s := by
  rw [planarHexTorusMeasure_apply (measurableSet_image_planarHexQuotMk hs),
    preimage_planarHexQuotMk_image, Set.iUnion_inter]
  have hdisj' : Pairwise (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume)
      fun g : planarHexAddSubgroup ↦ (g +ᵥ s) ∩ planarHexFundamentalDomain) := fun g₁ g₂ hne ↦ by
    dsimp only [Function.onFun]
    exact (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [MeasureTheory.measure_iUnion₀ hdisj' fun g ↦
    (hs.const_vadd g).nullMeasurableSet.inter
      measurableSet_planarHexFundamentalDomain.nullMeasurableSet]
  exact (isAddFundamentalDomain_planarHexFundamentalDomain.measure_eq_tsum s).symm

/-- For every center `t ∈ ℝ²` and radius `0 ≤ R ≤ 1`, the image of `Metric.closedBall t R` in
`PlanarHexTorus` has torus measure `π * R ^ 2`. -/
theorem planarHexTorusMeasure_image_closedBall (t : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    planarHexTorusMeasure (planarHexQuotMk '' Metric.closedBall t R) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hdisj : Pairwise (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume)
      fun g : planarHexAddSubgroup ↦ g +ᵥ Metric.closedBall t R) := by
    intro g₁ g₂ hne
    have hsub : (g₁ +ᵥ Metric.closedBall t R) ∩ (g₂ +ᵥ Metric.closedBall t R) ⊆
        (g₁ +ᵥ Metric.sphere t R) ∪ (g₂ +ᵥ Metric.sphere t R) := by
      intro x ⟨hx₁, hx₂⟩
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      rcases Set.mem_vadd_set.mp hx₁ with ⟨y₁, hy₁, hxy₁⟩
      rcases Set.mem_vadd_set.mp hx₂ with ⟨y₂, hy₂, hxy₂⟩
      have hs₁ : y₁ ∉ Metric.sphere t R := fun h ↦ hnot.1 (Set.mem_vadd_set.mpr ⟨y₁, h, hxy₁⟩)
      have hs₂ : y₂ ∉ Metric.sphere t R := fun h ↦ hnot.2 (Set.mem_vadd_set.mpr ⟨y₂, h, hxy₂⟩)
      rw [Metric.mem_closedBall] at hy₁ hy₂; rw [Metric.mem_sphere] at hs₁ hs₂
      have hdist_y : dist y₁ y₂ < 2 := by
        calc dist y₁ y₂ ≤ dist y₁ t + dist t y₂ := dist_triangle y₁ t y₂
          _ = dist y₁ t + dist y₂ t := by rw [dist_comm t y₂]
          _ < R + R := add_lt_add (lt_of_le_of_ne hy₁ hs₁) (lt_of_le_of_ne hy₂ hs₂)
          _ ≤ 2 := by linarith
      have hdist_g : dist (g₁ : EuclideanSpace ℝ (Fin 2)) (g₂ : EuclideanSpace ℝ (Fin 2)) =
          dist y₁ y₂ := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : (g₁ : EuclideanSpace ℝ (Fin 2)) + y₁ = (g₂ : EuclideanSpace ℝ (Fin 2)) + y₂ :=
          hxy₁.trans hxy₂.symm
        have hdiff : (g₁ : EuclideanSpace ℝ (Fin 2)) - (g₂ : EuclideanSpace ℝ (Fin 2)) =
            y₂ - y₁ := by
          calc (g₁ : EuclideanSpace ℝ (Fin 2)) - (g₂ : EuclideanSpace ℝ (Fin 2))
              = ((g₁ : EuclideanSpace ℝ (Fin 2)) + y₁) -
                  ((g₂ : EuclideanSpace ℝ (Fin 2)) + y₁) := by abel
            _ = ((g₂ : EuclideanSpace ℝ (Fin 2)) + y₂) -
                  ((g₂ : EuclideanSpace ℝ (Fin 2)) + y₁) := by rw [heq]
            _ = y₂ - y₁ := by abel
        rw [hdiff, norm_sub_rev]
      have hpack : 2 * 1 ≤ dist (g₁ : EuclideanSpace ℝ (Fin 2)) (g₂ : EuclideanSpace ℝ (Fin 2)) :=
        isSpherePacking_planarHexLattice.dist_le g₁.property g₂.property
          (fun h ↦ hne (Subtype.ext h))
      linarith
    have hzero : MeasureTheory.volume
        ((g₁ +ᵥ Metric.sphere t R) ∪ (g₂ +ᵥ Metric.sphere t R)) = 0 := by
      refine MeasureTheory.measure_union_null ?_ ?_ <;>
        rw [MeasureTheory.measure_vadd] <;>
        exact MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume t R
    exact MeasureTheory.measure_mono_null hsub hzero
  rw [planarHexTorusMeasure_image_eq_volume measurableSet_closedBall hdisj,
    EuclideanSpace.volume_closedBall_fin_two t R, mul_comm,
    ← ENNReal.ofReal_pow hR0, ← ENNReal.ofReal_mul Real.pi_nonneg]

/-- For every center `t ∈ ℝ²` and radius `0 ≤ R ≤ 1`, the complement of the image of
`Metric.closedBall t R` in `PlanarHexTorus` has torus measure `2 * √3 - π * R ^ 2`. -/
theorem planarHexTorusMeasure_compl_image_closedBall (t : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    planarHexTorusMeasure (planarHexQuotMk '' Metric.closedBall t R)ᶜ =
      ENNReal.ofReal (2 * Real.sqrt 3 - Real.pi * R ^ 2) := by
  rw [MeasureTheory.measure_compl (measurableSet_image_planarHexQuotMk measurableSet_closedBall)
      (by rw [planarHexTorusMeasure_image_closedBall t hR0 hR1]; exact ENNReal.ofReal_ne_top),
    planarHexTorusMeasure_univ, planarHexTorusMeasure_image_closedBall t hR0 hR1,
    ENNReal.ofReal_sub _ (by positivity)]

end QuotientTorus

/-! ### Homothetic subdivisions and non-vacuity witnesses -/

section SubdivisionsAndWitnesses

/-- The `(p.1, p.2)`-th vector in the homothetic `k`-subdivision of `planarHexFundamentalDomain`.
-/
noncomputable def planarHexSubdivVec (k : ℕ) (p : Fin k × Fin k) : EuclideanSpace ℝ (Fin 2) :=
  euclideanLatticePoint (scaledPlanarHexMatrix (2 / (k : ℝ))) ![(p.1 : ℤ), (p.2 : ℤ)]

theorem planarHexSubdivVec_def (k : ℕ) (p : Fin k × Fin k) :
    planarHexSubdivVec k p =
      euclideanLatticePoint (scaledPlanarHexMatrix (2 / (k : ℝ))) ![(p.1 : ℤ), (p.2 : ℤ)] := rfl

@[simp, grind =]
theorem planarHexSubdivVec_apply_zero (k : ℕ) (p : Fin k × Fin k) :
    planarHexSubdivVec k p 0 = 2 / (k : ℝ) * (p.1 : ℝ) + 1 / (k : ℝ) * (p.2 : ℝ) := by
  rw [planarHexSubdivVec_def, euclideanLatticePoint_scaledPlanarHexMatrix_apply_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]; ring

@[simp, grind =]
theorem planarHexSubdivVec_apply_one (k : ℕ) (p : Fin k × Fin k) :
    planarHexSubdivVec k p 1 = Real.sqrt 3 / (k : ℝ) * (p.2 : ℝ) := by
  rw [planarHexSubdivVec_def, euclideanLatticePoint_scaledPlanarHexMatrix_apply_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast]; ring

/-- Every subdivision vector belongs to the `(2 / k)`-scaled hexagonal lattice. -/
theorem planarHexSubdivVec_mem_scaledPlanarHexLattice (k : ℕ) (p : Fin k × Fin k) :
    planarHexSubdivVec k p ∈ scaledPlanarHexLattice (2 / (k : ℝ)) :=
  ⟨![(p.1 : ℤ), (p.2 : ℤ)], rfl⟩

/-- For `0 < k`, every subdivision vector lies in `planarHexFundamentalDomain`. -/
theorem planarHexSubdivVec_mem_planarHexFundamentalDomain {k : ℕ} (hk : 0 < k)
    (p : Fin k × Fin k) : planarHexSubdivVec k p ∈ planarHexFundamentalDomain := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [mem_planarHexFundamentalDomain_iff, Fin.forall_fin_two]
  constructor
  · rw [planarHexBasis_repr_zero, planarHexSubdivVec_apply_zero, planarHexSubdivVec_apply_one]
    have heq : (2 / (k : ℝ) * (p.1 : ℝ) + 1 / (k : ℝ) * (p.2 : ℝ) -
        Real.sqrt 3 / (k : ℝ) * (p.2 : ℝ) / Real.sqrt 3) / 2 = (p.1 : ℝ) / (k : ℝ) := by
      field_simp [hk_pos.ne', h3_ne]; ring
    rw [heq, Set.mem_Ico]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hk_pos.le,
      (div_lt_one hk_pos).mpr (Nat.cast_lt.mpr p.1.isLt)⟩
  · rw [planarHexBasis_repr_one, planarHexSubdivVec_apply_one]
    have heq : Real.sqrt 3 / (k : ℝ) * (p.2 : ℝ) / Real.sqrt 3 = (p.2 : ℝ) / (k : ℝ) := by
      field_simp [hk_pos.ne', h3_ne]
    rw [heq, Set.mem_Ico]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hk_pos.le,
      (div_lt_one hk_pos).mpr (Nat.cast_lt.mpr p.2.isLt)⟩

/-- For `0 < k`, the subdivision vector map `planarHexSubdivVec k` is injective. -/
theorem planarHexSubdivVec_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (planarHexSubdivVec k) := by
  intro p q h
  have hd : (2 / (k : ℝ)) ≠ 0 := div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hk.ne')
  have hz := euclideanLatticePoint_injective (det_scaledPlanarHexMatrix_ne_zero hd) h
  have h0 : (p.1 : ℤ) = (q.1 : ℤ) := congrFun hz 0
  have h1 : (p.2 : ℤ) = (q.2 : ℤ) := congrFun hz 1
  exact Prod.ext (Fin.ext (by exact_mod_cast h0)) (Fin.ext (by exact_mod_cast h1))

/-- For `0 < k`, the `k ^ 2` subdivision vectors map injectively into `PlanarHexTorus`. -/
theorem planarHexQuotMk_comp_planarHexSubdivVec_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (planarHexQuotMk ∘ planarHexSubdivVec k) := fun p q h ↦
  planarHexSubdivVec_injective hk
    (injOn_planarHexQuotMk_planarHexFundamentalDomain
      (planarHexSubdivVec_mem_planarHexFundamentalDomain hk p)
      (planarHexSubdivVec_mem_planarHexFundamentalDomain hk q) h)

/-- The finite set of homothetic `k`-subdivision cosets in `PlanarHexTorus`. -/
noncomputable def planarHexSubdivCosets (k : ℕ) : Finset PlanarHexTorus :=
  @Finset.image _ _ (Classical.decEq PlanarHexTorus)
    (planarHexQuotMk ∘ planarHexSubdivVec k) (Finset.univ : Finset (Fin k × Fin k))

theorem planarHexSubdivCosets_def (k : ℕ) :
    planarHexSubdivCosets k =
      @Finset.image _ _ (Classical.decEq PlanarHexTorus)
        (planarHexQuotMk ∘ planarHexSubdivVec k) (Finset.univ : Finset (Fin k × Fin k)) := rfl

@[simp, grind =]
theorem mem_planarHexSubdivCosets_iff {k : ℕ} {a : PlanarHexTorus} :
    a ∈ planarHexSubdivCosets k ↔
      ∃ p : Fin k × Fin k, planarHexQuotMk (planarHexSubdivVec k p) = a := by
  simp [planarHexSubdivCosets_def]

/-- For `0 < k`, the homothetic `k`-subdivision produces exactly `k ^ 2` distinct cosets in
`PlanarHexTorus`. -/
theorem card_planarHexSubdivCosets {k : ℕ} (hk : 0 < k) :
    (planarHexSubdivCosets k).card = k ^ 2 := by
  rw [planarHexSubdivCosets_def]
  let _ := Classical.decEq PlanarHexTorus
  rw [Finset.card_image_of_injective _ (planarHexQuotMk_comp_planarHexSubdivVec_injective hk),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

private theorem int_mod_toNat_sub_cast {k : ℕ} (hk : 0 < k) (a : ℤ) :
    (a % (k : ℤ)).toNat < k ∧
      (((a % (k : ℤ)).toNat : ℕ) : ℝ) - (a : ℝ) = -((a / (k : ℤ) : ℤ) : ℝ) * (k : ℝ) := by
  have hpos : 0 ≤ a % (k : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hk.ne')
  have hlt : a % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hk)
  have hdiv : a % (k : ℤ) + (k : ℤ) * (a / (k : ℤ)) = a := Int.emod_add_mul_ediv a k
  refine ⟨by omega, ?_⟩
  have hint : ((a % (k : ℤ)).toNat : ℤ) - a = -(a / (k : ℤ)) * (k : ℤ) := by
    rw [Int.toNat_of_nonneg hpos]; linarith
  exact_mod_cast hint

/-- For `0 < k`, the image of `scaledPlanarHexLattice (2 / k)` in `PlanarHexTorus` is precisely
`planarHexSubdivCosets k`. -/
theorem image_planarHexQuotMk_scaledPlanarHexLattice {k : ℕ} (hk : 0 < k) :
    planarHexQuotMk '' scaledPlanarHexLattice (2 / (k : ℝ)) =
      (planarHexSubdivCosets k : Set PlanarHexTorus) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  ext a
  simp only [Set.mem_image, mem_scaledPlanarHexLattice_iff, Finset.mem_coe,
    mem_planarHexSubdivCosets_iff]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨h0_lt, h0_eq⟩ := int_mod_toNat_sub_cast hk (z 0)
    obtain ⟨h1_lt, h1_eq⟩ := int_mod_toNat_sub_cast hk (z 1)
    refine ⟨(⟨(z 0 % (k : ℤ)).toNat, h0_lt⟩, ⟨(z 1 % (k : ℤ)).toNat, h1_lt⟩), ?_⟩
    rw [planarHexQuotMk_eq_iff, mem_planarHexLattice_iff]
    refine ⟨![-(z 0 / (k : ℤ)), -(z 1 / (k : ℤ))], ?_⟩
    ext i; revert i; rw [Fin.forall_fin_two]; constructor
    · rw [PiLp.sub_apply, planarHexSubdivVec_apply_zero,
        euclideanLatticePoint_scaledPlanarHexMatrix_apply_zero, euclideanLatticePoint_apply]
      simp only [planarHexMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg]
      field_simp [hk_ne]; linear_combination -2 * h0_eq - h1_eq
    · rw [PiLp.sub_apply, planarHexSubdivVec_apply_one,
        euclideanLatticePoint_scaledPlanarHexMatrix_apply_one, euclideanLatticePoint_apply]
      simp only [planarHexMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg]
      field_simp [hk_ne]; linear_combination -Real.sqrt 3 * h1_eq
  · rintro ⟨p, rfl⟩
    exact ⟨planarHexSubdivVec k p, ⟨![(p.1 : ℤ), (p.2 : ℤ)], rfl⟩, rfl⟩

/-- Non-vacuity witness: the origin belongs to `planarHexLattice`. -/
theorem zero_mem_planarHexLattice : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarHexLattice :=
  zero_mem_euclideanLatticeOfMatrix planarHexMatrix

/-- Non-tautology witness: the deep hole `planarHexDeepHole 2` does not belong to
`planarHexLattice`. -/
theorem planarHexDeepHole_two_notMem_planarHexLattice :
    planarHexDeepHole 2 ∉ planarHexLattice := by
  intro hmem
  have hdist := div_sqrt_three_le_dist_planarHexDeepHole (d := 2) (by norm_num)
    (scaledPlanarHexLattice_two.symm ▸ hmem)
  rw [dist_self] at hdist
  have hpos : 0 < 2 / Real.sqrt 3 := by positivity
  linarith

/-- Non-triviality witness in `PlanarHexTorus`: the image of `planarHexDeepHole 2` is nonzero. -/
theorem planarHexQuotMk_planarHexDeepHole_two_ne_zero :
    planarHexQuotMk (planarHexDeepHole 2) ≠ 0 := by
  rw [ne_eq, planarHexQuotMk_eq_zero_iff]
  exact planarHexDeepHole_two_notMem_planarHexLattice

/-- `PlanarHexTorus` is nontrivial. -/
instance instNontrivialPlanarHexTorus : Nontrivial PlanarHexTorus :=
  ⟨⟨planarHexQuotMk (planarHexDeepHole 2), 0, planarHexQuotMk_planarHexDeepHole_two_ne_zero⟩⟩

end SubdivisionsAndWitnesses

end EuclideanGeometry
