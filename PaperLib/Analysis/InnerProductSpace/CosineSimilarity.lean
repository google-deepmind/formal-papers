module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Cosine Similarity on Real Inner Product Spaces

Develops the cosine similarity function on real inner product spaces (`E : Type*`,
`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`), proved entirely under standard Lean axioms.

Given vectors `x, y : E`, the cosine similarity is defined as
`InnerProductSpace.cosineSimilarity x y = ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)`,
taking the value `0` by totalized division whenever either vector vanishes.

## Main declarations

* **Definition and basic symmetries**: `InnerProductSpace.cosineSimilarity`,
  `InnerProductSpace.cosineSimilarity_def`, `InnerProductSpace.cosineSimilarity_symm`,
  `InnerProductSpace.cosineSimilarity_zero_left`, `InnerProductSpace.cosineSimilarity_zero_right`,
  `InnerProductSpace.cosineSimilarity_self_of_ne_zero`,
  `InnerProductSpace.cosineSimilarity_self_neg_of_ne_zero`,
  `InnerProductSpace.cosineSimilarity_neg_self_of_ne_zero`,
  `InnerProductSpace.cosineSimilarity_neg_left`, `InnerProductSpace.cosineSimilarity_neg_right`,
  `InnerProductSpace.cosineSimilarity_neg_neg`.
* **Positive and negative ray scaling**: `InnerProductSpace.cosineSimilarity_smul_left_of_pos`,
  `InnerProductSpace.cosineSimilarity_smul_right_of_pos`,
  `InnerProductSpace.cosineSimilarity_smul_left_of_neg`,
  `InnerProductSpace.cosineSimilarity_smul_right_of_neg`,
  `InnerProductSpace.cosineSimilarity_smul_smul_of_ne_zero`.
* **Cauchy–Schwarz bounds, orthogonality, and angle bridge**:
  `InnerProductSpace.abs_cosineSimilarity_le_one`,
  `InnerProductSpace.neg_one_le_cosineSimilarity`, `InnerProductSpace.cosineSimilarity_le_one`,
  `InnerProductSpace.cosineSimilarity_sq_le_one`,
  `InnerProductSpace.cosineSimilarity_mul_norm_mul_norm`,
  `InnerProductSpace.cosineSimilarity_eq_zero_of_inner_eq_zero`,
  `InnerProductSpace.cosineSimilarity_eq_zero_iff`,
  `InnerProductSpace.cosineSimilarity_eq_cos_angle`,
  `InnerProductSpace.cosineSimilarity_eq_one_iff`,
  `InnerProductSpace.cosineSimilarity_eq_neg_one_iff`.
* **Unit vectors, linear isometries, and orthonormal families**:
  `InnerProductSpace.cosineSimilarity_eq_inner_div_norm_of_norm_eq_one`,
  `InnerProductSpace.cosineSimilarity_eq_inner_of_norm_eq_one`,
  `InnerProductSpace.cosineSimilarity_ratio_of_inner_eq_mul`,
  `InnerProductSpace.cosineSimilarity_map_isometry`,
  `InnerProductSpace.cosineSimilarity_map_isometryEquiv`,
  `InnerProductSpace.cosineSimilarity_orthonormal_eq_one_iff`,
  `InnerProductSpace.cosineSimilarity_orthonormal_self`,
  `InnerProductSpace.cosineSimilarity_orthonormal_of_ne`.
* **Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `InnerProductSpace.cosineSimilarity_euclideanFin2_basis_zero_one`,
  `InnerProductSpace.cosineSimilarity_euclideanFin2_parallel`,
  `InnerProductSpace.cosineSimilarity_euclideanFin2_diag_basis`.

## References

* Julian Suk, Christoph Brune, Jelmer M. Wolterink, *SE(3) symmetry lets graph neural networks
  learn arterial velocity estimation from small datasets*, arXiv:2302.08780 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace InnerProductSpace

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cosine similarity of two vectors `x` and `y` in a real inner product space, defined as
`⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)` (and equal to `0` when either vector is zero). -/
noncomputable def cosineSimilarity (x y : E) : ℝ :=
  ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)

/-- Definitional formula for `InnerProductSpace.cosineSimilarity`. -/
theorem cosineSimilarity_def (x y : E) :
    cosineSimilarity x y = ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := by
  rfl

/-- Cosine similarity is symmetric in its two arguments. -/
theorem cosineSimilarity_symm (x y : E) :
    cosineSimilarity x y = cosineSimilarity y x := by
  rw [cosineSimilarity_def, cosineSimilarity_def, real_inner_comm, mul_comm ‖x‖ ‖y‖]

/-- The cosine similarity of `0` with any vector is `0`. -/
@[simp, grind =]
theorem cosineSimilarity_zero_left (y : E) :
    cosineSimilarity (0 : E) y = 0 := by
  simp [cosineSimilarity_def]

/-- The cosine similarity of any vector with `0` is `0`. -/
@[simp, grind =]
theorem cosineSimilarity_zero_right (x : E) :
    cosineSimilarity x (0 : E) = 0 := by
  simp [cosineSimilarity_def]

/-- Any nonzero vector has cosine similarity `1` with itself. -/
theorem cosineSimilarity_self_of_ne_zero {x : E} (hx : x ≠ 0) :
    cosineSimilarity x x = 1 := by
  rw [cosineSimilarity_def, real_inner_self_eq_norm_mul_norm]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx))

/-- Negating the left argument negates the cosine similarity. -/
theorem cosineSimilarity_neg_left (x y : E) :
    cosineSimilarity (-x) y = -cosineSimilarity x y := by
  simp [cosineSimilarity_def, inner_neg_left, neg_div]

/-- Negating the right argument negates the cosine similarity. -/
theorem cosineSimilarity_neg_right (x y : E) :
    cosineSimilarity x (-y) = -cosineSimilarity x y := by
  simp [cosineSimilarity_def, inner_neg_right, neg_div]

/-- Negating both arguments leaves cosine similarity unchanged. -/
theorem cosineSimilarity_neg_neg (x y : E) :
    cosineSimilarity (-x) (-y) = cosineSimilarity x y := by
  rw [cosineSimilarity_neg_left, cosineSimilarity_neg_right, neg_neg]

/-- Any nonzero vector has cosine similarity `-1` with its negation. -/
theorem cosineSimilarity_self_neg_of_ne_zero {x : E} (hx : x ≠ 0) :
    cosineSimilarity x (-x) = -1 := by
  rw [cosineSimilarity_neg_right, cosineSimilarity_self_of_ne_zero hx]

/-- The negation of any nonzero vector has cosine similarity `-1` with the original vector. -/
theorem cosineSimilarity_neg_self_of_ne_zero {x : E} (hx : x ≠ 0) :
    cosineSimilarity (-x) x = -1 := by
  rw [cosineSimilarity_neg_left, cosineSimilarity_self_of_ne_zero hx]

/-- Scaling the left argument by a positive scalar leaves cosine similarity unchanged. -/
theorem cosineSimilarity_smul_left_of_pos {c : ℝ} (hc : 0 < c) (x y : E) :
    cosineSimilarity (c • x) y = cosineSimilarity x y := by
  rw [cosineSimilarity_def, cosineSimilarity_def, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg hc.le, mul_assoc]
  exact mul_div_mul_left ⟪x, y⟫_ℝ (‖x‖ * ‖y‖) hc.ne'

/-- Scaling the right argument by a positive scalar leaves cosine similarity unchanged. -/
theorem cosineSimilarity_smul_right_of_pos {c : ℝ} (hc : 0 < c) (x y : E) :
    cosineSimilarity x (c • y) = cosineSimilarity x y := by
  rw [cosineSimilarity_symm, cosineSimilarity_smul_left_of_pos hc, cosineSimilarity_symm]

/-- Scaling the left argument by a negative scalar negates the cosine similarity. -/
theorem cosineSimilarity_smul_left_of_neg {c : ℝ} (hc : c < 0) (x y : E) :
    cosineSimilarity (c • x) y = -cosineSimilarity x y := by
  have hpos : 0 < -c := neg_pos.mpr hc
  have hrew : c • x = (-c) • (-x) := by
    rw [smul_neg, neg_smul, neg_neg]
  rw [hrew, cosineSimilarity_smul_left_of_pos hpos, cosineSimilarity_neg_left]

/-- Scaling the right argument by a negative scalar negates the cosine similarity. -/
theorem cosineSimilarity_smul_right_of_neg {c : ℝ} (hc : c < 0) (x y : E) :
    cosineSimilarity x (c • y) = -cosineSimilarity x y := by
  rw [cosineSimilarity_symm, cosineSimilarity_smul_left_of_neg hc, cosineSimilarity_symm]

/-- Scaling both arguments by the same nonzero scalar leaves cosine similarity unchanged. -/
theorem cosineSimilarity_smul_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (x y : E) :
    cosineSimilarity (c • x) (c • y) = cosineSimilarity x y := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [cosineSimilarity_smul_left_of_neg hneg, cosineSimilarity_smul_right_of_neg hneg, neg_neg]
  · rw [cosineSimilarity_smul_left_of_pos hpos, cosineSimilarity_smul_right_of_pos hpos]

end Basic

section BoundsAndAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz bound: the absolute value of cosine similarity is at most `1`. -/
theorem abs_cosineSimilarity_le_one (x y : E) :
    |cosineSimilarity x y| ≤ 1 := by
  rw [cosineSimilarity_def, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
  by_cases h : ‖x‖ * ‖y‖ = 0
  · rw [h, div_zero]
    exact zero_le_one
  · have hpos : 0 < ‖x‖ * ‖y‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (Ne.symm h)
    exact (div_le_one hpos).mpr (abs_real_inner_le_norm x y)

/-- Lower bound: cosine similarity is always at least `-1`. -/
theorem neg_one_le_cosineSimilarity (x y : E) :
    -1 ≤ cosineSimilarity x y :=
  (abs_le.mp (abs_cosineSimilarity_le_one x y)).1

/-- Upper bound: cosine similarity is always at most `1`. -/
theorem cosineSimilarity_le_one (x y : E) :
    cosineSimilarity x y ≤ 1 :=
  (abs_le.mp (abs_cosineSimilarity_le_one x y)).2

/-- The square of the cosine similarity is at most `1`. -/
theorem cosineSimilarity_sq_le_one (x y : E) :
    (cosineSimilarity x y) ^ 2 ≤ 1 := by
  have h := abs_cosineSimilarity_le_one x y
  nlinarith [sq_abs (cosineSimilarity x y), abs_nonneg (cosineSimilarity x y)]

/-- Reconstructing the inner product from cosine similarity and norms. -/
theorem cosineSimilarity_mul_norm_mul_norm (x y : E) :
    cosineSimilarity x y * (‖x‖ * ‖y‖) = ⟪x, y⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hy : y = 0
    · simp [hy]
    · rw [cosineSimilarity_def]
      exact div_mul_cancel₀ _ (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy))

/-- Orthogonal vectors have cosine similarity `0`. -/
theorem cosineSimilarity_eq_zero_of_inner_eq_zero {x y : E} (h : ⟪x, y⟫_ℝ = 0) :
    cosineSimilarity x y = 0 := by
  rw [cosineSimilarity_def, h, zero_div]

/-- Cosine similarity vanishes if and only if the inner product vanishes. -/
theorem cosineSimilarity_eq_zero_iff {x y : E} :
    cosineSimilarity x y = 0 ↔ ⟪x, y⟫_ℝ = 0 := by
  constructor
  · intro h
    have hmul := cosineSimilarity_mul_norm_mul_norm x y
    rw [h, zero_mul] at hmul
    exact hmul.symm
  · exact cosineSimilarity_eq_zero_of_inner_eq_zero

/-- Cosine similarity equals the cosine of the unoriented angle `InnerProductGeometry.angle`. -/
theorem cosineSimilarity_eq_cos_angle (x y : E) :
    cosineSimilarity x y = Real.cos (InnerProductGeometry.angle x y) := by
  rw [InnerProductGeometry.angle, ← cosineSimilarity_def,
    Real.cos_arccos (neg_one_le_cosineSimilarity x y) (cosineSimilarity_le_one x y)]

/-- Cosine similarity equals `1` if and only if `x` is nonzero and `y` is a positive scalar
multiple of `x`. -/
theorem cosineSimilarity_eq_one_iff {x y : E} :
    cosineSimilarity x y = 1 ↔ x ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ y = r • x := by
  rw [← InnerProductGeometry.angle_eq_zero_iff, cosineSimilarity_eq_cos_angle]
  constructor
  · intro h
    have hmem : InnerProductGeometry.angle x y ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg x y, InnerProductGeometry.angle_le_pi x y⟩
    have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    exact Real.injOn_cos hmem h0 (by simpa using h)
  · intro h
    rw [h, Real.cos_zero]

/-- Cosine similarity equals `-1` if and only if `x` is nonzero and `y` is a negative scalar
multiple of `x`. -/
theorem cosineSimilarity_eq_neg_one_iff {x y : E} :
    cosineSimilarity x y = -1 ↔ x ≠ 0 ∧ ∃ r : ℝ, r < 0 ∧ y = r • x := by
  rw [← InnerProductGeometry.angle_eq_pi_iff, cosineSimilarity_eq_cos_angle]
  constructor
  · intro h
    have hmem : InnerProductGeometry.angle x y ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg x y, InnerProductGeometry.angle_le_pi x y⟩
    have hpi : Real.pi ∈ Set.Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
    exact Real.injOn_cos hmem hpi (by simpa using h)
  · intro h
    rw [h, Real.cos_pi]

end BoundsAndAngle

section UnitIsometryAndOrthonormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `e` is a unit vector, the cosine similarity of `x` with `e` simplifies to
`⟪x, e⟫_ℝ / ‖x‖`. -/
theorem cosineSimilarity_eq_inner_div_norm_of_norm_eq_one (x : E) {e : E} (he : ‖e‖ = 1) :
    cosineSimilarity x e = ⟪x, e⟫_ℝ / ‖x‖ := by
  rw [cosineSimilarity_def, he, mul_one]

/-- When both vectors have unit norm, their cosine similarity equals their inner product. -/
theorem cosineSimilarity_eq_inner_of_norm_eq_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    cosineSimilarity x y = ⟪x, y⟫_ℝ := by
  rw [cosineSimilarity_def, hx, hy, mul_one, div_one]

/-- Ratio formula relating the cosine similarities of two nonzero vectors `x` and `y` with a unit
vector `e` when their projections along `e` satisfy `⟪y, e⟫_ℝ = c * ⟪x, e⟫_ℝ`. -/
theorem cosineSimilarity_ratio_of_inner_eq_mul {x y e : E} {c : ℝ}
    (he : ‖e‖ = 1) (hx : x ≠ 0) (hy : y ≠ 0) (h : ⟪y, e⟫_ℝ = c * ⟪x, e⟫_ℝ) :
    cosineSimilarity y e = (‖x‖ / ‖y‖) * cosineSimilarity x e * c := by
  rw [cosineSimilarity_eq_inner_div_norm_of_norm_eq_one y he,
    cosineSimilarity_eq_inner_div_norm_of_norm_eq_one x he, h]
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp [hx0, hy0]

/-- Linear isometries preserve cosine similarity. -/
theorem cosineSimilarity_map_isometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E →ₗᵢ[ℝ] F) (x y : E) :
    cosineSimilarity (f x) (f y) = cosineSimilarity x y := by
  rw [cosineSimilarity_def, cosineSimilarity_def, f.inner_map_map, f.norm_map, f.norm_map]

/-- Linear isometric equivalences preserve cosine similarity. -/
theorem cosineSimilarity_map_isometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : E ≃ₗᵢ[ℝ] F) (x y : E) :
    cosineSimilarity (f x) (f y) = cosineSimilarity x y :=
  cosineSimilarity_map_isometry f.toLinearIsometry x y

/-- Pairs of vectors from an orthonormal family have cosine similarity `1` if their indices agree
and `0` otherwise. -/
theorem cosineSimilarity_orthonormal_eq_one_iff {ι : Type*} [DecidableEq ι] {e : ι → E}
    (he : Orthonormal ℝ e) (i j : ι) :
    cosineSimilarity (e i) (e j) = if i = j then 1 else 0 := by
  rw [cosineSimilarity_eq_inner_of_norm_eq_one (he.1 i) (he.1 j)]
  exact orthonormal_iff_ite.mp he i j

/-- Each element of an orthonormal family has cosine similarity `1` with itself. -/
theorem cosineSimilarity_orthonormal_self {ι : Type*} {e : ι → E}
    (he : Orthonormal ℝ e) (i : ι) :
    cosineSimilarity (e i) (e i) = 1 := by
  classical
  simpa using cosineSimilarity_orthonormal_eq_one_iff he i i

/-- Distinct elements of an orthonormal family have cosine similarity `0`. -/
theorem cosineSimilarity_orthonormal_of_ne {ι : Type*} {e : ι → E}
    (he : Orthonormal ℝ e) {i j : ι} (hij : i ≠ j) :
    cosineSimilarity (e i) (e j) = 0 := by
  classical
  simpa [hij] using cosineSimilarity_orthonormal_eq_one_iff he i j

end UnitIsometryAndOrthonormal

section EuclideanPlaneWitnesses

/-- The standard basis vectors `(1, 0)` and `(0, 1)` in `EuclideanSpace ℝ (Fin 2)` have cosine
similarity `0`. -/
theorem cosineSimilarity_euclideanFin2_basis_zero_one :
    cosineSimilarity (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
  apply cosineSimilarity_eq_zero_of_inner_eq_zero
  rw [EuclideanSpace.inner_single_left]
  simp

/-- Nonzero parallel vectors `(1, 0)` and `(3, 0)` in `EuclideanSpace ℝ (Fin 2)` have cosine
similarity `1`. -/
theorem cosineSimilarity_euclideanFin2_parallel :
    cosineSimilarity (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (3 : ℝ)) = 1 := by
  have hsmul :
      EuclideanSpace.single (0 : Fin 2) (3 : ℝ) =
        (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  rw [hsmul, cosineSimilarity_smul_right_of_pos (by norm_num : (0 : ℝ) < 3),
    cosineSimilarity_self_of_ne_zero hne]

/-- The diagonal vector `(1, 1)` and basis vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)` have
cosine similarity `1 / √2`. -/
theorem cosineSimilarity_euclideanFin2_diag_basis :
    cosineSimilarity
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 / Real.sqrt 2 := by
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    simp [e0]
  have hinner : ⟪e0 + e1, e0⟫_ℝ = 1 := by
    rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [e0]
  have hdiag_norm : ‖e0 + e1‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖(e0 + e1) i‖ ^ 2 = 2 := by
      rw [Fin.sum_univ_two]
      simp [e0, e1]
      norm_num
    rw [hsum]
  rw [cosineSimilarity_eq_inner_div_norm_of_norm_eq_one (e0 + e1) he0_norm, hinner, hdiag_norm]

end EuclideanPlaneWitnesses

end InnerProductSpace
