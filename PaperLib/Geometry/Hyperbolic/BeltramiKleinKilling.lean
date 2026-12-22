module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Beltrami–Klein Hyperbolic Metric, Killing 2-Tensors, and Projective Rigidity

Projective metric geometry of the Beltrami–Klein open unit ball model of hyperbolic space:
explicit Riemannian metric tensor, matrix determinant via the rank-one determinant lemma,
chord-speed reparametrization, projective equivalence of hyperbolic and Euclidean Killing
symmetric $2$-tensors, the Hangan–Killing determinant-rescaling bridge, and dense-geodesic
rigidity.

## Main declarations

- `TauCeti.kleinBallMetric`, `TauCeti.kleinBallMetricBilin`, `TauCeti.kleinBallMetric_symm`,
  `TauCeti.kleinBallMetric_pos`, `TauCeti.kleinBallMetricBilin_posDef`,
  `TauCeti.kleinBallMetric_chord_eq`: the Beltrami–Klein hyperbolic metric tensor on the open unit
  ball of a real inner product space, its symmetry and positive-definiteness, and the exact
  projective chord speed identity.
- `TauCeti.detRatio`, `TauCeti.detRatio_self`, `TauCeti.detRatio_pos`, `TauCeti.detRatio_smul`,
  `TauCeti.detRatio_mul_detRatio`, `TauCeti.detRatio_inv`, `TauCeti.detRatio_transpose_mul_mul`,
  `TauCeti.bilinDetRatio`, `TauCeti.kleinBallMetricMatrix`, `TauCeti.det_kleinBallMetricMatrix`,
  `TauCeti.det_kleinBallMetricMatrix_three`, `TauCeti.bilinDetRatio_kleinBallMetric_negHalf_three`:
  relative determinants of matrices and bilinear forms, the coordinate matrix of the
  Beltrami–Klein metric on `EuclideanSpace ℝ (Fin n)`, and its exact determinant
  `(1 - ‖x‖ ^ 2) ^ (-(n + 1))`.
- `TauCeti.IsEuclideanKillingTwoTensorOnBall`, `TauCeti.IsHyperbolicKillingTwoTensorOnBall`,
  `TauCeti.isHyperbolicKillingTwoTensorOnBall_iff`,
  `TauCeti.isHyperbolicKillingTwoTensorOnBall_iff_detRatio_dim`,
  `TauCeti.isHyperbolicKillingTwoTensorOnBall_iff_detRatio`,
  `TauCeti.isHyperbolicKilling_detRatio_iff_isEuclideanKilling_detRatio_dim`,
  `TauCeti.isHyperbolicKilling_detRatio_iff_isEuclideanKilling_detRatio`:
  Killing symmetric $2$-tensors on the open unit ball, exact projective equivalence under
  Beltrami–Klein reparametrization, and the Hangan–Killing determinant-rescaling bridge.
- `TauCeti.const_of_const_along_dense_orbit`, `TauCeti.exists_const_of_const_along_dense_orbit`,
  `TauCeti.eq_smul_of_quad_eq_on_posDef_unitSphere`, `TauCeti.eq_smul_of_quad_eq_on_unitSphere`,
  `TauCeti.eq_const_smul_of_detRatio_negHalf_smul_eq`, `TauCeti.detRatio_negHalf_smul_of_eq_smul`,
  `TauCeti.eq_const_smul_of_bilinDetRatio_negHalf_smul_eq`:
  constancy along dense orbits, unit-sphere polarization rigidity, and $3$-dimensional
  determinant-rescaling rigidity.
- `TauCeti.isHyperbolicKillingTwoTensorOnBall_kleinBallMetricBilin`,
  `TauCeti.isEuclideanKillingTwoTensorOnBall_innerₗ`,
  `TauCeti.not_isEuclideanKillingTwoTensorOnBall_one_add_norm_sq_smul`,
  `TauCeti.not_isHyperbolicKillingTwoTensorOnBall_one_add_norm_sq_smul`:
  non-vacuity and sharpness witnesses on nontrivial inner product spaces.

## References

* Ben Lowe, Andre Neves, *Minimal Surface Entropy and Average Area Ratio*, arXiv:2110.09451
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace TauCeti

/-! ### 1. The Beltrami–Klein Hyperbolic Metric Tensor and Projective Chord Speed -/

section KleinBallMetric

private lemma one_sub_norm_sq_pos_of_norm_lt_one {E : Type*} [SeminormedAddCommGroup E]
    {x : E} (hx : ‖x‖ < 1) : 0 < 1 - ‖x‖ ^ 2 := by
  nlinarith [norm_nonneg x]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Beltrami–Klein hyperbolic metric tensor** on the open unit ball of a real inner product
space `E`, evaluated at `x` on tangent vectors `u, v`:
`g_hyp(x)(u, v) = ⟪u, v⟫ / (1 - ‖x‖²) + ⟪x, u⟫ ⟪x, v⟫ / (1 - ‖x‖²)²`. -/
noncomputable def kleinBallMetric (x u v : E) : ℝ :=
  ⟪u, v⟫_ℝ / (1 - ‖x‖ ^ 2) + ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ / (1 - ‖x‖ ^ 2) ^ 2

lemma kleinBallMetric_def (x u v : E) :
    kleinBallMetric x u v =
      ⟪u, v⟫_ℝ / (1 - ‖x‖ ^ 2) + ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ / (1 - ‖x‖ ^ 2) ^ 2 := by
  rfl

/-- The Beltrami–Klein metric tensor is symmetric in its tangent vector arguments. -/
theorem kleinBallMetric_symm (x u v : E) : kleinBallMetric x u v = kleinBallMetric x v u := by
  simp only [kleinBallMetric_def, real_inner_comm u v, mul_comm ⟪x, u⟫_ℝ ⟪x, v⟫_ℝ]

/-- At the origin `0`, the Beltrami–Klein metric tensor agrees with the Euclidean inner product. -/
@[simp, grind =]
theorem kleinBallMetric_zero (u v : E) : kleinBallMetric (0 : E) u v = ⟪u, v⟫_ℝ := by
  simp [kleinBallMetric_def]

/-- Quadratic form evaluation of the Beltrami–Klein metric tensor. -/
theorem kleinBallMetric_self (x v : E) :
    kleinBallMetric x v v =
      ‖v‖ ^ 2 / (1 - ‖x‖ ^ 2) + ⟪x, v⟫_ℝ ^ 2 / (1 - ‖x‖ ^ 2) ^ 2 := by
  rw [kleinBallMetric_def, real_inner_self_eq_norm_sq, sq ⟪x, v⟫_ℝ]

/-- For every point `x` in the open unit ball (`‖x‖ < 1`), `kleinBallMetric x v v ≥ 0`. -/
theorem kleinBallMetric_self_nonneg {x : E} (hx : ‖x‖ < 1) (v : E) :
    0 ≤ kleinBallMetric x v v := by
  rw [kleinBallMetric_self]
  have h1 : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_norm_lt_one hx
  positivity

/-- For every point `x` in the open unit ball (`‖x‖ < 1`) and every nonzero tangent vector `v`,
the Beltrami–Klein metric tensor is strictly positive: `0 < kleinBallMetric x v v`. -/
theorem kleinBallMetric_pos {x v : E} (hx : ‖x‖ < 1) (hv : v ≠ 0) :
    0 < kleinBallMetric x v v := by
  rw [kleinBallMetric_self]
  have h1 : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_norm_lt_one hx
  have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hfirst : 0 < ‖v‖ ^ 2 / (1 - ‖x‖ ^ 2) := div_pos hnorm h1
  have hsecond : 0 ≤ ⟪x, v⟫_ℝ ^ 2 / (1 - ‖x‖ ^ 2) ^ 2 := by positivity
  linarith

/-- The Beltrami–Klein metric tensor at `x` bundled as a real bilinear form
`LinearMap.BilinForm ℝ E` (`E →ₗ[ℝ] E →ₗ[ℝ] ℝ`). -/
noncomputable def kleinBallMetricBilin (x : E) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (kleinBallMetric x)
    (fun u₁ u₂ v ↦ by
      simp only [kleinBallMetric_def, inner_add_left, inner_add_right]
      ring)
    (fun c u v ↦ by
      simp only [kleinBallMetric_def, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, smul_eq_mul]
      ring)
    (fun u v₁ v₂ ↦ by
      simp only [kleinBallMetric_def, inner_add_right]
      ring)
    (fun c u v ↦ by
      simp only [kleinBallMetric_def, inner_smul_right, smul_eq_mul]
      ring)

@[simp, grind =]
lemma kleinBallMetricBilin_apply (x u v : E) :
    kleinBallMetricBilin x u v = kleinBallMetric x u v := by
  rfl

@[simp, grind =]
lemma kleinBallMetricBilin_zero : kleinBallMetricBilin (0 : E) = innerₗ E := by
  ext u v; simp

/-- `kleinBallMetricBilin x` is a symmetric bilinear form for every `x : E`. -/
theorem kleinBallMetricBilin_isSymm (x : E) : (kleinBallMetricBilin x).IsSymm :=
  ⟨fun u v ↦ kleinBallMetric_symm x u v⟩

/-- For `‖x‖ < 1`, the quadratic form of `kleinBallMetricBilin x` is positive-definite. -/
theorem kleinBallMetricBilin_posDef {x : E} (hx : ‖x‖ < 1) :
    (kleinBallMetricBilin x).toQuadraticMap.PosDef := by
  intro v hv
  exact kleinBallMetric_pos hx hv

private lemma norm_sq_perp_eq_of_unit {x v : E} (hv : ‖v‖ = 1) :
    ‖x - ⟪x, v⟫_ℝ • v‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one,
    real_inner_smul_right, sq_abs]
  ring

private lemma perp_chord_eq_of_unit {x₀ v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    (x₀ + s • v) - ⟪x₀ + s • v, v⟫_ℝ • v = x₀ - ⟪x₀, v⟫_ℝ • v := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
    add_smul]
  abel

/-- Along any Euclidean chord `x₀ + s • v` (`‖v‖ = 1`) intersecting the open unit ball
(`‖x₀ + s • v‖ < 1`), the perpendicular defect `1 - ‖x₀ - ⟪x₀, v⟫ v‖²` is strictly positive. -/
theorem one_sub_norm_sq_perp_pos {x₀ v : E} {s : ℝ} (hv : ‖v‖ = 1) (hs : ‖x₀ + s • v‖ < 1) :
    0 < 1 - ‖x₀ - ⟪x₀, v⟫_ℝ • v‖ ^ 2 := by
  rw [← perp_chord_eq_of_unit hv s, norm_sq_perp_eq_of_unit hv]
  have h1 : 0 < 1 - ‖x₀ + s • v‖ ^ 2 := one_sub_norm_sq_pos_of_norm_lt_one hs
  nlinarith [sq_nonneg ⟪x₀ + s • v, v⟫_ℝ]

/-- **Projective chord speed identity**: along any Euclidean straight chord `s ↦ x₀ + s • v`
with unit direction `‖v‖ = 1` inside the open unit ball (`‖x₀ + s • v‖ < 1`), the squared
Beltrami–Klein speed factors as a chord-constant numerator `1 - ‖x₀ - ⟪x₀, v⟫ v‖² > 0` divided
by `(1 - ‖x₀ + s • v‖²)²`. -/
theorem kleinBallMetric_chord_eq {x₀ v : E} {s : ℝ} (hv : ‖v‖ = 1) (hs : ‖x₀ + s • v‖ < 1) :
    kleinBallMetric (x₀ + s • v) v v =
      (1 - ‖x₀ - ⟪x₀, v⟫_ℝ • v‖ ^ 2) / (1 - ‖x₀ + s • v‖ ^ 2) ^ 2 := by
  have h1 : 1 - ‖x₀ + s • v‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos_of_norm_lt_one hs).ne'
  rw [kleinBallMetric_self, hv, one_pow, ← perp_chord_eq_of_unit hv s,
    norm_sq_perp_eq_of_unit hv]
  field_simp [h1]
  ring

/-- Along a radial diameter `s ↦ s • v` (`‖v‖ = 1`, `|s| < 1`), the squared Beltrami–Klein speed
equals `(1 - s²)⁻²`. -/
theorem kleinBallMetric_radial_eq {v : E} {s : ℝ} (hv : ‖v‖ = 1) (hs : |s| < 1) :
    kleinBallMetric (s • v) v v = ((1 - s ^ 2) ^ 2)⁻¹ := by
  have hnorm : ‖(0 : E) + s • v‖ < 1 := by
    simpa [norm_smul, Real.norm_eq_abs, hv] using hs
  have h := kleinBallMetric_chord_eq (x₀ := (0 : E)) hv hnorm
  simpa [norm_smul, Real.norm_eq_abs, hv, sq_abs] using h

end KleinBallMetric

/-! ### 2. Relative Determinants and the Exact Beltrami–Klein Determinant -/

section DetRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **relative determinant** `det A / det B` of two square matrices `A, B : Matrix ι ι K`
over a field `K`. -/
def detRatio {K : Type*} [Field K] (A B : Matrix ι ι K) : K :=
  A.det / B.det

lemma detRatio_def {K : Type*} [Field K] (A B : Matrix ι ι K) :
    detRatio A B = A.det / B.det := by
  rfl

@[simp, grind =]
lemma detRatio_one {K : Type*} [Field K] (A : Matrix ι ι K) :
    detRatio A 1 = A.det := by
  simp [detRatio_def]

/-- The relative determinant of any nonsingular matrix with respect to itself is `1`. -/
theorem detRatio_self {K : Type*} [Field K] {A : Matrix ι ι K} (hA : A.det ≠ 0) :
    detRatio A A = 1 :=
  div_self hA

/-- Scaling the numerator matrix by `c` multiplies `detRatio` by `c ^ Fintype.card ι`. -/
theorem detRatio_smul {K : Type*} [Field K] (c : K) (A B : Matrix ι ι K) :
    detRatio (c • A) B = c ^ Fintype.card ι * detRatio A B := by
  simp [detRatio_def, mul_div_assoc]

/-- Scaling the denominator matrix by `c` divides `detRatio` by `c ^ Fintype.card ι`. -/
theorem detRatio_smul_right {K : Type*} [Field K] (c : K) (A B : Matrix ι ι K) :
    detRatio A (c • B) = detRatio A B / c ^ Fintype.card ι := by
  rw [detRatio_def, detRatio_def, Matrix.det_smul, div_div, mul_comm]

/-- Chain rule for relative determinants: `detRatio A B * detRatio B C = detRatio A C` whenever
`B.det ≠ 0`. -/
theorem detRatio_mul_detRatio {K : Type*} [Field K] {A B C : Matrix ι ι K} (hB : B.det ≠ 0) :
    detRatio A B * detRatio B C = detRatio A C := by
  simp only [detRatio_def]
  exact div_mul_div_cancel₀ hB

/-- Inverting a relative determinant swaps numerator and denominator. -/
@[simp, grind =]
theorem detRatio_inv {K : Type*} [Field K] (A B : Matrix ι ι K) :
    (detRatio A B)⁻¹ = detRatio B A := by
  simp [detRatio_def, inv_div]

/-- **Congruence (change-of-basis) invariance**: for any invertible matrix `P` (`P.det ≠ 0`),
`detRatio (Pᵀ * A * P) (Pᵀ * B * P) = detRatio A B`. -/
theorem detRatio_transpose_mul_mul {K : Type*} [Field K] {A B P : Matrix ι ι K} (hP : P.det ≠ 0) :
    detRatio (Pᵀ * A * P) (Pᵀ * B * P) = detRatio A B := by
  simp only [detRatio_def, Matrix.det_mul, Matrix.det_transpose]
  have hP2 : P.det * P.det ≠ 0 := mul_ne_zero hP hP
  calc
    P.det * A.det * P.det / (P.det * B.det * P.det)
        = (P.det * P.det) * A.det / ((P.det * P.det) * B.det) := by ring
    _ = A.det / B.det := mul_div_mul_left A.det B.det hP2

/-- The relative determinant of two positive-definite real matrices is strictly positive. -/
theorem detRatio_pos {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    0 < detRatio A B :=
  div_pos hA.det_pos hB.det_pos

/-- The relative determinant of a positive-definite real matrix with respect to itself is `1`. -/
theorem detRatio_self_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    detRatio A A = 1 :=
  detRatio_self hA.det_pos.ne'

end DetRatio

section KleinBallDeterminant

/-- The **relative determinant** `|h|_g` of two bilinear forms `h, g` on `EuclideanSpace ℝ (Fin n)`,
computed in the standard orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ` (and independent of
the choice of basis by `detRatio_transpose_mul_mul`). -/
noncomputable def bilinDetRatio {n : ℕ}
    (h g : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  detRatio (LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis h)
    (LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis g)

lemma bilinDetRatio_def {n : ℕ}
    (h g : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n))) :
    bilinDetRatio h g =
      detRatio (LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis h)
        (LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis g) := by
  rfl

/-- The coordinate matrix of the standard Euclidean inner product `innerₗ` in the standard
orthonormal basis is the identity matrix `1`. -/
@[simp, grind =]
theorem toMatrix_innerₗ (n : ℕ) :
    LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (innerₗ (EuclideanSpace ℝ (Fin n))) = 1 := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply]
  change ⟪EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = _
  rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j, Matrix.one_apply]

@[simp, grind =]
lemma bilinDetRatio_innerₗ {n : ℕ} (h : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n))) :
    bilinDetRatio h (innerₗ (EuclideanSpace ℝ (Fin n))) =
      (LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis h).det := by
  rw [bilinDetRatio_def, toMatrix_innerₗ, detRatio_one]

/-- Positive-definiteness of a symmetric bilinear form on `EuclideanSpace ℝ (Fin n)` is equivalent
to positive-definiteness of its matrix in the standard orthonormal basis. -/
theorem toMatrix_posDef_iff {n : ℕ}
    {h : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n))} (h_symm : h.IsSymm) :
    (LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis h).PosDef ↔
      ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < h v v := by
  rw [← LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis h h_symm]
  rfl

/-- The relative determinant `bilinDetRatio h g` of two symmetric positive-definite bilinear forms
on `EuclideanSpace ℝ (Fin n)` is strictly positive. -/
theorem bilinDetRatio_pos {n : ℕ}
    {h g : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n))}
    (hh_symm : h.IsSymm) (hh_pos : ∀ v ≠ 0, 0 < h v v)
    (hg_symm : g.IsSymm) (hg_pos : ∀ v ≠ 0, 0 < g v v) :
    0 < bilinDetRatio h g :=
  detRatio_pos ((toMatrix_posDef_iff hh_symm).mpr hh_pos)
    ((toMatrix_posDef_iff hg_symm).mpr hg_pos)

/-- Chain rule for `bilinDetRatio`: `|h|_g * |g|_k = |h|_k` whenever `g` is symmetric and
positive-definite. -/
theorem bilinDetRatio_mul_bilinDetRatio {n : ℕ}
    {h g k : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n))}
    (hg_symm : g.IsSymm) (hg_pos : ∀ v ≠ 0, 0 < g v v) :
    bilinDetRatio h g * bilinDetRatio g k = bilinDetRatio h k :=
  detRatio_mul_detRatio ((toMatrix_posDef_iff hg_symm).mpr hg_pos).det_pos.ne'

/-- Scaling `h` by `c` multiplies `bilinDetRatio h g` by `c ^ n`. -/
theorem bilinDetRatio_smul {n : ℕ} (c : ℝ)
    (h g : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n))) :
    bilinDetRatio (c • h) g = c ^ n * bilinDetRatio h g := by
  rw [bilinDetRatio_def, map_smul, detRatio_smul, Fintype.card_fin, bilinDetRatio_def]

/-- The matrix representation of the Beltrami–Klein metric tensor at `x : EuclideanSpace ℝ (Fin n)`
in the standard orthonormal basis. -/
noncomputable def kleinBallMetricMatrix {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (kleinBallMetricBilin x)

lemma kleinBallMetricMatrix_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    kleinBallMetricMatrix x =
      LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (kleinBallMetricBilin x) := by
  rfl

/-- Coordinate entries of `kleinBallMetricMatrix x`. -/
@[simp, grind =]
theorem kleinBallMetricMatrix_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    kleinBallMetricMatrix x i j =
      (if i = j then (1 - ‖x‖ ^ 2)⁻¹ else 0) + x i * x j / (1 - ‖x‖ ^ 2) ^ 2 := by
  rw [kleinBallMetricMatrix_def, LinearMap.BilinForm.toMatrix_apply, kleinBallMetricBilin_apply,
    kleinBallMetric_def]
  have h1 : ⟪(EuclideanSpace.basisFun (Fin n) ℝ).toBasis i,
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j
  have hxi : ⟪x, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i⟫_ℝ = x i := by
    rw [real_inner_comm]
    exact EuclideanSpace.basisFun_inner (Fin n) ℝ x i
  have hxj : ⟪x, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j⟫_ℝ = x j := by
    rw [real_inner_comm]
    exact EuclideanSpace.basisFun_inner (Fin n) ℝ x j
  rw [h1, hxi, hxj]
  split_ifs <;> simp [div_eq_mul_inv]

/-- Rank-one decomposition of the Beltrami–Klein metric matrix:
`g_hyp(x) = (1 - ‖x‖²)⁻¹ (I + ((1 - ‖x‖²)⁻¹ x) xᵀ)`. -/
theorem kleinBallMetricMatrix_eq_smul_one_add {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    kleinBallMetricMatrix x =
      (1 - ‖x‖ ^ 2)⁻¹ •
        (1 + Matrix.replicateCol Unit ((1 - ‖x‖ ^ 2)⁻¹ • x.ofLp) *
          Matrix.replicateRow Unit x.ofLp) := by
  ext i j
  rw [kleinBallMetricMatrix_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_unique]
  change (if i = j then (1 - ‖x‖ ^ 2)⁻¹ else 0) + x i * x j / (1 - ‖x‖ ^ 2) ^ 2 =
    (1 - ‖x‖ ^ 2)⁻¹ * ((if i = j then 1 else 0) + (1 - ‖x‖ ^ 2)⁻¹ * x i * x j)
  rw [div_eq_mul_inv, ← inv_pow]
  split_ifs <;> ring

/-- For every `x` in the open unit ball (`‖x‖ < 1`), `kleinBallMetricMatrix x` is
positive-definite. -/
theorem kleinBallMetricMatrix_posDef {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    (kleinBallMetricMatrix x).PosDef :=
  (toMatrix_posDef_iff (kleinBallMetricBilin_isSymm x)).mpr (fun _ hv ↦ kleinBallMetric_pos hx hv)

/-- **Exact Beltrami–Klein determinant formula**: for `x : EuclideanSpace ℝ (Fin n)` with
`‖x‖ < 1`, `det(g_hyp(x)) = ((1 - ‖x‖²) ^ (n + 1))⁻¹`, proved via the rank-one matrix determinant
lemma `det(I + u vᵀ) = 1 + ⟨u, v⟩`. -/
theorem det_kleinBallMetricMatrix {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    (kleinBallMetricMatrix x).det = ((1 - ‖x‖ ^ 2) ^ (n + 1))⁻¹ := by
  have h1 : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_norm_lt_one hx
  rw [kleinBallMetricMatrix_eq_smul_one_add, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hdot : dotProduct x.ofLp ((1 - ‖x‖ ^ 2)⁻¹ • x.ofLp) = (1 - ‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
    rw [dotProduct_smul, smul_eq_mul]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hdot]
  have hsum : 1 + (1 - ‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2 = (1 - ‖x‖ ^ 2)⁻¹ := by
    field_simp [h1.ne']; ring
  rw [hsum, inv_pow, ← mul_inv, ← pow_succ]

/-- Real-power form of the exact Beltrami–Klein determinant formula:
`det(g_hyp(x)) = (1 - ‖x‖²) ^ (-(n + 1))`. -/
theorem det_kleinBallMetricMatrix_rpow {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    (kleinBallMetricMatrix x).det = (1 - ‖x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) := by
  have h1 : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_norm_lt_one hx
  rw [det_kleinBallMetricMatrix hx, Real.rpow_neg h1.le, Real.rpow_natCast]

/-- In dimension `3`, the determinant of the Beltrami–Klein metric tensor at `x` (`‖x‖ < 1`)
equals `((1 - ‖x‖²) ^ 4)⁻¹`. -/
theorem det_kleinBallMetricMatrix_three {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 1) :
    (kleinBallMetricMatrix x).det = ((1 - ‖x‖ ^ 2) ^ 4)⁻¹ :=
  det_kleinBallMetricMatrix hx

/-- In any dimension `n`, raising the relative determinant `|g_hyp(x)|_δ` to the projective
exponent `-2 / (n + 1)` recovers `(1 - ‖x‖²)²`. -/
theorem bilinDetRatio_kleinBallMetric_rpow_dim {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < 1) :
    (bilinDetRatio (kleinBallMetricBilin x) (innerₗ (EuclideanSpace ℝ (Fin n)))) ^
        (-(2 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      (1 - ‖x‖ ^ 2) ^ 2 := by
  have h1 : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_norm_lt_one hx
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [bilinDetRatio_innerₗ, ← kleinBallMetricMatrix_def, det_kleinBallMetricMatrix_rpow hx,
    ← Real.rpow_mul h1.le]
  have hexp : -((n + 1 : ℕ) : ℝ) * (-(2 : ℝ) / ((n + 1 : ℕ) : ℝ)) = (2 : ℝ) := by
    field_simp [hn]
  rw [hexp, Real.rpow_two]

/-- In dimension `3`, `|g_hyp(x)|_δ ^ (-1/2) = (1 - ‖x‖²)²` for every `x` with `‖x‖ < 1`. -/
theorem bilinDetRatio_kleinBallMetric_negHalf_three {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ < 1) :
    (bilinDetRatio (kleinBallMetricBilin x) (innerₗ (EuclideanSpace ℝ (Fin 3)))) ^ (-(1 / 2 : ℝ)) =
      (1 - ‖x‖ ^ 2) ^ 2 := by
  have h := bilinDetRatio_kleinBallMetric_rpow_dim (n := 3) hx
  have hexp : (-(2 : ℝ) / ((3 + 1 : ℕ) : ℝ)) = -(1 / 2 : ℝ) := by norm_num
  rwa [hexp] at h

/-- Matrix form of the 3D identity:
`(detRatio (kleinBallMetricMatrix x) 1) ^ (-1/2) = (1 - ‖x‖²)²`. -/
theorem detRatio_kleinBallMetricMatrix_negHalf_three {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ < 1) :
    (detRatio (kleinBallMetricMatrix x) 1) ^ (-(1 / 2 : ℝ)) = (1 - ‖x‖ ^ 2) ^ 2 := by
  rw [detRatio_one, kleinBallMetricMatrix_def, ← bilinDetRatio_innerₗ]
  exact bilinDetRatio_kleinBallMetric_negHalf_three hx

end KleinBallDeterminant

/-! ### 3. Killing Symmetric 2-Tensors and Beltrami–Klein Projective Equivalence -/

section KillingTensors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric $2$-tensor field `k` on the open unit ball of `E` is a **Euclidean Killing
$2$-tensor** (`k ∈ K₂(B, δ)`) if `k x` is symmetric at every `x` with `‖x‖ < 1` and the
quadratic form `s ↦ k (x₀ + s • v) v v` is constant along every unit-speed Euclidean chord
`s ↦ x₀ + s • v` (`‖v‖ = 1`) inside the open unit ball. -/
def IsEuclideanKillingTwoTensorOnBall (k : E → LinearMap.BilinForm ℝ E) : Prop :=
  (∀ x : E, ‖x‖ < 1 → (k x).IsSymm) ∧
    ∀ x₀ v : E, ‖v‖ = 1 →
      ∀ s₁ s₂ : ℝ, ‖x₀ + s₁ • v‖ < 1 → ‖x₀ + s₂ • v‖ < 1 →
        k (x₀ + s₁ • v) v v = k (x₀ + s₂ • v) v v

lemma isEuclideanKillingTwoTensorOnBall_iff (k : E → LinearMap.BilinForm ℝ E) :
    IsEuclideanKillingTwoTensorOnBall k ↔
      (∀ x : E, ‖x‖ < 1 → (k x).IsSymm) ∧
        ∀ x₀ v : E, ‖v‖ = 1 →
          ∀ s₁ s₂ : ℝ, ‖x₀ + s₁ • v‖ < 1 → ‖x₀ + s₂ • v‖ < 1 →
            k (x₀ + s₁ • v) v v = k (x₀ + s₂ • v) v v := by
  rfl

/-- Equivalent existential-constant characterization of `IsEuclideanKillingTwoTensorOnBall`. -/
theorem isEuclideanKillingTwoTensorOnBall_iff_exists_const (k : E → LinearMap.BilinForm ℝ E) :
    IsEuclideanKillingTwoTensorOnBall k ↔
      (∀ x : E, ‖x‖ < 1 → (k x).IsSymm) ∧
        ∀ x₀ v : E, ‖v‖ = 1 →
          ∃ c : ℝ, ∀ s : ℝ, ‖x₀ + s • v‖ < 1 → k (x₀ + s • v) v v = c := by
  constructor
  · rintro ⟨hsym, hconst⟩
    refine ⟨hsym, fun x₀ v hv ↦ ?_⟩
    by_cases hne : ∃ s₀ : ℝ, ‖x₀ + s₀ • v‖ < 1
    · obtain ⟨s₀, hs₀⟩ := hne
      exact ⟨k (x₀ + s₀ • v) v v, fun s hs ↦ hconst x₀ v hv s s₀ hs hs₀⟩
    · refine ⟨0, fun s hs ↦ (hne ⟨s, hs⟩).elim⟩
  · rintro ⟨hsym, hex⟩
    refine ⟨hsym, fun x₀ v hv s₁ s₂ hs₁ hs₂ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hex x₀ v hv
    rw [hc s₁ hs₁, hc s₂ hs₂]

/-- Agreement on the open unit ball preserves `IsEuclideanKillingTwoTensorOnBall`. -/
theorem isEuclideanKillingTwoTensorOnBall_congr {k₁ k₂ : E → LinearMap.BilinForm ℝ E}
    (h : ∀ x : E, ‖x‖ < 1 → k₁ x = k₂ x) :
    IsEuclideanKillingTwoTensorOnBall k₁ ↔ IsEuclideanKillingTwoTensorOnBall k₂ := by
  constructor <;> rintro ⟨hsym, hconst⟩ <;> refine ⟨fun x hx ↦ ?_, fun x₀ v hv s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  · rw [← h x hx]; exact hsym x hx
  · rw [← h _ hs₁, ← h _ hs₂]; exact hconst x₀ v hv s₁ s₂ hs₁ hs₂
  · rw [h x hx]; exact hsym x hx
  · rw [h _ hs₁, h _ hs₂]; exact hconst x₀ v hv s₁ s₂ hs₁ hs₂

/-- The space of Euclidean Killing $2$-tensors on the open unit ball is closed under addition. -/
theorem IsEuclideanKillingTwoTensorOnBall.add {k₁ k₂ : E → LinearMap.BilinForm ℝ E}
    (hk₁ : IsEuclideanKillingTwoTensorOnBall k₁) (hk₂ : IsEuclideanKillingTwoTensorOnBall k₂) :
    IsEuclideanKillingTwoTensorOnBall (fun x ↦ k₁ x + k₂ x) := by
  refine ⟨fun x hx ↦ (hk₁.1 x hx).add (hk₂.1 x hx), fun x₀ v hv s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  simp only [LinearMap.add_apply]
  rw [hk₁.2 x₀ v hv s₁ s₂ hs₁ hs₂, hk₂.2 x₀ v hv s₁ s₂ hs₁ hs₂]

/-- The space of Euclidean Killing $2$-tensors on the open unit ball is closed under scalar
multiplication. -/
theorem IsEuclideanKillingTwoTensorOnBall.smul {k : E → LinearMap.BilinForm ℝ E}
    (c : ℝ) (hk : IsEuclideanKillingTwoTensorOnBall k) :
    IsEuclideanKillingTwoTensorOnBall (fun x ↦ c • k x) := by
  refine ⟨fun x hx ↦ (hk.1 x hx).smul c, fun x₀ v hv s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [hk.2 x₀ v hv s₁ s₂ hs₁ hs₂]

/-- A symmetric $2$-tensor field `k` on the open unit ball of `E` is a **hyperbolic Killing
$2$-tensor** (`k ∈ K₂(B, g_hyp)`) in the Beltrami–Klein model if `k x` is symmetric at every `x`
with `‖x‖ < 1` and the hyperbolic unit-speed quadratic form
`s ↦ k (x₀ + s • v) v v / kleinBallMetric (x₀ + s • v) v v` is constant along every Euclidean
chord `s ↦ x₀ + s • v` (`‖v‖ = 1`) inside the open unit ball. -/
def IsHyperbolicKillingTwoTensorOnBall (k : E → LinearMap.BilinForm ℝ E) : Prop :=
  (∀ x : E, ‖x‖ < 1 → (k x).IsSymm) ∧
    ∀ x₀ v : E, ‖v‖ = 1 →
      ∀ s₁ s₂ : ℝ, ‖x₀ + s₁ • v‖ < 1 → ‖x₀ + s₂ • v‖ < 1 →
        k (x₀ + s₁ • v) v v / kleinBallMetric (x₀ + s₁ • v) v v =
          k (x₀ + s₂ • v) v v / kleinBallMetric (x₀ + s₂ • v) v v

lemma isHyperbolicKillingTwoTensorOnBall_def (k : E → LinearMap.BilinForm ℝ E) :
    IsHyperbolicKillingTwoTensorOnBall k ↔
      (∀ x : E, ‖x‖ < 1 → (k x).IsSymm) ∧
        ∀ x₀ v : E, ‖v‖ = 1 →
          ∀ s₁ s₂ : ℝ, ‖x₀ + s₁ • v‖ < 1 → ‖x₀ + s₂ • v‖ < 1 →
            k (x₀ + s₁ • v) v v / kleinBallMetric (x₀ + s₁ • v) v v =
              k (x₀ + s₂ • v) v v / kleinBallMetric (x₀ + s₂ • v) v v := by
  rfl

/-- Agreement on the open unit ball preserves `IsHyperbolicKillingTwoTensorOnBall`. -/
theorem isHyperbolicKillingTwoTensorOnBall_congr {k₁ k₂ : E → LinearMap.BilinForm ℝ E}
    (h : ∀ x : E, ‖x‖ < 1 → k₁ x = k₂ x) :
    IsHyperbolicKillingTwoTensorOnBall k₁ ↔ IsHyperbolicKillingTwoTensorOnBall k₂ := by
  constructor <;> rintro ⟨hsym, hconst⟩ <;> refine ⟨fun x hx ↦ ?_, fun x₀ v hv s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  · rw [← h x hx]; exact hsym x hx
  · rw [← h _ hs₁, ← h _ hs₂]; exact hconst x₀ v hv s₁ s₂ hs₁ hs₂
  · rw [h x hx]; exact hsym x hx
  · rw [h _ hs₁, h _ hs₂]; exact hconst x₀ v hv s₁ s₂ hs₁ hs₂

/-- The space of hyperbolic Killing $2$-tensors on the open unit ball is closed under addition. -/
theorem IsHyperbolicKillingTwoTensorOnBall.add {k₁ k₂ : E → LinearMap.BilinForm ℝ E}
    (hk₁ : IsHyperbolicKillingTwoTensorOnBall k₁) (hk₂ : IsHyperbolicKillingTwoTensorOnBall k₂) :
    IsHyperbolicKillingTwoTensorOnBall (fun x ↦ k₁ x + k₂ x) := by
  refine ⟨fun x hx ↦ (hk₁.1 x hx).add (hk₂.1 x hx), fun x₀ v hv s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  simp only [LinearMap.add_apply, add_div]
  rw [hk₁.2 x₀ v hv s₁ s₂ hs₁ hs₂, hk₂.2 x₀ v hv s₁ s₂ hs₁ hs₂]

/-- The space of hyperbolic Killing $2$-tensors on the open unit ball is closed under scalar
multiplication. -/
theorem IsHyperbolicKillingTwoTensorOnBall.smul {k : E → LinearMap.BilinForm ℝ E}
    (c : ℝ) (hk : IsHyperbolicKillingTwoTensorOnBall k) :
    IsHyperbolicKillingTwoTensorOnBall (fun x ↦ c • k x) := by
  refine ⟨fun x hx ↦ (hk.1 x hx).smul c, fun x₀ v hv s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]
  rw [hk.2 x₀ v hv s₁ s₂ hs₁ hs₂]

/-- **Projective equivalence of hyperbolic and Euclidean Killing $2$-tensors** (any inner product
space `E`): a symmetric $2$-tensor `k` is a Killing $2$-tensor for the Beltrami–Klein hyperbolic
metric on the open unit ball if and only if `x ↦ (1 - ‖x‖²)² • k x` is a Killing $2$-tensor for
the Euclidean metric. -/
theorem isHyperbolicKillingTwoTensorOnBall_iff (k : E → LinearMap.BilinForm ℝ E) :
    IsHyperbolicKillingTwoTensorOnBall k ↔
      IsEuclideanKillingTwoTensorOnBall (fun x ↦ (1 - ‖x‖ ^ 2) ^ 2 • k x) := by
  constructor
  · rintro ⟨hsym, hconst⟩
    refine ⟨fun x hx ↦ (hsym x hx).smul _, fun x₀ v hv s₁ s₂ hs₁ hs₂ ↦ ?_⟩
    have hc : 1 - ‖x₀ - ⟪x₀, v⟫_ℝ • v‖ ^ 2 ≠ 0 := (one_sub_norm_sq_perp_pos hv hs₁).ne'
    have hq := hconst x₀ v hv s₁ s₂ hs₁ hs₂
    rw [kleinBallMetric_chord_eq hv hs₁, kleinBallMetric_chord_eq hv hs₂,
      div_div_eq_mul_div, div_div_eq_mul_div] at hq
    have hmul : k (x₀ + s₁ • v) v v * (1 - ‖x₀ + s₁ • v‖ ^ 2) ^ 2 =
        k (x₀ + s₂ • v) v v * (1 - ‖x₀ + s₂ • v‖ ^ 2) ^ 2 :=
      (div_left_inj₀ hc).mp hq
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linarith
  · rintro ⟨hsym, hconst⟩
    refine ⟨fun x hx ↦ ?_, fun x₀ v hv s₁ s₂ hs₁ hs₂ ↦ ?_⟩
    · have hpos : (1 - ‖x‖ ^ 2) ^ 2 ≠ 0 :=
        (sq_pos_of_pos (one_sub_norm_sq_pos_of_norm_lt_one hx)).ne'
      refine ⟨fun u w ↦ ?_⟩
      have heq := (hsym x hx).eq u w
      simp only [LinearMap.smul_apply, smul_eq_mul] at heq
      exact mul_left_cancel₀ hpos heq
    · have hq := hconst x₀ v hv s₁ s₂ hs₁ hs₂
      simp only [LinearMap.smul_apply, smul_eq_mul] at hq
      rw [kleinBallMetric_chord_eq hv hs₁, kleinBallMetric_chord_eq hv hs₂,
        div_div_eq_mul_div, div_div_eq_mul_div, mul_comm (k _ v v), mul_comm (k _ v v), hq]

/-- **General $n$-dimensional determinant-ratio projective equivalence**:
`k ∈ K₂(Bⁿ, g_hyp) ↔ |g_hyp|_δ ^ (-2 / (n + 1)) • k ∈ K₂(Bⁿ, δ)`. -/
theorem isHyperbolicKillingTwoTensorOnBall_iff_detRatio_dim {n : ℕ}
    (k : EuclideanSpace ℝ (Fin n) → LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n))) :
    IsHyperbolicKillingTwoTensorOnBall k ↔
      IsEuclideanKillingTwoTensorOnBall
        (fun x ↦
          (bilinDetRatio (kleinBallMetricBilin x) (innerₗ (EuclideanSpace ℝ (Fin n)))) ^
              (-(2 : ℝ) / ((n + 1 : ℕ) : ℝ)) • k x) := by
  rw [isHyperbolicKillingTwoTensorOnBall_iff]
  exact isEuclideanKillingTwoTensorOnBall_congr fun x hx ↦ by
    rw [bilinDetRatio_kleinBallMetric_rpow_dim hx]

/-- **Beltrami–Klein 3D Killing $2$-tensor equivalence**:
`k ∈ K₂(B³, g_hyp) ↔ |g_hyp|_δ ^ (-1/2) • k ∈ K₂(B³, δ)`. -/
theorem isHyperbolicKillingTwoTensorOnBall_iff_detRatio
    (k : EuclideanSpace ℝ (Fin 3) → LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))) :
    IsHyperbolicKillingTwoTensorOnBall k ↔
      IsEuclideanKillingTwoTensorOnBall
        (fun x ↦
          (bilinDetRatio (kleinBallMetricBilin x) (innerₗ (EuclideanSpace ℝ (Fin 3)))) ^
              (-(1 / 2 : ℝ)) • k x) := by
  rw [isHyperbolicKillingTwoTensorOnBall_iff]
  exact isEuclideanKillingTwoTensorOnBall_congr fun x hx ↦ by
    rw [bilinDetRatio_kleinBallMetric_negHalf_three hx]

/-- **General $n$-dimensional Hangan–Killing projective bridge**: for any symmetric
positive-definite $2$-tensor field `h` on the open unit ball `Bⁿ`,
`|h|_{g_hyp} ^ (-2 / (n + 1)) • h ∈ K₂(Bⁿ, g_hyp) ↔ |h|_δ ^ (-2 / (n + 1)) • h ∈ K₂(Bⁿ, δ)`. -/
theorem isHyperbolicKilling_detRatio_iff_isEuclideanKilling_detRatio_dim {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)))
    (h_symm : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < 1 → (h x).IsSymm)
    (h_pos : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < 1 → ∀ v ≠ 0, 0 < h x v v) :
    IsHyperbolicKillingTwoTensorOnBall
        (fun x ↦
          (bilinDetRatio (h x) (kleinBallMetricBilin x)) ^
              (-(2 : ℝ) / ((n + 1 : ℕ) : ℝ)) • h x) ↔
      IsEuclideanKillingTwoTensorOnBall
        (fun x ↦
          (bilinDetRatio (h x) (innerₗ (EuclideanSpace ℝ (Fin n)))) ^
              (-(2 : ℝ) / ((n + 1 : ℕ) : ℝ)) • h x) := by
  rw [isHyperbolicKillingTwoTensorOnBall_iff_detRatio_dim]
  refine isEuclideanKillingTwoTensorOnBall_congr fun x hx ↦ ?_
  have hg_symm : (kleinBallMetricBilin x).IsSymm := kleinBallMetricBilin_isSymm x
  have hg_pos : ∀ v ≠ 0, 0 < kleinBallMetricBilin x v v := fun _ hv ↦ kleinBallMetric_pos hx hv
  have hδ_symm : LinearMap.BilinForm.IsSymm (innerₗ (EuclideanSpace ℝ (Fin n))) :=
    LinearMap.BilinForm.isSymm_def.mpr fun u w ↦ real_inner_comm w u
  have hδ_pos : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < innerₗ (EuclideanSpace ℝ (Fin n)) v v := fun v hv ↦ by
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hr₁ : 0 < bilinDetRatio (h x) (kleinBallMetricBilin x) :=
    bilinDetRatio_pos (h_symm x hx) (h_pos x hx) hg_symm hg_pos
  have hr₂ : 0 < bilinDetRatio (kleinBallMetricBilin x) (innerₗ (EuclideanSpace ℝ (Fin n))) :=
    bilinDetRatio_pos hg_symm hg_pos hδ_symm hδ_pos
  have hchain : bilinDetRatio (h x) (kleinBallMetricBilin x) *
      bilinDetRatio (kleinBallMetricBilin x) (innerₗ (EuclideanSpace ℝ (Fin n))) =
      bilinDetRatio (h x) (innerₗ (EuclideanSpace ℝ (Fin n))) :=
    bilinDetRatio_mul_bilinDetRatio hg_symm hg_pos
  rw [smul_smul, ← hchain, Real.mul_rpow hr₁.le hr₂.le, mul_comm]

/-- **3D Hangan–Killing projective bridge**: for any symmetric positive-definite $2$-tensor field
`h` on the open unit ball `B³`,
`|h|_{g_hyp} ^ (-1/2) • h ∈ K₂(B³, g_hyp) ↔ |h|_δ ^ (-1/2) • h ∈ K₂(B³, δ)`. -/
theorem isHyperbolicKilling_detRatio_iff_isEuclideanKilling_detRatio
    (h : EuclideanSpace ℝ (Fin 3) → LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3)))
    (h_symm : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ < 1 → (h x).IsSymm)
    (h_pos : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ < 1 → ∀ v ≠ 0, 0 < h x v v) :
    IsHyperbolicKillingTwoTensorOnBall
        (fun x ↦ (bilinDetRatio (h x) (kleinBallMetricBilin x)) ^ (-(1 / 2 : ℝ)) • h x) ↔
      IsEuclideanKillingTwoTensorOnBall
        (fun x ↦
          (bilinDetRatio (h x) (innerₗ (EuclideanSpace ℝ (Fin 3)))) ^ (-(1 / 2 : ℝ)) • h x) := by
  have hdim := isHyperbolicKilling_detRatio_iff_isEuclideanKilling_detRatio_dim h h_symm h_pos
  have hexp : (-(2 : ℝ) / ((3 + 1 : ℕ) : ℝ)) = -(1 / 2 : ℝ) := by norm_num
  simpa only [hexp] using hdim

end KillingTensors

/-! ### 4. Dense-Geodesic Constancy, Unit-Sphere Polarization, and 3D Determinant Rigidity -/

section Rigidity

/-- **Dense-orbit constancy**: if a continuous map `q : X → Y` into a Hausdorff space `Y` takes
the constant value `c` on a dense subset `D ⊆ X` (for example, along a dense geodesic orbit in the
unit tangent bundle), then `q x = c` for all `x : X`. -/
theorem const_of_const_along_dense_orbit {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {q : X → Y} {D : Set X} {c : Y}
    (hq : Continuous q) (hD : Dense D) (hconst : ∀ x ∈ D, q x = c) (x : X) :
    q x = c :=
  congrFun (hq.ext_on hD continuous_const hconst) x

/-- **Existential dense-orbit constancy**: if `q : X → Y` is continuous into a Hausdorff space `Y`
and takes a single value on a nonempty dense subset `D ⊆ X`, then `q` is globally constant. -/
theorem exists_const_of_const_along_dense_orbit {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {q : X → Y} {D : Set X}
    (hq : Continuous q) (hD : Dense D) (hne : D.Nonempty)
    (hconst : ∀ x ∈ D, ∀ y ∈ D, q x = q y) :
    ∃ c : Y, ∀ x : X, q x = c := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨q x₀, fun x ↦ const_of_const_along_dense_orbit hq hD (fun y hy ↦ hconst y hy x₀ hx₀) x⟩

/-- **Unit-sphere polarization rigidity** for an arbitrary positive-definite symmetric bilinear
form `g₀`: if `G` and `g₀` are symmetric bilinear forms on a real vector space `V`, `g₀` is
positive-definite, and `G v v = c₀` on the unit sphere `{v | g₀ v v = 1}`, then
`G u w = c₀ * g₀ u w` for all `u, w : V`. -/
theorem eq_smul_of_quad_eq_on_posDef_unitSphere {V : Type*} [AddCommGroup V] [Module ℝ V]
    {G g₀ : LinearMap.BilinForm ℝ V} {c₀ : ℝ}
    (hG : G.IsSymm) (hg₀ : g₀.IsSymm) (hpos : ∀ v : V, v ≠ 0 → 0 < g₀ v v)
    (hsphere : ∀ v : V, g₀ v v = 1 → G v v = c₀) (u w : V) :
    G u w = c₀ * g₀ u w := by
  have hdiag : ∀ v : V, G v v = (c₀ • g₀) v v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hgv : 0 < g₀ v v := hpos v hv
      set r : ℝ := Real.sqrt (g₀ v v)
      have hr : 0 < r := Real.sqrt_pos.mpr hgv
      have hr2 : r ^ 2 = g₀ v v := Real.sq_sqrt hgv.le
      have he : g₀ (r⁻¹ • v) (r⁻¹ • v) = 1 := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← sq, inv_pow, hr2, inv_mul_cancel₀ hgv.ne']
      have hGe : G (r⁻¹ • v) (r⁻¹ • v) = c₀ := hsphere _ he
      have hscale : G v v = r ^ 2 * G (r⁻¹ • v) (r⁻¹ • v) := by
        have hv' : v = r • (r⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        nth_rw 1 [hv']
        nth_rw 2 [hv']
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hscale, hGe, hr2]
      simp [mul_comm]
  have heq : G = c₀ • g₀ := LinearMap.BilinForm.ext_of_isSymm hG (hg₀.smul c₀) hdiag
  rw [heq]
  rfl

/-- **Unit-sphere polarization rigidity on a real inner product space**: if a symmetric bilinear
form `G : LinearMap.BilinForm ℝ V` satisfies `G v v = c₀` for all unit vectors `‖v‖ = 1`, then
`G u w = c₀ * ⟪u, w⟫_ℝ` for all `u, w : V`. -/
theorem eq_smul_of_quad_eq_on_unitSphere {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : LinearMap.BilinForm ℝ V} {c₀ : ℝ}
    (hG : G.IsSymm) (hsphere : ∀ v : V, ‖v‖ = 1 → G v v = c₀) (u w : V) :
    G u w = c₀ * ⟪u, w⟫_ℝ := by
  have hg₀ : LinearMap.BilinForm.IsSymm (innerₗ V) :=
    LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ real_inner_comm y x
  have hpos : ∀ v : V, v ≠ 0 → 0 < innerₗ V v v := fun v hv ↦ by
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hs : ∀ v : V, innerₗ V v v = 1 → G v v = c₀ := fun v hv ↦ by
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hv
    have hnorm : ‖v‖ = 1 := by
      nlinarith [norm_nonneg v]
    exact hsphere v hnorm
  simpa using eq_smul_of_quad_eq_on_posDef_unitSphere hG hg₀ hpos hs u w

/-- In dimension `3`, if positive-definite matrices `A, B` satisfy
`(detRatio A B) ^ (-1/2) • A = c₀ • B`, then necessarily `0 < c₀`. -/
theorem pos_of_detRatio_negHalf_smul_eq {A B : Matrix (Fin 3) (Fin 3) ℝ} {c₀ : ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    (heq : (detRatio A B) ^ (-(1 / 2 : ℝ)) • A = c₀ • B) :
    0 < c₀ := by
  have hr : 0 < detRatio A B := detRatio_pos hA hB
  have hs : 0 < (detRatio A B) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr _
  let v : Fin 3 → ℝ := Pi.single 0 1
  have hv : v ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [v] at h
  have hAv : 0 < dotProduct v (A *ᵥ v) := hA.dotProduct_mulVec_pos hv
  have hBv : 0 < dotProduct v (B *ᵥ v) := hB.dotProduct_mulVec_pos hv
  have hquad : (detRatio A B) ^ (-(1 / 2 : ℝ)) * dotProduct v (A *ᵥ v) =
      c₀ * dotProduct v (B *ᵥ v) := by
    have hcongr := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ dotProduct v (M *ᵥ v)) heq
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hcongr
  nlinarith

/-- **3D determinant-rescaling rigidity**: for positive-definite `3 × 3` real matrices `A, B`,
if `(det A / det B) ^ (-1/2) • A = c₀ • B`, then `A = (c₀ ^ 2)⁻¹ • B`. -/
theorem eq_const_smul_of_detRatio_negHalf_smul_eq {A B : Matrix (Fin 3) (Fin 3) ℝ} {c₀ : ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    (heq : (detRatio A B) ^ (-(1 / 2 : ℝ)) • A = c₀ • B) :
    A = (c₀ ^ 2)⁻¹ • B := by
  have hr : 0 < detRatio A B := detRatio_pos hA hB
  have hc₀ : 0 < c₀ := pos_of_detRatio_negHalf_smul_eq hA hB heq
  set s : ℝ := (detRatio A B) ^ (-(1 / 2 : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hs2 : s ^ 2 = (detRatio A B)⁻¹ := by
    change ((detRatio A B) ^ (-(1 / 2 : ℝ))) ^ 2 = (detRatio A B)⁻¹
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hdet : s ^ 3 * A.det = c₀ ^ 3 * B.det := by
    have hd := congrArg Matrix.det heq
    simpa [Matrix.det_smul, Fintype.card_fin] using hd
  have hsr : s ^ 3 * detRatio A B = c₀ ^ 3 := by
    rw [detRatio_def, mul_div_assoc', hdet, mul_div_cancel_right₀ _ hB.det_pos.ne']
  have hs_eq : s = c₀ ^ 3 := by
    have hcalc : s ^ 3 * detRatio A B = s := by
      calc
        s ^ 3 * detRatio A B = s * (s ^ 2 * detRatio A B) := by ring
        _ = s * ((detRatio A B)⁻¹ * detRatio A B) := by rw [hs2]
        _ = s := by rw [inv_mul_cancel₀ hr.ne', mul_one]
    linarith
  have heq' : (c₀ ^ 3) • A = c₀ • B := by rwa [← hs_eq]
  calc
    A = ((c₀ ^ 3)⁻¹ * c₀ ^ 3) • A := by rw [inv_mul_cancel₀ (pow_ne_zero 3 hc₀.ne'), one_smul]
    _ = (c₀ ^ 3)⁻¹ • ((c₀ ^ 3) • A) := by rw [mul_smul]
    _ = (c₀ ^ 3)⁻¹ • (c₀ • B) := by rw [heq']
    _ = ((c₀ ^ 3)⁻¹ * c₀) • B := by rw [smul_smul]
    _ = (c₀ ^ 2)⁻¹ • B := by
      congr 1
      field_simp [hc₀.ne']

/-- Converse of 3D determinant-rescaling rigidity: if `B` is positive-definite, `0 < c`, and
`A = c • B`, then `(det A / det B) ^ (-1/2) • A = c ^ (-1/2) • B`. -/
theorem detRatio_negHalf_smul_of_eq_smul {A B : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}
    (hB : B.PosDef) (hc : 0 < c) (hAB : A = c • B) :
    (detRatio A B) ^ (-(1 / 2 : ℝ)) • A = c ^ (-(1 / 2 : ℝ)) • B := by
  rw [hAB, detRatio_smul, Fintype.card_fin, detRatio_self_of_posDef hB, mul_one, smul_smul]
  congr 1
  rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc.le]
  calc
    c ^ ((3 : ℕ) * -(1 / 2 : ℝ)) * c = c ^ (-(3 / 2 : ℝ)) * c ^ (1 : ℝ) := by
      rw [Real.rpow_one]; norm_num
    _ = c ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add hc _ _).symm
    _ = c ^ (-(1 / 2 : ℝ)) := by norm_num

/-- Bilinear-form version of 3D determinant-rescaling rigidity on `EuclideanSpace ℝ (Fin 3)`:
if symmetric positive-definite bilinear forms `h, g` satisfy
`|h|_g ^ (-1/2) • h = c₀ • g`, then `h = (c₀ ^ 2)⁻¹ • g`. -/
theorem eq_const_smul_of_bilinDetRatio_negHalf_smul_eq
    {h g : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))} {c₀ : ℝ}
    (hh_symm : h.IsSymm) (hh_pos : ∀ v ≠ 0, 0 < h v v)
    (hg_symm : g.IsSymm) (hg_pos : ∀ v ≠ 0, 0 < g v v)
    (heq : (bilinDetRatio h g) ^ (-(1 / 2 : ℝ)) • h = c₀ • g) :
    h = (c₀ ^ 2)⁻¹ • g := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : (detRatio (LinearMap.BilinForm.toMatrix b h) (LinearMap.BilinForm.toMatrix b g)) ^
      (-(1 / 2 : ℝ)) • LinearMap.BilinForm.toMatrix b h =
      c₀ • LinearMap.BilinForm.toMatrix b g := by
    have hcongr := congrArg (LinearMap.BilinForm.toMatrix b) heq
    simpa [bilinDetRatio_def, b] using hcongr
  have hres := eq_const_smul_of_detRatio_negHalf_smul_eq
    ((toMatrix_posDef_iff hh_symm).mpr hh_pos)
    ((toMatrix_posDef_iff hg_symm).mpr hg_pos) hmat
  apply (LinearMap.BilinForm.toMatrix b).injective
  simpa [b] using hres

end Rigidity

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Beltrami–Klein hyperbolic metric tensor `kleinBallMetricBilin` is a hyperbolic Killing
$2$-tensor on the open unit ball (`g_hyp ∈ K₂(B, g_hyp)`). -/
theorem isHyperbolicKillingTwoTensorOnBall_kleinBallMetricBilin :
    IsHyperbolicKillingTwoTensorOnBall (kleinBallMetricBilin (E := E)) := by
  refine ⟨fun x _ ↦ kleinBallMetricBilin_isSymm x, fun x₀ v hv s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  have hp₁ : kleinBallMetric (x₀ + s₁ • v) v v ≠ 0 := (kleinBallMetric_pos hs₁ hv0).ne'
  have hp₂ : kleinBallMetric (x₀ + s₂ • v) v v ≠ 0 := (kleinBallMetric_pos hs₂ hv0).ne'
  simp [div_self hp₁, div_self hp₂]

/-- The constant Euclidean metric `x ↦ innerₗ E` is a Euclidean Killing $2$-tensor on the open
unit ball (`δ ∈ K₂(B, δ)`). -/
theorem isEuclideanKillingTwoTensorOnBall_innerₗ :
    IsEuclideanKillingTwoTensorOnBall (fun _ : E ↦ innerₗ E) :=
  ⟨fun _ _ ↦ LinearMap.BilinForm.isSymm_def.mpr fun u w ↦ real_inner_comm w u,
    fun _ _ _ _ _ _ _ ↦ rfl⟩

/-- The rescaled Beltrami–Klein metric `x ↦ (1 - ‖x‖²)² • g_hyp(x)` is a nontrivial non-constant
Euclidean Killing $2$-tensor on the open unit ball. -/
theorem isEuclideanKillingTwoTensorOnBall_kleinBallMetricBilin_rescaled :
    IsEuclideanKillingTwoTensorOnBall
      (fun x : E ↦ (1 - ‖x‖ ^ 2) ^ 2 • kleinBallMetricBilin x) :=
  (isHyperbolicKillingTwoTensorOnBall_iff _).mp
    isHyperbolicKillingTwoTensorOnBall_kleinBallMetricBilin

/-- **Non-Killing sharpness witness (Euclidean)**: on any nontrivial real inner product space `E`
(in particular `EuclideanSpace ℝ (Fin n)` for `n ≥ 1`), the symmetric positive-definite tensor
`x ↦ (1 + ‖x‖²) • δ` is NOT a Euclidean Killing $2$-tensor on the open unit ball. -/
theorem not_isEuclideanKillingTwoTensorOnBall_one_add_norm_sq_smul [Nontrivial E] :
    ¬ IsEuclideanKillingTwoTensorOnBall (fun x : E ↦ (1 + ‖x‖ ^ 2) • innerₗ E) := by
  rintro ⟨_, hconst⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hu),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hs₁ : ‖(0 : E) + (0 : ℝ) • e‖ < 1 := by simp
  have hs₂ : ‖(0 : E) + (1 / 2 : ℝ) • e‖ < 1 := by
    rw [zero_add, norm_smul, Real.norm_eq_abs, he, mul_one]; norm_num
  have h := hconst 0 e he 0 (1 / 2) hs₁ hs₂
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
    he, one_pow, mul_one, zero_add, zero_smul, norm_zero, norm_smul, Real.norm_eq_abs] at h
  norm_num at h

/-- **Non-Killing sharpness witness (hyperbolic)**: on any nontrivial real inner product space `E`
(in particular `EuclideanSpace ℝ (Fin n)` for `n ≥ 1`), the symmetric positive-definite tensor
`x ↦ (1 + ‖x‖²) • g_hyp(x)` is NOT a hyperbolic Killing $2$-tensor on the open unit ball. -/
theorem not_isHyperbolicKillingTwoTensorOnBall_one_add_norm_sq_smul [Nontrivial E] :
    ¬ IsHyperbolicKillingTwoTensorOnBall (fun x : E ↦ (1 + ‖x‖ ^ 2) • kleinBallMetricBilin x) := by
  rintro ⟨_, hconst⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hu),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have he0 : e ≠ 0 := fun h0 ↦ by simp [h0] at he
  have hs₁ : ‖(0 : E) + (0 : ℝ) • e‖ < 1 := by simp
  have hs₂ : ‖(0 : E) + (1 / 2 : ℝ) • e‖ < 1 := by
    rw [zero_add, norm_smul, Real.norm_eq_abs, he, mul_one]; norm_num
  have h := hconst 0 e he 0 (1 / 2) hs₁ hs₂
  have hp₁ : kleinBallMetric ((0 : E) + (0 : ℝ) • e) e e ≠ 0 := (kleinBallMetric_pos hs₁ he0).ne'
  have hp₂ : kleinBallMetric ((0 : E) + (1 / 2 : ℝ) • e) e e ≠ 0 :=
    (kleinBallMetric_pos hs₂ he0).ne'
  simp only [LinearMap.smul_apply, kleinBallMetricBilin_apply, smul_eq_mul] at h
  rw [mul_div_cancel_right₀ _ hp₁, mul_div_cancel_right₀ _ hp₂] at h
  simp only [zero_add, zero_smul, norm_zero, norm_smul, Real.norm_eq_abs, he, mul_one] at h
  norm_num at h

end Witnesses

end TauCeti
