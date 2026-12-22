module

public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

/-!
# Euclidean Szyld Identity, Oblique Projectors, and Stewart Perturbation Bounds

For finite matrices over `[CommRing 𝕜]` and `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module develops
the Euclidean operator-norm Szyld identity, algebraic and weighted-Hermitian oblique projector
calculus, weighted Schur-complement inverse bounds, and Stewart's oblique projector perturbation
theory:

1. **Euclidean Szyld identity and nonzero idempotent lower bound**: identifies
   `qOpNorm (1 : Matrix n n ℝ) A = ‖A‖` directly without `[LinearOrder n]`, proves `1 ≤ ‖P‖`
   for every nonzero idempotent `P * P = P` over `[RCLike 𝕜]`, and deduces Szyld's Euclidean
   inequality `‖(1 : Matrix n n ℝ) - P‖ ≤ ‖P‖` and identity `‖(1 : Matrix n n ℝ) - P‖ = ‖P‖`.
2. **Oblique projectors and nullspace-basis formula**: defines `Matrix.obliqueRangeProj`
   (`B * (A * B)⁻¹ * A`) and `Matrix.obliqueComplProj` (`1 - obliqueRangeProj A B`), proves
   projection/annihilation algebra under `IsUnit (A * B)`, establishes `Γ`-Hermiticity of
   `Γ * obliqueRangeProj A (Γ⁻¹ * Aᴴ)` and `Γ * obliqueComplProj A (Γ⁻¹ * Aᴴ)`, and proves the
   weighted nullspace-basis representation
   `Z * (Zᴴ * Γ * Z)⁻¹ * Zᴴ * Γ = obliqueComplProj A (Γ⁻¹ * Aᴴ)`.
3. **Weighted Schur-complement inverse bound**: proves positive definiteness of
   `A * Γ⁻¹ * Aᴴ` when `Γ.PosDef` and `(A * Aᴴ).PosDef`, derives the nullspace-basis corollaries
   under `Function.Injective Z.mulVecLin` or `Zᴴ * Z = 1`, and proves
   `‖(A * Γ⁻¹ * Aᴴ)⁻¹‖ ≤ ‖Γ‖ * ‖(A * Aᴴ)⁻¹‖` (together with the real transpose specialization).
4. **Stewart's oblique projector perturbation theory**: proves the exact difference factorization
   `obliqueRangeProj A B - obliqueRangeProj A' B'`, the norm equality with complementary
   projectors, the a priori perturbation bound, and Banach invertibility and closed-form
   perturbation control under `η < 1`.
5. **Concrete `Fin 2` witnesses**: exhibits a non-orthogonal oblique projector on `ℝ²` satisfying
   idempotence, nullspace-basis identity, `1 ≤ ‖P‖`, and strict separation `‖1 - P‖ = ‖P‖ > 1`.

## Main declarations

* `Matrix.qOpNorm_one_eq_l2_opNorm`, `Matrix.one_le_l2_opNorm_of_isIdempotentElem`,
  `Matrix.l2_opNorm_one_sub_le_of_isIdempotentElem`,
  `Matrix.l2_opNorm_one_sub_eq_of_isIdempotentElem`.
* `Matrix.obliqueRangeProj`, `Matrix.obliqueRangeProj_def`, `Matrix.obliqueComplProj`,
  `Matrix.obliqueComplProj_def`, `Matrix.obliqueRangeProj_add_obliqueComplProj`,
  `Matrix.one_sub_obliqueRangeProj`, `Matrix.one_sub_obliqueComplProj`,
  `Matrix.obliqueRangeProj_mul_self`, `Matrix.obliqueComplProj_mul_self`,
  `Matrix.mul_obliqueComplProj_eq_zero`, `Matrix.obliqueRangeProj_mul_right`,
  `Matrix.obliqueComplProj_mul_right`,
  `Matrix.obliqueRangeProj_mul_obliqueComplProj`, `Matrix.obliqueComplProj_mul_obliqueRangeProj`,
  `Matrix.PosDef.isHermitian_mul_obliqueRangeProj`,
  `Matrix.PosDef.isHermitian_mul_obliqueComplProj`,
  `Matrix.PosDef.obliqueComplProj_eq_basis_proj`.
* `Matrix.PosDef.posDef_mul_inv_mul_conjTranspose`,
  `Matrix.PosDef.posDef_mul_inv_mul_transpose`,
  `Matrix.PosDef.obliqueComplProj_eq_basis_proj_of_injective`,
  `Matrix.PosDef.obliqueComplProj_eq_basis_proj_of_conjTranspose_mul_self`,
  `Matrix.PosDef.l2_opNorm_inv_mul_inv_conjTranspose_le`,
  `Matrix.PosDef.l2_opNorm_inv_mul_inv_transpose_le`.
* `Matrix.obliqueRangeProj_sub_obliqueRangeProj_eq`,
  `Matrix.obliqueComplProj_sub_obliqueComplProj_eq`,
  `Matrix.l2_opNorm_obliqueComplProj_sub_eq_obliqueRangeProj`,
  `Matrix.l2_opNorm_obliqueComplProj_sub_le`,
  `Matrix.isUnit_mul_of_oblique_perturbation_lt_one`,
  `Matrix.l2_opNorm_obliqueComplProj_sub_le_of_lt_one`.
* `Matrix.obliqueComplProj_witness_fin_two`.

## References

* Frank E. Curtis, Shima Dezfulian, Andreas Waechter, *An Interior-Point Algorithm for
  Continuous Nonlinearly Constrained Optimization with Noisy Function and Derivative
  Evaluations*, arXiv:2502.11302 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Euclidean Szyld Identity & Nonzero Idempotent Lower Bound -/

section EuclideanSzyld

/-- On any finite index type, the `1`-weighted operator norm `qOpNorm 1 A` agrees with the
Euclidean `ℓ₂` operator norm `‖A‖`. -/
theorem qOpNorm_one_eq_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    qOpNorm (1 : Matrix n n ℝ) A = ‖A‖ := by
  have hq : ∀ x : n → ℝ, qNorm (1 : Matrix n n ℝ) x = ‖WithLp.toLp 2 x‖ := fun x ↦ by
    rw [qNorm_eq_weightedNorm, weightedNorm_one]
  refine le_antisymm ?_ ?_
  · refine qOpNorm_le_of_forall_le (norm_nonneg A) fun x ↦ ?_
    rw [hq (A *ᵥ x), hq x]
    exact norm_toEuclideanLin_le A (WithLp.toLp 2 x)
  · refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le (qOpNorm_nonneg 1 A) fun y ↦ ?_
    change ‖WithLp.toLp 2 (A *ᵥ y.ofLp)‖ ≤ qOpNorm 1 A * ‖WithLp.toLp 2 y.ofLp‖
    rw [← hq (A *ᵥ y.ofLp), ← hq y.ofLp]
    exact qNorm_mulVec_le_qOpNorm PosDef.one A y.ofLp

/-- Every nonzero idempotent matrix `P * P = P` over `[RCLike 𝕜]` has Euclidean operator norm at
least `1`. -/
theorem one_le_l2_opNorm_of_isIdempotentElem {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {P : Matrix n n 𝕜} (hP : P * P = P) (hP0 : P ≠ 0) : 1 ≤ ‖P‖ := by
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have hle : 1 * ‖P‖ ≤ ‖P‖ * ‖P‖ := by
    rw [one_mul]
    conv_lhs => rw [← hP]
    exact norm_mul_le P P
  exact le_of_mul_le_mul_right hle hpos

/-- **Euclidean Szyld inequality**: for any nonzero real idempotent `P * P = P`,
`‖1 - P‖ ≤ ‖P‖` in the Euclidean `ℓ₂` operator norm. -/
theorem l2_opNorm_one_sub_le_of_isIdempotentElem {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P * P = P) (hP0 : P ≠ 0) :
    ‖(1 : Matrix n n ℝ) - P‖ ≤ ‖P‖ := by
  rw [← qOpNorm_one_eq_l2_opNorm, ← qOpNorm_one_eq_l2_opNorm]
  exact qOpNorm_one_sub_le_of_isIdempotentElem PosDef.one hP hP0

/-- **Euclidean Szyld identity**: for any nontrivial real idempotent `P * P = P` (`P ≠ 0`, `P ≠ 1`),
`‖1 - P‖ = ‖P‖` in the Euclidean `ℓ₂` operator norm. -/
theorem l2_opNorm_one_sub_eq_of_isIdempotentElem {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P * P = P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    ‖(1 : Matrix n n ℝ) - P‖ = ‖P‖ := by
  rw [← qOpNorm_one_eq_l2_opNorm, ← qOpNorm_one_eq_l2_opNorm]
  exact qOpNorm_one_sub_eq_of_isIdempotentElem PosDef.one hP hP0 hP1

end EuclideanSzyld

/-! ### 2. Oblique Projectors and Nullspace Basis Formula -/

section ObliqueProjDefs

variable {𝕜 m n : Type*} [CommRing 𝕜] [Fintype m] [DecidableEq m] [Fintype n]

/-- The oblique projector `B * (A * B)⁻¹ * A` onto `range(B)` along `ker(A)`. -/
noncomputable def obliqueRangeProj (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) : Matrix n n 𝕜 :=
  B * (A * B)⁻¹ * A

/-- Definitional unfolding of `Matrix.obliqueRangeProj`. -/
theorem obliqueRangeProj_def (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    obliqueRangeProj A B = B * (A * B)⁻¹ * A := by rfl

@[simp, grind =]
theorem obliqueRangeProj_zero_left (B : Matrix n m 𝕜) :
    obliqueRangeProj (0 : Matrix m n 𝕜) B = 0 := by
  simp [obliqueRangeProj_def]

@[simp, grind =]
theorem obliqueRangeProj_zero_right (A : Matrix m n 𝕜) :
    obliqueRangeProj A (0 : Matrix n m 𝕜) = 0 := by
  simp [obliqueRangeProj_def]

variable [DecidableEq n]

/-- The complementary oblique projector `1 - obliqueRangeProj A B` onto `ker(A)` along
`range(B)`. -/
noncomputable def obliqueComplProj (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) : Matrix n n 𝕜 :=
  1 - obliqueRangeProj A B

/-- Definitional unfolding of `Matrix.obliqueComplProj`. -/
theorem obliqueComplProj_def (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    obliqueComplProj A B = 1 - obliqueRangeProj A B := by rfl

@[simp, grind =]
theorem obliqueComplProj_zero_left (B : Matrix n m 𝕜) :
    obliqueComplProj (0 : Matrix m n 𝕜) B = 1 := by
  simp [obliqueComplProj_def]

@[simp, grind =]
theorem obliqueComplProj_zero_right (A : Matrix m n 𝕜) :
    obliqueComplProj A (0 : Matrix n m 𝕜) = 1 := by
  simp [obliqueComplProj_def]

/-- Partition-of-unity relation `obliqueRangeProj A B + obliqueComplProj A B = 1`. -/
@[simp, grind =]
theorem obliqueRangeProj_add_obliqueComplProj (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    obliqueRangeProj A B + obliqueComplProj A B = 1 := by
  rw [obliqueComplProj_def, add_sub_cancel]

/-- Complement rewrite `1 - obliqueRangeProj A B = obliqueComplProj A B`. -/
@[simp, grind =]
theorem one_sub_obliqueRangeProj (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    1 - obliqueRangeProj A B = obliqueComplProj A B := by rfl

/-- Complement involution `1 - obliqueComplProj A B = obliqueRangeProj A B`. -/
@[simp, grind =]
theorem one_sub_obliqueComplProj (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    1 - obliqueComplProj A B = obliqueRangeProj A B := by
  rw [obliqueComplProj_def, sub_sub_cancel]

end ObliqueProjDefs

section ObliqueProjAlgebra

variable {𝕜 m n : Type*} [CommRing 𝕜] [Fintype m] [DecidableEq m] [Fintype n]
  {A : Matrix m n 𝕜} {B : Matrix n m 𝕜}

/-- Left constraint invariance `A * obliqueRangeProj A B = A` when `IsUnit (A * B)`. -/
theorem mul_obliqueRangeProj (hAB : IsUnit (A * B)) :
    A * obliqueRangeProj A B = A := by
  have hdet : IsUnit (A * B).det := (Matrix.isUnit_iff_isUnit_det (A * B)).mp hAB
  rw [obliqueRangeProj_def]
  calc A * (B * (A * B)⁻¹ * A)
      = ((A * B) * (A * B)⁻¹) * A := by simp only [Matrix.mul_assoc]
    _ = A := by rw [mul_nonsing_inv (A * B) hdet, Matrix.one_mul]

/-- Idempotence of `obliqueRangeProj A B` when `IsUnit (A * B)`. -/
theorem obliqueRangeProj_mul_self (hAB : IsUnit (A * B)) :
    obliqueRangeProj A B * obliqueRangeProj A B = obliqueRangeProj A B := by
  rw [obliqueRangeProj_def]
  calc B * (A * B)⁻¹ * A * obliqueRangeProj A B
      = B * (A * B)⁻¹ * (A * obliqueRangeProj A B) := by simp only [Matrix.mul_assoc]
    _ = B * (A * B)⁻¹ * A := by rw [mul_obliqueRangeProj hAB]
    _ = obliqueRangeProj A B := by rw [obliqueRangeProj_def]

/-- Right range invariance `obliqueRangeProj A B * B = B` when `IsUnit (A * B)`. -/
theorem obliqueRangeProj_mul_right (hAB : IsUnit (A * B)) :
    obliqueRangeProj A B * B = B := by
  have hdet : IsUnit (A * B).det := (Matrix.isUnit_iff_isUnit_det (A * B)).mp hAB
  rw [obliqueRangeProj_def]
  calc B * (A * B)⁻¹ * A * B
      = B * ((A * B)⁻¹ * (A * B)) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [nonsing_inv_mul (A * B) hdet, Matrix.mul_one]

variable [DecidableEq n]

/-- Idempotence of `obliqueComplProj A B` when `IsUnit (A * B)`. -/
theorem obliqueComplProj_mul_self (hAB : IsUnit (A * B)) :
    obliqueComplProj A B * obliqueComplProj A B = obliqueComplProj A B := by
  rw [obliqueComplProj_def, mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul,
    obliqueRangeProj_mul_self hAB, sub_self, sub_zero]

/-- Left annihilation `A * obliqueComplProj A B = 0` when `IsUnit (A * B)`. -/
theorem mul_obliqueComplProj_eq_zero (hAB : IsUnit (A * B)) :
    A * obliqueComplProj A B = 0 := by
  rw [obliqueComplProj_def, Matrix.mul_sub, Matrix.mul_one, mul_obliqueRangeProj hAB, sub_self]

/-- Right annihilation `obliqueComplProj A B * B = 0` when `IsUnit (A * B)`. -/
theorem obliqueComplProj_mul_right (hAB : IsUnit (A * B)) :
    obliqueComplProj A B * B = 0 := by
  rw [obliqueComplProj_def, Matrix.sub_mul, Matrix.one_mul, obliqueRangeProj_mul_right hAB,
    sub_self]

/-- Complementary orthogonality `obliqueRangeProj A B * obliqueComplProj A B = 0` when
`IsUnit (A * B)`. -/
theorem obliqueRangeProj_mul_obliqueComplProj (hAB : IsUnit (A * B)) :
    obliqueRangeProj A B * obliqueComplProj A B = 0 := by
  rw [obliqueComplProj_def, mul_sub, Matrix.mul_one, obliqueRangeProj_mul_self hAB, sub_self]

/-- Complementary orthogonality `obliqueComplProj A B * obliqueRangeProj A B = 0` when
`IsUnit (A * B)`. -/
theorem obliqueComplProj_mul_obliqueRangeProj (hAB : IsUnit (A * B)) :
    obliqueComplProj A B * obliqueRangeProj A B = 0 := by
  rw [obliqueComplProj_def, sub_mul, Matrix.one_mul, obliqueRangeProj_mul_self hAB, sub_self]

end ObliqueProjAlgebra

section ObliqueWeightedUnit

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [Fintype r] [DecidableEq r]

/-- If `Γ` is positive definite and `Z.mulVecLin` is injective, then `Zᴴ * Γ * Z` is a unit. -/
theorem PosDef.isUnit_conjTranspose_mul_mul_of_injective {Γ : Matrix n n 𝕜} (hΓ : Γ.PosDef)
    {Z : Matrix n r 𝕜} (hZ : Function.Injective Z.mulVecLin) : IsUnit (Zᴴ * Γ * Z) :=
  (hΓ.conjTranspose_mul_mul_same hZ).isUnit

/-- If `Γ` is positive definite and `Zᴴ * Z = 1`, then `Zᴴ * Γ * Z` is a unit. -/
theorem PosDef.isUnit_conjTranspose_mul_mul_of_conjTranspose_mul_self {Γ : Matrix n n 𝕜}
    (hΓ : Γ.PosDef) {Z : Matrix n r 𝕜} (hZZ : Zᴴ * Z = 1) :
    IsUnit (Zᴴ * Γ * Z) := by
  refine hΓ.isUnit_conjTranspose_mul_mul_of_injective ?_
  intro x y hxy
  calc x = (Zᴴ * Z) *ᵥ x := by rw [hZZ, one_mulVec]
    _ = Zᴴ *ᵥ (Z *ᵥ x) := (mulVec_mulVec x Zᴴ Z).symm
    _ = Zᴴ *ᵥ (Z *ᵥ y) := by rw [show Z *ᵥ x = Z *ᵥ y from hxy]
    _ = (Zᴴ * Z) *ᵥ y := mulVec_mulVec y Zᴴ Z
    _ = y := by rw [hZZ, one_mulVec]

end ObliqueWeightedUnit

section ObliqueWeightedHermitian

variable {𝕜 m n r : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma mul_obliqueRangeProj_weighted {Γ : Matrix n n 𝕜} (hΓ : Γ.PosDef)
    (A : Matrix m n 𝕜) :
    Γ * obliqueRangeProj A (Γ⁻¹ * Aᴴ) = Aᴴ * (A * Γ⁻¹ * Aᴴ)⁻¹ * A := by
  have hΓdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  rw [obliqueRangeProj_def]
  calc Γ * (Γ⁻¹ * Aᴴ * (A * (Γ⁻¹ * Aᴴ))⁻¹ * A)
      = (Γ * Γ⁻¹) * (Aᴴ * (A * Γ⁻¹ * Aᴴ)⁻¹ * A) := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * (A * Γ⁻¹ * Aᴴ)⁻¹ * A := by rw [mul_nonsing_inv Γ hΓdet, Matrix.one_mul]

/-- For positive definite `Γ`, `Γ * obliqueRangeProj A (Γ⁻¹ * Aᴴ)` is Hermitian. -/
theorem PosDef.isHermitian_mul_obliqueRangeProj {Γ : Matrix n n 𝕜} (hΓ : Γ.PosDef)
    (A : Matrix m n 𝕜) :
    (Γ * obliqueRangeProj A (Γ⁻¹ * Aᴴ)).IsHermitian := by
  rw [mul_obliqueRangeProj_weighted hΓ]
  have hS : (A * Γ⁻¹ * Aᴴ).IsHermitian := by
    simpa only [conjTranspose_conjTranspose, Matrix.mul_assoc] using
      isHermitian_conjTranspose_mul_mul Aᴴ hΓ.inv.isHermitian
  exact isHermitian_conjTranspose_mul_mul A hS.inv

/-- For positive definite `Γ`, `Γ * obliqueComplProj A (Γ⁻¹ * Aᴴ)` is Hermitian. -/
theorem PosDef.isHermitian_mul_obliqueComplProj {Γ : Matrix n n 𝕜} (hΓ : Γ.PosDef)
    (A : Matrix m n 𝕜) :
    (Γ * obliqueComplProj A (Γ⁻¹ * Aᴴ)).IsHermitian := by
  rw [obliqueComplProj_def, mul_sub, Matrix.mul_one]
  exact hΓ.isHermitian.sub (hΓ.isHermitian_mul_obliqueRangeProj A)

/-- **Weighted nullspace-basis projector identity**: if `Γ.PosDef`, `A * Z = 0`,
`IsUnit (Zᴴ * Γ * Z)`, `IsUnit (A * Γ⁻¹ * Aᴴ)`, and every vector in `ker(A)` lies in `range(Z)`,
then `Z * (Zᴴ * Γ * Z)⁻¹ * Zᴴ * Γ = obliqueComplProj A (Γ⁻¹ * Aᴴ)`. -/
theorem PosDef.obliqueComplProj_eq_basis_proj [Fintype r] [DecidableEq r]
    {Γ : Matrix n n 𝕜} (hΓ : Γ.PosDef) {A : Matrix m n 𝕜} {Z : Matrix n r 𝕜}
    (hAZ : A * Z = 0) (hZunit : IsUnit (Zᴴ * Γ * Z)) (hAunit : IsUnit (A * Γ⁻¹ * Aᴴ))
    (hker : ∀ u : n → 𝕜, A *ᵥ u = 0 → ∃ c : r → 𝕜, Z *ᵥ c = u) :
    Z * (Zᴴ * Γ * Z)⁻¹ * Zᴴ * Γ = obliqueComplProj A (Γ⁻¹ * Aᴴ) := by
  set P := obliqueComplProj A (Γ⁻¹ * Aᴴ)
  set Q := Z * (Zᴴ * Γ * Z)⁻¹ * Zᴴ * Γ
  have hAunit' : IsUnit (A * (Γ⁻¹ * Aᴴ)) := by simpa only [Matrix.mul_assoc] using hAunit
  have hZdet : IsUnit (Zᴴ * Γ * Z).det := (Matrix.isUnit_iff_isUnit_det _).mp hZunit
  have hΓdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  have hPQ : P * Q = Q := by
    have hAQ : A * Q = 0 := by
      calc A * Q
          = (A * Z) * ((Zᴴ * Γ * Z)⁻¹ * Zᴴ * Γ) := by simp only [Q, Matrix.mul_assoc]
        _ = 0 := by rw [hAZ, Matrix.zero_mul]
    rw [show P = 1 - obliqueRangeProj A (Γ⁻¹ * Aᴴ) from obliqueComplProj_def A (Γ⁻¹ * Aᴴ),
      Matrix.sub_mul, Matrix.one_mul, obliqueRangeProj_def]
    calc Q - (Γ⁻¹ * Aᴴ * (A * (Γ⁻¹ * Aᴴ))⁻¹ * A) * Q
        = Q - Γ⁻¹ * Aᴴ * (A * (Γ⁻¹ * Aᴴ))⁻¹ * (A * Q) := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hAQ, Matrix.mul_zero, sub_zero]
  have hQZ : Q * Z = Z := by
    calc Q * Z
        = Z * ((Zᴴ * Γ * Z)⁻¹ * (Zᴴ * Γ * Z)) := by simp only [Q, Matrix.mul_assoc]
      _ = Z := by rw [nonsing_inv_mul _ hZdet, Matrix.mul_one]
  have hQP : Q * P = P := by
    ext i j
    have hAPj : A *ᵥ (P *ᵥ Pi.single j 1) = 0 := by
      rw [mulVec_mulVec, mul_obliqueComplProj_eq_zero hAunit', zero_mulVec]
    obtain ⟨c, hc⟩ := hker (P *ᵥ Pi.single j 1) hAPj
    have hvec : (Q * P) *ᵥ Pi.single j 1 = P *ᵥ Pi.single j 1 := by
      calc (Q * P) *ᵥ Pi.single j 1
          = Q *ᵥ (P *ᵥ Pi.single j 1) := (mulVec_mulVec _ Q P).symm
        _ = Q *ᵥ (Z *ᵥ c) := by rw [hc]
        _ = (Q * Z) *ᵥ c := mulVec_mulVec c Q Z
        _ = P *ᵥ Pi.single j 1 := by rw [hQZ, hc]
    simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply] using congr_fun hvec i
  have hΓPH : (Γ * P).IsHermitian := hΓ.isHermitian_mul_obliqueComplProj A
  have hΓQH : (Γ * Q).IsHermitian := by
    have h1 : (Zᴴ * Γ * Z)⁻¹.IsHermitian :=
      (isHermitian_conjTranspose_mul_mul Z hΓ.isHermitian).inv
    have h2 : (Γ * Z * (Zᴴ * Γ * Z)⁻¹ * (Γ * Z)ᴴ).IsHermitian := by
      simpa only [conjTranspose_conjTranspose] using
        isHermitian_conjTranspose_mul_mul (Γ * Z)ᴴ h1
    simpa only [Q, conjTranspose_mul, hΓ.isHermitian.eq, Matrix.mul_assoc] using h2
  have hΓ_eq : Γ * P = Γ * Q := by
    calc Γ * P
        = (Γ * P)ᴴ := hΓPH.eq.symm
      _ = (Γ * (Q * P))ᴴ := by rw [hQP]
      _ = Pᴴ * (Γ * Q)ᴴ := by rw [← Matrix.mul_assoc, conjTranspose_mul]
      _ = Pᴴ * (Γ * Q) := by rw [hΓQH.eq]
      _ = (Pᴴ * Γᴴ) * Q := by rw [hΓ.isHermitian.eq, Matrix.mul_assoc]
      _ = (Γ * P)ᴴ * Q := by rw [conjTranspose_mul]
      _ = (Γ * P) * Q := by rw [hΓPH.eq]
      _ = Γ * Q := by rw [Matrix.mul_assoc, hPQ]
  calc Q = (Γ⁻¹ * Γ) * Q := by rw [nonsing_inv_mul Γ hΓdet, Matrix.one_mul]
    _ = Γ⁻¹ * (Γ * P) := by rw [Matrix.mul_assoc, ← hΓ_eq]
    _ = P := by rw [← Matrix.mul_assoc, nonsing_inv_mul Γ hΓdet, Matrix.one_mul]

end ObliqueWeightedHermitian

/-! ### 3. Weighted Schur-Complement Inverse Bound -/

section WeightedSchurComplement

variable {𝕜 m n r : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- If `Γ` is positive definite and `A * Aᴴ` is positive definite, then the weighted Schur
complement `A * Γ⁻¹ * Aᴴ` is positive definite. -/
theorem PosDef.posDef_mul_inv_mul_conjTranspose [Finite m] {Γ : Matrix n n 𝕜} (hΓ : Γ.PosDef)
    {A : Matrix m n 𝕜} (hAA : (A * Aᴴ).PosDef) : (A * Γ⁻¹ * Aᴴ).PosDef := by
  have := Fintype.ofFinite m
  have hA_inj : Function.Injective Aᴴ.mulVec := by
    intro x y hxy
    apply hAA.mulVec_injective
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa only [conjTranspose_conjTranspose] using hΓ.inv.conjTranspose_mul_mul_same hA_inj

/-- Real transpose specialization of `Matrix.PosDef.posDef_mul_inv_mul_conjTranspose`: if `Γ.PosDef`
and `(A * Aᵀ).PosDef`, then `(A * Γ⁻¹ * Aᵀ).PosDef`. -/
theorem PosDef.posDef_mul_inv_mul_transpose [Finite m] {Γ : Matrix n n ℝ} (hΓ : Γ.PosDef)
    {A : Matrix m n ℝ} (hAA : (A * Aᵀ).PosDef) : (A * Γ⁻¹ * Aᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hΓ.posDef_mul_inv_mul_conjTranspose
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hAA)

/-- Nullspace-basis projector corollary deriving `IsUnit (Zᴴ * Γ * Z)` from injectivity of
`Z.mulVecLin` and `IsUnit (A * Γ⁻¹ * Aᴴ)` from `(A * Aᴴ).PosDef`. -/
theorem PosDef.obliqueComplProj_eq_basis_proj_of_injective [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] {Γ : Matrix n n 𝕜} (hΓ : Γ.PosDef) {A : Matrix m n 𝕜}
    {Z : Matrix n r 𝕜} (hAZ : A * Z = 0) (hZ : Function.Injective Z.mulVecLin)
    (hAA : (A * Aᴴ).PosDef) (hker : ∀ u : n → 𝕜, A *ᵥ u = 0 → ∃ c : r → 𝕜, Z *ᵥ c = u) :
    Z * (Zᴴ * Γ * Z)⁻¹ * Zᴴ * Γ = obliqueComplProj A (Γ⁻¹ * Aᴴ) :=
  hΓ.obliqueComplProj_eq_basis_proj hAZ (hΓ.isUnit_conjTranspose_mul_mul_of_injective hZ)
    (hΓ.posDef_mul_inv_mul_conjTranspose hAA).isUnit hker

/-- Nullspace-basis projector corollary deriving `IsUnit (Zᴴ * Γ * Z)` from `Zᴴ * Z = 1` and
`IsUnit (A * Γ⁻¹ * Aᴴ)` from `(A * Aᴴ).PosDef`. -/
theorem PosDef.obliqueComplProj_eq_basis_proj_of_conjTranspose_mul_self [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] {Γ : Matrix n n 𝕜} (hΓ : Γ.PosDef) {A : Matrix m n 𝕜}
    {Z : Matrix n r 𝕜} (hAZ : A * Z = 0) (hZZ : Zᴴ * Z = 1) (hAA : (A * Aᴴ).PosDef)
    (hker : ∀ u : n → 𝕜, A *ᵥ u = 0 → ∃ c : r → 𝕜, Z *ᵥ c = u) :
    Z * (Zᴴ * Γ * Z)⁻¹ * Zᴴ * Γ = obliqueComplProj A (Γ⁻¹ * Aᴴ) :=
  hΓ.obliqueComplProj_eq_basis_proj hAZ
    (hΓ.isUnit_conjTranspose_mul_mul_of_conjTranspose_mul_self hZZ)
    (hΓ.posDef_mul_inv_mul_conjTranspose hAA).isUnit hker

private lemma norm_sq_le_l2_opNorm_mul_re_inner_inv {q : Type*} [Fintype q] [DecidableEq q]
    {M : Matrix q q 𝕜} (hM : M.PosDef) (v : EuclideanSpace 𝕜 q) :
    ‖v‖ ^ 2 ≤ ‖M‖ * RCLike.re ⟪v, M⁻¹.toEuclideanLin v⟫_𝕜 := by
  let U : Matrix q q 𝕜 := hM.isHermitian.eigenvectorUnitary
  have hU : U ∈ unitaryGroup q 𝕜 := SetLike.coe_mem _
  let d : q → ℝ := hM.isHermitian.eigenvalues
  let dinv : q → 𝕜 := fun i ↦ ((d i)⁻¹ : 𝕜)
  have hd_pos : ∀ i, 0 < d i := hM.eigenvalues_pos
  have hM_spec : M = U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose]
      using hM.isHermitian.spectral_theorem
  have hMinv : M⁻¹ = U * diagonal dinv * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have hdiag : diagonal (fun i ↦ (d i : 𝕜)) * diagonal dinv = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : (d i : 𝕜) ≠ 0 := by exact_mod_cast (hd_pos i).ne'
        simp [dinv, mul_inv_cancel₀ hne]
      · simp [hij]
    calc M * (U * diagonal dinv * Uᴴ)
        = U * diagonal (fun i ↦ (d i : 𝕜)) * (Uᴴ * U) * diagonal dinv * Uᴴ := by
            rw [hM_spec]; simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ (d i : 𝕜)) * diagonal dinv) * Uᴴ := by
            rw [← star_eq_conjTranspose U, Unitary.star_mul_self_of_mem hU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [hdiag, Matrix.mul_one, ← star_eq_conjTranspose U, Unitary.mul_star_self_of_mem hU]
  let w : EuclideanSpace 𝕜 q := Uᴴ.toEuclideanLin v
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hUstar : Uᴴ ∈ unitaryGroup q 𝕜 := Unitary.star_mem hU
    have hinner := (mem_unitaryGroup_iff_inner_toEuclideanCLM (𝕜 := 𝕜) (M := Uᴴ)).mp hUstar v v
    have hre := congrArg RCLike.re hinner
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      simpa only [w, toEuclideanCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow,
        RCLike.re_ofReal_pow] using hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hquad : RCLike.re ⟪v, M⁻¹.toEuclideanLin v⟫_𝕜 = ∑ i, ‖w i‖ ^ 2 * (d i)⁻¹ := by
    have hpull : ⟪w, (diagonal dinv).toEuclideanLin w⟫_𝕜 = ⟪v, M⁻¹.toEuclideanLin v⟫_𝕜 := by
      simpa only [w, hMinv, conjTranspose_conjTranspose] using
        inner_toEuclideanLin_toEuclideanLin Uᴴ (diagonal dinv) v
    have hsym : RCLike.re ⟪w, (diagonal dinv).toEuclideanLin w⟫_𝕜 =
        RCLike.re ⟪(diagonal dinv).toEuclideanLin w, w⟫_𝕜 := by
      rw [← RCLike.conj_re, inner_conj_symm]
    rw [← hpull, hsym]
    simpa [dinv] using re_inner_toEuclideanLin_diagonal_apply_self (fun i ↦ (d i)⁻¹) w
  have hd_le : ∀ i, d i ≤ ‖M‖ := fun i ↦ by
    rw [hM.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs, abs_of_pos (hd_pos i)] using norm_le_pi_norm d i
  have hsum : ∑ i, ‖w i‖ ^ 2 ≤ ‖M‖ * ∑ i, ‖w i‖ ^ 2 * (d i)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : 1 ≤ ‖M‖ * (d i)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div (hd_pos i)).mpr (hd_le i)
    calc ‖w i‖ ^ 2 = ‖w i‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖w i‖ ^ 2 * (‖M‖ * (d i)⁻¹) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ‖M‖ * (‖w i‖ ^ 2 * (d i)⁻¹) := by ring
  rw [← hw_norm, EuclideanSpace.norm_sq_eq, hquad]
  exact hsum

/-- **Weighted Schur-complement inverse bound**: when `Γ.PosDef` and `(A * Aᴴ).PosDef`,
`‖(A * Γ⁻¹ * Aᴴ)⁻¹‖ ≤ ‖Γ‖ * ‖(A * Aᴴ)⁻¹‖`. -/
theorem PosDef.l2_opNorm_inv_mul_inv_conjTranspose_le [Fintype m] [DecidableEq m]
    {Γ : Matrix n n 𝕜} (hΓ : Γ.PosDef) {A : Matrix m n 𝕜} (hAA : (A * Aᴴ).PosDef) :
    ‖(A * Γ⁻¹ * Aᴴ)⁻¹‖ ≤ ‖Γ‖ * ‖(A * Aᴴ)⁻¹‖ := by
  by_cases hm : Nonempty m
  · have : Nonempty m := hm
    set S := A * Γ⁻¹ * Aᴴ
    have hS : S.PosDef := hΓ.posDef_mul_inv_mul_conjTranspose hAA
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    have hAAdet : IsUnit (A * Aᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hAA.isUnit
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
    let i₀ : m := e ⟨0, Fintype.card_pos⟩
    have hnorm_Sinv : ‖S⁻¹‖ = hS.inv.isHermitian.eigenvalues i₀ := by
      rw [hS.inv.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
      simp [IsHermitian.eigenvalues, e, i₀]
    let x : EuclideanSpace 𝕜 m := hS.inv.isHermitian.eigenvectorBasis i₀
    have hx_norm : ‖x‖ = 1 := hS.inv.isHermitian.eigenvectorBasis.norm_eq_one i₀
    have hx_eig : S⁻¹.toEuclideanLin x = (‖S⁻¹‖ : 𝕜) • x := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul, hnorm_Sinv,
        RCLike.real_smul_eq_coe_smul (K := 𝕜), x] using
        hS.inv.isHermitian.mulVec_eigenvectorBasis i₀
    have hSx : (‖S⁻¹‖ : 𝕜) • S.toEuclideanLin x = x := by
      rw [← map_smul, ← hx_eig, ← mul_toEuclideanLin_apply, mul_nonsing_inv S hSdet]
      simp [toEuclideanLin]
    have hS_quad : ‖S⁻¹‖ * RCLike.re ⟪x, S.toEuclideanLin x⟫_𝕜 = 1 := by
      have hinner : (‖S⁻¹‖ : 𝕜) * ⟪x, S.toEuclideanLin x⟫_𝕜 = 1 := by
        calc (‖S⁻¹‖ : 𝕜) * ⟪x, S.toEuclideanLin x⟫_𝕜
            = ⟪x, (‖S⁻¹‖ : 𝕜) • S.toEuclideanLin x⟫_𝕜 := (inner_smul_right _ _ _).symm
          _ = ⟪x, x⟫_𝕜 := by rw [hSx]
          _ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx_norm]; simp
      have hre := congrArg RCLike.re hinner
      simpa using hre
    have hS_quad_pos : 0 < RCLike.re ⟪x, S.toEuclideanLin x⟫_𝕜 := by
      by_contra hle
      have hnonpos : RCLike.re ⟪x, S.toEuclideanLin x⟫_𝕜 ≤ 0 := not_lt.mp hle
      have hprod : ‖S⁻¹‖ * RCLike.re ⟪x, S.toEuclideanLin x⟫_𝕜 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hnonpos
      linarith
    let y : EuclideanSpace 𝕜 n := Aᴴ.toEuclideanLin x
    have hquad_pull : RCLike.re ⟪x, S.toEuclideanLin x⟫_𝕜 =
        RCLike.re ⟪y, Γ⁻¹.toEuclideanLin y⟫_𝕜 := by
      have hpull := inner_toEuclideanLin_toEuclideanLin Aᴴ Γ⁻¹ x
      rw [conjTranspose_conjTranspose] at hpull
      exact congrArg RCLike.re hpull.symm
    have hy_norm_sq : ‖y‖ ^ 2 = RCLike.re ⟪x, (A * Aᴴ).toEuclideanLin x⟫_𝕜 := by
      have hgram := inner_conjTranspose_mul_self_toEuclideanLin Aᴴ x
      rw [conjTranspose_conjTranspose] at hgram
      simpa [y] using (congrArg RCLike.re hgram).symm
    have hx_AA : 1 ≤ ‖(A * Aᴴ)⁻¹‖ * ‖y‖ ^ 2 := by
      have h := norm_sq_le_l2_opNorm_mul_re_inner_inv hAA.inv x
      rw [nonsing_inv_nonsing_inv _ hAAdet, hx_norm, one_pow, ← hy_norm_sq] at h
      exact h
    have hy_Γ : ‖y‖ ^ 2 ≤ ‖Γ‖ * RCLike.re ⟪x, S.toEuclideanLin x⟫_𝕜 := by
      rw [hquad_pull]
      exact norm_sq_le_l2_opNorm_mul_re_inner_inv hΓ y
    have hmul : ‖S⁻¹‖ * RCLike.re ⟪x, S.toEuclideanLin x⟫_𝕜 ≤
        (‖Γ‖ * ‖(A * Aᴴ)⁻¹‖) * RCLike.re ⟪x, S.toEuclideanLin x⟫_𝕜 := by
      rw [hS_quad]
      calc (1 : ℝ) ≤ ‖(A * Aᴴ)⁻¹‖ * ‖y‖ ^ 2 := hx_AA
        _ ≤ ‖(A * Aᴴ)⁻¹‖ * (‖Γ‖ * RCLike.re ⟪x, S.toEuclideanLin x⟫_𝕜) :=
            mul_le_mul_of_nonneg_left hy_Γ (norm_nonneg _)
        _ = (‖Γ‖ * ‖(A * Aᴴ)⁻¹‖) * RCLike.re ⟪x, S.toEuclideanLin x⟫_𝕜 := by ring
    exact le_of_mul_le_mul_right hmul hS_quad_pos
  · have : IsEmpty m := not_nonempty_iff.mp hm
    rw [Subsingleton.elim ((A * Γ⁻¹ * Aᴴ)⁻¹) 0, norm_zero]
    exact mul_nonneg (norm_nonneg Γ) (norm_nonneg (A * Aᴴ)⁻¹)

/-- Real transpose specialization of `Matrix.PosDef.l2_opNorm_inv_mul_inv_conjTranspose_le`:
`‖(A * Γ⁻¹ * Aᵀ)⁻¹‖ ≤ ‖Γ‖ * ‖(A * Aᵀ)⁻¹‖`. -/
theorem PosDef.l2_opNorm_inv_mul_inv_transpose_le [Fintype m] [DecidableEq m]
    {Γ : Matrix n n ℝ} (hΓ : Γ.PosDef) {A : Matrix m n ℝ} (hAA : (A * Aᵀ).PosDef) :
    ‖(A * Γ⁻¹ * Aᵀ)⁻¹‖ ≤ ‖Γ‖ * ‖(A * Aᵀ)⁻¹‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hΓ.l2_opNorm_inv_mul_inv_conjTranspose_le
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hAA)

end WeightedSchurComplement

/-! ### 4. Stewart's Oblique Projector Perturbation Theory -/

section StewartPerturbation

section AlgebraicIdentity

variable {𝕜 m n : Type*} [CommRing 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Stewart's oblique projector difference identity**: for any `A, A'` and `B, B'` with
`IsUnit (A * B)` and `IsUnit (A' * B')`,
`obliqueRangeProj A B - obliqueRangeProj A' B' =`
`obliqueComplProj A' B' * (B - B') * (A * B)⁻¹ * A -`
`B' * (A' * B')⁻¹ * (A' - A) * obliqueComplProj A B`. -/
theorem obliqueRangeProj_sub_obliqueRangeProj_eq {A A' : Matrix m n 𝕜} {B B' : Matrix n m 𝕜}
    (hAB : IsUnit (A * B)) (hAB' : IsUnit (A' * B')) :
    obliqueRangeProj A B - obliqueRangeProj A' B' =
      obliqueComplProj A' B' * (B - B') * (A * B)⁻¹ * A -
        B' * (A' * B')⁻¹ * (A' - A) * obliqueComplProj A B := by
  have h1 : obliqueComplProj A' B' * (B - B') * (A * B)⁻¹ * A =
      obliqueRangeProj A B - obliqueRangeProj A' B' * obliqueRangeProj A B := by
    calc obliqueComplProj A' B' * (B - B') * (A * B)⁻¹ * A
        = (obliqueComplProj A' B' * B - obliqueComplProj A' B' * B') * (A * B)⁻¹ * A := by
          rw [Matrix.mul_sub]
      _ = obliqueComplProj A' B' * B * (A * B)⁻¹ * A := by
          rw [obliqueComplProj_mul_right hAB', sub_zero]
      _ = obliqueComplProj A' B' * obliqueRangeProj A B := by
          rw [obliqueRangeProj_def]; simp only [Matrix.mul_assoc]
      _ = obliqueRangeProj A B - obliqueRangeProj A' B' * obliqueRangeProj A B := by
          rw [obliqueComplProj_def, sub_mul, Matrix.one_mul]
  have h2 : B' * (A' * B')⁻¹ * (A' - A) * obliqueComplProj A B =
      obliqueRangeProj A' B' - obliqueRangeProj A' B' * obliqueRangeProj A B := by
    calc B' * (A' * B')⁻¹ * (A' - A) * obliqueComplProj A B
        = B' * (A' * B')⁻¹ * ((A' - A) * obliqueComplProj A B) := by
          simp only [Matrix.mul_assoc]
      _ = B' * (A' * B')⁻¹ * (A' * obliqueComplProj A B - A * obliqueComplProj A B) := by
          rw [Matrix.sub_mul]
      _ = B' * (A' * B')⁻¹ * A' * obliqueComplProj A B := by
          rw [mul_obliqueComplProj_eq_zero hAB, sub_zero]; simp only [Matrix.mul_assoc]
      _ = obliqueRangeProj A' B' * obliqueComplProj A B := by
          rw [obliqueRangeProj_def]
      _ = obliqueRangeProj A' B' - obliqueRangeProj A' B' * obliqueRangeProj A B := by
          rw [obliqueComplProj_def, mul_sub, Matrix.mul_one]
  rw [h1, h2]
  abel

/-- Complementary oblique projector difference identity:
`obliqueComplProj A B - obliqueComplProj A' B' = obliqueRangeProj A' B' - obliqueRangeProj A B`. -/
theorem obliqueComplProj_sub_obliqueComplProj_eq (A A' : Matrix m n 𝕜) (B B' : Matrix n m 𝕜) :
    obliqueComplProj A B - obliqueComplProj A' B' =
      obliqueRangeProj A' B' - obliqueRangeProj A B := by
  rw [obliqueComplProj_def, obliqueComplProj_def]; abel

end AlgebraicIdentity

section NormBounds

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Equality of Euclidean operator norms for complementary and range oblique projector differences:
`‖obliqueComplProj A B - obliqueComplProj A' B'‖ = ‖obliqueRangeProj A B - obliqueRangeProj A' B'‖`.
-/
theorem l2_opNorm_obliqueComplProj_sub_eq_obliqueRangeProj (A A' : Matrix m n 𝕜)
    (B B' : Matrix n m 𝕜) :
    ‖obliqueComplProj A B - obliqueComplProj A' B'‖ =
      ‖obliqueRangeProj A B - obliqueRangeProj A' B'‖ := by
  rw [obliqueComplProj_sub_obliqueComplProj_eq, norm_sub_rev]

/-- **A priori Stewart oblique projector perturbation bound**: under `IsUnit (A * B)` and
`IsUnit (A' * B')`,
`‖obliqueComplProj A B - obliqueComplProj A' B'‖ ≤`
`‖obliqueComplProj A' B'‖ * ‖(A * B)⁻¹ * A‖ * ‖B - B'‖ +`
`‖B' * (A' * B')⁻¹‖ * ‖obliqueComplProj A B‖ * ‖A - A'‖`. -/
theorem l2_opNorm_obliqueComplProj_sub_le {A A' : Matrix m n 𝕜} {B B' : Matrix n m 𝕜}
    (hAB : IsUnit (A * B)) (hAB' : IsUnit (A' * B')) :
    ‖obliqueComplProj A B - obliqueComplProj A' B'‖ ≤
      ‖obliqueComplProj A' B'‖ * ‖(A * B)⁻¹ * A‖ * ‖B - B'‖ +
        ‖B' * (A' * B')⁻¹‖ * ‖obliqueComplProj A B‖ * ‖A - A'‖ := by
  rw [l2_opNorm_obliqueComplProj_sub_eq_obliqueRangeProj,
    obliqueRangeProj_sub_obliqueRangeProj_eq hAB hAB']
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hassoc : obliqueComplProj A' B' * (B - B') * (A * B)⁻¹ * A =
        (obliqueComplProj A' B' * (B - B')) * ((A * B)⁻¹ * A) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    calc ‖(obliqueComplProj A' B' * (B - B')) * ((A * B)⁻¹ * A)‖
        ≤ ‖obliqueComplProj A' B' * (B - B')‖ * ‖(A * B)⁻¹ * A‖ := l2_opNorm_mul _ _
      _ ≤ (‖obliqueComplProj A' B'‖ * ‖B - B'‖) * ‖(A * B)⁻¹ * A‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖obliqueComplProj A' B'‖ * ‖(A * B)⁻¹ * A‖ * ‖B - B'‖ := by ring
  · have hassoc : B' * (A' * B')⁻¹ * (A' - A) * obliqueComplProj A B =
        (B' * (A' * B')⁻¹) * ((A' - A) * obliqueComplProj A B) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    calc ‖(B' * (A' * B')⁻¹) * ((A' - A) * obliqueComplProj A B)‖
        ≤ ‖B' * (A' * B')⁻¹‖ * ‖(A' - A) * obliqueComplProj A B‖ := l2_opNorm_mul _ _
      _ ≤ ‖B' * (A' * B')⁻¹‖ * (‖A' - A‖ * ‖obliqueComplProj A B‖) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖B' * (A' * B')⁻¹‖ * ‖obliqueComplProj A B‖ * ‖A - A'‖ := by
          rw [norm_sub_rev A' A]; ring

private lemma l2_opNorm_mul_sub_mul_le {A A' : Matrix m n 𝕜} {B B' : Matrix n m 𝕜} :
    ‖A * B - A' * B'‖ ≤ ‖A'‖ * ‖B - B'‖ + ‖B'‖ * ‖A - A'‖ + ‖B - B'‖ * ‖A - A'‖ := by
  have hid : A * B - A' * B' = A' * (B - B') + (A - A') * B' + (A - A') * (B - B') := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hid]
  calc ‖A' * (B - B') + (A - A') * B' + (A - A') * (B - B')‖
      ≤ ‖A' * (B - B') + (A - A') * B'‖ + ‖(A - A') * (B - B')‖ := norm_add_le _ _
    _ ≤ (‖A' * (B - B')‖ + ‖(A - A') * B'‖) + ‖(A - A') * (B - B')‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖A'‖ * ‖B - B'‖ + ‖A - A'‖ * ‖B'‖ + ‖A - A'‖ * ‖B - B'‖ :=
        add_le_add (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)) (l2_opNorm_mul _ _)
    _ = ‖A'‖ * ‖B - B'‖ + ‖B'‖ * ‖A - A'‖ + ‖B - B'‖ * ‖A - A'‖ := by ring

/-- **Banach invertibility under oblique perturbation**: if `IsUnit (A' * B')` and
`η := ‖(A' * B')⁻¹‖ * (‖A'‖ * ‖B - B'‖ + ‖B'‖ * ‖A - A'‖ + ‖B - B'‖ * ‖A - A'‖) < 1`, then
`IsUnit (A * B)` and `‖(A * B)⁻¹‖ ≤ ‖(A' * B')⁻¹‖ / (1 - η)`. -/
theorem isUnit_mul_of_oblique_perturbation_lt_one {A A' : Matrix m n 𝕜} {B B' : Matrix n m 𝕜}
    (hAB' : IsUnit (A' * B'))
    (hη : ‖(A' * B')⁻¹‖ * (‖A'‖ * ‖B - B'‖ + ‖B'‖ * ‖A - A'‖ + ‖B - B'‖ * ‖A - A'‖) < 1) :
    let η := ‖(A' * B')⁻¹‖ * (‖A'‖ * ‖B - B'‖ + ‖B'‖ * ‖A - A'‖ + ‖B - B'‖ * ‖A - A'‖)
    IsUnit (A * B) ∧ ‖(A * B)⁻¹‖ ≤ ‖(A' * B')⁻¹‖ / (1 - η) := by
  let E := A * B - A' * B'
  have hE : A' * B' + E = A * B := by simp [E]
  have hη_le : ‖(A' * B')⁻¹‖ * ‖E‖ ≤
      ‖(A' * B')⁻¹‖ * (‖A'‖ * ‖B - B'‖ + ‖B'‖ * ‖A - A'‖ + ‖B - B'‖ * ‖A - A'‖) :=
    mul_le_mul_of_nonneg_left l2_opNorm_mul_sub_mul_le (norm_nonneg _)
  obtain ⟨hunit, hinv⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le hAB' (hη_le.trans_lt hη)
  rw [hE] at hunit hinv
  refine ⟨hunit, hinv.trans (div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hη) ?_)⟩
  linarith

/-- **Closed-form Stewart oblique projector perturbation bound**: under `IsUnit (A' * B')` and
`η < 1`, bounds `‖obliqueComplProj A B - obliqueComplProj A' B'‖` explicitly in terms of
`(A', B')`, `‖B - B'‖`, `‖A - A'‖`, and `(1 - η)⁻¹`. -/
theorem l2_opNorm_obliqueComplProj_sub_le_of_lt_one {A A' : Matrix m n 𝕜} {B B' : Matrix n m 𝕜}
    (hAB' : IsUnit (A' * B'))
    (hη : ‖(A' * B')⁻¹‖ * (‖A'‖ * ‖B - B'‖ + ‖B'‖ * ‖A - A'‖ + ‖B - B'‖ * ‖A - A'‖) < 1) :
    let η := ‖(A' * B')⁻¹‖ * (‖A'‖ * ‖B - B'‖ + ‖B'‖ * ‖A - A'‖ + ‖B - B'‖ * ‖A - A'‖)
    ‖obliqueComplProj A B - obliqueComplProj A' B'‖ ≤
      ‖obliqueComplProj A' B'‖ * (‖(A' * B')⁻¹‖ * (1 - η)⁻¹ * (‖A'‖ + ‖A - A'‖)) * ‖B - B'‖ +
        ‖B' * (A' * B')⁻¹‖ *
          (1 + (‖B'‖ + ‖B - B'‖) * (‖(A' * B')⁻¹‖ * (1 - η)⁻¹) * (‖A'‖ + ‖A - A'‖)) *
          ‖A - A'‖ := by
  dsimp only
  set η := ‖(A' * B')⁻¹‖ * (‖A'‖ * ‖B - B'‖ + ‖B'‖ * ‖A - A'‖ + ‖B - B'‖ * ‖A - A'‖)
  obtain ⟨hAB, hinv_le⟩ := isUnit_mul_of_oblique_perturbation_lt_one hAB' hη
  rw [div_eq_mul_inv] at hinv_le
  have hA_le : ‖A‖ ≤ ‖A'‖ + ‖A - A'‖ := by
    calc ‖A‖ = ‖A' + (A - A')‖ := by abel_nf
      _ ≤ ‖A'‖ + ‖A - A'‖ := norm_add_le _ _
  have hB_le : ‖B‖ ≤ ‖B'‖ + ‖B - B'‖ := by
    calc ‖B‖ = ‖B' + (B - B')‖ := by abel_nf
      _ ≤ ‖B'‖ + ‖B - B'‖ := norm_add_le _ _
  have hinvA_le : ‖(A * B)⁻¹ * A‖ ≤ ‖(A' * B')⁻¹‖ * (1 - η)⁻¹ * (‖A'‖ + ‖A - A'‖) :=
    (l2_opNorm_mul _ _).trans (mul_le_mul hinv_le hA_le (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hη).le)))
  have hone : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  have hQ_le : ‖obliqueComplProj A B‖ ≤
      1 + (‖B'‖ + ‖B - B'‖) * (‖(A' * B')⁻¹‖ * (1 - η)⁻¹) * (‖A'‖ + ‖A - A'‖) := by
    rw [obliqueComplProj_def]
    calc ‖1 - obliqueRangeProj A B‖
        ≤ ‖(1 : Matrix n n 𝕜)‖ + ‖obliqueRangeProj A B‖ := norm_sub_le _ _
      _ ≤ 1 + ‖B * ((A * B)⁻¹ * A)‖ := by
          rw [obliqueRangeProj_def, Matrix.mul_assoc]
          exact add_le_add hone le_rfl
      _ ≤ 1 + ‖B‖ * ‖(A * B)⁻¹ * A‖ := add_le_add le_rfl (l2_opNorm_mul _ _)
      _ ≤ 1 + (‖B'‖ + ‖B - B'‖) * (‖(A' * B')⁻¹‖ * (1 - η)⁻¹ * (‖A'‖ + ‖A - A'‖)) :=
          add_le_add le_rfl (mul_le_mul hB_le hinvA_le (norm_nonneg _) (by positivity))
      _ = 1 + (‖B'‖ + ‖B - B'‖) * (‖(A' * B')⁻¹‖ * (1 - η)⁻¹) * (‖A'‖ + ‖A - A'‖) := by ring
  refine (l2_opNorm_obliqueComplProj_sub_le hAB hAB').trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinvA_le (norm_nonneg _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQ_le (norm_nonneg _)) (norm_nonneg _)

end NormBounds

end StewartPerturbation

/-! ### 5. Concrete `Fin 2` Witnesses -/

section Witnesses

/-- **Concrete `Fin 2` non-orthogonal oblique projector witness**: for
`A = ![![1, 0]]`, `Γ = ![![1, 1/2], ![1/2, 1]]`, `Z = ![![0], ![1]]`, and
`P = obliqueComplProj A (Γ⁻¹ * Aᵀ)`, proves `Γ.PosDef`, `(A * Aᵀ).PosDef`, `A * Z = 0`,
`Zᵀ * Z = 1`, the nullspace basis equality `Z * (Zᵀ * Γ * Z)⁻¹ * Zᵀ * Γ = P`, idempotence
`P * P = P`, `P ≠ 0`, `P ≠ 1`, non-orthogonality `Pᵀ ≠ P`, `1 ≤ ‖P‖`, and strict separation
`‖1 - P‖ = ‖P‖ > 1`. -/
theorem obliqueComplProj_witness_fin_two :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]
    let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := obliqueComplProj A (Γ⁻¹ * Aᵀ)
    Γ.PosDef ∧ (A * Aᵀ).PosDef ∧ A * Z = 0 ∧ Zᵀ * Z = 1 ∧
      Z * (Zᵀ * Γ * Z)⁻¹ * Zᵀ * Γ = P ∧
      P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧ Pᵀ ≠ P ∧
      1 ≤ ‖P‖ ∧ 1 < ‖P‖ ∧ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - P‖ = ‖P‖ := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]
  let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let P : Matrix (Fin 2) (Fin 2) ℝ := obliqueComplProj A (Γ⁻¹ * Aᵀ)
  have hΓ : Γ.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
    · have hquad : star x ⬝ᵥ Γ *ᵥ x =
          (x 0 + 1 / 2 * x 1) ^ 2 + 3 / 4 * x 1 ^ 2 := by
        simp [Γ, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hquad]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
        have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        simpa [hx1] using hpos
      · have hpos1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        nlinarith [sq_nonneg (x 0 + 1 / 2 * x 1)]
  have hAA : (A * Aᵀ).PosDef := by
    have heq : A * Aᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]; exact PosDef.one
  have hAZ : A * Z = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [A, Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hZZ : Zᵀ * Z = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hker : ∀ u : Fin 2 → ℝ, A *ᵥ u = 0 → ∃ c : Fin 1 → ℝ, Z *ᵥ c = u := by
    intro u hu
    have hu0 : u 0 = 0 := by
      have h := congrFun hu 0
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using h
    refine ⟨![u 1], ?_⟩
    ext i; fin_cases i <;> simp [Z, mulVec, dotProduct, hu0]
  have hbasis : Z * (Zᵀ * Γ * Z)⁻¹ * Zᵀ * Γ = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hΓ.obliqueComplProj_eq_basis_proj_of_conjTranspose_mul_self hAZ
        (by simpa only [conjTranspose_eq_transpose_of_trivial] using hZZ)
        (by simpa only [conjTranspose_eq_transpose_of_trivial] using hAA) hker
  have hAΓA_unit : IsUnit (A * (Γ⁻¹ * Aᵀ)) := by
    have hunit := (hΓ.posDef_mul_inv_mul_transpose hAA).isUnit
    simpa only [Matrix.mul_assoc] using hunit
  have hPidem : P * P = P := obliqueComplProj_mul_self hAΓA_unit
  have hP_eval : P = Matrix.of ![![0, 0], ![1 / 2, 1]] := by
    have hZΓZ : Zᵀ * Γ * Z = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [Z, Γ, Matrix.mul_apply, Fin.sum_univ_two]
    have hZZT : Z * Zᵀ = Matrix.of ![![0, 0], ![0, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply]
    rw [← hbasis, hZΓZ, inv_one, Matrix.mul_one, hZZT]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ, Matrix.mul_apply, Fin.sum_univ_two]
  have hP0 : P ≠ 0 := fun h ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    simp [hP_eval] at h11
  have hP1 : P ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [hP_eval] at h00
  have hP_nonorth : Pᵀ ≠ P := fun h ↦ by
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
    simp [hP_eval] at h10
  have hgt1 : 1 < ‖P‖ := by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hx_norm_sq : ‖x‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; norm_num
    have hPx_sq : ‖P.toEuclideanLin x‖ ^ 2 = 9 / 4 := by
      have hPx : P.toEuclideanLin x = WithLp.toLp 2 ![0, 3 / 2] := by
        apply WithLp.ofLp_injective 2
        ext i; fin_cases i <;> simp [x, hP_eval, toLpLin_apply]
        norm_num
      rw [hPx, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
    have hle := norm_toEuclideanLin_le P x
    have hsq : ‖P.toEuclideanLin x‖ ^ 2 ≤ (‖P‖ * ‖x‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle
    rw [mul_pow, hx_norm_sq, hPx_sq] at hsq
    nlinarith [norm_nonneg P]
  exact ⟨hΓ, hAA, hAZ, hZZ, hbasis, hPidem, hP0, hP1, hP_nonorth,
    one_le_l2_opNorm_of_isIdempotentElem hPidem hP0, hgt1,
    l2_opNorm_one_sub_eq_of_isIdempotentElem hPidem hP0 hP1⟩

end Witnesses

end Matrix
