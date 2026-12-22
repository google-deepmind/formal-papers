module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt

/-!
# Kantorovich and Bauer–Householder Inequalities for Positive-Definite Matrices

For finite Hermitian and real symmetric positive-definite matrices, this module develops the
spectral condition number, the angle-tilted condition number, the minimax cosine degeneracy factor,
the Kantorovich quadratic-form inequality, the Bauer–Householder two-vector generalization under an
acute-angle lower bound, and sharp Euclidean angle lower bounds between nonzero vectors and
positive-definite inverse images via symmetric square-root factorization.

## Main declarations

- `Matrix.IsHermitian.spectralCondNumber`, `Matrix.IsHermitian.tiltedCondNumber`,
  `Matrix.IsHermitian.minimaxDegeneracy`: extreme-eigenvalue condition ratio `λ_max / λ_min`,
  tilted ratio `(λ_max / λ_min) * (1 + sin ψ) / (1 - sin ψ)`, and minimax cosine bound
  `2 √(λ_max λ_min) / (λ_max + λ_min)`, together with `Matrix.l2CondNumber` identification,
  monotonicity on `[0, π / 2)`, and reciprocal-sum / cosine identities.
- `Matrix.PosDef.add_quadratic_mul_inv_le_of_pair`, `Matrix.PosDef.add_quadratic_mul_inv_le`,
  `Matrix.PosDef.kantorovich_mul_le`, `Matrix.PosDef.kantorovich_inequality`,
  `Matrix.PosDef.kantorovich_dotProduct_inequality`: spectral additive quadratic-form bounds and
  Kantorovich inequalities in `EuclideanSpace` and `dotProduct` forms.
- `Matrix.PosDef.bauer_householder_cos_mul_le`, `Matrix.PosDef.bauer_householder_cos_inequality`,
  `Matrix.PosDef.bauer_householder_inequality`,
  `Matrix.PosDef.bauer_householder_inv_sum_inequality`,
  `Matrix.PosDef.bauer_householder_inequality_of_angle_le`,
  `Matrix.PosDef.bauer_householder_dotProduct_inequality`: Bauer–Householder inequalities on closed
  `[0, π / 2]` (trigonometric form) and half-open `[0, π / 2)` (tilted condition number form).
- `Matrix.PosDef.sqrt_inv_mul_self_mul_sqrt_inv`,
  `Matrix.PosDef.cos_angle_toEuclideanLin_inv_eq_sqrt_ratio`,
  `Matrix.PosDef.cos_angle_toEuclideanLin_inv_pair_eq_sqrt_ratio`,
  `Matrix.PosDef.cos_sq_angle_toEuclideanLin_inv`,
  `Matrix.PosDef.minimaxDegeneracy_le_cos_angle_toEuclideanLin_inv`,
  `Matrix.PosDef.cos_sq_angle_toEuclideanLin_inv_of_cos_le`,
  `Matrix.PosDef.cos_angle_toEuclideanLin_inv_ge_of_cos_le`,
  `Matrix.PosDef.two_mul_sqrt_div_le_cos_angle_inv_of_cos_le`: symmetric square-root angle
  reductions and Kantorovich / Bauer–Householder inverse-image cosine bounds.
- `Matrix.PosDef.kantorovich_angle_attainment`,
  `Matrix.PosDef.bauer_householder_angle_attainment`,
  `Matrix.PosDef.exists_kantorovich_angle_attainment`,
  `Matrix.PosDef.exists_bauer_householder_angle_attainment`,
  `Matrix.bauerHouseholder_diagonal_four_one_witness`: exact attainment on extremal eigenvector
  pairs and concrete `2 × 2` strict-inequality witness under standard Lean axioms.

## References

* Lara Dalmeyer, Tim Gebbie, *Geometric insights into robust portfolio construction*,
  arXiv:2107.06194 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Spectral Condition Ratio, Tilted Condition Ratio, and Minimax Degeneracy -/

section SpectralAndTiltedConditionNumbers

private lemma sin_nonneg_and_lt_one_of_Ico {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    0 ≤ Real.sin ψ ∧ Real.sin ψ < 1 := by
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos]), ?_⟩
  rw [← Real.sin_pi_div_two]
  exact Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos], hψ1.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hψ1

private lemma four_mul_div_add_one_sq_antitone {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    4 * b / (b + 1) ^ 2 ≤ 4 * a / (a + 1) ^ 2 := by
  have ha1 : 0 < (a + 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hb1 : 0 < (b + 1) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_div_iff₀ hb1 ha1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a * b - 1 by nlinarith)]

private lemma four_mul_div_sq_eq_inv_sum {x : ℝ} (hx : 0 < x) :
    4 * x / (x + 1) ^ 2 = 4 / (x + 2 + x⁻¹) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx1 : (x + 1) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith)).ne'
  have hx2 : x + 2 + x⁻¹ ≠ 0 := (by positivity : 0 < x + 2 + x⁻¹).ne'
  rw [div_eq_div_iff hx1 hx2]
  field_simp [hx0]
  ring

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Spectral condition ratio `λ_max(T) / λ_min(T)` of a Hermitian matrix on a nonempty finite
index type. -/
noncomputable def IsHermitian.spectralCondNumber {T : Matrix ι ι 𝕜} (hT : T.IsHermitian) : ℝ :=
  hT.maxEigenvalue / hT.minEigenvalue

/-- Definitional unfolding of `Matrix.IsHermitian.spectralCondNumber`. -/
theorem IsHermitian.spectralCondNumber_def {T : Matrix ι ι 𝕜} (hT : T.IsHermitian) :
    hT.spectralCondNumber = hT.maxEigenvalue / hT.minEigenvalue := by rfl

@[simp, grind =]
theorem IsHermitian.spectralCondNumber_one :
    (isHermitian_one : (1 : Matrix ι ι 𝕜).IsHermitian).spectralCondNumber = 1 := by
  rw [spectralCondNumber_def, maxEigenvalue_one, minEigenvalue_one, div_one]

/-- Every positive-definite matrix has spectral condition number at least `1`. -/
theorem PosDef.one_le_spectralCondNumber {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    1 ≤ hT.isHermitian.spectralCondNumber := by
  rw [IsHermitian.spectralCondNumber_def, one_le_div hT.minEigenvalue_pos]
  exact hT.isHermitian.minEigenvalue_le_maxEigenvalue

/-- Every positive-definite matrix has strictly positive spectral condition number. -/
theorem PosDef.spectralCondNumber_pos {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    0 < hT.isHermitian.spectralCondNumber :=
  lt_of_lt_of_le zero_lt_one hT.one_le_spectralCondNumber

/-- For positive-definite `T`, `spectralCondNumber` equals `‖T‖ * ‖T⁻¹‖`. -/
theorem PosDef.spectralCondNumber_eq_l2_opNorm_mul_inv {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    hT.isHermitian.spectralCondNumber = ‖T‖ * ‖T⁻¹‖ :=
  hT.l2_opNorm_mul_l2_opNorm_inv.symm

/-- For positive-definite `T`, `spectralCondNumber` agrees with `Matrix.l2CondNumber`. -/
theorem PosDef.spectralCondNumber_eq_l2CondNumber {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    hT.isHermitian.spectralCondNumber = T.l2CondNumber := by
  rw [l2CondNumber_def, hT.spectralCondNumber_eq_l2_opNorm_mul_inv]

/-- Inversion preserves the spectral condition number of a positive-definite matrix. -/
theorem PosDef.spectralCondNumber_inv {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    hT.inv.isHermitian.spectralCondNumber = hT.isHermitian.spectralCondNumber := by
  have hm : hT.isHermitian.minEigenvalue ≠ 0 := hT.minEigenvalue_pos.ne'
  have hM : hT.isHermitian.maxEigenvalue ≠ 0 :=
    (hT.minEigenvalue_pos.trans_le hT.isHermitian.minEigenvalue_le_maxEigenvalue).ne'
  rw [IsHermitian.spectralCondNumber_def, IsHermitian.spectralCondNumber_def,
    hT.maxEigenvalue_inv, hT.minEigenvalue_inv, inv_div_inv]

/-- Angle-tilted spectral condition number `(λ_max(T) / λ_min(T)) * (1 + sin ψ) / (1 - sin ψ)`
governing the Bauer–Householder bound at acute angle `ψ`. -/
noncomputable def IsHermitian.tiltedCondNumber {T : Matrix ι ι 𝕜} (hT : T.IsHermitian)
    (ψ : ℝ) : ℝ :=
  hT.spectralCondNumber * ((1 + Real.sin ψ) / (1 - Real.sin ψ))

/-- Definitional unfolding of `Matrix.IsHermitian.tiltedCondNumber`. -/
theorem IsHermitian.tiltedCondNumber_def {T : Matrix ι ι 𝕜} (hT : T.IsHermitian) (ψ : ℝ) :
    hT.tiltedCondNumber ψ = hT.spectralCondNumber * ((1 + Real.sin ψ) / (1 - Real.sin ψ)) := by
  rfl

@[simp, grind =]
theorem IsHermitian.tiltedCondNumber_zero {T : Matrix ι ι 𝕜} (hT : T.IsHermitian) :
    hT.tiltedCondNumber 0 = hT.spectralCondNumber := by
  simp [tiltedCondNumber_def]

/-- On `[0, π / 2)`, the tilted condition number dominates `spectralCondNumber`. -/
theorem PosDef.spectralCondNumber_le_tiltedCondNumber {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    hT.isHermitian.spectralCondNumber ≤ hT.isHermitian.tiltedCondNumber ψ := by
  obtain ⟨hs0, hs1⟩ := sin_nonneg_and_lt_one_of_Ico hψ0 hψ1
  rw [IsHermitian.tiltedCondNumber_def]
  exact le_mul_of_one_le_right hT.spectralCondNumber_pos.le
    ((one_le_div (by linarith)).mpr (by linarith))

/-- On `[0, π / 2)`, the tilted condition number of a positive-definite matrix is at least `1`. -/
theorem PosDef.one_le_tiltedCondNumber {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    1 ≤ hT.isHermitian.tiltedCondNumber ψ :=
  hT.one_le_spectralCondNumber.trans (hT.spectralCondNumber_le_tiltedCondNumber hψ0 hψ1)

/-- On `[0, π / 2)`, the tilted condition number of a positive-definite matrix is positive. -/
theorem PosDef.tiltedCondNumber_pos {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    0 < hT.isHermitian.tiltedCondNumber ψ :=
  lt_of_lt_of_le zero_lt_one (hT.one_le_tiltedCondNumber hψ0 hψ1)

/-- Monotonicity of `tiltedCondNumber` with respect to the tilt angle `ψ` on `[0, π / 2)`. -/
theorem PosDef.tiltedCondNumber_mono_on {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    {ψ₁ ψ₂ : ℝ} (hψ₁ : 0 ≤ ψ₁) (h₁₂ : ψ₁ ≤ ψ₂) (hψ₂ : ψ₂ < Real.pi / 2) :
    hT.isHermitian.tiltedCondNumber ψ₁ ≤ hT.isHermitian.tiltedCondNumber ψ₂ := by
  obtain ⟨_, hs₁⟩ := sin_nonneg_and_lt_one_of_Ico hψ₁ (h₁₂.trans_lt hψ₂)
  obtain ⟨_, hs₂⟩ := sin_nonneg_and_lt_one_of_Ico (hψ₁.trans h₁₂) hψ₂
  have hsin : Real.sin ψ₁ ≤ Real.sin ψ₂ :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], (h₁₂.trans_lt hψ₂).le⟩
      ⟨by linarith [Real.pi_pos], hψ₂.le⟩ h₁₂
  rw [IsHermitian.tiltedCondNumber_def, IsHermitian.tiltedCondNumber_def]
  refine mul_le_mul_of_nonneg_left ?_ hT.spectralCondNumber_pos.le
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Minimax cosine degeneracy factor `2 √(λ_max(T) λ_min(T)) / (λ_max(T) + λ_min(T))` governing
Kantorovich's angle bound between `x` and `T⁻¹ x`. -/
noncomputable def IsHermitian.minimaxDegeneracy {T : Matrix ι ι 𝕜} (hT : T.IsHermitian) : ℝ :=
  2 * Real.sqrt (hT.maxEigenvalue * hT.minEigenvalue) / (hT.maxEigenvalue + hT.minEigenvalue)

/-- Definitional unfolding of `Matrix.IsHermitian.minimaxDegeneracy`. -/
theorem IsHermitian.minimaxDegeneracy_def {T : Matrix ι ι 𝕜} (hT : T.IsHermitian) :
    hT.minimaxDegeneracy =
      2 * Real.sqrt (hT.maxEigenvalue * hT.minEigenvalue) /
        (hT.maxEigenvalue + hT.minEigenvalue) := by rfl

@[simp, grind =]
theorem IsHermitian.minimaxDegeneracy_one :
    (isHermitian_one : (1 : Matrix ι ι 𝕜).IsHermitian).minimaxDegeneracy = 1 := by
  norm_num [minimaxDegeneracy_def]

/-- For positive-definite `T`, `minimaxDegeneracy` is strictly positive. -/
theorem PosDef.minimaxDegeneracy_pos {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    0 < hT.isHermitian.minimaxDegeneracy := by
  have hm := hT.minEigenvalue_pos
  have hM := hm.trans_le hT.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [IsHermitian.minimaxDegeneracy_def]
  exact div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hM hm))) (by linarith)

/-- By AM–GM, `minimaxDegeneracy ≤ 1` for every positive-definite matrix. -/
theorem PosDef.minimaxDegeneracy_le_one {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    hT.isHermitian.minimaxDegeneracy ≤ 1 := by
  have hm := hT.minEigenvalue_pos
  have hM := hm.trans_le hT.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [IsHermitian.minimaxDegeneracy_def, div_le_one (by linarith), Real.sqrt_mul hM.le]
  have hsq : 0 ≤ (Real.sqrt hT.isHermitian.maxEigenvalue -
      Real.sqrt hT.isHermitian.minEigenvalue) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt hM.le, Real.sq_sqrt hm.le]

/-- Squared minimax degeneracy in terms of extreme eigenvalues:
`minimaxDegeneracy ^ 2 = 4 λ_max λ_min / (λ_max + λ_min) ^ 2`. -/
theorem PosDef.sq_minimaxDegeneracy_eq {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    hT.isHermitian.minimaxDegeneracy ^ 2 =
      4 * hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue /
        (hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) ^ 2 := by
  have hm := hT.minEigenvalue_pos
  have hM := hm.trans_le hT.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [IsHermitian.minimaxDegeneracy_def, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hM.le hm.le)]
  ring

/-- Squared minimax degeneracy in terms of `spectralCondNumber`:
`minimaxDegeneracy ^ 2 = 4 κ / (κ + 1) ^ 2`. -/
theorem PosDef.sq_minimaxDegeneracy_eq_spectralCondNumber {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    hT.isHermitian.minimaxDegeneracy ^ 2 =
      4 * hT.isHermitian.spectralCondNumber / (hT.isHermitian.spectralCondNumber + 1) ^ 2 := by
  have hm : hT.isHermitian.minEigenvalue ≠ 0 := hT.minEigenvalue_pos.ne'
  rw [hT.sq_minimaxDegeneracy_eq, IsHermitian.spectralCondNumber_def]
  field_simp

/-- Minimax degeneracy in terms of `spectralCondNumber`:
`minimaxDegeneracy = 2 √κ / (κ + 1)`. -/
theorem PosDef.minimaxDegeneracy_eq_spectralCondNumber {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    hT.isHermitian.minimaxDegeneracy =
      2 * Real.sqrt hT.isHermitian.spectralCondNumber /
        (hT.isHermitian.spectralCondNumber + 1) := by
  have hκ := hT.spectralCondNumber_pos
  have hrhs : 0 ≤ 2 * Real.sqrt hT.isHermitian.spectralCondNumber /
      (hT.isHermitian.spectralCondNumber + 1) :=
    div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (by linarith)
  rw [← Real.sqrt_sq hT.minimaxDegeneracy_pos.le, ← Real.sqrt_sq hrhs,
    hT.sq_minimaxDegeneracy_eq_spectralCondNumber, div_pow, mul_pow, Real.sq_sqrt hκ.le]
  ring_nf

/-- Reciprocal-sum form `4 κ / (κ + 1) ^ 2 = 4 / (κ + 2 + κ⁻¹)` for `spectralCondNumber`. -/
theorem PosDef.four_mul_spectralCondNumber_div_sq_eq {T : Matrix ι ι 𝕜} (hT : T.PosDef) :
    4 * hT.isHermitian.spectralCondNumber / (hT.isHermitian.spectralCondNumber + 1) ^ 2 =
      4 / (hT.isHermitian.spectralCondNumber + 2 + (hT.isHermitian.spectralCondNumber)⁻¹) :=
  four_mul_div_sq_eq_inv_sum hT.spectralCondNumber_pos

/-- Reciprocal-sum form `4 κ_ψ / (κ_ψ + 1) ^ 2 = 4 / (κ_ψ + 2 + κ_ψ⁻¹)` for `tiltedCondNumber`
on `[0, π / 2)`. -/
theorem PosDef.four_mul_tiltedCondNumber_div_sq_eq {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    4 * hT.isHermitian.tiltedCondNumber ψ / (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2 =
      4 / (hT.isHermitian.tiltedCondNumber ψ + 2 + (hT.isHermitian.tiltedCondNumber ψ)⁻¹) :=
  four_mul_div_sq_eq_inv_sum (hT.tiltedCondNumber_pos hψ0 hψ1)

/-- Trigonometric expansion of `4 κ_ψ / (κ_ψ + 1) ^ 2` on `[0, π / 2)`, eliminating the
`(1 - sin ψ)` pole into `cos ψ ^ 2` over a strictly positive denominator. -/
theorem PosDef.four_mul_tiltedCondNumber_div_sq_eq_cos_sq {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    4 * hT.isHermitian.tiltedCondNumber ψ / (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2 =
      4 * hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue * Real.cos ψ ^ 2 /
        ((hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) +
          (hT.isHermitian.maxEigenvalue - hT.isHermitian.minEigenvalue) * Real.sin ψ) ^ 2 := by
  obtain ⟨hs0, hs1⟩ := sin_nonneg_and_lt_one_of_Ico hψ0 hψ1
  have hm := hT.minEigenvalue_pos
  have hle := hT.isHermitian.minEigenvalue_le_maxEigenvalue
  have hm_ne : hT.isHermitian.minEigenvalue ≠ 0 := hm.ne'
  have hs_ne : 1 - Real.sin ψ ≠ 0 := by linarith
  have hden_pos : 0 < (hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) +
      (hT.isHermitian.maxEigenvalue - hT.isHermitian.minEigenvalue) * Real.sin ψ := by
    nlinarith
  have hκ1_ne : (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (by linarith [hT.tiltedCondNumber_pos hψ0 hψ1])).ne'
  rw [div_eq_div_iff hκ1_ne (sq_pos_of_pos hden_pos).ne', Real.cos_sq' ψ,
    IsHermitian.tiltedCondNumber_def, IsHermitian.spectralCondNumber_def]
  field_simp [hm_ne, hs_ne]
  ring

/-- Antitonicity of the Bauer–Householder lower-bound ratio `4 κ_ψ / (κ_ψ + 1) ^ 2` in `ψ`
on `[0, π / 2)`. -/
theorem PosDef.tiltedCondNumber_bound_antitone {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    {ψ₁ ψ₂ : ℝ} (hψ₁ : 0 ≤ ψ₁) (h₁₂ : ψ₁ ≤ ψ₂) (hψ₂ : ψ₂ < Real.pi / 2) :
    4 * hT.isHermitian.tiltedCondNumber ψ₂ / (hT.isHermitian.tiltedCondNumber ψ₂ + 1) ^ 2 ≤
      4 * hT.isHermitian.tiltedCondNumber ψ₁ / (hT.isHermitian.tiltedCondNumber ψ₁ + 1) ^ 2 :=
  four_mul_div_add_one_sq_antitone
    (hT.one_le_tiltedCondNumber hψ₁ (h₁₂.trans_lt hψ₂))
    (hT.tiltedCondNumber_mono_on hψ₁ h₁₂ hψ₂)

/-- The Bauer–Householder lower bound `4 κ_ψ / (κ_ψ + 1) ^ 2` is at most Kantorovich's bound
`minimaxDegeneracy ^ 2` for every `ψ ∈ [0, π / 2)`. -/
theorem PosDef.tiltedCondNumber_bound_le_sq_minimaxDegeneracy {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    4 * hT.isHermitian.tiltedCondNumber ψ / (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2 ≤
      hT.isHermitian.minimaxDegeneracy ^ 2 := by
  rw [hT.sq_minimaxDegeneracy_eq_spectralCondNumber]
  simpa only [IsHermitian.tiltedCondNumber_zero] using
    hT.tiltedCondNumber_bound_antitone le_rfl hψ0 hψ1

end SpectralAndTiltedConditionNumbers

/-! ### Kantorovich Quadratic-Form Inequality -/

section KantorovichInequality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posSemidef_inner_nonneg {S : Matrix ι ι ℝ} [Nonempty ι] (hS : S.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, S.toEuclideanLin x⟫_ℝ := by
  have hm : 0 ≤ hS.isHermitian.minEigenvalue :=
    hS.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hS
  have h := hS.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
  rw [RCLike.re_to_real] at h
  exact (mul_nonneg hm (sq_nonneg _)).trans h

private lemma posDef_inner_pos {T : Matrix ι ι ℝ} (hT : T.PosDef) [Nonempty ι]
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < ⟪x, T.toEuclideanLin x⟫_ℝ := by
  have h := hT.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
  rw [RCLike.re_to_real] at h
  exact lt_of_lt_of_le
    (mul_pos hT.minEigenvalue_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))) h

private lemma spectral_sum_quadratic_and_inv {T : Matrix ι ι ℝ} (hT : T.PosDef)
    (u v : EuclideanSpace ℝ ι) :
    let b := (isSymmetric_toEuclideanLin_iff.mpr hT.isHermitian).eigenvectorBasis
      finrank_euclideanSpace
    ⟪u, T.toEuclideanLin u⟫_ℝ =
        ∑ i : Fin (Fintype.card ι), hT.isHermitian.eigenvalues₀ i * (b.repr u i) ^ 2 ∧
      ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ =
        ∑ i : Fin (Fintype.card ι), (hT.isHermitian.eigenvalues₀ i)⁻¹ * (b.repr v i) ^ 2 := by
  intro b
  set hSymm := isSymmetric_toEuclideanLin_iff.mpr hT.isHermitian
  have hSymmInv := isSymmetric_toEuclideanLin_iff.mpr hT.inv.isHermitian
  have hdet := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  have heig : ∀ i, T.toEuclideanLin (b i) = hT.isHermitian.eigenvalues₀ i • b i := fun i ↦ by
    simpa only [b, IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
      hSymm.apply_eigenvectorBasis finrank_euclideanSpace i
  have heigInv : ∀ i, T⁻¹.toEuclideanLin (b i) = (hT.isHermitian.eigenvalues₀ i)⁻¹ • b i := by
    intro i
    have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
    have hpos : 0 < hT.isHermitian.eigenvalues₀ i :=
      hT.minEigenvalue_pos.trans_le (hT.isHermitian.minEigenvalue_le_eigenvalues₀ i)
    have hid : T⁻¹.toEuclideanLin (T.toEuclideanLin (b i)) = b i := by
      apply WithLp.ofLp_injective 2
      change T⁻¹ *ᵥ (T *ᵥ (b i).ofLp) = (b i).ofLp
      rw [mulVec_mulVec, nonsing_inv_mul T hdet, one_mulVec]
    have hmul : hT.isHermitian.eigenvalues₀ i • T⁻¹.toEuclideanLin (b i) = b i := by
      simpa only [heig i, map_smul] using hid
    calc T⁻¹.toEuclideanLin (b i)
        = (hT.isHermitian.eigenvalues₀ i)⁻¹ •
            (hT.isHermitian.eigenvalues₀ i • T⁻¹.toEuclideanLin (b i)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      _ = (hT.isHermitian.eigenvalues₀ i)⁻¹ • b i := by rw [hmul]
  refine ⟨?_, ?_⟩
  · rw [← b.repr.inner_map_map u (T.toEuclideanLin u), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, b.repr_apply_apply, b.repr_apply_apply,
      ← hSymm (b i) u, heig i, inner_smul_left, conj_trivial]
    ring
  · rw [← b.repr.inner_map_map v (T⁻¹.toEuclideanLin v), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, b.repr_apply_apply, b.repr_apply_apply,
      ← hSymmInv (b i) v, heigInv i, inner_smul_left, conj_trivial]
    ring

variable [Nonempty ι]

/-- **Two-vector spectral additive inequality**: for positive-definite `T` and arbitrary vectors
`u, v`, `⟪u, T u⟫ + λ_max λ_min ⟪v, T⁻¹ v⟫` is bounded above by
`((λ_max + λ_min) / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) + ((λ_max - λ_min) / 2) * ‖u + v‖ * ‖u - v‖`. -/
theorem PosDef.add_quadratic_mul_inv_le_of_pair {T : Matrix ι ι ℝ} (hT : T.PosDef)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, T.toEuclideanLin u⟫_ℝ +
        (hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue) *
          ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ ≤
      ((hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) / 2) *
          (‖u‖ ^ 2 + ‖v‖ ^ 2) +
        ((hT.isHermitian.maxEigenvalue - hT.isHermitian.minEigenvalue) / 2) *
          (‖u + v‖ * ‖u - v‖) := by
  set M := hT.isHermitian.maxEigenvalue
  set m := hT.isHermitian.minEigenvalue
  set b := (isSymmetric_toEuclideanLin_iff.mpr hT.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  obtain ⟨hu_eq, hv_eq⟩ := spectral_sum_quadratic_and_inv hT u v
  change ⟪u, T.toEuclideanLin u⟫_ℝ =
    ∑ i : Fin (Fintype.card ι), hT.isHermitian.eigenvalues₀ i * (b.repr u i) ^ 2 at hu_eq
  change ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ =
    ∑ i : Fin (Fintype.card ι), (hT.isHermitian.eigenvalues₀ i)⁻¹ * (b.repr v i) ^ 2 at hv_eq
  rw [hu_eq, hv_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin (Fintype.card ι),
      hT.isHermitian.eigenvalues₀ i * (b.repr u i) ^ 2 +
          M * m * ((hT.isHermitian.eigenvalues₀ i)⁻¹ * (b.repr v i) ^ 2) ≤
        ((M + m) / 2) * ((b.repr u i) ^ 2 + (b.repr v i) ^ 2) +
          ((M - m) / 2) * (|b.repr (u + v) i| * |b.repr (u - v) i|) := by
    intro i
    set μ := hT.isHermitian.eigenvalues₀ i
    have hm_le : m ≤ μ := hT.isHermitian.minEigenvalue_le_eigenvalues₀ i
    have hμ_le : μ ≤ M := hT.isHermitian.eigenvalues₀_le_maxEigenvalue i
    have hμ_pos : 0 < μ := lt_of_lt_of_le hT.minEigenvalue_pos hm_le
    have hrec : M * m * μ⁻¹ ≤ M + m - μ := by
      rw [mul_inv_le_iff₀ hμ_pos]
      nlinarith [mul_nonneg (sub_nonneg.mpr hμ_le) (sub_nonneg.mpr hm_le)]
    have hv_step : M * m * (μ⁻¹ * (b.repr v i) ^ 2) ≤ (M + m - μ) * (b.repr v i) ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hrec (sq_nonneg _)
    have hsplit : μ * (b.repr u i) ^ 2 + (M + m - μ) * (b.repr v i) ^ 2 =
        ((M + m) / 2) * ((b.repr u i) ^ 2 + (b.repr v i) ^ 2) +
          (μ - (M + m) / 2) * ((b.repr u i) ^ 2 - (b.repr v i) ^ 2) := by ring
    have habs_μ : |μ - (M + m) / 2| ≤ (M - m) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs_uv : |(b.repr u i) ^ 2 - (b.repr v i) ^ 2| =
        |b.repr (u + v) i| * |b.repr (u - v) i| := by
      rw [map_add, map_sub, PiLp.add_apply, PiLp.sub_apply, ← abs_mul]
      congr 1
      ring
    have hprod : (μ - (M + m) / 2) * ((b.repr u i) ^ 2 - (b.repr v i) ^ 2) ≤
        ((M - m) / 2) * (|b.repr (u + v) i| * |b.repr (u - v) i|) := by
      calc (μ - (M + m) / 2) * ((b.repr u i) ^ 2 - (b.repr v i) ^ 2)
          ≤ |(μ - (M + m) / 2) * ((b.repr u i) ^ 2 - (b.repr v i) ^ 2)| := le_abs_self _
        _ = |μ - (M + m) / 2| * |(b.repr u i) ^ 2 - (b.repr v i) ^ 2| := abs_mul _ _
        _ = |μ - (M + m) / 2| * (|b.repr (u + v) i| * |b.repr (u - v) i|) := by rw [habs_uv]
        _ ≤ ((M - m) / 2) * (|b.repr (u + v) i| * |b.repr (u - v) i|) :=
          mul_le_mul_of_nonneg_right habs_μ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
  have hnorm_sq : ∀ w : EuclideanSpace ℝ ι,
      ∑ i : Fin (Fintype.card ι), (b.repr w i) ^ 2 = ‖w‖ ^ 2 := fun w ↦ by
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  have hrhs : ∑ i : Fin (Fintype.card ι),
      (((M + m) / 2) * ((b.repr u i) ^ 2 + (b.repr v i) ^ 2) +
        ((M - m) / 2) * (|b.repr (u + v) i| * |b.repr (u - v) i|)) =
      ((M + m) / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) +
        ((M - m) / 2) * ∑ i : Fin (Fintype.card ι),
          |b.repr (u + v) i| * |b.repr (u - v) i| := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      hnorm_sq u, hnorm_sq v]
  rw [hrhs] at hsum_le
  set w₁ : EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    WithLp.toLp 2 fun i ↦ |b.repr (u + v) i|
  set w₂ : EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    WithLp.toLp 2 fun i ↦ |b.repr (u - v) i|
  have hw₁ : ‖w₁‖ = ‖u + v‖ := by
    have hsq : ‖w₁‖ ^ 2 = ‖u + v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← hnorm_sq (u + v)]
      simp [w₁, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hw₂ : ‖w₂‖ = ‖u - v‖ := by
    have hsq : ‖w₂‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← hnorm_sq (u - v)]
      simp [w₂, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hcs : ∑ i : Fin (Fintype.card ι), |b.repr (u + v) i| * |b.repr (u - v) i| ≤
      ‖u + v‖ * ‖u - v‖ := by
    have hinner : ⟪w₁, w₂⟫_ℝ =
        ∑ i : Fin (Fintype.card ι), |b.repr (u + v) i| * |b.repr (u - v) i| := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w₁, w₂, mul_comm]
    rw [← hinner, ← hw₁, ← hw₂]
    exact real_inner_le_norm w₁ w₂
  have hMm : 0 ≤ (M - m) / 2 := by linarith [hT.isHermitian.minEigenvalue_le_maxEigenvalue]
  linarith [mul_le_mul_of_nonneg_left hcs hMm]

/-- **Single-vector spectral additive inequality**: for positive-definite `T` and every `x`,
`⟪x, T x⟫ + λ_max(T) λ_min(T) ⟪x, T⁻¹ x⟫ ≤ (λ_max(T) + λ_min(T)) * ‖x‖ ^ 2`. -/
theorem PosDef.add_quadratic_mul_inv_le {T : Matrix ι ι ℝ} (hT : T.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, T.toEuclideanLin x⟫_ℝ +
        (hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue) *
          ⟪x, T⁻¹.toEuclideanLin x⟫_ℝ ≤
      (hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) * ‖x‖ ^ 2 := by
  have h := hT.add_quadratic_mul_inv_le_of_pair x x
  rw [sub_self, norm_zero, mul_zero, mul_zero, add_zero] at h
  linarith

/-- **Kantorovich inequality (multiplicative form)**: valid for all `x : EuclideanSpace ℝ ι`
without nonzero side conditions. -/
theorem PosDef.kantorovich_mul_le {T : Matrix ι ι ℝ} (hT : T.PosDef)
    (x : EuclideanSpace ℝ ι) :
    4 * hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue *
        (⟪x, T.toEuclideanLin x⟫_ℝ * ⟪x, T⁻¹.toEuclideanLin x⟫_ℝ) ≤
      (hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) ^ 2 * ‖x‖ ^ 4 := by
  set a := ⟪x, T.toEuclideanLin x⟫_ℝ
  set b := (hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue) *
    ⟪x, T⁻¹.toEuclideanLin x⟫_ℝ
  have ha : 0 ≤ a := posSemidef_inner_nonneg hT.posSemidef x
  have hb : 0 ≤ b := mul_nonneg
    (mul_nonneg (hT.minEigenvalue_pos.trans_le hT.isHermitian.minEigenvalue_le_maxEigenvalue).le
      hT.minEigenvalue_pos.le)
    (posSemidef_inner_nonneg hT.inv.posSemidef x)
  have hsum := hT.add_quadratic_mul_inv_le x
  have hamgm : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hsq : (a + b) ^ 2 ≤
      ((hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) * ‖x‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg ha hb) hsum 2
  calc 4 * hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue *
          (⟪x, T.toEuclideanLin x⟫_ℝ * ⟪x, T⁻¹.toEuclideanLin x⟫_ℝ)
      = 4 * a * b := by ring
    _ ≤ (a + b) ^ 2 := hamgm
    _ ≤ ((hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) * ‖x‖ ^ 2) ^ 2 := hsq
    _ = (hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) ^ 2 * ‖x‖ ^ 4 := by ring

/-- **Kantorovich inequality (quotient form)**: for every nonzero `x : EuclideanSpace ℝ ι`,
`4 λ_max(T) λ_min(T) / (λ_max(T) + λ_min(T)) ^ 2 ≤ ‖x‖ ^ 4 / (⟪x, T x⟫ * ⟪x, T⁻¹ x⟫)`. -/
theorem PosDef.kantorovich_inequality {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    4 * hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue /
        (hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) ^ 2 ≤
      ‖x‖ ^ 4 / (⟪x, T.toEuclideanLin x⟫_ℝ * ⟪x, T⁻¹.toEuclideanLin x⟫_ℝ) := by
  have hm := hT.minEigenvalue_pos
  have hM := hm.trans_le hT.isHermitian.minEigenvalue_le_maxEigenvalue
  have hden₁ : 0 < (hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) ^ 2 :=
    sq_pos_of_pos (by linarith)
  have hden₂ : 0 < ⟪x, T.toEuclideanLin x⟫_ℝ * ⟪x, T⁻¹.toEuclideanLin x⟫_ℝ :=
    mul_pos (posDef_inner_pos hT hx) (posDef_inner_pos hT.inv hx)
  rw [div_le_div_iff₀ hden₁ hden₂]
  linarith [hT.kantorovich_mul_le x]

/-- **Kantorovich inequality (`dotProduct` form)**: for every nonzero `v : ι → ℝ`,
`(v ⬝ᵥ v) ^ 2 / ((v ⬝ᵥ T *ᵥ v) * (v ⬝ᵥ T⁻¹ *ᵥ v))` is bounded below by
`4 λ_max(T) λ_min(T) / (λ_max(T) + λ_min(T)) ^ 2`. -/
theorem PosDef.kantorovich_dotProduct_inequality {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {v : ι → ℝ} (hv : v ≠ 0) :
    4 * hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue /
        (hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) ^ 2 ≤
      (v ⬝ᵥ v) ^ 2 / ((v ⬝ᵥ T *ᵥ v) * (v ⬝ᵥ T⁻¹ *ᵥ v)) := by
  set x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h0 ↦ hv (congrArg (WithLp.ofLp (p := 2)) h0)
  have hnorm : ‖x‖ ^ 4 = (v ⬝ᵥ v) ^ 2 := by
    have hsq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, dotProduct, Real.norm_eq_abs, sq]
    calc ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
      _ = (v ⬝ᵥ v) ^ 2 := by rw [hsq]
  have hT_inner : ⟪x, T.toEuclideanLin x⟫_ℝ = v ⬝ᵥ T *ᵥ v := inner_toEuclideanCLM T x x
  have hTinv_inner : ⟪x, T⁻¹.toEuclideanLin x⟫_ℝ = v ⬝ᵥ T⁻¹ *ᵥ v := inner_toEuclideanCLM T⁻¹ x x
  simpa only [hnorm, hT_inner, hTinv_inner] using hT.kantorovich_inequality hx

end KantorovichInequality

/-! ### Bauer–Householder Inequality -/

section BauerHouseholderInequality

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Bauer–Householder inequality (multiplicative cosine form)**: valid on the full closed acute
interval `0 ≤ ψ ≤ π / 2` for nonzero vectors `p, q` satisfying `cos ψ ≤ ⟪p, q⟫ / (‖p‖ * ‖q‖)`. -/
theorem PosDef.bauer_householder_cos_mul_le {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {p q : EuclideanSpace ℝ ι} (hp : p ≠ 0) (hq : q ≠ 0)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 2)
    (hcos : Real.cos ψ ≤ ⟪p, q⟫_ℝ / (‖p‖ * ‖q‖)) :
    4 * hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue * Real.cos ψ ^ 2 *
        (⟪p, T.toEuclideanLin p⟫_ℝ * ⟪q, T⁻¹.toEuclideanLin q⟫_ℝ) ≤
      ((hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) +
          (hT.isHermitian.maxEigenvalue - hT.isHermitian.minEigenvalue) * Real.sin ψ) ^ 2 *
        ⟪p, q⟫_ℝ ^ 2 := by
  set M := hT.isHermitian.maxEigenvalue
  set m := hT.isHermitian.minEigenvalue
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  set u : EuclideanSpace ℝ ι := ‖p‖⁻¹ • p
  set v : EuclideanSpace ℝ ι := ‖q‖⁻¹ • q
  have hu_norm : ‖u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
    inv_mul_cancel₀ hp_pos.ne']
  have hv_norm : ‖v‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le),
    inv_mul_cancel₀ hq_pos.ne']
  have huv_inner : ⟪u, v⟫_ℝ = ⟪p, q⟫_ℝ / (‖p‖ * ‖q‖) := by
    rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hcos_nonneg : 0 ≤ Real.cos ψ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψ1⟩
  have hsin_nonneg : 0 ≤ Real.sin ψ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos])
  have hc_ge : Real.cos ψ ≤ ⟪u, v⟫_ℝ := huv_inner ▸ hcos
  have hc_le_one : ⟪u, v⟫_ℝ ≤ 1 := by
    simpa only [hu_norm, hv_norm, mul_one] using real_inner_le_norm u v
  have hcos_sq_le : Real.cos ψ ^ 2 ≤ ⟪u, v⟫_ℝ ^ 2 := pow_le_pow_left₀ hcos_nonneg hc_ge 2
  have hprod_norm : ‖u + v‖ * ‖u - v‖ ≤ 2 * Real.sin ψ := by
    have hadd : ‖u + v‖ ^ 2 = 2 * (1 + ⟪u, v⟫_ℝ) := by
      rw [norm_add_sq_real, hu_norm, hv_norm]; ring
    have hsub : ‖u - v‖ ^ 2 = 2 * (1 - ⟪u, v⟫_ℝ) := by
      rw [norm_sub_sq_real, hu_norm, hv_norm]; ring
    have hsq_le : (‖u + v‖ * ‖u - v‖) ^ 2 ≤ (2 * Real.sin ψ) ^ 2 := by
      calc (‖u + v‖ * ‖u - v‖) ^ 2
          = ‖u + v‖ ^ 2 * ‖u - v‖ ^ 2 := mul_pow _ _ 2
        _ = 4 * (1 - ⟪u, v⟫_ℝ ^ 2) := by rw [hadd, hsub]; ring
        _ ≤ 4 * (1 - Real.cos ψ ^ 2) := by linarith
        _ = (2 * Real.sin ψ) ^ 2 := by rw [← Real.sin_sq]; ring
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg zero_le_two hsin_nonneg)).mp hsq_le
  have hpair := hT.add_quadratic_mul_inv_le_of_pair u v
  rw [hu_norm, hv_norm] at hpair
  have hMm : 0 ≤ (M - m) / 2 := by linarith [hT.isHermitian.minEigenvalue_le_maxEigenvalue]
  have hsum_le : ⟪u, T.toEuclideanLin u⟫_ℝ + (M * m) * ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ ≤
      (M + m) + (M - m) * Real.sin ψ := by
    linarith [mul_le_mul_of_nonneg_left hprod_norm hMm]
  set a := ⟪u, T.toEuclideanLin u⟫_ℝ
  set b := (M * m) * ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ
  have ha : 0 ≤ a := posSemidef_inner_nonneg hT.posSemidef u
  have hb : 0 ≤ b := mul_nonneg
    (mul_nonneg (hT.minEigenvalue_pos.trans_le hT.isHermitian.minEigenvalue_le_maxEigenvalue).le
      hT.minEigenvalue_pos.le)
    (posSemidef_inner_nonneg hT.inv.posSemidef v)
  have hamgm : 4 * M * m * (a * ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ) ≤
      ((M + m) + (M - m) * Real.sin ψ) ^ 2 := by
    calc 4 * M * m * (a * ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ)
        = 4 * a * b := by ring
      _ ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
      _ ≤ ((M + m) + (M - m) * Real.sin ψ) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg ha hb) hsum_le 2
  have hunit : 4 * M * m * Real.cos ψ ^ 2 * (a * ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ) ≤
      ((M + m) + (M - m) * Real.sin ψ) ^ 2 * ⟪u, v⟫_ℝ ^ 2 := by
    calc 4 * M * m * Real.cos ψ ^ 2 * (a * ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ)
        = (4 * M * m * (a * ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ)) * Real.cos ψ ^ 2 := by ring
      _ ≤ ((M + m) + (M - m) * Real.sin ψ) ^ 2 * ⟪u, v⟫_ℝ ^ 2 :=
        mul_le_mul hamgm hcos_sq_le (sq_nonneg _) (sq_nonneg _)
  have hp_scale : ‖p‖ ^ 2 * a = ⟪p, T.toEuclideanLin p⟫_ℝ := by
    simp only [a, u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    field_simp [hp_pos.ne']
  have hq_scale : ‖q‖ ^ 2 * ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ = ⟪q, T⁻¹.toEuclideanLin q⟫_ℝ := by
    simp only [v, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    field_simp [hq_pos.ne']
  have huv_scale : ‖p‖ ^ 2 * ‖q‖ ^ 2 * ⟪u, v⟫_ℝ ^ 2 = ⟪p, q⟫_ℝ ^ 2 := by
    rw [huv_inner]; field_simp [hp_pos.ne', hq_pos.ne']
  have hscaled := mul_le_mul_of_nonneg_left hunit
    (mul_nonneg (sq_nonneg ‖p‖) (sq_nonneg ‖q‖))
  calc 4 * M * m * Real.cos ψ ^ 2 * (⟪p, T.toEuclideanLin p⟫_ℝ * ⟪q, T⁻¹.toEuclideanLin q⟫_ℝ)
      = (‖p‖ ^ 2 * ‖q‖ ^ 2) *
          (4 * M * m * Real.cos ψ ^ 2 * (a * ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ)) := by
        rw [← hp_scale, ← hq_scale]; ring
    _ ≤ (‖p‖ ^ 2 * ‖q‖ ^ 2) * (((M + m) + (M - m) * Real.sin ψ) ^ 2 * ⟪u, v⟫_ℝ ^ 2) := hscaled
    _ = ((M + m) + (M - m) * Real.sin ψ) ^ 2 * ⟪p, q⟫_ℝ ^ 2 := by
      rw [← huv_scale]; ring

/-- **Bauer–Householder inequality (smooth trigonometric form)**: valid on the entire closed
interval `0 ≤ ψ ≤ π / 2` without singularity at `ψ = π / 2`. -/
theorem PosDef.bauer_householder_cos_inequality {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {p q : EuclideanSpace ℝ ι} (hp : p ≠ 0) (hq : q ≠ 0)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 2)
    (hcos : Real.cos ψ ≤ ⟪p, q⟫_ℝ / (‖p‖ * ‖q‖)) :
    4 * hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue * Real.cos ψ ^ 2 /
        ((hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) +
          (hT.isHermitian.maxEigenvalue - hT.isHermitian.minEigenvalue) * Real.sin ψ) ^ 2 ≤
      ⟪p, q⟫_ℝ ^ 2 / (⟪p, T.toEuclideanLin p⟫_ℝ * ⟪q, T⁻¹.toEuclideanLin q⟫_ℝ) := by
  have hm := hT.minEigenvalue_pos
  have hle := hT.isHermitian.minEigenvalue_le_maxEigenvalue
  have hsin : 0 ≤ Real.sin ψ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos])
  have hden₁ : 0 < ((hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) +
      (hT.isHermitian.maxEigenvalue - hT.isHermitian.minEigenvalue) * Real.sin ψ) ^ 2 :=
    sq_pos_of_pos (by nlinarith)
  have hden₂ : 0 < ⟪p, T.toEuclideanLin p⟫_ℝ * ⟪q, T⁻¹.toEuclideanLin q⟫_ℝ :=
    mul_pos (posDef_inner_pos hT hp) (posDef_inner_pos hT.inv hq)
  rw [div_le_div_iff₀ hden₁ hden₂]
  linarith [hT.bauer_householder_cos_mul_le hp hq hψ0 hψ1 hcos]

/-- **Bauer–Householder inequality (`tiltedCondNumber` form)**: for `0 ≤ ψ < π / 2` and nonzero
`p, q` with `cos ψ ≤ ⟪p, q⟫ / (‖p‖ * ‖q‖)`,
`4 κ_ψ / (κ_ψ + 1) ^ 2 ≤ ⟪p, q⟫ ^ 2 / (⟪p, T p⟫ * ⟪q, T⁻¹ q⟫)`. -/
theorem PosDef.bauer_householder_inequality {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {p q : EuclideanSpace ℝ ι} (hp : p ≠ 0) (hq : q ≠ 0)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2)
    (hcos : Real.cos ψ ≤ ⟪p, q⟫_ℝ / (‖p‖ * ‖q‖)) :
    4 * hT.isHermitian.tiltedCondNumber ψ / (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2 ≤
      ⟪p, q⟫_ℝ ^ 2 / (⟪p, T.toEuclideanLin p⟫_ℝ * ⟪q, T⁻¹.toEuclideanLin q⟫_ℝ) := by
  rw [hT.four_mul_tiltedCondNumber_div_sq_eq_cos_sq hψ0 hψ1]
  exact hT.bauer_householder_cos_inequality hp hq hψ0 hψ1.le hcos

/-- **Bauer–Householder inequality (reciprocal-sum form)**: for `0 ≤ ψ < π / 2` and nonzero
`p, q` with `cos ψ ≤ ⟪p, q⟫ / (‖p‖ * ‖q‖)`,
`4 / (κ_ψ + 2 + κ_ψ⁻¹) ≤ ⟪p, q⟫ ^ 2 / (⟪p, T p⟫ * ⟪q, T⁻¹ q⟫)`. -/
theorem PosDef.bauer_householder_inv_sum_inequality {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {p q : EuclideanSpace ℝ ι} (hp : p ≠ 0) (hq : q ≠ 0)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2)
    (hcos : Real.cos ψ ≤ ⟪p, q⟫_ℝ / (‖p‖ * ‖q‖)) :
    4 / (hT.isHermitian.tiltedCondNumber ψ + 2 + (hT.isHermitian.tiltedCondNumber ψ)⁻¹) ≤
      ⟪p, q⟫_ℝ ^ 2 / (⟪p, T.toEuclideanLin p⟫_ℝ * ⟪q, T⁻¹.toEuclideanLin q⟫_ℝ) := by
  rw [← hT.four_mul_tiltedCondNumber_div_sq_eq hψ0 hψ1]
  exact hT.bauer_householder_inequality hp hq hψ0 hψ1 hcos

/-- **Bauer–Householder inequality under Euclidean angle bound**: if `angle p q ≤ ψ < π / 2` for
nonzero `p, q`, then `4 κ_ψ / (κ_ψ + 1) ^ 2 ≤ ⟪p, q⟫ ^ 2 / (⟪p, T p⟫ * ⟪q, T⁻¹ q⟫)`. -/
theorem PosDef.bauer_householder_inequality_of_angle_le {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {p q : EuclideanSpace ℝ ι} (hp : p ≠ 0) (hq : q ≠ 0)
    {ψ : ℝ} (hψ1 : ψ < Real.pi / 2) (hangle : InnerProductGeometry.angle p q ≤ ψ) :
    4 * hT.isHermitian.tiltedCondNumber ψ / (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2 ≤
      ⟪p, q⟫_ℝ ^ 2 / (⟪p, T.toEuclideanLin p⟫_ℝ * ⟪q, T⁻¹.toEuclideanLin q⟫_ℝ) := by
  have h0 : 0 ≤ InnerProductGeometry.angle p q := InnerProductGeometry.angle_nonneg p q
  have hψ0 : 0 ≤ ψ := h0.trans hangle
  have hcos : Real.cos ψ ≤ ⟪p, q⟫_ℝ / (‖p‖ * ‖q‖) := by
    rw [← InnerProductGeometry.cos_angle]
    exact Real.antitoneOn_cos
      ⟨h0, (hangle.trans hψ1.le).trans (by linarith [Real.pi_pos])⟩
      ⟨hψ0, hψ1.le.trans (by linarith [Real.pi_pos])⟩ hangle
  exact hT.bauer_householder_inequality hp hq hψ0 hψ1 hcos

/-- **Bauer–Householder inequality (`dotProduct` form)**: for nonzero `u, v : ι → ℝ` and
`0 ≤ ψ < π / 2` with `cos ψ ≤ (u ⬝ᵥ v) / (√(u ⬝ᵥ u) * √(v ⬝ᵥ v))`,
`4 κ_ψ / (κ_ψ + 1) ^ 2 ≤ (u ⬝ᵥ v) ^ 2 / ((u ⬝ᵥ T *ᵥ u) * (v ⬝ᵥ T⁻¹ *ᵥ v))`. -/
theorem PosDef.bauer_householder_dotProduct_inequality {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2)
    (hcos : Real.cos ψ ≤ (u ⬝ᵥ v) / (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v))) :
    4 * hT.isHermitian.tiltedCondNumber ψ / (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2 ≤
      (u ⬝ᵥ v) ^ 2 / ((u ⬝ᵥ T *ᵥ u) * (v ⬝ᵥ T⁻¹ *ᵥ v)) := by
  set p : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  set q : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hp : p ≠ 0 := fun h0 ↦ hu (congrArg (WithLp.ofLp (p := 2)) h0)
  have hq : q ≠ 0 := fun h0 ↦ hv (congrArg (WithLp.ofLp (p := 2)) h0)
  have hp_norm : ‖p‖ = Real.sqrt (u ⬝ᵥ u) := by
    rw [← Real.sqrt_sq (norm_nonneg p), EuclideanSpace.norm_sq_eq]
    simp [p, dotProduct, Real.norm_eq_abs, sq]
  have hq_norm : ‖q‖ = Real.sqrt (v ⬝ᵥ v) := by
    rw [← Real.sqrt_sq (norm_nonneg q), EuclideanSpace.norm_sq_eq]
    simp [q, dotProduct, Real.norm_eq_abs, sq]
  have hpq_inner : ⟪p, q⟫_ℝ = u ⬝ᵥ v := by
    rw [PiLp.inner_apply]; simp [p, q, dotProduct, mul_comm]
  have hp_T : ⟪p, T.toEuclideanLin p⟫_ℝ = u ⬝ᵥ T *ᵥ u := inner_toEuclideanCLM T p p
  have hq_Tinv : ⟪q, T⁻¹.toEuclideanLin q⟫_ℝ = v ⬝ᵥ T⁻¹ *ᵥ v := inner_toEuclideanCLM T⁻¹ q q
  simpa only [hpq_inner, hp_T, hq_Tinv] using
    hT.bauer_householder_inequality hp hq hψ0 hψ1
      (by simpa only [hpq_inner, hp_norm, hq_norm] using hcos)

end BauerHouseholderInequality

/-! ### Positive-Definite Inverse Angle Bounds and Eigenvector Attainment -/

section InverseAngleReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric square-root whitening identity `CFC.sqrt T⁻¹ * T * CFC.sqrt T⁻¹ = 1` for real
positive-definite `T`. -/
theorem PosDef.sqrt_inv_mul_self_mul_sqrt_inv {T : Matrix ι ι ℝ} (hT : T.PosDef) :
    CFC.sqrt T⁻¹ * T * CFC.sqrt T⁻¹ = 1 := by
  have hsq : CFC.sqrt T⁻¹ * CFC.sqrt T⁻¹ = T⁻¹ :=
    CFC.sqrt_mul_sqrt_self T⁻¹ hT.inv.posSemidef.nonneg
  have hdetT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  have hdetTinv : IsUnit T⁻¹.det := (Matrix.isUnit_iff_isUnit_det T⁻¹).mp hT.inv.isUnit
  have hdetS : IsUnit (CFC.sqrt T⁻¹).det := by
    rw [← hsq, det_mul] at hdetTinv
    exact isUnit_of_mul_isUnit_left hdetTinv
  calc CFC.sqrt T⁻¹ * T * CFC.sqrt T⁻¹
      = (CFC.sqrt T⁻¹ * T * CFC.sqrt T⁻¹) * (CFC.sqrt T⁻¹ * (CFC.sqrt T⁻¹)⁻¹) := by
          rw [mul_nonsing_inv _ hdetS, Matrix.mul_one]
    _ = CFC.sqrt T⁻¹ * (T * (CFC.sqrt T⁻¹ * CFC.sqrt T⁻¹)) * (CFC.sqrt T⁻¹)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = CFC.sqrt T⁻¹ * (CFC.sqrt T⁻¹)⁻¹ := by
          rw [hsq, mul_nonsing_inv T hdetT, Matrix.mul_one]
    _ = 1 := mul_nonsing_inv _ hdetS

private lemma sqrt_inv_quad_identities {T : Matrix ι ι ℝ} (hT : T.PosDef)
    (α z : EuclideanSpace ℝ ι) :
    let x := (CFC.sqrt T⁻¹).toEuclideanLin α
    let y := (CFC.sqrt T⁻¹).toEuclideanLin z
    ⟪α, T⁻¹.toEuclideanLin z⟫_ℝ = ⟪x, y⟫_ℝ ∧
      ⟪x, T.toEuclideanLin x⟫_ℝ = ‖α‖ ^ 2 ∧
      ⟪y, T⁻¹.toEuclideanLin y⟫_ℝ = ‖T⁻¹.toEuclideanLin z‖ ^ 2 := by
  intro x y
  have hS_herm : (CFC.sqrt T⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T⁻¹)).isHermitian
  have hS_symm := isSymmetric_toEuclideanLin_iff.mpr hS_herm
  have hTinv_symm := isSymmetric_toEuclideanLin_iff.mpr hT.inv.isHermitian
  have hsq : CFC.sqrt T⁻¹ * CFC.sqrt T⁻¹ = T⁻¹ :=
    CFC.sqrt_mul_sqrt_self T⁻¹ hT.inv.posSemidef.nonneg
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← hsq]
    have hcomp : (CFC.sqrt T⁻¹ * CFC.sqrt T⁻¹).toEuclideanLin z =
        (CFC.sqrt T⁻¹).toEuclideanLin y := by
      simp only [y, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp]
    exact (hS_symm α y).symm
  · have h := inner_toEuclideanCLM_sqrt_toEuclideanLin T⁻¹ T α
    rw [← ContinuousLinearMap.coe_coe, coe_toEuclideanCLM_eq_toEuclideanLin] at h
    change ⟪x, T.toEuclideanLin x⟫_ℝ =
      ⟪α, (CFC.sqrt T⁻¹ * T * CFC.sqrt T⁻¹).toEuclideanLin α⟫_ℝ at h
    rw [h, hT.sqrt_inv_mul_self_mul_sqrt_inv]
    have hone : (1 : Matrix ι ι ℝ).toEuclideanLin α = α := by
      apply WithLp.ofLp_injective 2
      exact one_mulVec α.ofLp
    rw [hone, real_inner_self_eq_norm_sq]
  · have h := inner_toEuclideanCLM_sqrt_toEuclideanLin T⁻¹ T⁻¹ z
    rw [← ContinuousLinearMap.coe_coe, coe_toEuclideanCLM_eq_toEuclideanLin] at h
    change ⟪y, T⁻¹.toEuclideanLin y⟫_ℝ =
      ⟪z, (CFC.sqrt T⁻¹ * T⁻¹ * CFC.sqrt T⁻¹).toEuclideanLin z⟫_ℝ at h
    have hmul : CFC.sqrt T⁻¹ * T⁻¹ * CFC.sqrt T⁻¹ = T⁻¹ * T⁻¹ :=
      calc CFC.sqrt T⁻¹ * T⁻¹ * CFC.sqrt T⁻¹
          = CFC.sqrt T⁻¹ * (CFC.sqrt T⁻¹ * CFC.sqrt T⁻¹) * CFC.sqrt T⁻¹ := by rw [hsq]
        _ = (CFC.sqrt T⁻¹ * CFC.sqrt T⁻¹) * (CFC.sqrt T⁻¹ * CFC.sqrt T⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = T⁻¹ * T⁻¹ := by rw [hsq]
    have hcomp : (T⁻¹ * T⁻¹).toEuclideanLin z =
        T⁻¹.toEuclideanLin (T⁻¹.toEuclideanLin z) := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [h, hmul, hcomp, ← hTinv_symm z (T⁻¹.toEuclideanLin z), real_inner_self_eq_norm_sq]

private lemma sqrt_inv_apply_ne_zero {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) :
    (CFC.sqrt T⁻¹).toEuclideanLin α ≠ 0 := by
  intro hx0
  obtain ⟨_, hx_norm, _⟩ := sqrt_inv_quad_identities hT α α
  change ⟪(CFC.sqrt T⁻¹).toEuclideanLin α,
    T.toEuclideanLin ((CFC.sqrt T⁻¹).toEuclideanLin α)⟫_ℝ = ‖α‖ ^ 2 at hx_norm
  rw [hx0, map_zero, inner_zero_left] at hx_norm
  exact hα (norm_eq_zero.mp (sq_eq_zero_iff.mp hx_norm.symm))

/-- **Symmetric square-root two-vector angle identity**: for positive-definite `T`, the Euclidean
angle cosine between `α` and `T⁻¹ z` equals `⟪x, y⟫ / √(⟪x, T x⟫ * ⟪y, T⁻¹ y⟫)` with
`x = CFC.sqrt T⁻¹ α` and `y = CFC.sqrt T⁻¹ z`. -/
theorem PosDef.cos_angle_toEuclideanLin_inv_pair_eq_sqrt_ratio {T : Matrix ι ι ℝ} (hT : T.PosDef)
    (α z : EuclideanSpace ℝ ι) :
    Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin z)) =
      ⟪(CFC.sqrt T⁻¹).toEuclideanLin α, (CFC.sqrt T⁻¹).toEuclideanLin z⟫_ℝ /
        Real.sqrt (⟪(CFC.sqrt T⁻¹).toEuclideanLin α,
            T.toEuclideanLin ((CFC.sqrt T⁻¹).toEuclideanLin α)⟫_ℝ *
          ⟪(CFC.sqrt T⁻¹).toEuclideanLin z,
            T⁻¹.toEuclideanLin ((CFC.sqrt T⁻¹).toEuclideanLin z)⟫_ℝ) := by
  obtain ⟨hinner, hx_norm, hy_norm⟩ := sqrt_inv_quad_identities hT α z
  rw [InnerProductGeometry.cos_angle, hinner, hx_norm, hy_norm,
    Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **Symmetric square-root single-vector angle identity**: for positive-definite `T`,
`cos (angle α (T⁻¹ α)) = ‖x‖ ^ 2 / √(⟪x, T x⟫ * ⟪x, T⁻¹ x⟫)` where `x = CFC.sqrt T⁻¹ α`. -/
theorem PosDef.cos_angle_toEuclideanLin_inv_eq_sqrt_ratio {T : Matrix ι ι ℝ} (hT : T.PosDef)
    (α : EuclideanSpace ℝ ι) :
    Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin α)) =
      ‖(CFC.sqrt T⁻¹).toEuclideanLin α‖ ^ 2 /
        Real.sqrt (⟪(CFC.sqrt T⁻¹).toEuclideanLin α,
            T.toEuclideanLin ((CFC.sqrt T⁻¹).toEuclideanLin α)⟫_ℝ *
          ⟪(CFC.sqrt T⁻¹).toEuclideanLin α,
            T⁻¹.toEuclideanLin ((CFC.sqrt T⁻¹).toEuclideanLin α)⟫_ℝ) := by
  rw [hT.cos_angle_toEuclideanLin_inv_pair_eq_sqrt_ratio α α, real_inner_self_eq_norm_sq]

end InverseAngleReduction

section OrthLincombHelpers

variable {ι : Type*} [Fintype ι]

private lemma norm_sq_orth_lincomb {q₁ qₙ : EuclideanSpace ℝ ι}
    (hq₁ : ‖q₁‖ = 1) (hqₙ : ‖qₙ‖ = 1) (horth : ⟪q₁, qₙ⟫_ℝ = 0) (a b : ℝ) :
    ‖a • q₁ + b • qₙ‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hq₁, hqₙ, inner_smul_left, inner_smul_right,
    conj_trivial, horth]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_orth_lincomb {q₁ qₙ : EuclideanSpace ℝ ι}
    (hq₁ : ‖q₁‖ = 1) (hqₙ : ‖qₙ‖ = 1) (horth : ⟪q₁, qₙ⟫_ℝ = 0) (a b c d : ℝ) :
    ⟪a • q₁ + b • qₙ, c • q₁ + d • qₙ⟫_ℝ = a * c + b * d := by
  have h11 : ⟪q₁, q₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hq₁, one_pow]
  have hnn : ⟪qₙ, qₙ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hqₙ, one_pow]
  have hn1 : ⟪qₙ, q₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    h11, hnn, horth, hn1]
  ring

end OrthLincombHelpers

section InverseAngleBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Kantorovich squared cosine lower bound**: for nonzero `α : EuclideanSpace ℝ ι`,
`minimaxDegeneracy ^ 2 ≤ cos (angle α (T⁻¹ α)) ^ 2`. -/
theorem PosDef.cos_sq_angle_toEuclideanLin_inv {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) :
    hT.isHermitian.minimaxDegeneracy ^ 2 ≤
      Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin α)) ^ 2 := by
  set x := (CFC.sqrt T⁻¹).toEuclideanLin α
  have hx : x ≠ 0 := sqrt_inv_apply_ne_zero hT hα
  have hprod_pos : 0 < ⟪x, T.toEuclideanLin x⟫_ℝ * ⟪x, T⁻¹.toEuclideanLin x⟫_ℝ :=
    mul_pos (posDef_inner_pos hT hx) (posDef_inner_pos hT.inv hx)
  rw [hT.cos_angle_toEuclideanLin_inv_eq_sqrt_ratio α, div_pow, ← pow_mul,
    Real.sq_sqrt hprod_pos.le, hT.sq_minimaxDegeneracy_eq]
  exact hT.kantorovich_inequality hx

/-- **Kantorovich cosine lower bound**: for nonzero `α : EuclideanSpace ℝ ι`,
`minimaxDegeneracy ≤ cos (angle α (T⁻¹ α))`. -/
theorem PosDef.minimaxDegeneracy_le_cos_angle_toEuclideanLin_inv {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) :
    hT.isHermitian.minimaxDegeneracy ≤
      Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin α)) := by
  have hcos_nonneg : 0 ≤ Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin α)) := by
    rw [hT.cos_angle_toEuclideanLin_inv_eq_sqrt_ratio α]
    exact div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  exact (sq_le_sq₀ hT.minimaxDegeneracy_pos.le hcos_nonneg).mp
    (hT.cos_sq_angle_toEuclideanLin_inv hα)

/-- **Bauer–Householder squared cosine lower bound for `T⁻¹`**: for nonzero `α, z` whose
`CFC.sqrt T⁻¹`-whitened images have inner-product cosine at least `cos ψ` (`0 ≤ ψ < π / 2`),
`4 κ_ψ / (κ_ψ + 1) ^ 2 ≤ cos (angle α (T⁻¹ z)) ^ 2`. -/
theorem PosDef.cos_sq_angle_toEuclideanLin_inv_of_cos_le {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {α z : EuclideanSpace ℝ ι} (hα : α ≠ 0) (hz : z ≠ 0)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2)
    (hxy : Real.cos ψ ≤
      ⟪(CFC.sqrt T⁻¹).toEuclideanLin α, (CFC.sqrt T⁻¹).toEuclideanLin z⟫_ℝ /
        (‖(CFC.sqrt T⁻¹).toEuclideanLin α‖ * ‖(CFC.sqrt T⁻¹).toEuclideanLin z‖)) :
    4 * hT.isHermitian.tiltedCondNumber ψ / (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2 ≤
      Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin z)) ^ 2 := by
  set x := (CFC.sqrt T⁻¹).toEuclideanLin α
  set y := (CFC.sqrt T⁻¹).toEuclideanLin z
  have hx : x ≠ 0 := sqrt_inv_apply_ne_zero hT hα
  have hy : y ≠ 0 := sqrt_inv_apply_ne_zero hT hz
  have hprod_pos : 0 < ⟪x, T.toEuclideanLin x⟫_ℝ * ⟪y, T⁻¹.toEuclideanLin y⟫_ℝ :=
    mul_pos (posDef_inner_pos hT hx) (posDef_inner_pos hT.inv hy)
  rw [hT.cos_angle_toEuclideanLin_inv_pair_eq_sqrt_ratio α z, div_pow,
    Real.sq_sqrt hprod_pos.le]
  exact hT.bauer_householder_inequality hx hy hψ0 hψ1 hxy

/-- **Bauer–Householder cosine lower bound (`Real.sqrt` form)**: under the hypotheses of
`cos_sq_angle_toEuclideanLin_inv_of_cos_le`,
`√(4 κ_ψ / (κ_ψ + 1) ^ 2) ≤ cos (angle α (T⁻¹ z))`. -/
theorem PosDef.cos_angle_toEuclideanLin_inv_ge_of_cos_le {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {α z : EuclideanSpace ℝ ι} (hα : α ≠ 0) (hz : z ≠ 0)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2)
    (hxy : Real.cos ψ ≤
      ⟪(CFC.sqrt T⁻¹).toEuclideanLin α, (CFC.sqrt T⁻¹).toEuclideanLin z⟫_ℝ /
        (‖(CFC.sqrt T⁻¹).toEuclideanLin α‖ * ‖(CFC.sqrt T⁻¹).toEuclideanLin z‖)) :
    Real.sqrt (4 * hT.isHermitian.tiltedCondNumber ψ /
        (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2) ≤
      Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin z)) := by
  set x := (CFC.sqrt T⁻¹).toEuclideanLin α
  set y := (CFC.sqrt T⁻¹).toEuclideanLin z
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (sqrt_inv_apply_ne_zero hT hα)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (sqrt_inv_apply_ne_zero hT hz)
  have hcos_ψ : 0 ≤ Real.cos ψ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψ1.le⟩
  have hxy_nonneg : 0 ≤ ⟪x, y⟫_ℝ := by
    have h0 := (le_div_iff₀ (mul_pos hx_pos hy_pos)).mp (hcos_ψ.trans hxy)
    linarith
  have hcos_nonneg : 0 ≤ Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin z)) := by
    rw [hT.cos_angle_toEuclideanLin_inv_pair_eq_sqrt_ratio α z]
    exact div_nonneg hxy_nonneg (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hcos_nonneg]
  exact Real.sqrt_le_sqrt (hT.cos_sq_angle_toEuclideanLin_inv_of_cos_le hα hz hψ0 hψ1 hxy)

/-- **Bauer–Householder cosine lower bound (`2 √κ_ψ / (κ_ψ + 1)` form)**: under the hypotheses of
`cos_sq_angle_toEuclideanLin_inv_of_cos_le`,
`2 * √κ_ψ / (κ_ψ + 1) ≤ cos (angle α (T⁻¹ z))`. -/
theorem PosDef.two_mul_sqrt_div_le_cos_angle_inv_of_cos_le {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {α z : EuclideanSpace ℝ ι} (hα : α ≠ 0) (hz : z ≠ 0)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2)
    (hxy : Real.cos ψ ≤
      ⟪(CFC.sqrt T⁻¹).toEuclideanLin α, (CFC.sqrt T⁻¹).toEuclideanLin z⟫_ℝ /
        (‖(CFC.sqrt T⁻¹).toEuclideanLin α‖ * ‖(CFC.sqrt T⁻¹).toEuclideanLin z‖)) :
    2 * Real.sqrt (hT.isHermitian.tiltedCondNumber ψ) /
        (hT.isHermitian.tiltedCondNumber ψ + 1) ≤
      Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin z)) := by
  have hκ := hT.tiltedCondNumber_pos hψ0 hψ1
  have hrewrite : Real.sqrt (4 * hT.isHermitian.tiltedCondNumber ψ /
      (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2) =
      2 * Real.sqrt (hT.isHermitian.tiltedCondNumber ψ) /
        (hT.isHermitian.tiltedCondNumber ψ + 1) := by
    have hrhs : 0 ≤ 2 * Real.sqrt (hT.isHermitian.tiltedCondNumber ψ) /
        (hT.isHermitian.tiltedCondNumber ψ + 1) :=
      div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (by linarith)
    rw [← Real.sqrt_sq hrhs]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt hκ.le]
    ring
  rw [← hrewrite]
  exact hT.cos_angle_toEuclideanLin_inv_ge_of_cos_le hα hz hψ0 hψ1 hxy

/-! ### Exact Attainment on Extremal Eigenvector Pairs -/

private lemma inv_and_sqrt_inv_on_eigenvector {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {q : EuclideanSpace ℝ ι} {μ : ℝ} (hμ : 0 < μ) (hq : T.toEuclideanLin q = μ • q) :
    T⁻¹.toEuclideanLin q = μ⁻¹ • q ∧
      (CFC.sqrt T⁻¹).toEuclideanLin q = (Real.sqrt μ)⁻¹ • q := by
  have hdet := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  have hid : T⁻¹.toEuclideanLin (T.toEuclideanLin q) = q := by
    apply WithLp.ofLp_injective 2
    change T⁻¹ *ᵥ (T *ᵥ q.ofLp) = q.ofLp
    rw [mulVec_mulVec, nonsing_inv_mul T hdet, one_mulVec]
  have hinv : T⁻¹.toEuclideanLin q = μ⁻¹ • q := by
    have hmul : μ • T⁻¹.toEuclideanLin q = q := by simpa only [hq, map_smul] using hid
    calc T⁻¹.toEuclideanLin q
        = μ⁻¹ • (μ • T⁻¹.toEuclideanLin q) := by rw [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
      _ = μ⁻¹ • q := by rw [hmul]
  refine ⟨hinv, ?_⟩
  set ν := (Real.sqrt μ)⁻¹
  have hν_pos : 0 < ν := inv_pos.mpr (Real.sqrt_pos.mpr hμ)
  have hν_sq : ν * ν = μ⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt hμ.le]
  have hsq : CFC.sqrt T⁻¹ * CFC.sqrt T⁻¹ = T⁻¹ :=
    CFC.sqrt_mul_sqrt_self T⁻¹ hT.inv.posSemidef.nonneg
  set w := (CFC.sqrt T⁻¹).toEuclideanLin q - ν • q
  have hw_ann : (CFC.sqrt T⁻¹).toEuclideanLin w + ν • w = 0 := by
    have hss : (CFC.sqrt T⁻¹).toEuclideanLin ((CFC.sqrt T⁻¹).toEuclideanLin q) = μ⁻¹ • q := by
      have hcomp : (CFC.sqrt T⁻¹).toEuclideanLin ((CFC.sqrt T⁻¹).toEuclideanLin q) =
          (CFC.sqrt T⁻¹ * CFC.sqrt T⁻¹).toEuclideanLin q := by
        simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      rw [hcomp, hsq, hinv]
    simp only [w, map_sub, map_smul, smul_sub, smul_smul, hss, hν_sq]
    abel
  have hS_psd : (CFC.sqrt T⁻¹).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T⁻¹)
  have hS_nonneg : 0 ≤ ⟪w, (CFC.sqrt T⁻¹).toEuclideanLin w⟫_ℝ :=
    posSemidef_inner_nonneg hS_psd w
  have hzero : ⟪w, (CFC.sqrt T⁻¹).toEuclideanLin w⟫_ℝ + ν * ‖w‖ ^ 2 = 0 := by
    calc ⟪w, (CFC.sqrt T⁻¹).toEuclideanLin w⟫_ℝ + ν * ‖w‖ ^ 2
        = ⟪w, (CFC.sqrt T⁻¹).toEuclideanLin w + ν • w⟫_ℝ := by
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      _ = 0 := by rw [hw_ann, inner_zero_right]
  have hnorm_zero : ‖w‖ = 0 := by
    have hsq0 : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
    exact sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- **Sharp Kantorovich angle attainment**: on any orthonormal pair of eigenvectors `(q₁, qₙ)` for
`λ_max(T)` and `λ_min(T)`, the vector `α = √λ_max • q₁ + √λ_min • qₙ` is nonzero, satisfies
`T⁻¹ α = (√λ_max)⁻¹ • q₁ + (√λ_min)⁻¹ • qₙ`, and attains
`cos (angle α (T⁻¹ α)) = minimaxDegeneracy`. -/
theorem PosDef.kantorovich_angle_attainment {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {q₁ qₙ : EuclideanSpace ℝ ι} (hq₁ : ‖q₁‖ = 1) (hqₙ : ‖qₙ‖ = 1) (horth : ⟪q₁, qₙ⟫_ℝ = 0)
    (heig₁ : T.toEuclideanLin q₁ = hT.isHermitian.maxEigenvalue • q₁)
    (heigₙ : T.toEuclideanLin qₙ = hT.isHermitian.minEigenvalue • qₙ) :
    let α := Real.sqrt hT.isHermitian.maxEigenvalue • q₁ +
      Real.sqrt hT.isHermitian.minEigenvalue • qₙ
    α ≠ 0 ∧
      T⁻¹.toEuclideanLin α =
        (Real.sqrt hT.isHermitian.maxEigenvalue)⁻¹ • q₁ +
          (Real.sqrt hT.isHermitian.minEigenvalue)⁻¹ • qₙ ∧
      Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin α)) =
        hT.isHermitian.minimaxDegeneracy := by
  set M := hT.isHermitian.maxEigenvalue
  set m := hT.isHermitian.minEigenvalue
  have hm : 0 < m := hT.minEigenvalue_pos
  have hM : 0 < M := hm.trans_le hT.isHermitian.minEigenvalue_le_maxEigenvalue
  intro α
  obtain ⟨hinv₁, _⟩ := inv_and_sqrt_inv_on_eigenvector hT hM heig₁
  obtain ⟨hinvₙ, _⟩ := inv_and_sqrt_inv_on_eigenvector hT hm heigₙ
  have hα_norm_sq : ‖α‖ ^ 2 = M + m := by
    rw [norm_sq_orth_lincomb hq₁ hqₙ horth, Real.sq_sqrt hM.le, Real.sq_sqrt hm.le]
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, zero_pow two_ne_zero] at hα_norm_sq; linarith
  have hTinv_α : T⁻¹.toEuclideanLin α = (Real.sqrt M)⁻¹ • q₁ + (Real.sqrt m)⁻¹ • qₙ := by
    simp only [α, map_add, map_smul, hinv₁, hinvₙ, smul_smul]
    have h₁ : Real.sqrt M * M⁻¹ = (Real.sqrt M)⁻¹ := by
      have hne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
      field_simp [hM.ne', hne]
      exact Real.sq_sqrt hM.le
    have h₂ : Real.sqrt m * m⁻¹ = (Real.sqrt m)⁻¹ := by
      have hne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
      field_simp [hm.ne', hne]
      exact Real.sq_sqrt hm.le
    rw [h₁, h₂]
  have hTinv_norm_sq : ‖T⁻¹.toEuclideanLin α‖ ^ 2 = (M + m) / (M * m) := by
    rw [hTinv_α, norm_sq_orth_lincomb hq₁ hqₙ horth, inv_pow, inv_pow,
      Real.sq_sqrt hM.le, Real.sq_sqrt hm.le]
    field_simp [hM.ne', hm.ne']
    ring
  have hinner : ⟪α, T⁻¹.toEuclideanLin α⟫_ℝ = 2 := by
    rw [hTinv_α, inner_orth_lincomb hq₁ hqₙ horth,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hM).ne', mul_inv_cancel₀ (Real.sqrt_pos.mpr hm).ne']
    norm_num
  refine ⟨hα_ne, hTinv_α, ?_⟩
  rw [InnerProductGeometry.cos_angle, hinner, IsHermitian.minimaxDegeneracy_def]
  have hprod_norm : ‖α‖ * ‖T⁻¹.toEuclideanLin α‖ = (M + m) / Real.sqrt (M * m) := by
    have hsq : (‖α‖ * ‖T⁻¹.toEuclideanLin α‖) ^ 2 = ((M + m) / Real.sqrt (M * m)) ^ 2 := by
      rw [mul_pow, hα_norm_sq, hTinv_norm_sq, div_pow, Real.sq_sqrt (mul_pos hM hm).le]
      field_simp [(mul_pos hM hm).ne']
    exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (div_nonneg (by linarith) (Real.sqrt_nonneg _))).mp hsq
  rw [hprod_norm]
  change (2 : ℝ) / ((M + m) / Real.sqrt (M * m)) = 2 * Real.sqrt (M * m) / (M + m)
  have hMm_ne : M + m ≠ 0 := by linarith
  have hsqrt_ne : Real.sqrt (M * m) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hM hm)).ne'
  field_simp [hMm_ne, hsqrt_ne]

/-- **Sharp Bauer–Householder angle attainment**: for `0 ≤ ψ < π / 2` and
`η = (1 + sin ψ) / (1 - sin ψ)`, on any orthonormal pair of eigenvectors `(q₁, qₙ)` for `λ_max(T)`
and `λ_min(T)`, the vectors `α = √(η λ_max) • q₁ + √λ_min • qₙ` and
`z = √(λ_max / η) • q₁ + √λ_min • qₙ` are nonzero, satisfy
`cos (angle (CFC.sqrt T⁻¹ α) (CFC.sqrt T⁻¹ z)) = cos ψ`, and attain
`cos (angle α (T⁻¹ z)) = 2 * √κ_ψ / (κ_ψ + 1)`. -/
theorem PosDef.bauer_householder_angle_attainment {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {q₁ qₙ : EuclideanSpace ℝ ι} (hq₁ : ‖q₁‖ = 1) (hqₙ : ‖qₙ‖ = 1) (horth : ⟪q₁, qₙ⟫_ℝ = 0)
    (heig₁ : T.toEuclideanLin q₁ = hT.isHermitian.maxEigenvalue • q₁)
    (heigₙ : T.toEuclideanLin qₙ = hT.isHermitian.minEigenvalue • qₙ)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    let η := (1 + Real.sin ψ) / (1 - Real.sin ψ)
    let α := Real.sqrt (η * hT.isHermitian.maxEigenvalue) • q₁ +
      Real.sqrt hT.isHermitian.minEigenvalue • qₙ
    let z := Real.sqrt (hT.isHermitian.maxEigenvalue / η) • q₁ +
      Real.sqrt hT.isHermitian.minEigenvalue • qₙ
    α ≠ 0 ∧ z ≠ 0 ∧
      T⁻¹.toEuclideanLin z =
        (Real.sqrt (η * hT.isHermitian.maxEigenvalue))⁻¹ • q₁ +
          (Real.sqrt hT.isHermitian.minEigenvalue)⁻¹ • qₙ ∧
      Real.cos (InnerProductGeometry.angle
          ((CFC.sqrt T⁻¹).toEuclideanLin α) ((CFC.sqrt T⁻¹).toEuclideanLin z)) = Real.cos ψ ∧
      Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin z)) =
        2 * Real.sqrt (hT.isHermitian.tiltedCondNumber ψ) /
          (hT.isHermitian.tiltedCondNumber ψ + 1) := by
  set M := hT.isHermitian.maxEigenvalue
  set m := hT.isHermitian.minEigenvalue
  have hm : 0 < m := hT.minEigenvalue_pos
  have hM : 0 < M := hm.trans_le hT.isHermitian.minEigenvalue_le_maxEigenvalue
  obtain ⟨hs0, hs1⟩ := sin_nonneg_and_lt_one_of_Ico hψ0 hψ1
  intro η α z
  have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
  obtain ⟨hinv₁, hsqrt₁⟩ := inv_and_sqrt_inv_on_eigenvector hT hM heig₁
  obtain ⟨hinvₙ, hsqrtₙ⟩ := inv_and_sqrt_inv_on_eigenvector hT hm heigₙ
  have hα_norm_sq : ‖α‖ ^ 2 = η * M + m := by
    rw [norm_sq_orth_lincomb hq₁ hqₙ horth, Real.sq_sqrt (mul_pos hη_pos hM).le,
      Real.sq_sqrt hm.le]
  have hz_norm_sq : ‖z‖ ^ 2 = M / η + m := by
    rw [norm_sq_orth_lincomb hq₁ hqₙ horth, Real.sq_sqrt (div_pos hM hη_pos).le,
      Real.sq_sqrt hm.le]
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hα_norm_sq
    linarith [mul_pos hη_pos hM]
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hz_norm_sq
    linarith [div_pos hM hη_pos]
  have hTinv_z : T⁻¹.toEuclideanLin z = (Real.sqrt (η * M))⁻¹ • q₁ + (Real.sqrt m)⁻¹ • qₙ := by
    simp only [z, map_add, map_smul, hinv₁, hinvₙ, smul_smul]
    have h₁ : Real.sqrt (M / η) * M⁻¹ = (Real.sqrt (η * M))⁻¹ := by
      rw [Real.sqrt_div hM.le, Real.sqrt_mul hη_pos.le]
      have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
      have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
      field_simp [hM.ne', hsM, hsη]
      exact Real.sq_sqrt hM.le
    have h₂ : Real.sqrt m * m⁻¹ = (Real.sqrt m)⁻¹ := by
      have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
      field_simp [hm.ne', hsm]
      exact Real.sq_sqrt hm.le
    rw [h₁, h₂]
  have hS_α : (CFC.sqrt T⁻¹).toEuclideanLin α = Real.sqrt η • q₁ + (1 : ℝ) • qₙ := by
    simp only [α, map_add, map_smul, hsqrt₁, hsqrtₙ, smul_smul]
    rw [Real.sqrt_mul hη_pos.le, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hM).ne', mul_one,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hm).ne']
  have hS_z : (CFC.sqrt T⁻¹).toEuclideanLin z = (Real.sqrt η)⁻¹ • q₁ + (1 : ℝ) • qₙ := by
    simp only [z, map_add, map_smul, hsqrt₁, hsqrtₙ, smul_smul]
    rw [Real.sqrt_div hM.le, div_eq_mul_inv, mul_comm (Real.sqrt M), mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hM).ne', mul_one,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hm).ne']
  have hcos_S : Real.cos (InnerProductGeometry.angle
      ((CFC.sqrt T⁻¹).toEuclideanLin α) ((CFC.sqrt T⁻¹).toEuclideanLin z)) = Real.cos ψ := by
    rw [InnerProductGeometry.cos_angle, hS_α, hS_z, inner_orth_lincomb hq₁ hqₙ horth,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hη_pos).ne', one_mul]
    have hSα_sq : ‖Real.sqrt η • q₁ + (1 : ℝ) • qₙ‖ ^ 2 = η + 1 := by
      rw [norm_sq_orth_lincomb hq₁ hqₙ horth, Real.sq_sqrt hη_pos.le, one_pow]
    have hSz_sq : ‖(Real.sqrt η)⁻¹ • q₁ + (1 : ℝ) • qₙ‖ ^ 2 = (η + 1) / η := by
      rw [norm_sq_orth_lincomb hq₁ hqₙ horth, inv_pow, Real.sq_sqrt hη_pos.le, one_pow]
      field_simp [hη_pos.ne']; ring
    have hprod_S : ‖Real.sqrt η • q₁ + (1 : ℝ) • qₙ‖ *
        ‖(Real.sqrt η)⁻¹ • q₁ + (1 : ℝ) • qₙ‖ = (η + 1) / Real.sqrt η := by
      have hsq : (‖Real.sqrt η • q₁ + (1 : ℝ) • qₙ‖ *
          ‖(Real.sqrt η)⁻¹ • q₁ + (1 : ℝ) • qₙ‖) ^ 2 = ((η + 1) / Real.sqrt η) ^ 2 := by
        rw [mul_pow, hSα_sq, hSz_sq, div_pow, Real.sq_sqrt hη_pos.le]
        field_simp [hη_pos.ne']
      exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (div_nonneg (by linarith) (Real.sqrt_nonneg _))).mp hsq
    rw [hprod_S]
    have hcos_pos : 0 ≤ Real.cos ψ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψ1.le⟩
    have hsqrt_η : Real.sqrt η = Real.cos ψ / (1 - Real.sin ψ) := by
      have hrhs : 0 ≤ Real.cos ψ / (1 - Real.sin ψ) := div_nonneg hcos_pos (by linarith)
      rw [← Real.sqrt_sq hrhs]
      congr 1
      rw [div_pow, Real.cos_sq' ψ]
      dsimp only [η]
      field_simp [show 1 - Real.sin ψ ≠ 0 by linarith]
      ring
    have hη_add : η + 1 = 2 / (1 - Real.sin ψ) := by
      dsimp only [η]
      field_simp [show 1 - Real.sin ψ ≠ 0 by linarith]
      ring
    rw [hsqrt_η, hη_add]
    field_simp [show 1 - Real.sin ψ ≠ 0 by linarith]
    ring
  have hcos_αz : Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin z)) =
      2 * Real.sqrt (hT.isHermitian.tiltedCondNumber ψ) /
        (hT.isHermitian.tiltedCondNumber ψ + 1) := by
    rw [InnerProductGeometry.cos_angle, hTinv_z, inner_orth_lincomb hq₁ hqₙ horth,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (mul_pos hη_pos hM)).ne',
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hm).ne']
    have hTinv_sq : ‖(Real.sqrt (η * M))⁻¹ • q₁ + (Real.sqrt m)⁻¹ • qₙ‖ ^ 2 =
        (η * M + m) / (η * M * m) := by
      rw [norm_sq_orth_lincomb hq₁ hqₙ horth, inv_pow, inv_pow,
        Real.sq_sqrt (mul_pos hη_pos hM).le, Real.sq_sqrt hm.le]
      field_simp [hη_pos.ne', hM.ne', hm.ne']
      ring
    have hprod_αz : ‖α‖ * ‖(Real.sqrt (η * M))⁻¹ • q₁ + (Real.sqrt m)⁻¹ • qₙ‖ =
        (η * M + m) / Real.sqrt (η * M * m) := by
      have hsq : (‖α‖ * ‖(Real.sqrt (η * M))⁻¹ • q₁ + (Real.sqrt m)⁻¹ • qₙ‖) ^ 2 =
          ((η * M + m) / Real.sqrt (η * M * m)) ^ 2 := by
        have hpos_prod := (mul_pos (mul_pos hη_pos hM) hm).le
        rw [mul_pow, hα_norm_sq, hTinv_sq, div_pow, Real.sq_sqrt hpos_prod]
        field_simp [hη_pos.ne', hM.ne', hm.ne']
      exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (div_nonneg (by linarith [mul_pos hη_pos hM]) (Real.sqrt_nonneg _))).mp hsq
    rw [hprod_αz]
    have hκ_eq : hT.isHermitian.tiltedCondNumber ψ = η * M / m := by
      rw [IsHermitian.tiltedCondNumber_def, IsHermitian.spectralCondNumber_def]
      dsimp only [η, M, m]
      ring
    rw [hκ_eq, Real.sqrt_div (mul_pos hη_pos hM).le, Real.sqrt_mul (mul_pos hη_pos hM).le]
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    have hsηM : Real.sqrt (η * M) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hη_pos hM)).ne'
    have hden_ne : η * M + m ≠ 0 := by linarith [mul_pos hη_pos hM]
    have hκ1_ne : η * M / m + 1 ≠ 0 := by
      have : 0 < η * M / m := div_pos (mul_pos hη_pos hM) hm
      linarith
    field_simp [hm.ne', hsm, hsηM, hden_ne, hκ1_ne]
    rw [Real.sq_sqrt hm.le]
    ring
  exact ⟨hα_ne, hz_ne, hTinv_z, hcos_S, hcos_αz⟩

end InverseAngleBounds

section NontrivialAttainment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

private lemma exists_extremal_orthonormal_eigenvectors {T : Matrix ι ι ℝ} (hT : T.PosDef) :
    ∃ q₁ qₙ : EuclideanSpace ℝ ι,
      ‖q₁‖ = 1 ∧ ‖qₙ‖ = 1 ∧ ⟪q₁, qₙ⟫_ℝ = 0 ∧
        T.toEuclideanLin q₁ = hT.isHermitian.maxEigenvalue • q₁ ∧
        T.toEuclideanLin qₙ = hT.isHermitian.minEigenvalue • qₙ := by
  have hcard : 1 < Fintype.card ι := Fintype.one_lt_card
  set hSymm := isSymmetric_toEuclideanLin_iff.mpr hT.isHermitian
  set b := hSymm.eigenvectorBasis finrank_euclideanSpace
  set i₁ : Fin (Fintype.card ι) := ⟨0, by omega⟩
  set iₙ : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
  have hne : i₁ ≠ iₙ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i₁, iₙ] at hv
    omega
  refine ⟨b i₁, b iₙ, b.norm_eq_one i₁, b.norm_eq_one iₙ, b.inner_eq_zero hne, ?_, ?_⟩
  · simpa only [IsHermitian.maxEigenvalue_def, IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id,
      id_eq] using hSymm.apply_eigenvectorBasis finrank_euclideanSpace i₁
  · simpa only [IsHermitian.minEigenvalue_eq_eigenvalues₀_last, IsHermitian.eigenvalues₀,
      RCLike.ofReal_real_eq_id, id_eq] using hSymm.apply_eigenvectorBasis finrank_euclideanSpace iₙ

/-- On any nontrivial finite index type (`Fintype.card ι ≥ 2`), every real positive-definite matrix
admits a nonzero vector `α` attaining Kantorovich's angle bound
`cos (angle α (T⁻¹ α)) = minimaxDegeneracy`. -/
theorem PosDef.exists_kantorovich_angle_attainment {T : Matrix ι ι ℝ} (hT : T.PosDef) :
    ∃ α : EuclideanSpace ℝ ι, α ≠ 0 ∧
      Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin α)) =
        hT.isHermitian.minimaxDegeneracy := by
  obtain ⟨q₁, qₙ, hq₁, hqₙ, horth, heig₁, heigₙ⟩ := exists_extremal_orthonormal_eigenvectors hT
  obtain ⟨hα, _, hcos⟩ := hT.kantorovich_angle_attainment hq₁ hqₙ horth heig₁ heigₙ
  exact ⟨_, hα, hcos⟩

/-- On any nontrivial finite index type (`Fintype.card ι ≥ 2`) and any tilt `0 ≤ ψ < π / 2`, every
real positive-definite matrix admits nonzero vectors `α, z` whose `CFC.sqrt T⁻¹`-whitened images
have angle cosine `cos ψ` and attain Bauer–Householder's bound
`cos (angle α (T⁻¹ z)) = 2 * √κ_ψ / (κ_ψ + 1)`. -/
theorem PosDef.exists_bauer_householder_angle_attainment {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    ∃ α z : EuclideanSpace ℝ ι, α ≠ 0 ∧ z ≠ 0 ∧
      Real.cos (InnerProductGeometry.angle
          ((CFC.sqrt T⁻¹).toEuclideanLin α) ((CFC.sqrt T⁻¹).toEuclideanLin z)) = Real.cos ψ ∧
      Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin z)) =
        2 * Real.sqrt (hT.isHermitian.tiltedCondNumber ψ) /
          (hT.isHermitian.tiltedCondNumber ψ + 1) := by
  obtain ⟨q₁, qₙ, hq₁, hqₙ, horth, heig₁, heigₙ⟩ := exists_extremal_orthonormal_eigenvectors hT
  obtain ⟨hα, hz, _, hcosS, hcos⟩ :=
    hT.bauer_householder_angle_attainment hq₁ hqₙ horth heig₁ heigₙ hψ0 hψ1
  exact ⟨_, _, hα, hz, hcosS, hcos⟩

end NontrivialAttainment

/-! ### Concrete `Fin 2` Diagonal Witness -/

section Witnesses

/-- **Concrete `2 × 2` diagonal witness (`diagonal ![4, 1]`)**: verifies positive definiteness,
`spectralCondNumber = 4`, strict Kantorovich degeneracy `minimaxDegeneracy = 4 / 5 < 1`, and exact
attainment `cos (angle α (T⁻¹ α)) = 4 / 5` at `α = !₂[2, 1]` under standard Lean axioms. -/
theorem bauerHouseholder_diagonal_four_one_witness :
    let T : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(4 : ℝ), 1]
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 1]
    ∃ hT : T.PosDef,
      hT.isHermitian.maxEigenvalue = 4 ∧
      hT.isHermitian.minEigenvalue = 1 ∧
      hT.isHermitian.spectralCondNumber = 4 ∧
      hT.isHermitian.minimaxDegeneracy = 4 / 5 ∧
      hT.isHermitian.minimaxDegeneracy < 1 ∧
      α ≠ 0 ∧
      Real.cos (InnerProductGeometry.angle α (T⁻¹.toEuclideanLin α)) = 4 / 5 := by
  dsimp only
  set T : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(4 : ℝ), 1]
  set α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 1]
  have hTsymm : T.IsSymm := isSymm_diagonal ![(4 : ℝ), 1]
  have htr : T.trace = 5 := by simp [T]; norm_num
  have hdet : T.det = 4 := by simp [T]
  have hT : T.PosDef := (isHermitian_iff_isSymm.mpr hTsymm)
    |>.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [htr, hdet]; norm_num)
  have hsq : (RCLike.re T.trace) ^ 2 - 4 * RCLike.re T.det = 3 ^ 2 := by
    simp only [RCLike.re_to_real, htr, hdet]; norm_num
  have hmax : hT.isHermitian.maxEigenvalue = 4 := by
    rw [hT.isHermitian.maxEigenvalue_fin_two, hsq, Real.sqrt_sq (by norm_num)]
    simp only [RCLike.re_to_real, htr]; norm_num
  have hmin : hT.isHermitian.minEigenvalue = 1 := by
    rw [hT.isHermitian.minEigenvalue_fin_two, hsq, Real.sqrt_sq (by norm_num)]
    simp only [RCLike.re_to_real, htr]; norm_num
  have hcond : hT.isHermitian.spectralCondNumber = 4 := by
    rw [IsHermitian.spectralCondNumber_def, hmax, hmin]; norm_num
  have hdeg : hT.isHermitian.minimaxDegeneracy = 4 / 5 := by
    rw [IsHermitian.minimaxDegeneracy_def, hmax, hmin,
      show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  set q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  set qₙ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hq₁ : ‖q₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg q₁), EuclideanSpace.norm_sq_eq]
    simp [q₁, Fin.sum_univ_two]
  have hqₙ : ‖qₙ‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg qₙ), EuclideanSpace.norm_sq_eq]
    simp [qₙ, Fin.sum_univ_two]
  have horth : ⟪q₁, qₙ⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]; simp [q₁, qₙ, Fin.sum_univ_two]
  have heig₁ : T.toEuclideanLin q₁ = hT.isHermitian.maxEigenvalue • q₁ := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [T, q₁, hmax, mulVec_diagonal]
  have heigₙ : T.toEuclideanLin qₙ = hT.isHermitian.minEigenvalue • qₙ := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [T, qₙ, hmin, mulVec_diagonal]
  obtain ⟨hα_att_ne, _, hcos_att⟩ :=
    hT.kantorovich_angle_attainment hq₁ hqₙ horth heig₁ heigₙ
  have hα_eq : Real.sqrt hT.isHermitian.maxEigenvalue • q₁ +
      Real.sqrt hT.isHermitian.minEigenvalue • qₙ = α := by
    rw [hmax, hmin, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [q₁, qₙ, α]
  rw [hα_eq] at hα_att_ne hcos_att
  rw [hdeg] at hcos_att
  exact ⟨hT, hmax, hmin, hcond, hdeg, by norm_num [hdeg], hα_att_ne, hcos_att⟩

end Witnesses

end Matrix
