module

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

/-!
# Kaczmarz Row-Action, Matrix-Weighted, and Block Affine Projections

This module develops the algebraic, metric, and variational theory of Kaczmarz affine-projection
methods for consistent linear systems over fields, commutative rings, and `ℝ` (Kaczmarz 1937,
Tanabe 1971, Elfving 1980, Needell–Tropp 2014):

1. **Classical row-action Kaczmarz (`Matrix.kaczmarzStep`)**: single-hyperplane projection,
   feasibility, error orthogonality, idempotence, Euclidean Pythagorean error splitting, monotone
   and strict contraction, and `IsLeast` Euclidean hyperplane optimality over `ℝ`.
2. **Matrix-weighted single-row Kaczmarz (`Matrix.weightedKaczmarzStep`)**: metric-weighted row
   update, reduction to `kaczmarzStep` at `W = 1`, feasibility, error orthogonality, idempotence,
   and real SPD nondegeneracy.
3. **Matrix-weighted block Kaczmarz & oblique error projector (`Matrix.blockKaczmarzStep`,
   `Matrix.kaczmarzErrorProj`, `Matrix.blockKaczmarzStepPinv`)**: block updates over commutative
   rings, column-oriented transpose helpers, oblique error projector identities, unconditional
   diagonal rescaling invariance over fields, single-row reduction, pseudoinverse block Kaczmarz
   over `ℝ` bridging to `WeightedMinNorm`, unconditional zero-row padding invariance via
   `Matrix.pinv_fromBlocks_zero`, and `W⁻¹`-Pythagorean error decomposition and `IsLeast`
   variational characterization.
4. **Concrete witnesses**: a `2 × 3` real SPD block Kaczmarz witness and a rank-deficient `2 × 2`
   sharpness witness separating `blockKaczmarzStep` from `blockKaczmarzStepPinv`.

## Main declarations

- **Classical row-action Kaczmarz**: `Matrix.kaczmarzStep`, `Matrix.dotProduct_kaczmarzStep`,
  `Matrix.dotProduct_sub_self_eq_kaczmarzStep_add`, `Matrix.isLeast_dotProduct_sub_kaczmarzStep`,
  `Matrix.eq_kaczmarzStep_iff_dotProduct_sub_eq`, `Matrix.isLeast_norm_sq_sub_kaczmarzStep`.
- **Weighted single-row Kaczmarz**: `Matrix.weightedKaczmarzStep`,
  `Matrix.weightedKaczmarzStep_one`, `Matrix.dotProduct_weightedKaczmarzStep`,
  `Matrix.dotProduct_posDef_mulVec_ne_zero_iff`.
- **Block Kaczmarz & oblique projector**: `Matrix.blockKaczmarzStep`,
  `Matrix.mulVec_blockKaczmarzStep`, `Matrix.kaczmarzErrorProj`,
  `Matrix.mul_kaczmarzErrorProj_eq_zero`, `Matrix.kaczmarzErrorProj_mul_mul_transpose_eq_zero`,
  `Matrix.mul_kaczmarzErrorProj_self`, `Matrix.inv_diagonal_mul_mul_diagonal`,
  `Matrix.blockKaczmarzStep_diagonal_mul`, `Matrix.blockKaczmarzStep_mul_diagonal_transpose`,
  `Matrix.kaczmarzErrorProj_diagonal_mul`, `Matrix.blockKaczmarzStep_replicateRow`.
- **Pseudoinverse block Kaczmarz & optimality**: `Matrix.blockKaczmarzStepPinv`,
  `Matrix.mulVec_blockKaczmarzStepPinv`, `Matrix.blockKaczmarzStepPinv_elim_zero`,
  `Matrix.weightedNormSq_sub_eq_blockKaczmarzStepPinv_add`,
  `Matrix.isLeast_weightedNormSq_sub_blockKaczmarzStepPinv`,
  `Matrix.eq_blockKaczmarzStepPinv_iff_weightedNormSq_sub_eq`,
  `Matrix.weightedNormSq_sub_eq_blockKaczmarzStep_add`,
  `Matrix.isLeast_weightedNormSq_sub_blockKaczmarzStep`,
  `Matrix.weightedNormSq_sub_eq_weightedKaczmarzStep_add`.
- **Witnesses**: `Matrix.blockKaczmarzStep_spd_two_three_witness`,
  `Matrix.blockKaczmarzStepPinv_rank_deficient_fin_two_witness`.

## References

* Alexander Stotsky, *Kaczmarz Projection Algorithms in Moving Window: Performance Improvement
  via Extended Orthogonality & Forgetting*, arXiv:2405.16903 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

/-! ### 1. Classical Row-Action Kaczmarz Step -/

section ClassicalRowField

variable {K n : Type*} [Field K] [Fintype n]

/-- Classical single-row Kaczmarz projection step `x - ((a ⬝ᵥ x - b) / (a ⬝ᵥ a)) • a`. -/
@[expose]
def kaczmarzStep (a : n → K) (b : K) (x : n → K) : n → K :=
  x - ((a ⬝ᵥ x - b) / (a ⬝ᵥ a)) • a

/-- Definitional formula for `Matrix.kaczmarzStep`. -/
theorem kaczmarzStep_def (a : n → K) (b : K) (x : n → K) :
    kaczmarzStep a b x = x - ((a ⬝ᵥ x - b) / (a ⬝ᵥ a)) • a := rfl

@[simp, grind =]
theorem kaczmarzStep_zero_left (b : K) (x : n → K) :
    kaczmarzStep (0 : n → K) b x = x := by simp [kaczmarzStep_def]

/-- A vector `x` satisfying `a ⬝ᵥ x = b` is a fixed point of `kaczmarzStep a b`. -/
theorem kaczmarzStep_of_dotProduct_eq {a : n → K} {b : K} {x : n → K} (hx : a ⬝ᵥ x = b) :
    kaczmarzStep a b x = x := by simp [kaczmarzStep_def, hx]

/-- Whenever `a ⬝ᵥ a ≠ 0`, `kaczmarzStep a b x` lies on `{z | a ⬝ᵥ z = b}`. -/
theorem dotProduct_kaczmarzStep {a : n → K} (ha : a ⬝ᵥ a ≠ 0) (b : K) (x : n → K) :
    a ⬝ᵥ kaczmarzStep a b x = b := by
  rw [kaczmarzStep_def, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ ha, sub_sub_cancel]

/-- Error-propagation formula for `kaczmarzStep` relative to `a ⬝ᵥ x_star = b`. -/
theorem kaczmarzStep_sub_eq {a : n → K} {b : K} {x x_star : n → K} (hx_star : a ⬝ᵥ x_star = b) :
    kaczmarzStep a b x - x_star = x - x_star - ((a ⬝ᵥ (x - x_star)) / (a ⬝ᵥ a)) • a := by
  rw [kaczmarzStep_def, dotProduct_sub, hx_star, sub_right_comm]

/-- When `a ⬝ᵥ a ≠ 0` and `a ⬝ᵥ x_star = b`, `kaczmarzStep a b x - x_star` is orthogonal to `a`. -/
theorem dotProduct_kaczmarzStep_sub_eq_zero {a : n → K} (ha : a ⬝ᵥ a ≠ 0) {b : K}
    {x x_star : n → K} (hx_star : a ⬝ᵥ x_star = b) :
    a ⬝ᵥ (kaczmarzStep a b x - x_star) = 0 := by
  rw [dotProduct_sub, dotProduct_kaczmarzStep ha, hx_star, sub_self]

/-- When `a ⬝ᵥ a ≠ 0`, `kaczmarzStep a b` is idempotent. -/
theorem kaczmarzStep_idem {a : n → K} (ha : a ⬝ᵥ a ≠ 0) (b : K) (x : n → K) :
    kaczmarzStep a b (kaczmarzStep a b x) = kaczmarzStep a b x :=
  kaczmarzStep_of_dotProduct_eq (dotProduct_kaczmarzStep ha b x)

end ClassicalRowField

section ClassicalRowReal

variable {n : Type*} [Fintype n]

/-- Over `ℝ`, `a ⬝ᵥ a ≠ 0` holds if and only if `a ≠ 0`. -/
theorem dotProduct_self_ne_zero_iff {a : n → ℝ} : a ⬝ᵥ a ≠ 0 ↔ a ≠ 0 :=
  not_congr dotProduct_self_eq_zero

/-- Real hyperplane feasibility of `kaczmarzStep` under `a ≠ 0`. -/
theorem dotProduct_kaczmarzStep_of_ne_zero {a : n → ℝ} (ha : a ≠ 0) (b : ℝ) (x : n → ℝ) :
    a ⬝ᵥ kaczmarzStep a b x = b :=
  dotProduct_kaczmarzStep (dotProduct_self_ne_zero_iff.mpr ha) b x

/-- Real error orthogonality of `kaczmarzStep` under `a ≠ 0` and `a ⬝ᵥ x_star = b`. -/
theorem dotProduct_kaczmarzStep_sub_eq_zero_of_ne_zero {a : n → ℝ} (ha : a ≠ 0) {b : ℝ}
    {x x_star : n → ℝ} (hx_star : a ⬝ᵥ x_star = b) :
    a ⬝ᵥ (kaczmarzStep a b x - x_star) = 0 :=
  dotProduct_kaczmarzStep_sub_eq_zero (dotProduct_self_ne_zero_iff.mpr ha) hx_star

/-- **Euclidean Pythagorean error splitting for classical Kaczmarz.** -/
theorem dotProduct_sub_self_eq_kaczmarzStep_add {a : n → ℝ} (ha : a ≠ 0) {b : ℝ}
    {x x_star : n → ℝ} (hx_star : a ⬝ᵥ x_star = b) :
    let xNext := kaczmarzStep a b x
    (x - x_star) ⬝ᵥ (x - x_star) =
      (xNext - x_star) ⬝ᵥ (xNext - x_star) + (a ⬝ᵥ x - b) ^ 2 / (a ⬝ᵥ a) := by
  intro xNext
  have haa : a ⬝ᵥ a ≠ 0 := dotProduct_self_ne_zero_iff.mpr ha
  have horth : (xNext - x_star) ⬝ᵥ a = 0 := by
    rw [dotProduct_comm]; exact dotProduct_kaczmarzStep_sub_eq_zero haa hx_star
  let c : ℝ := (a ⬝ᵥ x - b) / (a ⬝ᵥ a)
  have hdiff : x - x_star = (xNext - x_star) + c • a := by
    simp only [xNext, kaczmarzStep_def, c]; abel
  have hstep : (c • a) ⬝ᵥ (c • a) = (a ⬝ᵥ x - b) ^ 2 / (a ⬝ᵥ a) := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    simp only [c]; field_simp [haa]
  conv_lhs => rw [hdiff]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
    horth, smul_eq_mul, mul_zero, add_zero, dotProduct_comm a (xNext - x_star), horth,
    smul_eq_mul, mul_zero, zero_add, hstep]

/-- Monotone Euclidean error reduction for classical Kaczmarz (`a ≠ 0`, `a ⬝ᵥ x_star = b`). -/
theorem dotProduct_kaczmarzStep_sub_self_le {a : n → ℝ} (ha : a ≠ 0) {b : ℝ} {x x_star : n → ℝ}
    (hx_star : a ⬝ᵥ x_star = b) :
    (kaczmarzStep a b x - x_star) ⬝ᵥ (kaczmarzStep a b x - x_star) ≤
      (x - x_star) ⬝ᵥ (x - x_star) := by
  have hsplit := dotProduct_sub_self_eq_kaczmarzStep_add ha hx_star (x := x)
  dsimp only at hsplit; rw [hsplit]
  exact le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (by simpa using dotProduct_star_self_nonneg a))

/-- Strict Euclidean error reduction for classical Kaczmarz whenever `a ⬝ᵥ x ≠ b`. -/
theorem dotProduct_kaczmarzStep_sub_self_lt {a : n → ℝ} (ha : a ≠ 0) {b : ℝ} {x x_star : n → ℝ}
    (hx_star : a ⬝ᵥ x_star = b) (hx : a ⬝ᵥ x ≠ b) :
    (kaczmarzStep a b x - x_star) ⬝ᵥ (kaczmarzStep a b x - x_star) <
      (x - x_star) ⬝ᵥ (x - x_star) := by
  have hsplit := dotProduct_sub_self_eq_kaczmarzStep_add ha hx_star (x := x)
  dsimp only at hsplit; rw [hsplit]
  have haa_pos : 0 < a ⬝ᵥ a := by simpa using dotProduct_star_self_pos_iff.mpr ha
  exact lt_add_of_pos_right _ (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) haa_pos)

/-- Step-wise Euclidean Pythagorean splitting around `xNext = kaczmarzStep a b x` for
`a ⬝ᵥ z = b`. -/
theorem dotProduct_sub_eq_kaczmarzStep_sub_add {a : n → ℝ} (ha : a ≠ 0) {b : ℝ}
    (x : n → ℝ) {z : n → ℝ} (hz : a ⬝ᵥ z = b) :
    let xNext := kaczmarzStep a b x
    (z - x) ⬝ᵥ (z - x) = (xNext - x) ⬝ᵥ (xNext - x) + (z - xNext) ⬝ᵥ (z - xNext) := by
  intro xNext
  have horth : a ⬝ᵥ (z - xNext) = 0 := by
    rw [dotProduct_sub, hz, dotProduct_kaczmarzStep_of_ne_zero ha, sub_self]
  let c : ℝ := (a ⬝ᵥ x - b) / (a ⬝ᵥ a)
  have hxNext_sub : xNext - x = (-c) • a := by
    simp only [xNext, kaczmarzStep_def, c, neg_smul]; abel
  have horth_step : (xNext - x) ⬝ᵥ (z - xNext) = 0 := by
    rw [hxNext_sub, smul_dotProduct, horth, smul_eq_mul, mul_zero]
  have hsplit : z - x = (xNext - x) + (z - xNext) := by abel
  conv_lhs => rw [hsplit]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, horth_step,
    dotProduct_comm (z - xNext) (xNext - x), horth_step, add_zero, zero_add]

/-- **Variational hyperplane projection (`IsLeast`).** For `a ≠ 0`, `xNext = kaczmarzStep a b x`
minimizes `(z - x) ⬝ᵥ (z - x)` over `{z : n → ℝ | a ⬝ᵥ z = b}`. -/
theorem isLeast_dotProduct_sub_kaczmarzStep {a : n → ℝ} (ha : a ≠ 0) (b : ℝ) (x : n → ℝ) :
    let xNext := kaczmarzStep a b x
    IsLeast ((fun z : n → ℝ ↦ (z - x) ⬝ᵥ (z - x)) '' {z | a ⬝ᵥ z = b})
      ((xNext - x) ⬝ᵥ (xNext - x)) := by
  intro xNext
  refine ⟨⟨xNext, dotProduct_kaczmarzStep_of_ne_zero ha b x, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; dsimp only
  rw [dotProduct_sub_eq_kaczmarzStep_sub_add ha x hz]
  exact le_add_of_nonneg_right (by simpa using dotProduct_star_self_nonneg (z - xNext))

/-- Uniqueness of the Euclidean hyperplane projection onto `{z | a ⬝ᵥ z = b}`. -/
theorem eq_kaczmarzStep_iff_dotProduct_sub_eq {a : n → ℝ} (ha : a ≠ 0) (b : ℝ) (x : n → ℝ)
    {z : n → ℝ} (hz : a ⬝ᵥ z = b) :
    let xNext := kaczmarzStep a b x
    (z - x) ⬝ᵥ (z - x) = (xNext - x) ⬝ᵥ (xNext - x) ↔ z = xNext := by
  intro xNext
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsplit := dotProduct_sub_eq_kaczmarzStep_sub_add ha x hz
  dsimp only at hsplit; rw [heq] at hsplit
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by linarith))

/-- `EuclideanSpace` norm-squared version of `Matrix.isLeast_dotProduct_sub_kaczmarzStep`. -/
theorem isLeast_norm_sq_sub_kaczmarzStep {a : n → ℝ} (ha : a ≠ 0) (b : ℝ) (x : n → ℝ) :
    let xNext := kaczmarzStep a b x
    IsLeast ((fun z : n → ℝ ↦ ‖WithLp.toLp 2 (z - x)‖ ^ 2) '' {z | a ⬝ᵥ z = b})
      (‖WithLp.toLp 2 (xNext - x)‖ ^ 2) := by
  have hnorm (u : n → ℝ) : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  simpa only [hnorm] using isLeast_dotProduct_sub_kaczmarzStep ha b x

end ClassicalRowReal

/-! ### 2. Matrix-Weighted Single-Row Kaczmarz Step -/

section WeightedSingleRowField

variable {K n : Type*} [Field K] [Fintype n]

/-- Matrix-weighted single-row Kaczmarz step
`x - ((a ⬝ᵥ x - b) / (a ⬝ᵥ (W *ᵥ a))) • (W *ᵥ a)`. -/
@[expose]
def weightedKaczmarzStep (W : Matrix n n K) (a : n → K) (b : K) (x : n → K) : n → K :=
  x - ((a ⬝ᵥ x - b) / (a ⬝ᵥ (W *ᵥ a))) • (W *ᵥ a)

/-- Definitional formula for `Matrix.weightedKaczmarzStep`. -/
theorem weightedKaczmarzStep_def (W : Matrix n n K) (a : n → K) (b : K) (x : n → K) :
    weightedKaczmarzStep W a b x = x - ((a ⬝ᵥ x - b) / (a ⬝ᵥ (W *ᵥ a))) • (W *ᵥ a) := rfl

@[simp, grind =]
theorem weightedKaczmarzStep_one [DecidableEq n] (a : n → K) (b : K) (x : n → K) :
    weightedKaczmarzStep (1 : Matrix n n K) a b x = kaczmarzStep a b x := by
  simp [weightedKaczmarzStep_def, kaczmarzStep_def]

@[simp, grind =]
theorem weightedKaczmarzStep_zero_left (a : n → K) (b : K) (x : n → K) :
    weightedKaczmarzStep (0 : Matrix n n K) a b x = x := by simp [weightedKaczmarzStep_def]

@[simp, grind =]
theorem weightedKaczmarzStep_zero_vec (W : Matrix n n K) (b : K) (x : n → K) :
    weightedKaczmarzStep W (0 : n → K) b x = x := by simp [weightedKaczmarzStep_def]

/-- Any feasible iterate `a ⬝ᵥ x = b` is fixed by `weightedKaczmarzStep W a b`. -/
theorem weightedKaczmarzStep_of_dotProduct_eq (W : Matrix n n K) {a : n → K} {b : K} {x : n → K}
    (hx : a ⬝ᵥ x = b) : weightedKaczmarzStep W a b x = x := by
  simp [weightedKaczmarzStep_def, hx]

/-- Whenever `a ⬝ᵥ (W *ᵥ a) ≠ 0`, `weightedKaczmarzStep W a b x` satisfies `a ⬝ᵥ z = b`. -/
theorem dotProduct_weightedKaczmarzStep {W : Matrix n n K} {a : n → K}
    (hWa : a ⬝ᵥ (W *ᵥ a) ≠ 0) (b : K) (x : n → K) :
    a ⬝ᵥ weightedKaczmarzStep W a b x = b := by
  rw [weightedKaczmarzStep_def, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ hWa, sub_sub_cancel]

/-- Error-propagation formula for `weightedKaczmarzStep` relative to `a ⬝ᵥ x_star = b`. -/
theorem weightedKaczmarzStep_sub_eq (W : Matrix n n K) {a : n → K} {b : K} {x x_star : n → K}
    (hx_star : a ⬝ᵥ x_star = b) :
    weightedKaczmarzStep W a b x - x_star =
      x - x_star - ((a ⬝ᵥ (x - x_star)) / (a ⬝ᵥ (W *ᵥ a))) • (W *ᵥ a) := by
  rw [weightedKaczmarzStep_def, dotProduct_sub, hx_star, sub_right_comm]

/-- When `a ⬝ᵥ (W *ᵥ a) ≠ 0` and `a ⬝ᵥ x_star = b`, `weightedKaczmarzStep W a b x - x_star`
is orthogonal to `a`. -/
theorem dotProduct_weightedKaczmarzStep_sub_eq_zero {W : Matrix n n K} {a : n → K}
    (hWa : a ⬝ᵥ (W *ᵥ a) ≠ 0) {b : K} {x x_star : n → K} (hx_star : a ⬝ᵥ x_star = b) :
    a ⬝ᵥ (weightedKaczmarzStep W a b x - x_star) = 0 := by
  rw [dotProduct_sub, dotProduct_weightedKaczmarzStep hWa, hx_star, sub_self]

/-- When `a ⬝ᵥ (W *ᵥ a) ≠ 0`, `weightedKaczmarzStep W a b` is idempotent. -/
theorem weightedKaczmarzStep_idem {W : Matrix n n K} {a : n → K} (hWa : a ⬝ᵥ (W *ᵥ a) ≠ 0)
    (b : K) (x : n → K) :
    weightedKaczmarzStep W a b (weightedKaczmarzStep W a b x) =
      weightedKaczmarzStep W a b x :=
  weightedKaczmarzStep_of_dotProduct_eq W (dotProduct_weightedKaczmarzStep hWa b x)

end WeightedSingleRowField

section WeightedSingleRowReal

variable {n : Type*} [Fintype n]

/-- For real SPD `W`, `a ⬝ᵥ (W *ᵥ a) ≠ 0` holds if and only if `a ≠ 0`. -/
theorem dotProduct_posDef_mulVec_ne_zero_iff {W : Matrix n n ℝ} (hW : W.PosDef) {a : n → ℝ} :
    a ⬝ᵥ (W *ᵥ a) ≠ 0 ↔ a ≠ 0 :=
  ⟨fun hWa ha ↦ hWa (by simp [ha]),
    fun ha ↦ (by simpa using hW.dotProduct_mulVec_pos ha : 0 < a ⬝ᵥ (W *ᵥ a)).ne'⟩

/-- For real SPD `W` and `a ≠ 0`, `weightedKaczmarzStep W a b x` satisfies `a ⬝ᵥ z = b`. -/
theorem dotProduct_weightedKaczmarzStep_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef) {a : n → ℝ}
    (ha : a ≠ 0) (b : ℝ) (x : n → ℝ) : a ⬝ᵥ weightedKaczmarzStep W a b x = b :=
  dotProduct_weightedKaczmarzStep ((dotProduct_posDef_mulVec_ne_zero_iff hW).mpr ha) b x

/-- Real SPD error orthogonality for `weightedKaczmarzStep`. -/
theorem dotProduct_weightedKaczmarzStep_sub_eq_zero_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef)
    {a : n → ℝ} (ha : a ≠ 0) {b : ℝ} {x x_star : n → ℝ} (hx_star : a ⬝ᵥ x_star = b) :
    a ⬝ᵥ (weightedKaczmarzStep W a b x - x_star) = 0 :=
  dotProduct_weightedKaczmarzStep_sub_eq_zero ((dotProduct_posDef_mulVec_ne_zero_iff hW).mpr ha)
    hx_star

end WeightedSingleRowReal

/-! ### 3. Matrix-Weighted Block Kaczmarz Step & Oblique Error Projector -/

section BlockKaczmarzRing

variable {R n m : Type*} [CommRing R] [Fintype n] [Fintype m] [DecidableEq m]

/-- Matrix-weighted block Kaczmarz step `x - (W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ (C *ᵥ x - d)`. -/
@[expose]
noncomputable def blockKaczmarzStep (W : Matrix n n R) (C : Matrix m n R) (d : m → R)
    (x : n → R) : n → R :=
  x - (W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ (C *ᵥ x - d)

/-- Definitional formula for `Matrix.blockKaczmarzStep`. -/
theorem blockKaczmarzStep_def (W : Matrix n n R) (C : Matrix m n R) (d : m → R) (x : n → R) :
    blockKaczmarzStep W C d x = x - (W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ (C *ᵥ x - d) := rfl

@[simp, grind =]
theorem blockKaczmarzStep_zero_left (C : Matrix m n R) (d : m → R) (x : n → R) :
    blockKaczmarzStep (0 : Matrix n n R) C d x = x := by simp [blockKaczmarzStep_def]

@[simp, grind =]
theorem blockKaczmarzStep_zero_mat (W : Matrix n n R) (d : m → R) (x : n → R) :
    blockKaczmarzStep W (0 : Matrix m n R) d x = x := by simp [blockKaczmarzStep_def]

/-- Any feasible iterate `C *ᵥ x = d` is fixed by `blockKaczmarzStep W C d`. -/
theorem blockKaczmarzStep_of_mulVec_eq (W : Matrix n n R) {C : Matrix m n R} {d : m → R}
    {x : n → R} (hx : C *ᵥ x = d) : blockKaczmarzStep W C d x = x := by
  simp [blockKaczmarzStep_def, hx]

/-- Column-oriented transpose formula for `Matrix.blockKaczmarzStep`. -/
theorem blockKaczmarzStep_transpose (W : Matrix n n R) (Q : Matrix n m R) (d : m → R)
    (x : n → R) :
    blockKaczmarzStep W Qᵀ d x = x - (W * Q * (Qᵀ * W * Q)⁻¹) *ᵥ (Qᵀ *ᵥ x - d) := by
  rw [blockKaczmarzStep_def, transpose_transpose]

/-- When `IsUnit (C * W * Cᵀ)`, `blockKaczmarzStep W C d x` satisfies `C *ᵥ z = d`. -/
theorem mulVec_blockKaczmarzStep {W : Matrix n n R} {C : Matrix m n R}
    (hCW : IsUnit (C * W * Cᵀ)) (d : m → R) (x : n → R) :
    C *ᵥ blockKaczmarzStep W C d x = d := by
  have hdet : IsUnit (C * W * Cᵀ).det := (isUnit_iff_isUnit_det _).mp hCW
  rw [blockKaczmarzStep_def, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc C (W * Cᵀ),
    ← Matrix.mul_assoc C W Cᵀ, mul_nonsing_inv _ hdet, one_mulVec, sub_sub_cancel]

/-- Column-oriented feasibility: if `IsUnit (Qᵀ * W * Q)`, then
`Qᵀ *ᵥ blockKaczmarzStep W Qᵀ d x = d`. -/
theorem mulVec_transpose_blockKaczmarzStep_transpose {W : Matrix n n R} {Q : Matrix n m R}
    (hQW : IsUnit (Qᵀ * W * Q)) (d : m → R) (x : n → R) :
    Qᵀ *ᵥ blockKaczmarzStep W Qᵀ d x = d :=
  mulVec_blockKaczmarzStep (by simpa only [transpose_transpose] using hQW) d x

/-- Oblique block-Kaczmarz error projector `1 - W * Cᵀ * (C * W * Cᵀ)⁻¹ * C`. -/
@[expose]
noncomputable def kaczmarzErrorProj [DecidableEq n] (W : Matrix n n R) (C : Matrix m n R) :
    Matrix n n R :=
  1 - W * Cᵀ * (C * W * Cᵀ)⁻¹ * C

/-- Definitional formula for `Matrix.kaczmarzErrorProj`. -/
theorem kaczmarzErrorProj_def [DecidableEq n] (W : Matrix n n R) (C : Matrix m n R) :
    kaczmarzErrorProj W C = 1 - W * Cᵀ * (C * W * Cᵀ)⁻¹ * C := rfl

@[simp, grind =]
theorem kaczmarzErrorProj_zero_left [DecidableEq n] (C : Matrix m n R) :
    kaczmarzErrorProj (0 : Matrix n n R) C = 1 := by simp [kaczmarzErrorProj_def]

@[simp, grind =]
theorem kaczmarzErrorProj_zero_right [DecidableEq n] (W : Matrix n n R) :
    kaczmarzErrorProj W (0 : Matrix m n R) = 1 := by simp [kaczmarzErrorProj_def]

/-- Error propagation via the oblique error projector: for any `x_star` with `C *ᵥ x_star = d`,
`blockKaczmarzStep W C d x - x_star = kaczmarzErrorProj W C *ᵥ (x - x_star)`. -/
theorem blockKaczmarzStep_sub_eq_kaczmarzErrorProj_mulVec [DecidableEq n] (W : Matrix n n R)
    {C : Matrix m n R} {d : m → R} {x x_star : n → R} (hx_star : C *ᵥ x_star = d) :
    blockKaczmarzStep W C d x - x_star = kaczmarzErrorProj W C *ᵥ (x - x_star) := by
  rw [blockKaczmarzStep_def, kaczmarzErrorProj_def, sub_mulVec, one_mulVec, ← hx_star,
    ← mulVec_sub, mulVec_mulVec, sub_right_comm]

/-- When `IsUnit (C * W * Cᵀ)`, `C * kaczmarzErrorProj W C = 0`. -/
theorem mul_kaczmarzErrorProj_eq_zero [DecidableEq n] {W : Matrix n n R} {C : Matrix m n R}
    (hCW : IsUnit (C * W * Cᵀ)) : C * kaczmarzErrorProj W C = 0 := by
  have hdet : IsUnit (C * W * Cᵀ).det := (isUnit_iff_isUnit_det _).mp hCW
  rw [kaczmarzErrorProj_def, Matrix.mul_sub, Matrix.mul_one]
  calc C - C * (W * Cᵀ * (C * W * Cᵀ)⁻¹ * C)
      = C - (C * W * Cᵀ) * (C * W * Cᵀ)⁻¹ * C := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]

/-- When `IsUnit (C * W * Cᵀ)`, `kaczmarzErrorProj W C * (W * Cᵀ) = 0`. -/
theorem kaczmarzErrorProj_mul_mul_transpose_eq_zero [DecidableEq n] {W : Matrix n n R}
    {C : Matrix m n R} (hCW : IsUnit (C * W * Cᵀ)) :
    kaczmarzErrorProj W C * (W * Cᵀ) = 0 := by
  have hdet : IsUnit (C * W * Cᵀ).det := (isUnit_iff_isUnit_det _).mp hCW
  rw [kaczmarzErrorProj_def, Matrix.sub_mul, Matrix.one_mul]
  calc W * Cᵀ - W * Cᵀ * (C * W * Cᵀ)⁻¹ * C * (W * Cᵀ)
      = W * Cᵀ - W * Cᵀ * ((C * W * Cᵀ)⁻¹ * (C * W * Cᵀ)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one, sub_self]

/-- When `IsUnit (C * W * Cᵀ)`, `kaczmarzErrorProj W C` is idempotent. -/
theorem mul_kaczmarzErrorProj_self [DecidableEq n] {W : Matrix n n R} {C : Matrix m n R}
    (hCW : IsUnit (C * W * Cᵀ)) :
    kaczmarzErrorProj W C * kaczmarzErrorProj W C = kaczmarzErrorProj W C := by
  calc kaczmarzErrorProj W C * kaczmarzErrorProj W C
      = kaczmarzErrorProj W C * (1 - W * Cᵀ * (C * W * Cᵀ)⁻¹ * C) := by rw [kaczmarzErrorProj_def]
    _ = kaczmarzErrorProj W C -
          (kaczmarzErrorProj W C * (W * Cᵀ)) * ((C * W * Cᵀ)⁻¹ * C) := by
          rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = kaczmarzErrorProj W C := by
          rw [kaczmarzErrorProj_mul_mul_transpose_eq_zero hCW, Matrix.zero_mul, sub_zero]

/-- When `IsUnit (C * W * Cᵀ)` and `C *ᵥ x_star = d`, `blockKaczmarzStep W C d x - x_star`
lies in `ker C`. -/
theorem mulVec_blockKaczmarzStep_sub_eq_zero {W : Matrix n n R} {C : Matrix m n R}
    (hCW : IsUnit (C * W * Cᵀ)) {d : m → R} {x x_star : n → R} (hx_star : C *ᵥ x_star = d) :
    C *ᵥ (blockKaczmarzStep W C d x - x_star) = 0 := by
  rw [mulVec_sub, mulVec_blockKaczmarzStep hCW, hx_star, sub_self]

/-- Column-oriented mismatch orthogonality for `blockKaczmarzStep W Qᵀ d x`. -/
theorem mulVec_transpose_blockKaczmarzStep_transpose_sub_eq_zero {W : Matrix n n R}
    {Q : Matrix n m R} (hQW : IsUnit (Qᵀ * W * Q)) {d : m → R} {x x_star : n → R}
    (hx_star : Qᵀ *ᵥ x_star = d) :
    Qᵀ *ᵥ (blockKaczmarzStep W Qᵀ d x - x_star) = 0 :=
  mulVec_blockKaczmarzStep_sub_eq_zero (by simpa only [transpose_transpose] using hQW) hx_star

/-- When `IsUnit (C * W * Cᵀ)`, `blockKaczmarzStep W C d` is idempotent. -/
theorem blockKaczmarzStep_idem {W : Matrix n n R} {C : Matrix m n R}
    (hCW : IsUnit (C * W * Cᵀ)) (d : m → R) (x : n → R) :
    blockKaczmarzStep W C d (blockKaczmarzStep W C d x) = blockKaczmarzStep W C d x :=
  blockKaczmarzStep_of_mulVec_eq W (mulVec_blockKaczmarzStep hCW d x)

end BlockKaczmarzRing

section BlockKaczmarzInvarianceField

variable {K n m : Type*} [Field K] [Fintype n] [Fintype m] [DecidableEq m]

private lemma diagonal_mul_diagonal_inv {s : m → K} (hs : ∀ j, s j ≠ 0) :
    diagonal s * diagonal s⁻¹ = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j; exact mul_inv_cancel₀ (hs j)

private lemma diagonal_inv_mul_diagonal {s : m → K} (hs : ∀ j, s j ≠ 0) :
    diagonal s⁻¹ * diagonal s = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j; exact inv_mul_cancel₀ (hs j)

/-- Unconditional diagonal congruence inversion over a field `K`: if `∀ j, s j ≠ 0`, then
`(diagonal s * M * diagonal s)⁻¹ = diagonal s⁻¹ * M⁻¹ * diagonal s⁻¹` for every `M`. -/
theorem inv_diagonal_mul_mul_diagonal (M : Matrix m m K) {s : m → K} (hs : ∀ j, s j ≠ 0) :
    (diagonal s * M * diagonal s)⁻¹ = diagonal s⁻¹ * M⁻¹ * diagonal s⁻¹ := by
  have hDD : diagonal s * diagonal s⁻¹ = 1 := diagonal_mul_diagonal_inv hs
  by_cases hM : IsUnit M
  · have hdet : IsUnit M.det := (isUnit_iff_isUnit_det _).mp hM
    refine Matrix.inv_eq_right_inv ?_
    calc (diagonal s * M * diagonal s) * (diagonal s⁻¹ * M⁻¹ * diagonal s⁻¹)
        = diagonal s * M * (diagonal s * diagonal s⁻¹) * M⁻¹ * diagonal s⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = diagonal s * (M * M⁻¹) * diagonal s⁻¹ := by
            rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one, hDD]
  · have hM_det : ¬ IsUnit M.det := mt (isUnit_iff_isUnit_det _).mpr hM
    have hM_det_zero : M.det = 0 := not_ne_iff.mp fun hne ↦ hM_det hne.isUnit
    have hDMD_det : ¬ IsUnit (diagonal s * M * diagonal s).det := by simp [det_mul, hM_det_zero]
    rw [nonsing_inv_apply_not_isUnit _ hDMD_det, nonsing_inv_apply_not_isUnit _ hM_det,
      Matrix.mul_zero, Matrix.zero_mul]

private lemma mul_transpose_inv_diagonal_left (W : Matrix n n K) (C : Matrix m n K)
    {s : m → K} (hs : ∀ j, s j ≠ 0) :
    W * (diagonal s * C)ᵀ * ((diagonal s * C) * W * (diagonal s * C)ᵀ)⁻¹ =
      W * Cᵀ * (C * W * Cᵀ)⁻¹ * diagonal s⁻¹ := by
  have hDD : diagonal s * diagonal s⁻¹ = 1 := diagonal_mul_diagonal_inv hs
  have hgram :
      (diagonal s * C) * W * (diagonal s * C)ᵀ = diagonal s * (C * W * Cᵀ) * diagonal s := by
    rw [transpose_mul, diagonal_transpose]; simp only [Matrix.mul_assoc]
  rw [hgram, inv_diagonal_mul_mul_diagonal (C * W * Cᵀ) hs, transpose_mul, diagonal_transpose]
  calc W * (Cᵀ * diagonal s) * (diagonal s⁻¹ * (C * W * Cᵀ)⁻¹ * diagonal s⁻¹)
      = W * Cᵀ * (diagonal s * diagonal s⁻¹) * (C * W * Cᵀ)⁻¹ * diagonal s⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = W * Cᵀ * (C * W * Cᵀ)⁻¹ * diagonal s⁻¹ := by rw [hDD, Matrix.mul_one]

/-- Unconditional diagonal row-rescaling invariance for `blockKaczmarzStep`. -/
theorem blockKaczmarzStep_diagonal_mul (W : Matrix n n K) (C : Matrix m n K) (d : m → K)
    (x : n → K) {s : m → K} (hs : ∀ j, s j ≠ 0) :
    blockKaczmarzStep W (diagonal s * C) (diagonal s *ᵥ d) x = blockKaczmarzStep W C d x := by
  have hDD : diagonal s⁻¹ * diagonal s = 1 := diagonal_inv_mul_diagonal hs
  have hsub : (diagonal s * C) *ᵥ x - diagonal s *ᵥ d = diagonal s *ᵥ (C *ᵥ x - d) := by
    rw [← mulVec_mulVec, ← mulVec_sub]
  rw [blockKaczmarzStep_def, blockKaczmarzStep_def, mul_transpose_inv_diagonal_left W C hs, hsub,
    mulVec_mulVec, Matrix.mul_assoc, hDD, Matrix.mul_one]

/-- Unconditional diagonal column-rescaling invariance for `blockKaczmarzStep`. -/
theorem blockKaczmarzStep_mul_diagonal_transpose (W : Matrix n n K) (Q : Matrix n m K)
    (d : m → K) (x : n → K) {s : m → K} (hs : ∀ j, s j ≠ 0) :
    blockKaczmarzStep W (Q * diagonal s)ᵀ (diagonal s *ᵥ d) x = blockKaczmarzStep W Qᵀ d x := by
  rw [transpose_mul, diagonal_transpose]
  exact blockKaczmarzStep_diagonal_mul W Qᵀ d x hs

/-- Unconditional diagonal row-rescaling invariance for `kaczmarzErrorProj`. -/
theorem kaczmarzErrorProj_diagonal_mul [DecidableEq n] (W : Matrix n n K) (C : Matrix m n K)
    {s : m → K} (hs : ∀ j, s j ≠ 0) :
    kaczmarzErrorProj W (diagonal s * C) = kaczmarzErrorProj W C := by
  have hDD : diagonal s⁻¹ * diagonal s = 1 := diagonal_inv_mul_diagonal hs
  rw [kaczmarzErrorProj_def, kaczmarzErrorProj_def, mul_transpose_inv_diagonal_left W C hs]
  congr 1
  calc W * Cᵀ * (C * W * Cᵀ)⁻¹ * diagonal s⁻¹ * (diagonal s * C)
      = W * Cᵀ * (C * W * Cᵀ)⁻¹ * (diagonal s⁻¹ * diagonal s) * C := by
          simp only [Matrix.mul_assoc]
    _ = W * Cᵀ * (C * W * Cᵀ)⁻¹ * C := by rw [hDD, Matrix.mul_one]

/-- Single-row specialization over `[Unique m]`: `blockKaczmarzStep` reduces unconditionally to
`weightedKaczmarzStep`. -/
theorem blockKaczmarzStep_replicateRow [Unique m] (W : Matrix n n K) (a : n → K) (b : m → K)
    (x : n → K) :
    blockKaczmarzStep W (replicateRow m a) b x = weightedKaczmarzStep W a (b default) x := by
  have hgram :
      replicateRow m a * W * (replicateRow m a)ᵀ = diagonal (fun _ : m ↦ a ⬝ᵥ (W *ᵥ a)) := by
    rw [transpose_replicateRow, ← replicateRow_vecMul, replicateRow_mul_replicateCol]
    simp_rw [← dotProduct_mulVec]
    exact (diagonal_unique (fun _ : m ↦ a ⬝ᵥ (W *ᵥ a))).symm
  have hinv :
      (replicateRow m a * W * (replicateRow m a)ᵀ)⁻¹ =
        diagonal (fun _ : m ↦ (a ⬝ᵥ (W *ᵥ a))⁻¹) := by
    rw [hgram]
    by_cases hc : a ⬝ᵥ (W *ᵥ a) = 0
    · simp [hc]
    · refine Matrix.inv_eq_right_inv ?_
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext _; exact mul_inv_cancel₀ hc
  rw [blockKaczmarzStep_def, weightedKaczmarzStep_def, hinv, transpose_replicateRow,
    ← replicateCol_mulVec]
  ext i
  simp [mulVec, dotProduct, replicateRow_apply, replicateCol_apply, div_eq_mul_inv, mul_assoc]
  ring

/-- `Fin 1` specialization of `Matrix.blockKaczmarzStep_replicateRow`. -/
theorem blockKaczmarzStep_replicateRow_fin_one (W : Matrix n n K) (a : n → K) (b : K)
    (x : n → K) :
    blockKaczmarzStep W (replicateRow (Fin 1) a) (fun _ ↦ b) x = weightedKaczmarzStep W a b x :=
  blockKaczmarzStep_replicateRow W a (fun _ ↦ b) x

end BlockKaczmarzInvarianceField

/-! ### 4. Real Pseudoinverse Block Kaczmarz & Variational Optimality -/

section BlockKaczmarzReal

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Over `ℝ`, `blockKaczmarzStep` expresses the update in terms of `weightedMinNormSol`. -/
theorem blockKaczmarzStep_eq_sub_weightedMinNormSol [DecidableEq m] (W : Matrix n n ℝ)
    (C : Matrix m n ℝ) (d : m → ℝ) (x : n → ℝ) :
    blockKaczmarzStep W C d x = x - weightedMinNormSol W C (C *ᵥ x - d) := by
  rw [blockKaczmarzStep_def, weightedMinNormSol_def]

/-- Pseudoinverse matrix-weighted block Kaczmarz step
`x - weightedMinNormSolPinv W C (C *ᵥ x - d)` without Gram invertibility assumptions. -/
@[expose]
noncomputable def blockKaczmarzStepPinv (W : Matrix n n ℝ) (C : Matrix m n ℝ) (d : m → ℝ)
    (x : n → ℝ) : n → ℝ :=
  x - weightedMinNormSolPinv W C (C *ᵥ x - d)

/-- Definitional formula for `Matrix.blockKaczmarzStepPinv`. -/
theorem blockKaczmarzStepPinv_def (W : Matrix n n ℝ) (C : Matrix m n ℝ) (d : m → ℝ)
    (x : n → ℝ) :
    blockKaczmarzStepPinv W C d x = x - weightedMinNormSolPinv W C (C *ᵥ x - d) := rfl

/-- Explicit Moore–Penrose formula for `Matrix.blockKaczmarzStepPinv`. -/
theorem blockKaczmarzStepPinv_eq_sub_mulVec_pinv (W : Matrix n n ℝ) (C : Matrix m n ℝ)
    (d : m → ℝ) (x : n → ℝ) :
    blockKaczmarzStepPinv W C d x = x - (W * Cᵀ * (C * W * Cᵀ).pinv) *ᵥ (C *ᵥ x - d) := by
  rw [blockKaczmarzStepPinv_def, weightedMinNormSolPinv_def]

@[simp, grind =]
theorem blockKaczmarzStepPinv_zero_left (C : Matrix m n ℝ) (d : m → ℝ) (x : n → ℝ) :
    blockKaczmarzStepPinv (0 : Matrix n n ℝ) C d x = x := by
  simp [blockKaczmarzStepPinv_eq_sub_mulVec_pinv]

@[simp, grind =]
theorem blockKaczmarzStepPinv_zero_mat (W : Matrix n n ℝ) (d : m → ℝ) (x : n → ℝ) :
    blockKaczmarzStepPinv W (0 : Matrix m n ℝ) d x = x := by
  simp [blockKaczmarzStepPinv_eq_sub_mulVec_pinv]

/-- Any feasible iterate `C *ᵥ x = d` is fixed by `blockKaczmarzStepPinv W C d`. -/
theorem blockKaczmarzStepPinv_of_mulVec_eq (W : Matrix n n ℝ) {C : Matrix m n ℝ} {d : m → ℝ}
    {x : n → ℝ} (hx : C *ᵥ x = d) : blockKaczmarzStepPinv W C d x = x := by
  simp [blockKaczmarzStepPinv_def, hx]

/-- When `IsUnit (C * W * Cᵀ)`, `blockKaczmarzStepPinv` coincides with `blockKaczmarzStep`. -/
theorem blockKaczmarzStepPinv_eq_blockKaczmarzStep [DecidableEq m] {W : Matrix n n ℝ}
    {C : Matrix m n ℝ} (hCW : IsUnit (C * W * Cᵀ)) (d : m → ℝ) (x : n → ℝ) :
    blockKaczmarzStepPinv W C d x = blockKaczmarzStep W C d x := by
  rw [blockKaczmarzStepPinv_def, blockKaczmarzStep_eq_sub_weightedMinNormSol,
    weightedMinNormSolPinv_eq_weightedMinNormSol hCW]

/-- For real SPD `W` and consistent `hd : ∃ z, C *ᵥ z = d`,
`C *ᵥ blockKaczmarzStepPinv W C d x = d` without assuming `IsUnit (C * W * Cᵀ)`. -/
theorem mulVec_blockKaczmarzStepPinv {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix m n ℝ}
    {d : m → ℝ} (hd : ∃ z : n → ℝ, C *ᵥ z = d) (x : n → ℝ) :
    C *ᵥ blockKaczmarzStepPinv W C d x = d := by
  obtain ⟨z₀, rfl⟩ := hd
  have hres : ∃ z : n → ℝ, C *ᵥ z = C *ᵥ x - C *ᵥ z₀ := ⟨x - z₀, mulVec_sub C x z₀⟩
  rw [blockKaczmarzStepPinv_def, mulVec_sub, mulVec_weightedMinNormSolPinv hW hres, sub_sub_cancel]

/-- For real SPD `W` and `C *ᵥ x_star = d`, the updated error lies in `ker C`. -/
theorem mulVec_blockKaczmarzStepPinv_sub_eq_zero {W : Matrix n n ℝ} (hW : W.PosDef)
    {C : Matrix m n ℝ} {d : m → ℝ} {x x_star : n → ℝ} (hx_star : C *ᵥ x_star = d) :
    C *ᵥ (blockKaczmarzStepPinv W C d x - x_star) = 0 := by
  rw [mulVec_sub, mulVec_blockKaczmarzStepPinv hW ⟨x_star, hx_star⟩, hx_star, sub_self]

/-- For real SPD `W` and consistent `d`, `blockKaczmarzStepPinv W C d` is idempotent. -/
theorem blockKaczmarzStepPinv_idem {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix m n ℝ}
    {d : m → ℝ} (hd : ∃ z : n → ℝ, C *ᵥ z = d) (x : n → ℝ) :
    blockKaczmarzStepPinv W C d (blockKaczmarzStepPinv W C d x) =
      blockKaczmarzStepPinv W C d x :=
  blockKaczmarzStepPinv_of_mulVec_eq W (mulVec_blockKaczmarzStepPinv hW hd x)

/-- **Unconditional zero-row padding invariance.** Appending arbitrary zero rows to `C` and zero
entries to `d` leaves `blockKaczmarzStepPinv W C d x` unchanged for every `W : Matrix n n ℝ`. -/
theorem blockKaczmarzStepPinv_elim_zero {p : Type*} [Fintype p] (W : Matrix n n ℝ)
    (C : Matrix m n ℝ) (d : m → ℝ) (x : n → ℝ) :
    blockKaczmarzStepPinv W (Matrix.of (Sum.elim C (0 : Matrix p n ℝ)))
        (Sum.elim d (0 : p → ℝ)) x =
      blockKaczmarzStepPinv W C d x := by
  let C' : Matrix (m ⊕ p) n ℝ := Matrix.of (Sum.elim C (0 : Matrix p n ℝ))
  let d' : m ⊕ p → ℝ := Sum.elim d (0 : p → ℝ)
  have hC'_inl (i : m) (k : n) : C' (Sum.inl i) k = C i k := rfl
  have hC'_inr (i : p) (k : n) : C' (Sum.inr i) k = 0 := rfl
  have hgram :
      C' * W * C'ᵀ =
        fromBlocks (C * W * Cᵀ) (0 : Matrix m p ℝ) (0 : Matrix p m ℝ) (0 : Matrix p p ℝ) := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, hC'_inl, hC'_inr]
  have hpinv :
      (C' * W * C'ᵀ).pinv =
        fromBlocks (C * W * Cᵀ).pinv (0 : Matrix m p ℝ) (0 : Matrix p m ℝ)
          (0 : Matrix p p ℝ) := by
    rw [hgram]; exact pinv_fromBlocks_zero (C * W * Cᵀ)
  have hres : C' *ᵥ x - d' = Sum.elim (C *ᵥ x - d) (0 : p → ℝ) := by
    ext (i | i) <;> simp [d', mulVec, dotProduct, hC'_inl, hC'_inr]
  have hc1 : (Sum.elim (C *ᵥ x - d) (0 : p → ℝ)) ∘ Sum.inl = C *ᵥ x - d := rfl
  have hc2 : (Sum.elim (C *ᵥ x - d) (0 : p → ℝ)) ∘ Sum.inr = 0 := rfl
  have hpinv_mul :
      (C' * W * C'ᵀ).pinv *ᵥ (C' *ᵥ x - d') =
        Sum.elim ((C * W * Cᵀ).pinv *ᵥ (C *ᵥ x - d)) (0 : p → ℝ) := by
    rw [hpinv, hres, fromBlocks_mulVec, hc1, hc2]; simp
  have hCt_elim (u : m → ℝ) : C'ᵀ *ᵥ Sum.elim u (0 : p → ℝ) = Cᵀ *ᵥ u := by
    ext k; simp [mulVec, dotProduct, Fintype.sum_sum_type, hC'_inl, hC'_inr]
  rw [blockKaczmarzStepPinv_eq_sub_mulVec_pinv, blockKaczmarzStepPinv_eq_sub_mulVec_pinv]
  congr 1
  calc (W * C'ᵀ * (C' * W * C'ᵀ).pinv) *ᵥ (C' *ᵥ x - d')
      = (W * (C'ᵀ * (C' * W * C'ᵀ).pinv)) *ᵥ (C' *ᵥ x - d') := by rw [Matrix.mul_assoc]
    _ = W *ᵥ (C'ᵀ *ᵥ ((C' * W * C'ᵀ).pinv *ᵥ (C' *ᵥ x - d'))) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
    _ = W *ᵥ (Cᵀ *ᵥ ((C * W * Cᵀ).pinv *ᵥ (C *ᵥ x - d))) := by rw [hpinv_mul, hCt_elim]
    _ = (W * Cᵀ * (C * W * Cᵀ).pinv) *ᵥ (C *ᵥ x - d) := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- **`W⁻¹`-weighted Pythagorean error decomposition for pseudoinverse block Kaczmarz.** -/
theorem weightedNormSq_sub_eq_blockKaczmarzStepPinv_add [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosDef) {C : Matrix m n ℝ} {d : m → ℝ} {x x_star : n → ℝ}
    (hx_star : C *ᵥ x_star = d) :
    let xNext := blockKaczmarzStepPinv W C d x
    (x - x_star) ⬝ᵥ (W⁻¹ *ᵥ (x - x_star)) =
      (xNext - x_star) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x_star)) +
        (x - xNext) ⬝ᵥ (W⁻¹ *ᵥ (x - xNext)) := by
  intro xNext
  have hd_err : ∃ z : n → ℝ, C *ᵥ z = C *ᵥ x - d := ⟨x - x_star, by rw [mulVec_sub, hx_star]⟩
  have hp : C *ᵥ (x - x_star) = C *ᵥ x - d := by rw [mulVec_sub, hx_star]
  have hdecomp := weightedNormSq_eq_weightedNormSq_weightedMinNormSolPinv_add hW hd_err hp
  dsimp only at hdecomp
  have hpStar : weightedMinNormSolPinv W C (C *ᵥ x - d) = x - xNext := by
    simp only [xNext, blockKaczmarzStepPinv_def, sub_sub_cancel]
  have hsub : x - x_star - (x - xNext) = xNext - x_star := by abel
  rw [hpStar, hsub, add_comm] at hdecomp
  exact hdecomp

/-- Monotone `W⁻¹`-error reduction for `blockKaczmarzStepPinv`. -/
theorem weightedNormSq_blockKaczmarzStepPinv_sub_le [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosDef) {C : Matrix m n ℝ} {d : m → ℝ} {x x_star : n → ℝ}
    (hx_star : C *ᵥ x_star = d) :
    let xNext := blockKaczmarzStepPinv W C d x
    (xNext - x_star) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x_star)) ≤
      (x - x_star) ⬝ᵥ (W⁻¹ *ᵥ (x - x_star)) := by
  intro xNext
  have hsplit := weightedNormSq_sub_eq_blockKaczmarzStepPinv_add hW hx_star (x := x)
  dsimp only at hsplit; rw [hsplit]
  exact le_add_of_nonneg_right
    (by simpa using hW.inv.posSemidef.dotProduct_mulVec_nonneg (x - xNext))

/-- Strict `W⁻¹`-error reduction for `blockKaczmarzStepPinv` whenever `C *ᵥ x ≠ d`. -/
theorem weightedNormSq_blockKaczmarzStepPinv_sub_lt [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosDef) {C : Matrix m n ℝ} {d : m → ℝ} {x x_star : n → ℝ}
    (hx_star : C *ᵥ x_star = d) (hx : C *ᵥ x ≠ d) :
    let xNext := blockKaczmarzStepPinv W C d x
    (xNext - x_star) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x_star)) <
      (x - x_star) ⬝ᵥ (W⁻¹ *ᵥ (x - x_star)) := by
  intro xNext
  have hsplit := weightedNormSq_sub_eq_blockKaczmarzStepPinv_add hW hx_star (x := x)
  dsimp only at hsplit; rw [hsplit]
  have hne : x - xNext ≠ 0 := fun hzero ↦
    hx (by rw [sub_eq_zero.mp hzero]; exact mulVec_blockKaczmarzStepPinv hW ⟨x_star, hx_star⟩ x)
  exact lt_add_of_pos_right _ (by simpa using hW.inv.dotProduct_mulVec_pos hne)

private lemma dotProduct_inv_neg_sub (W : Matrix n n ℝ) [DecidableEq n] (u v : n → ℝ) :
    (u - v) ⬝ᵥ (W⁻¹ *ᵥ (u - v)) = (v - u) ⬝ᵥ (W⁻¹ *ᵥ (v - u)) := by
  rw [show u - v = -(v - u) by abel, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Dual step-wise `W⁻¹`-Pythagorean splitting around `xNext = blockKaczmarzStepPinv W C d x`
for any feasible `z` (`C *ᵥ z = d`). -/
theorem weightedNormSq_sub_eq_blockKaczmarzStepPinv_sub_add [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosDef) {C : Matrix m n ℝ} {d : m → ℝ} (x : n → ℝ) {z : n → ℝ} (hz : C *ᵥ z = d) :
    let xNext := blockKaczmarzStepPinv W C d x
    (z - x) ⬝ᵥ (W⁻¹ *ᵥ (z - x)) =
      (xNext - x) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x)) + (z - xNext) ⬝ᵥ (W⁻¹ *ᵥ (z - xNext)) := by
  intro xNext
  have h := weightedNormSq_sub_eq_blockKaczmarzStepPinv_add hW (x := x) hz
  dsimp only at h
  rw [dotProduct_inv_neg_sub W z x, dotProduct_inv_neg_sub W xNext x,
    dotProduct_inv_neg_sub W z xNext, add_comm]
  exact h

/-- **Variational characterization (`IsLeast`) of `blockKaczmarzStepPinv`.** -/
theorem isLeast_weightedNormSq_sub_blockKaczmarzStepPinv [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosDef) (C : Matrix m n ℝ) {d : m → ℝ} (hd : ∃ z : n → ℝ, C *ᵥ z = d) (x : n → ℝ) :
    let xNext := blockKaczmarzStepPinv W C d x
    IsLeast ((fun z : n → ℝ ↦ (z - x) ⬝ᵥ (W⁻¹ *ᵥ (z - x))) '' {z | C *ᵥ z = d})
      ((xNext - x) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x))) := by
  intro xNext
  refine ⟨⟨xNext, mulVec_blockKaczmarzStepPinv hW hd x, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; dsimp only
  rw [weightedNormSq_sub_eq_blockKaczmarzStepPinv_sub_add hW x hz]
  exact le_add_of_nonneg_right
    (by simpa using hW.inv.posSemidef.dotProduct_mulVec_nonneg (z - xNext))

/-- Uniqueness of the `W⁻¹`-metric affine projection `blockKaczmarzStepPinv`. -/
theorem eq_blockKaczmarzStepPinv_iff_weightedNormSq_sub_eq [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosDef) {C : Matrix m n ℝ} {d : m → ℝ} (x : n → ℝ) {z : n → ℝ} (hz : C *ᵥ z = d) :
    let xNext := blockKaczmarzStepPinv W C d x
    (z - x) ⬝ᵥ (W⁻¹ *ᵥ (z - x)) = (xNext - x) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x)) ↔ z = xNext := by
  intro xNext
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsplit := weightedNormSq_sub_eq_blockKaczmarzStepPinv_sub_add hW x hz
  dsimp only at hsplit; rw [heq] at hsplit
  have hzero : (z - xNext) ⬝ᵥ (W⁻¹ *ᵥ (z - xNext)) = 0 := by linarith
  by_contra hne
  exact (by simpa using hW.inv.dotProduct_mulVec_pos (sub_ne_zero.mpr hne) :
    0 < (z - xNext) ⬝ᵥ (W⁻¹ *ᵥ (z - xNext))).ne' hzero

/-- Nonsingular `W⁻¹`-Pythagorean error decomposition for `blockKaczmarzStep`. -/
theorem weightedNormSq_sub_eq_blockKaczmarzStep_add [DecidableEq n] [DecidableEq m]
    {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix m n ℝ} (hCW : IsUnit (C * W * Cᵀ))
    {d : m → ℝ} {x x_star : n → ℝ} (hx_star : C *ᵥ x_star = d) :
    let xNext := blockKaczmarzStep W C d x
    (x - x_star) ⬝ᵥ (W⁻¹ *ᵥ (x - x_star)) =
      (xNext - x_star) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x_star)) +
        (x - xNext) ⬝ᵥ (W⁻¹ *ᵥ (x - xNext)) := by
  simpa only [blockKaczmarzStepPinv_eq_blockKaczmarzStep hCW] using
    weightedNormSq_sub_eq_blockKaczmarzStepPinv_add hW hx_star

/-- Nonsingular monotone `W⁻¹`-error reduction for `blockKaczmarzStep`. -/
theorem weightedNormSq_blockKaczmarzStep_sub_le [DecidableEq n] [DecidableEq m]
    {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix m n ℝ} (hCW : IsUnit (C * W * Cᵀ))
    {d : m → ℝ} {x x_star : n → ℝ} (hx_star : C *ᵥ x_star = d) :
    let xNext := blockKaczmarzStep W C d x
    (xNext - x_star) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x_star)) ≤
      (x - x_star) ⬝ᵥ (W⁻¹ *ᵥ (x - x_star)) := by
  simpa only [blockKaczmarzStepPinv_eq_blockKaczmarzStep hCW] using
    weightedNormSq_blockKaczmarzStepPinv_sub_le hW hx_star

/-- Nonsingular strict `W⁻¹`-error reduction for `blockKaczmarzStep` when `C *ᵥ x ≠ d`. -/
theorem weightedNormSq_blockKaczmarzStep_sub_lt [DecidableEq n] [DecidableEq m]
    {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix m n ℝ} (hCW : IsUnit (C * W * Cᵀ))
    {d : m → ℝ} {x x_star : n → ℝ} (hx_star : C *ᵥ x_star = d) (hx : C *ᵥ x ≠ d) :
    let xNext := blockKaczmarzStep W C d x
    (xNext - x_star) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x_star)) <
      (x - x_star) ⬝ᵥ (W⁻¹ *ᵥ (x - x_star)) := by
  simpa only [blockKaczmarzStepPinv_eq_blockKaczmarzStep hCW] using
    weightedNormSq_blockKaczmarzStepPinv_sub_lt hW hx_star hx

/-- Nonsingular variational characterization (`IsLeast`) for `blockKaczmarzStep`. -/
theorem isLeast_weightedNormSq_sub_blockKaczmarzStep [DecidableEq n] [DecidableEq m]
    {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix m n ℝ} (hCW : IsUnit (C * W * Cᵀ))
    (d : m → ℝ) (x : n → ℝ) :
    let xNext := blockKaczmarzStep W C d x
    IsLeast ((fun z : n → ℝ ↦ (z - x) ⬝ᵥ (W⁻¹ *ᵥ (z - x))) '' {z | C *ᵥ z = d})
      ((xNext - x) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x))) := by
  have hd : ∃ z : n → ℝ, C *ᵥ z = d :=
    ⟨blockKaczmarzStep W C d x, mulVec_blockKaczmarzStep hCW d x⟩
  simpa only [blockKaczmarzStepPinv_eq_blockKaczmarzStep hCW] using
    isLeast_weightedNormSq_sub_blockKaczmarzStepPinv hW C hd x

/-- Nonsingular uniqueness of the `W⁻¹`-metric affine projection `blockKaczmarzStep`. -/
theorem eq_blockKaczmarzStep_iff_weightedNormSq_sub_eq [DecidableEq n] [DecidableEq m]
    {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix m n ℝ} (hCW : IsUnit (C * W * Cᵀ))
    (d : m → ℝ) (x : n → ℝ) {z : n → ℝ} (hz : C *ᵥ z = d) :
    let xNext := blockKaczmarzStep W C d x
    (z - x) ⬝ᵥ (W⁻¹ *ᵥ (z - x)) = (xNext - x) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x)) ↔ z = xNext := by
  simpa only [blockKaczmarzStepPinv_eq_blockKaczmarzStep hCW] using
    eq_blockKaczmarzStepPinv_iff_weightedNormSq_sub_eq hW x hz

/-- `W⁻¹`-weighted Pythagorean error decomposition for matrix-weighted single-row Kaczmarz. -/
theorem weightedNormSq_sub_eq_weightedKaczmarzStep_add [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosDef) {a : n → ℝ} (ha : a ≠ 0) {b : ℝ} {x x_star : n → ℝ}
    (hx_star : a ⬝ᵥ x_star = b) :
    let xNext := weightedKaczmarzStep W a b x
    (x - x_star) ⬝ᵥ (W⁻¹ *ᵥ (x - x_star)) =
      (xNext - x_star) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x_star)) +
        (a ⬝ᵥ x - b) ^ 2 / (a ⬝ᵥ (W *ᵥ a)) := by
  intro xNext
  have hWa : a ⬝ᵥ (W *ᵥ a) ≠ 0 := (dotProduct_posDef_mulVec_ne_zero_iff hW).mpr ha
  have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW.isUnit
  have hWinv_W : W⁻¹ *ᵥ (W *ᵥ a) = a := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hW_det, one_mulVec]
  let c : ℝ := (a ⬝ᵥ x - b) / (a ⬝ᵥ (W *ᵥ a))
  have hdiff : x - x_star = (xNext - x_star) + c • (W *ᵥ a) := by
    simp only [xNext, weightedKaczmarzStep_def, c]; abel
  have hWinv_step : W⁻¹ *ᵥ (c • (W *ᵥ a)) = c • a := by rw [mulVec_smul, hWinv_W]
  have horth1 : (xNext - x_star) ⬝ᵥ (W⁻¹ *ᵥ (c • (W *ᵥ a))) = 0 := by
    rw [hWinv_step, dotProduct_smul, dotProduct_comm (xNext - x_star) a,
      dotProduct_weightedKaczmarzStep_sub_eq_zero hWa hx_star, smul_eq_mul, mul_zero]
  have hWinv_symm : W⁻¹ᵀ = W⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hW.inv.isHermitian.eq
  have horth2 : (c • (W *ᵥ a)) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x_star)) = 0 := by
    calc (c • (W *ᵥ a)) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x_star))
        = (xNext - x_star) ⬝ᵥ (W⁻¹ᵀ *ᵥ (c • (W *ᵥ a))) := by
            rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
      _ = 0 := by rw [hWinv_symm, horth1]
  have hstep :
      (c • (W *ᵥ a)) ⬝ᵥ (W⁻¹ *ᵥ (c • (W *ᵥ a))) = (a ⬝ᵥ x - b) ^ 2 / (a ⬝ᵥ (W *ᵥ a)) := by
    rw [hWinv_step, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (W *ᵥ a) a]
    simp only [c]; field_simp [hWa]
  conv_lhs => rw [hdiff]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2, hstep,
    add_zero, zero_add]

end BlockKaczmarzReal

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Concrete `2 × 3` real SPD block Kaczmarz witness demonstrating `W.PosDef`,
`IsUnit (C * W * Cᵀ)`, exact constraint satisfaction, mismatch orthogonality, and strict
`W⁻¹`-norm error reduction. -/
theorem blockKaczmarzStep_spd_two_three_witness :
    let W : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 3]
    let C : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 1]]
    let d : Fin 2 → ℝ := ![1, 5]
    let x : Fin 3 → ℝ := 0
    let x_star : Fin 3 → ℝ := ![1, 5, 0]
    let xNext := blockKaczmarzStep W C d x
    W.PosDef ∧ IsUnit (C * W * Cᵀ) ∧ C *ᵥ x_star = d ∧ C *ᵥ x ≠ d ∧
      C *ᵥ xNext = d ∧ C *ᵥ (xNext - x_star) = 0 ∧
      (xNext - x_star) ⬝ᵥ (W⁻¹ *ᵥ (xNext - x_star)) <
        (x - x_star) ⬝ᵥ (W⁻¹ *ᵥ (x - x_star)) := by
  intro W C d x x_star xNext
  have hW : W.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hgram : C * W * Cᵀ = diagonal ![1, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, C, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three]
    norm_num
  have hCW : IsUnit (C * W * Cᵀ) := by
    rw [hgram, isUnit_diagonal]
    exact Pi.isUnit_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hx_star : C *ᵥ x_star = d := by
    ext i; fin_cases i <;> simp [C, x_star, d, mulVec, dotProduct, Fin.sum_univ_three]
  have hx_ne : C *ᵥ x ≠ d := fun h ↦ by have h0 := congrFun h 0; simp [x, d] at h0
  exact ⟨hW, hCW, hx_star, hx_ne, mulVec_blockKaczmarzStep hCW d x,
    mulVec_blockKaczmarzStep_sub_eq_zero hCW hx_star,
    weightedNormSq_blockKaczmarzStep_sub_lt hW hCW hx_star hx_ne⟩

/-- Concrete rank-deficient `2 × 2` sharpness witness: for `C = !![1, 1; 0, 0]`, `d = ![2, 0]`,
`W = 1`, and `x = 0`, `C * W * Cᵀ` is singular so `C *ᵥ blockKaczmarzStep W C d x ≠ d`, while
`C *ᵥ blockKaczmarzStepPinv W C d x = d` and
`blockKaczmarzStepPinv W C d x = kaczmarzStep ![1, 1] 2 x`. -/
theorem blockKaczmarzStepPinv_rank_deficient_fin_two_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let d : Fin 2 → ℝ := ![2, 0]
    let x : Fin 2 → ℝ := 0
    W.PosDef ∧ ¬ IsUnit (C * W * Cᵀ) ∧ C *ᵥ blockKaczmarzStep W C d x ≠ d ∧
      C *ᵥ blockKaczmarzStepPinv W C d x = d ∧
      blockKaczmarzStepPinv W C d x = kaczmarzStep ![1, 1] 2 x := by
  intro W C d x
  have hW : W.PosDef := PosDef.one
  have hgram : C * W * Cᵀ = Matrix.of ![![(2 : ℝ), 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, C, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hCW_not : ¬ IsUnit (C * W * Cᵀ) := by
    intro h
    have hdet := (isUnit_iff_isUnit_det _).mp h
    exact hdet.ne_zero (by rw [hgram, det_fin_two]; norm_num)
  have hinv_zero : (C * W * Cᵀ)⁻¹ = 0 :=
    nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hCW_not)
  have hbk_ne : C *ᵥ blockKaczmarzStep W C d x ≠ d := fun h ↦ by
    have h0 := congrFun h 0; simp [blockKaczmarzStep_def, hinv_zero, x, d] at h0
  have hd : ∃ z : Fin 2 → ℝ, C *ᵥ z = d := ⟨![1, 1], by
    ext i; fin_cases i <;> simp [C, d, mulVec, dotProduct, Fin.sum_univ_two]; norm_num⟩
  have hpinv : (C * W * Cᵀ).pinv = Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 0]] := by
    rw [hgram]
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [IsHermitian]; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [IsHermitian]; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have heq : blockKaczmarzStepPinv W C d x = kaczmarzStep ![1, 1] 2 x := by
    rw [blockKaczmarzStepPinv_eq_sub_mulVec_pinv, hpinv, kaczmarzStep_def]
    ext i; fin_cases i <;>
      simp [W, C, d, x, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨hW, hCW_not, hbk_ne, mulVec_blockKaczmarzStepPinv hW hd x, heq⟩

end Witnesses

end Matrix
