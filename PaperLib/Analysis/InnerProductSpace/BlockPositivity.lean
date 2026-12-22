module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import TauCeti.Analysis.InnerProductSpace.Modulus

import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# General Two-by-Two Block Positivity, Contraction Factorizations, and Modulus Order Chains

This module develops the general (possibly singular) positivity theory of self-adjoint `2 × 2`
block operators `blockOp A (C†) C B` on `L²` direct sums `WithLp 2 (E₁ × E₂)` of complete Hilbert
spaces over `𝕜` (`[RCLike 𝕜]`), together with product block positivity, Loewner order monotonicity
under congruence and operator norms, and the contraction modulus chain
`K.modulus ≤ CFC.sqrt K.modulus ≤ 1`.

## Main declarations

* `ContinuousLinearMap.re_inner_blockOp_adjoint_self`,
  `ContinuousLinearMap.nonneg_left_of_blockOp_nonneg`,
  `ContinuousLinearMap.nonneg_right_of_blockOp_nonneg`: quadratic-form expansion and diagonal
  positivity extraction for `blockOp A (C†) C B`.
* `ContinuousLinearMap.blockOp_nonneg_tfae`, `ContinuousLinearMap.blockOp_nonneg_tfae_sq`,
  `ContinuousLinearMap.blockOp_nonneg_iff_norm_inner_le`,
  `ContinuousLinearMap.blockOp_nonneg_iff_norm_inner_sq_le`,
  `ContinuousLinearMap.blockOp_nonneg_iff_exists_contraction_comp_sqrt`,
  `ContinuousLinearMap.norm_inner_le_iff_exists_contraction_comp_sqrt`: three-way equivalence
  between `0 ≤ blockOp A (C†) C B`, the off-diagonal inner-product bound
  `‖⟪C x, y⟫_𝕜‖ ≤ √(re ⟪A x, x⟫_𝕜 * re ⟪B y, y⟫_𝕜)` (and its squared form), and the contraction
  factorization `C = CFC.sqrt B ∘L K ∘L CFC.sqrt A` with `‖K‖ ≤ 1`, without invertibility
  assumptions on `A` or `B`.
* `ContinuousLinearMap.blockOp_adjoint_comp_nonneg`,
  `ContinuousLinearMap.exists_contraction_adjoint_comp`: positivity of the product block
  `blockOp (B† ∘L B) (B† ∘L A) (A† ∘L B) (A† ∘L A)` and contraction factorization
  `A† ∘L B = A.modulus ∘L K ∘L B.modulus`.
* `ContinuousLinearMap.re_inner_le_of_le`, `ContinuousLinearMap.re_inner_right_le_of_le`,
  `ContinuousLinearMap.conj_le_conj_of_le`,
  `ContinuousLinearMap.modulus_le_one_of_norm_le_one`,
  `ContinuousLinearMap.adjoint_modulus_le_one_of_norm_le_one`,
  `ContinuousLinearMap.modulus_le_sqrt_modulus_of_norm_le_one`,
  `ContinuousLinearMap.sqrt_modulus_le_one_of_norm_le_one`,
  `ContinuousLinearMap.adjoint_modulus_le_sqrt_modulus_of_norm_le_one`,
  `ContinuousLinearMap.sqrt_adjoint_modulus_le_one_of_norm_le_one`: Loewner order monotonicity
  under quadratic forms, congruences, and operator norms, and the contraction modulus chain.
* `ContinuousLinearMap.exists_singular_blockOp_nonneg_complex_fin_two`,
  `ContinuousLinearMap.exists_not_blockOp_nonneg_complex_fin_two`: positive (singular) and negative
  non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)`.
-/

@[expose] public section
noncomputable section
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

section BlockQuadraticForm

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]

/-- Real quadratic-form expansion of `blockOp A (C†) C B` on `WithLp 2 (E₁ × E₂)`. -/
theorem re_inner_blockOp_adjoint_self (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₂) (C : E₁ →L[𝕜] E₂)
    (x : WithLp 2 (E₁ × E₂)) :
    RCLike.re ⟪x, blockOp A (C†) C B x⟫_𝕜 =
      RCLike.re ⟪x.fst, A x.fst⟫_𝕜 + 2 * RCLike.re ⟪C x.fst, x.snd⟫_𝕜 +
        RCLike.re ⟪x.snd, B x.snd⟫_𝕜 := by
  rw [inner_blockOp_apply, map_add, map_add, map_add, adjoint_inner_right,
    inner_re_symm (x := x.snd) (y := C x.fst)]
  ring

/-- The upper-left diagonal block of a positive `2 × 2` block operator is positive. -/
theorem nonneg_left_of_blockOp_nonneg {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂} {C : E₁ →L[𝕜] E₂}
    (h : 0 ≤ blockOp A (C†) C B) : 0 ≤ A := by
  have hpos := nonneg_iff_isPositive.mp h
  have hAsa := (isSelfAdjoint_blockOp_iff.mp hpos.isSelfAdjoint).1
  refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hAsa, fun x₁ ↦ ?_⟩)
  have hx := hpos.re_inner_nonneg_right (WithLp.toLp 2 (x₁, (0 : E₂)))
  rw [re_inner_blockOp_adjoint_self] at hx
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, map_zero, mul_zero, add_zero] at hx
  rwa [reApplyInnerSelf, inner_re_symm]

/-- The lower-right diagonal block of a positive `2 × 2` block operator is positive. -/
theorem nonneg_right_of_blockOp_nonneg {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂} {C : E₁ →L[𝕜] E₂}
    (h : 0 ≤ blockOp A (C†) C B) : 0 ≤ B := by
  have hpos := nonneg_iff_isPositive.mp h
  have hBsa := (isSelfAdjoint_blockOp_iff.mp hpos.isSelfAdjoint).2.1
  refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hBsa, fun x₂ ↦ ?_⟩)
  have hx := hpos.re_inner_nonneg_right (WithLp.toLp 2 ((0 : E₁), x₂))
  rw [re_inner_blockOp_adjoint_self] at hx
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, inner_zero_left, mul_zero, zero_add] at hx
  rwa [reApplyInnerSelf, inner_re_symm]

/-- A `2 × 2` block operator `blockOp A (C†) C B` with `0 ≤ A` and `0 ≤ B` is positive if and only
if the off-diagonal quadratic bound `‖⟪C x, y⟫_𝕜‖ ^ 2 ≤ re ⟪A x, x⟫_𝕜 * re ⟪B y, y⟫_𝕜` holds for
all `x : E₁` and `y : E₂`. -/
theorem blockOp_nonneg_iff_norm_inner_sq_le {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (C : E₁ →L[𝕜] E₂) :
    0 ≤ blockOp A (C†) C B ↔
      ∀ (x : E₁) (y : E₂),
        ‖⟪C x, y⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜 := by
  have hApos := nonneg_iff_isPositive.mp hA
  have hBpos := nonneg_iff_isPositive.mp hB
  have hMsa : IsSelfAdjoint (blockOp A (C†) C B) :=
    isSelfAdjoint_blockOp_iff.mpr ⟨hApos.isSelfAdjoint, hBpos.isSelfAdjoint, rfl⟩
  rw [nonneg_iff_isPositive, isPositive_def', and_iff_right hMsa]
  constructor
  · intro hM x y
    set a : ℝ := RCLike.re ⟪A x, x⟫_𝕜
    set b : ℝ := RCLike.re ⟪B y, y⟫_𝕜
    set c : ℝ := ‖⟪C x, y⟫_𝕜‖
    have ha : 0 ≤ a := hApos.re_inner_nonneg_left x
    have hb : 0 ≤ b := hBpos.re_inner_nonneg_left y
    have hc : 0 ≤ c := norm_nonneg _
    by_cases hc0 : c = 0
    · rw [hc0, zero_pow two_ne_zero]
      exact mul_nonneg ha hb
    set ω : 𝕜 := -(starRingEnd 𝕜 ⟪C x, y⟫_𝕜) / (c : 𝕜)
    have hω_norm : ‖ω‖ = 1 := by
      rw [norm_div, norm_neg, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_nonneg hc, div_self hc0]
    have hω_mul : RCLike.re (ω * ⟪C x, y⟫_𝕜) = -c := by
      have hc_ne : (c : 𝕜) ≠ 0 := by exact_mod_cast hc0
      have hprod : ω * ⟪C x, y⟫_𝕜 = ((-c : ℝ) : 𝕜) := by
        simp only [ω, neg_div, neg_mul, div_mul_eq_mul_div, RCLike.conj_mul, RCLike.ofReal_neg]
        rw [show ((‖⟪C x, y⟫_𝕜‖ : 𝕜) ^ 2) = (c : 𝕜) * (c : 𝕜) from sq (c : 𝕜),
          mul_div_cancel_right₀ _ hc_ne]
      rw [hprod, RCLike.ofReal_re]
    have hquad (t : ℝ) : 0 ≤ a * t ^ 2 - 2 * c * t + b := by
      let z : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 ((t : 𝕜) • x, ω • y)
      have hz : 0 ≤ RCLike.re ⟪z, blockOp A (C†) C B z⟫_𝕜 := by
        rw [← inner_re_symm]
        exact hM z
      rw [re_inner_blockOp_adjoint_self] at hz
      have h1 : RCLike.re ⟪(t : 𝕜) • x, A ((t : 𝕜) • x)⟫_𝕜 = a * t ^ 2 := by
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
          ← RCLike.ofReal_mul, RCLike.re_ofReal_mul, inner_re_symm]
        ring
      have h2 : RCLike.re ⟪C ((t : 𝕜) • x), ω • y⟫_𝕜 = -(c * t) := by
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
          RCLike.re_ofReal_mul, hω_mul]
        ring
      have h3 : RCLike.re ⟪ω • y, B (ω • y)⟫_𝕜 = b := by
        rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul,
          hω_norm, RCLike.ofReal_one, one_pow, one_mul, inner_re_symm]
      simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, h1, h2, h3] at hz
      linarith
    by_cases ha0 : a = 0
    · have hlin (t : ℝ) : 2 * c * t ≤ b := by
        have ht := hquad t
        rw [ha0, zero_mul, zero_sub] at ht
        linarith
      have hcontra := hlin ((b + 1) / (2 * c))
      have hcpos : 0 < 2 * c := by positivity
      rw [mul_div_cancel₀ _ hcpos.ne'] at hcontra
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hmin := hquad (c / a)
      have hmul := mul_nonneg hapos.le hmin
      have halg : a * (a * (c / a) ^ 2 - 2 * c * (c / a) + b) = a * b - c ^ 2 := by
        field_simp
        ring
      rw [halg] at hmul
      linarith
  · intro hbound x
    rw [reApplyInnerSelf, inner_re_symm, re_inner_blockOp_adjoint_self]
    have h1 : 0 ≤ RCLike.re ⟪x.fst, A x.fst⟫_𝕜 := hApos.re_inner_nonneg_right x.fst
    have h2 : 0 ≤ RCLike.re ⟪x.snd, B x.snd⟫_𝕜 := hBpos.re_inner_nonneg_right x.snd
    have hsq : ‖⟪C x.fst, x.snd⟫_𝕜‖ ^ 2 ≤
        RCLike.re ⟪x.fst, A x.fst⟫_𝕜 * RCLike.re ⟪x.snd, B x.snd⟫_𝕜 := by
      simpa only [inner_re_symm (x := x.fst), inner_re_symm (x := x.snd)] using
        hbound x.fst x.snd
    have hre : -‖⟪C x.fst, x.snd⟫_𝕜‖ ≤ RCLike.re ⟪C x.fst, x.snd⟫_𝕜 := by
      have habs : |RCLike.re ⟪C x.fst, x.snd⟫_𝕜| ≤ ‖⟪C x.fst, x.snd⟫_𝕜‖ := RCLike.abs_re_le_norm _
      exact (abs_le.mp habs).1
    have hamgm : 2 * ‖⟪C x.fst, x.snd⟫_𝕜‖ ≤
        RCLike.re ⟪x.fst, A x.fst⟫_𝕜 + RCLike.re ⟪x.snd, B x.snd⟫_𝕜 := by
      nlinarith [sq_nonneg (√(RCLike.re ⟪x.fst, A x.fst⟫_𝕜) - √(RCLike.re ⟪x.snd, B x.snd⟫_𝕜)),
        Real.sq_sqrt h1, Real.sq_sqrt h2,
        Real.le_sqrt_of_sq_le hsq, Real.sqrt_mul h1 (RCLike.re ⟪x.snd, B x.snd⟫_𝕜)]
    linarith

/-- A `2 × 2` block operator `blockOp A (C†) C B` with `0 ≤ A` and `0 ≤ B` is positive if and only
if `‖⟪C x, y⟫_𝕜‖ ≤ √(re ⟪A x, x⟫_𝕜 * re ⟪B y, y⟫_𝕜)` for all `x : E₁` and `y : E₂`. -/
theorem blockOp_nonneg_iff_norm_inner_le {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (C : E₁ →L[𝕜] E₂) :
    0 ≤ blockOp A (C†) C B ↔
      ∀ (x : E₁) (y : E₂),
        ‖⟪C x, y⟫_𝕜‖ ≤ √(RCLike.re ⟪A x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜) := by
  rw [blockOp_nonneg_iff_norm_inner_sq_le hA hB C]
  refine forall₂_congr fun x y ↦ ?_
  have hprod : 0 ≤ RCLike.re ⟪A x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜 :=
    mul_nonneg ((nonneg_iff_isPositive.mp hA).re_inner_nonneg_left x)
      ((nonneg_iff_isPositive.mp hB).re_inner_nonneg_left y)
  exact (Real.le_sqrt (norm_nonneg _) hprod).symm

end BlockQuadraticForm

section ContractionFactorization

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
  [Algebra ℝ (E₁ →L[𝕜] E₁)] [IsScalarTower ℝ 𝕜 (E₁ →L[𝕜] E₁)]
  [Algebra ℝ (E₂ →L[𝕜] E₂)] [IsScalarTower ℝ 𝕜 (E₂ →L[𝕜] E₂)]

private lemma norm_sqrt_apply_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {T : E →L[𝕜] E} (hT : 0 ≤ T) (x : E) :
    ‖CFC.sqrt T x‖ ^ 2 = RCLike.re ⟪T x, x⟫_𝕜 := by
  have hsq : CFC.sqrt T ∘L CFC.sqrt T = T := CFC.sqrt_mul_sqrt_self T hT
  have hsym := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).inner_left_eq_inner_right
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), hsym, ← comp_apply, hsq, inner_re_symm]

private lemma norm_sqrt_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {T : E →L[𝕜] E} (hT : 0 ≤ T) (x : E) :
    ‖CFC.sqrt T x‖ = √(RCLike.re ⟪T x, x⟫_𝕜) := by
  rw [← norm_sqrt_apply_sq hT x, Real.sqrt_sq (norm_nonneg _)]

/-- A bounded sesquilinear form on `range (CFC.sqrt A) × range (CFC.sqrt B)` satisfying
`‖⟪C x, y⟫‖ ≤ ‖CFC.sqrt A x‖ * ‖CFC.sqrt B y‖` induces a contraction `K : E₁ →L[𝕜] E₂` with
`C = CFC.sqrt B ∘L K ∘L CFC.sqrt A`. -/
private theorem exists_contraction_of_norm_inner_le_sqrt
    {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂} (hA : 0 ≤ A) (hB : 0 ≤ B) {C : E₁ →L[𝕜] E₂}
    (hbound : ∀ (x : E₁) (y : E₂),
      ‖⟪C x, y⟫_𝕜‖ ≤ √(RCLike.re ⟪A x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜)) :
    ∃ K : E₁ →L[𝕜] E₂, ‖K‖ ≤ 1 ∧ C = CFC.sqrt B ∘L K ∘L CFC.sqrt A := by
  set S : E₁ →L[𝕜] E₁ := CFC.sqrt A
  set T : E₂ →L[𝕜] E₂ := CFC.sqrt B
  have hTsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)).isSelfAdjoint
  have hSTbound (x : E₁) (y : E₂) : ‖⟪C x, y⟫_𝕜‖ ≤ ‖S x‖ * ‖T y‖ := by
    calc ‖⟪C x, y⟫_𝕜‖
        ≤ √(RCLike.re ⟪A x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜) := hbound x y
      _ = √(RCLike.re ⟪A x, x⟫_𝕜) * √(RCLike.re ⟪B y, y⟫_𝕜) :=
          Real.sqrt_mul ((nonneg_iff_isPositive.mp hA).re_inner_nonneg_left x) _
      _ = ‖S x‖ * ‖T y‖ := by rw [norm_sqrt_apply hA x, norm_sqrt_apply hB y]
  let φ₀ (x : E₁) : E₂ →L[𝕜] 𝕜 := (innerSL 𝕜 (C x)).factorThru T
  have hφ₀_bound (x : E₁) : ∀ y : E₂, ‖innerSL 𝕜 (C x) y‖ ≤ ‖S x‖ * ‖T y‖ := fun y ↦ by
    simpa only [innerSL_apply_apply] using hSTbound x y
  have hφ₀_apply (x : E₁) (y : E₂) : φ₀ x (T y) = ⟪C x, y⟫_𝕜 := by
    simpa only [φ₀, innerSL_apply_apply] using
      (innerSL 𝕜 (C x)).factorThru_apply_apply (A := T) ⟨‖S x‖, hφ₀_bound x⟩ y
  have hφ₀_norm (x : E₁) : ‖φ₀ x‖ ≤ ‖S x‖ :=
    (innerSL 𝕜 (C x)).norm_factorThru_le (norm_nonneg _) (hφ₀_bound x)
  have hφ₀_orth (x : E₁) {z : E₂} (hz : z ∈ T.rangeᗮ) : φ₀ x z = 0 :=
    (innerSL 𝕜 (C x)).factorThru_apply_of_mem_orthogonal hz
  let Φ_fun (x : E₁) : E₂ := (InnerProductSpace.toDual 𝕜 E₂).symm (φ₀ x)
  have hΦ_inner (x : E₁) (y : E₂) : ⟪Φ_fun x, T y⟫_𝕜 = ⟪C x, y⟫_𝕜 := by
    rw [InnerProductSpace.toDual_symm_apply, hφ₀_apply]
  have hΦ_orth (x : E₁) {z : E₂} (hz : z ∈ T.rangeᗮ) : ⟪Φ_fun x, z⟫_𝕜 = 0 := by
    rw [InnerProductSpace.toDual_symm_apply, hφ₀_orth x hz]
  have hΦ_norm (x : E₁) : ‖Φ_fun x‖ ≤ ‖S x‖ := by
    rw [show ‖Φ_fun x‖ = ‖φ₀ x‖ from (InnerProductSpace.toDual 𝕜 E₂).symm.norm_map (φ₀ x)]
    exact hφ₀_norm x
  have hΦ_eq_of_inner {x : E₁} {w : E₂} (hwT : ∀ y, ⟪w, T y⟫_𝕜 = ⟪C x, y⟫_𝕜)
      (hwO : ∀ z ∈ T.rangeᗮ, ⟪w, z⟫_𝕜 = 0) : w = Φ_fun x := by
    refine ext_inner_right 𝕜 fun u ↦ ?_
    obtain ⟨v, hv, z, hz, rfl⟩ := T.range.topologicalClosure.exists_add_mem_mem_orthogonal u
    rw [Submodule.orthogonal_closure] at hz
    rw [inner_add_right, inner_add_right, hwO z hz, hΦ_orth x hz, add_zero, add_zero]
    have hEq : Set.EqOn (fun y : E₂ ↦ ⟪w, y⟫_𝕜) (fun y : E₂ ↦ ⟪Φ_fun x, y⟫_𝕜)
        (T.range : Set E₂) := by
      rintro _ ⟨y, rfl⟩
      dsimp only [coe_coe]
      rw [hwT y, hΦ_inner x y]
    have hcl := hEq.closure (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)
    exact hcl (by rwa [← Submodule.topologicalClosure_coe])
  let Φ_lin : E₁ →ₗ[𝕜] E₂ :=
    { toFun := Φ_fun
      map_add' := fun x₁ x₂ ↦ (hΦ_eq_of_inner
        (fun y ↦ by
          rw [inner_add_left, hΦ_inner, hΦ_inner, map_add, inner_add_left])
        (fun z hz ↦ by
          rw [inner_add_left, hΦ_orth x₁ hz, hΦ_orth x₂ hz, add_zero])).symm
      map_smul' := fun c x ↦ (hΦ_eq_of_inner
        (fun y ↦ by
          simp only [RingHom.id_apply, inner_smul_left, hΦ_inner, map_smul])
        (fun z hz ↦ by
          rw [RingHom.id_apply, inner_smul_left, hΦ_orth x hz, mul_zero])).symm }
  let Φ : E₁ →L[𝕜] E₂ :=
    Φ_lin.mkContinuous ‖S‖ fun x ↦ (hΦ_norm x).trans (S.le_opNorm x)
  have hΦ_bound : ∀ x : E₁, ‖Φ x‖ ≤ 1 * ‖S x‖ := fun x ↦ by
    rw [one_mul]; exact hΦ_norm x
  let K : E₁ →L[𝕜] E₂ := Φ.factorThru S
  have hK_norm : ‖K‖ ≤ 1 := Φ.norm_factorThru_le zero_le_one hΦ_bound
  have hKS : K ∘L S = Φ := Φ.factorThru_comp ⟨1, hΦ_bound⟩
  refine ⟨K, hK_norm, ?_⟩
  ext x
  refine ext_inner_right 𝕜 fun y ↦ ?_
  rw [comp_apply, comp_apply, ← hTsa.adjoint_eq, adjoint_inner_left, ← comp_apply, hKS]
  exact (hΦ_inner x y).symm

/-- Three-way characterization of positivity for a general (possibly singular) `2 × 2` block
operator `blockOp A (C†) C B` with `0 ≤ A` and `0 ≤ B`:
1. `0 ≤ blockOp A (C†) C B`;
2. `∀ x y, ‖⟪C x, y⟫_𝕜‖ ≤ √(RCLike.re ⟪A x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜)`;
3. `∃ K : E₁ →L[𝕜] E₂, ‖K‖ ≤ 1 ∧ C = CFC.sqrt B ∘L K ∘L CFC.sqrt A`. -/
theorem blockOp_nonneg_tfae {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (C : E₁ →L[𝕜] E₂) :
    [0 ≤ blockOp A (C†) C B,
      ∀ (x : E₁) (y : E₂),
        ‖⟪C x, y⟫_𝕜‖ ≤ √(RCLike.re ⟪A x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜),
      ∃ K : E₁ →L[𝕜] E₂, ‖K‖ ≤ 1 ∧ C = CFC.sqrt B ∘L K ∘L CFC.sqrt A].TFAE := by
  tfae_have 1 ↔ 2 := blockOp_nonneg_iff_norm_inner_le hA hB C
  tfae_have 2 → 3 := exists_contraction_of_norm_inner_le_sqrt hA hB
  tfae_have 3 → 2 := by
    rintro ⟨K, hK, rfl⟩ x y
    have hTsa : IsSelfAdjoint (CFC.sqrt B) :=
      (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)).isSelfAdjoint
    calc ‖⟪(CFC.sqrt B ∘L K ∘L CFC.sqrt A) x, y⟫_𝕜‖
        = ‖⟪K (CFC.sqrt A x), CFC.sqrt B y⟫_𝕜‖ := by
          rw [comp_apply, comp_apply, ← adjoint_inner_right, hTsa.adjoint_eq]
      _ ≤ ‖K (CFC.sqrt A x)‖ * ‖CFC.sqrt B y‖ := norm_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖CFC.sqrt A x‖) * ‖CFC.sqrt B y‖ :=
          mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _)
      _ ≤ (1 * ‖CFC.sqrt A x‖) * ‖CFC.sqrt B y‖ := by
          gcongr
      _ = ‖CFC.sqrt A x‖ * ‖CFC.sqrt B y‖ := by rw [one_mul]
      _ = √(RCLike.re ⟪A x, x⟫_𝕜) * √(RCLike.re ⟪B y, y⟫_𝕜) := by
          rw [norm_sqrt_apply hA x, norm_sqrt_apply hB y]
      _ = √(RCLike.re ⟪A x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜) :=
          (Real.sqrt_mul ((nonneg_iff_isPositive.mp hA).re_inner_nonneg_left x) _).symm
  tfae_finish

/-- Three-way characterization of positivity for `blockOp A (C†) C B` with `0 ≤ A` and `0 ≤ B`,
using the squared inner-product inequality `‖⟪C x, y⟫_𝕜‖ ^ 2 ≤ re ⟪A x, x⟫_𝕜 * re ⟪B y, y⟫_𝕜`. -/
theorem blockOp_nonneg_tfae_sq {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (C : E₁ →L[𝕜] E₂) :
    [0 ≤ blockOp A (C†) C B,
      ∀ (x : E₁) (y : E₂),
        ‖⟪C x, y⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜,
      ∃ K : E₁ →L[𝕜] E₂, ‖K‖ ≤ 1 ∧ C = CFC.sqrt B ∘L K ∘L CFC.sqrt A].TFAE := by
  tfae_have 1 ↔ 2 := blockOp_nonneg_iff_norm_inner_sq_le hA hB C
  tfae_have 1 ↔ 3 := (blockOp_nonneg_tfae hA hB C).out 1 3
  tfae_finish

/-- For `0 ≤ A` and `0 ≤ B`, `0 ≤ blockOp A (C†) C B` if and only if `C` factors as
`CFC.sqrt B ∘L K ∘L CFC.sqrt A` for some contraction `K : E₁ →L[𝕜] E₂`. -/
theorem blockOp_nonneg_iff_exists_contraction_comp_sqrt {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (C : E₁ →L[𝕜] E₂) :
    0 ≤ blockOp A (C†) C B ↔
      ∃ K : E₁ →L[𝕜] E₂, ‖K‖ ≤ 1 ∧ C = CFC.sqrt B ∘L K ∘L CFC.sqrt A :=
  (blockOp_nonneg_tfae hA hB C).out 1 3

/-- For `0 ≤ A` and `0 ≤ B`, the off-diagonal inner-product bound
`∀ x y, ‖⟪C x, y⟫_𝕜‖ ≤ √(re ⟪A x, x⟫_𝕜 * re ⟪B y, y⟫_𝕜)` is equivalent to the contraction
factorization `C = CFC.sqrt B ∘L K ∘L CFC.sqrt A` with `‖K‖ ≤ 1`. -/
theorem norm_inner_le_iff_exists_contraction_comp_sqrt {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (C : E₁ →L[𝕜] E₂) :
    (∀ (x : E₁) (y : E₂),
        ‖⟪C x, y⟫_𝕜‖ ≤ √(RCLike.re ⟪A x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜)) ↔
      ∃ K : E₁ →L[𝕜] E₂, ‖K‖ ≤ 1 ∧ C = CFC.sqrt B ∘L K ∘L CFC.sqrt A :=
  (blockOp_nonneg_tfae hA hB C).out 2 3

end ContractionFactorization

section ProductBlockPositivity

variable {𝕜 E₁ E₂ G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- For any bounded operators `A : E₂ →L[𝕜] G` and `B : E₁ →L[𝕜] G`, the `2 × 2` Gram block
`blockOp (B† ∘L B) (B† ∘L A) (A† ∘L B) (A† ∘L A)` is positive in the Loewner order. -/
theorem blockOp_adjoint_comp_nonneg (A : E₂ →L[𝕜] G) (B : E₁ →L[𝕜] G) :
    0 ≤ blockOp (B† ∘L B) (B† ∘L A) (A† ∘L B) (A† ∘L A) := by
  let M : WithLp 2 (E₁ × E₂) →L[𝕜] G :=
    B ∘L WithLp.fstL 2 𝕜 E₁ E₂ + A ∘L WithLp.sndL 2 𝕜 E₁ E₂
  have hgram : M† ∘L M = blockOp (B† ∘L B) (B† ∘L A) (A† ∘L B) (A† ∘L A) := by
    ext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
    · simp only [M, map_add, adjoint_comp, WithLp.adjoint_fstL, WithLp.adjoint_sndL, add_comp,
      comp_add, comp_apply, add_apply, WithLp.inlL2_apply, WithLp.inrL2_apply, WithLp.fstL_apply,
      WithLp.sndL_apply, blockOp_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
      WithLp.ofLp_toLp, add_zero, zero_add]
  rw [← hgram]
  exact nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self M)

section ProductBlockFactorization

attribute [local instance] realAlgebra realIsScalarTower

/-- For any bounded operators `A : E₂ →L[𝕜] G` and `B : E₁ →L[𝕜] G`, there exists a contraction
`K : E₁ →L[𝕜] E₂` such that `A† ∘L B = A.modulus ∘L K ∘L B.modulus`. -/
theorem exists_contraction_adjoint_comp (A : E₂ →L[𝕜] G) (B : E₁ →L[𝕜] G) :
    ∃ K : E₁ →L[𝕜] E₂, ‖K‖ ≤ 1 ∧ A† ∘L B = A.modulus ∘L K ∘L B.modulus := by
  have hblk : 0 ≤ blockOp (B† ∘L B) ((A† ∘L B)†) (A† ∘L B) (A† ∘L A) := by
    simpa only [adjoint_comp, adjoint_adjoint] using blockOp_adjoint_comp_nonneg A B
  obtain ⟨K, hK, hfac⟩ := (blockOp_nonneg_iff_exists_contraction_comp_sqrt
    (nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self B))
    (nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self A))
    (A† ∘L B)).mp hblk
  exact ⟨K, hK, by simpa only [← modulus_eq_sqrt] using hfac⟩

end ProductBlockFactorization

end ProductBlockPositivity

section OrderAndModulusChain

variable {𝕜 E E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]

/-- Loewner order monotonicity of the quadratic form `re ⟪S x, x⟫_𝕜`. -/
theorem re_inner_le_of_le {S T : E →L[𝕜] E} (h : S ≤ T) (x : E) :
    RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  have hx := (le_def.mp h).re_inner_nonneg_left x
  rw [sub_apply, inner_sub_left, map_sub, sub_nonneg] at hx
  exact hx

/-- Loewner order monotonicity of the quadratic form `re ⟪x, S x⟫_𝕜`. -/
theorem re_inner_right_le_of_le {S T : E →L[𝕜] E} (h : S ≤ T) (x : E) :
    RCLike.re ⟪x, S x⟫_𝕜 ≤ RCLike.re ⟪x, T x⟫_𝕜 := by
  simpa only [inner_re_symm] using re_inner_le_of_le h x

/-- Congruence monotonicity in the Loewner order: if `S ≤ T`, then `P† ∘L S ∘L P ≤ P† ∘L T ∘L P`. -/
theorem conj_le_conj_of_le [CompleteSpace E₁] [CompleteSpace E₂]
    {S T : E₂ →L[𝕜] E₂} (h : S ≤ T) (P : E₁ →L[𝕜] E₂) :
    P† ∘L S ∘L P ≤ P† ∘L T ∘L P := by
  rw [le_def]
  have hsub : P† ∘L T ∘L P - P† ∘L S ∘L P = P† ∘L (T - S) ∘L P := by
    ext x; simp [sub_apply]
  rw [hsub]
  exact (le_def.mp h).adjoint_conj P

section ContractionModulus

variable [CompleteSpace E₁] [CompleteSpace E₂]

section ContractionModulusLeOne

attribute [local instance] realAlgebra realIsScalarTower

/-- For every contraction `K : E₁ →L[𝕜] E₂` (`‖K‖ ≤ 1`), its modulus satisfies `K.modulus ≤ 1`. -/
theorem modulus_le_one_of_norm_le_one {K : E₁ →L[𝕜] E₂} (hK : ‖K‖ ≤ 1) :
    K.modulus ≤ 1 := by
  have hgram : K† ∘L K ≤ 1 := by
    have hadj := K†.self_comp_adjoint_le_one_iff.mpr (by rwa [adjoint.norm_map])
    rwa [adjoint_adjoint] at hadj
  have hgram₀ : 0 ≤ K† ∘L K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self K)
  rw [modulus_eq_sqrt, CFC.sqrt_eq_real_sqrt (K† ∘L K) hgram₀, cfcₙ_eq_cfc,
    ← cfc_const_one ℝ (K† ∘L K)]
  refine (cfc_le_iff Real.sqrt (fun _ : ℝ ↦ 1) (K† ∘L K)).mpr fun r hr ↦ ?_
  have hr1 : r ≤ 1 :=
    (CFC.le_one_iff (R := ℝ) (K† ∘L K) (isPositive_adjoint_comp_self K).isSelfAdjoint).mp hgram r hr
  exact Real.sqrt_le_one.mpr hr1

/-- For every contraction `K : E₁ →L[𝕜] E₂` (`‖K‖ ≤ 1`), the modulus of its adjoint satisfies
`(K†).modulus ≤ 1`. -/
theorem adjoint_modulus_le_one_of_norm_le_one {K : E₁ →L[𝕜] E₂} (hK : ‖K‖ ≤ 1) :
    (K†).modulus ≤ 1 :=
  modulus_le_one_of_norm_le_one (by rwa [adjoint.norm_map])

end ContractionModulusLeOne

section ContractionModulusSqrtLeft

variable [Algebra ℝ (E₁ →L[𝕜] E₁)] [IsScalarTower ℝ 𝕜 (E₁ →L[𝕜] E₁)]

/-- For every contraction `K : E₁ →L[𝕜] E₂` (`‖K‖ ≤ 1`), `K.modulus ≤ CFC.sqrt K.modulus`. -/
theorem modulus_le_sqrt_modulus_of_norm_le_one {K : E₁ →L[𝕜] E₂} (hK : ‖K‖ ≤ 1) :
    K.modulus ≤ CFC.sqrt K.modulus := by
  have h0 : 0 ≤ K.modulus := K.modulus_nonneg
  have h1 : K.modulus ≤ 1 := modulus_le_one_of_norm_le_one hK
  rw [CFC.sqrt_eq_real_sqrt K.modulus h0, cfcₙ_eq_cfc]
  conv_lhs => rw [← cfc_id ℝ K.modulus]
  refine (cfc_le_iff (id : ℝ → ℝ) Real.sqrt K.modulus).mpr fun r hr ↦ ?_
  have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg h0 hr
  have hr1 : r ≤ 1 := (CFC.le_one_iff (R := ℝ) K.modulus K.isSelfAdjoint_modulus).mp h1 r hr
  exact Real.le_sqrt_of_sq_le (by dsimp only [id_eq]; nlinarith)

/-- For every contraction `K : E₁ →L[𝕜] E₂` (`‖K‖ ≤ 1`), `CFC.sqrt K.modulus ≤ 1`. -/
theorem sqrt_modulus_le_one_of_norm_le_one {K : E₁ →L[𝕜] E₂} (hK : ‖K‖ ≤ 1) :
    CFC.sqrt K.modulus ≤ 1 := by
  have h0 : 0 ≤ K.modulus := K.modulus_nonneg
  have h1 : K.modulus ≤ 1 := modulus_le_one_of_norm_le_one hK
  rw [CFC.sqrt_eq_real_sqrt K.modulus h0, cfcₙ_eq_cfc, ← cfc_const_one ℝ K.modulus]
  refine (cfc_le_iff Real.sqrt (fun _ : ℝ ↦ 1) K.modulus).mpr fun r hr ↦ ?_
  have hr1 : r ≤ 1 := (CFC.le_one_iff (R := ℝ) K.modulus K.isSelfAdjoint_modulus).mp h1 r hr
  exact Real.sqrt_le_one.mpr hr1

end ContractionModulusSqrtLeft

section ContractionModulusSqrtRight

variable [Algebra ℝ (E₂ →L[𝕜] E₂)] [IsScalarTower ℝ 𝕜 (E₂ →L[𝕜] E₂)]

/-- For every contraction `K : E₁ →L[𝕜] E₂` (`‖K‖ ≤ 1`), `(K†).modulus ≤ CFC.sqrt (K†).modulus`. -/
theorem adjoint_modulus_le_sqrt_modulus_of_norm_le_one {K : E₁ →L[𝕜] E₂} (hK : ‖K‖ ≤ 1) :
    (K†).modulus ≤ CFC.sqrt (K†).modulus :=
  modulus_le_sqrt_modulus_of_norm_le_one (by rwa [adjoint.norm_map])

/-- For every contraction `K : E₁ →L[𝕜] E₂` (`‖K‖ ≤ 1`), `CFC.sqrt (K†).modulus ≤ 1`. -/
theorem sqrt_adjoint_modulus_le_one_of_norm_le_one {K : E₁ →L[𝕜] E₂} (hK : ‖K‖ ≤ 1) :
    CFC.sqrt (K†).modulus ≤ 1 :=
  sqrt_modulus_le_one_of_norm_le_one (by rwa [adjoint.norm_map])

end ContractionModulusSqrtRight

end ContractionModulus

end OrderAndModulusChain

section Witnesses

/-- Active singular positive witness on `EuclideanSpace ℂ (Fin 2)`: there exist singular positive
operators `A, B` (not invertible, with `A ≠ 0`, `B ≠ 0`) and a nonzero `C` such that
`0 ≤ blockOp A (C†) C B`. -/
theorem exists_singular_blockOp_nonneg_complex_fin_two :
    ∃ (A B C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      0 ≤ A ∧ ¬ IsUnit A ∧ 0 ≤ B ∧ ¬ IsUnit B ∧ C ≠ 0 ∧ 0 ≤ blockOp A (C†) C B := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  have hP_pos : 0 ≤ P := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP_adj : P† = P := (nonneg_iff_isPositive.mp hP_pos).isSelfAdjoint.adjoint_eq
  have hP_sq : P ∘L P = P := by
    ext x i
    simp [P, e₀, InnerProductSpace.rankOne_apply]
  have hP_not_unit : ¬ IsUnit P := by
    intro hu
    have hinner : ⟪e₀, e₁⟫_ℂ = 0 := by
      simp [e₀, e₁, EuclideanSpace.inner_single_left]
    have hker : P e₁ = 0 := by
      rw [show P e₁ = ⟪e₀, e₁⟫_ℂ • e₀ from rfl, hinner, zero_smul]
    have he₁ : e₁ = 0 := by
      have h := DFunLike.congr_fun (Ring.inverse_mul_cancel P hu) e₁
      simpa only [mul_apply_eq_comp, comp_apply, hker, map_zero, one_apply_eq_self] using h.symm
    have h1 : (1 : ℂ) = 0 := by
      simpa [e₁] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) he₁
    exact one_ne_zero h1
  have hP_ne : P ≠ 0 := by
    intro h0
    have h := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (DFunLike.congr_fun h0 e₀)
    simp [P, e₀, InnerProductSpace.rankOne_apply] at h
  have hblk : 0 ≤ blockOp P (P†) P P := by
    have h := blockOp_adjoint_comp_nonneg P P
    rw [hP_adj, hP_sq] at h
    rwa [hP_adj]
  exact ⟨P, P, P, hP_pos, hP_not_unit, hP_pos, hP_not_unit, hP_ne, hblk⟩

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)`: there exist positive operators `A, B` and a
nonzero operator `C` such that `¬ (0 ≤ blockOp A (C†) C B)`. -/
theorem exists_not_blockOp_nonneg_complex_fin_two :
    ∃ (A B C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      0 ≤ A ∧ 0 ≤ B ∧ C ≠ 0 ∧ ¬ 0 ≤ blockOp A (C†) C B := by
  let C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • 1
  have hC_ne : C ≠ 0 := by
    intro h0
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have h := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (DFunLike.congr_fun h0 e₀)
    simp [C, e₀] at h
  refine ⟨1, 1, C, zero_le_one, zero_le_one, hC_ne, fun hpos ↦ ?_⟩
  have hsq := (blockOp_nonneg_iff_norm_inner_sq_le zero_le_one zero_le_one C).mp hpos
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have h0 := hsq e₀ e₀
  have hCe₀ : ⟪C e₀, e₀⟫_ℂ = 2 := by
    simp [C, e₀, inner_smul_left, map_ofNat]
  have he₀ : ⟪e₀, e₀⟫_ℂ = 1 := by
    simp [e₀]
  rw [hCe₀, one_apply_eq_self, he₀] at h0
  norm_num at h0

end Witnesses

end ContinuousLinearMap
