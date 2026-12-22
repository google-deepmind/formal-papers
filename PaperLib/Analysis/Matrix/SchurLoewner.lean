module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Schur Complements and Anderson–Trapp Loewner Monotonicity

For finite matrices over a commutative star-ring `R` and over an `RCLike` scalar field `𝕜`
($\mathbb{R}$ or $\mathbb{C}$), this module develops the bottom-right Schur complement
$A - B D^{-1} B^*$, its quadratic completion of squares, variational minimum characterization,
block Schur positivity, Anderson–Trapp Loewner monotonicity (1975, Corollary 1), and explicit
$2 \times 2$ non-vacuity and sharpness witnesses:

1. `Matrix.schurComplement A B D = A - B * D⁻¹ * Bᴴ`, together with entrywise evaluation, zero-block
   simplifications, equivalence with `Matrix.quadOverLin`, real transpose specialization, and
   Hermitian / symmetric preservation.
2. Quadratic completion of squares for `fromBlocks A B Bᴴ D`, yielding the variational lower bound
   `le_fromBlocks_quadratic`, exact attainment `fromBlocks_quadratic_eq_schurComplement`, and
   `isLeast_re_fromBlocks_quadratic`.
3. Block Schur positivity `posSemidef_schurComplement_of_fromBlocks`,
   `fromBlocks_posSemidef_iff_posDef_schurComplement`, `posDef_schurComplement_of_fromBlocks`, and
   `fromBlocks_posDef_iff_posDef_schurComplement`.
4. **Anderson–Trapp Loewner monotonicity**:
   `Matrix.PosDef.schurComplement_le_schurComplement_of_fromBlocks_le`, its positive-semidefinite
   difference form `Matrix.posSemidef_schurComplement_sub_schurComplement`, and the real symmetric
   specialization `Matrix.PosDef.schurComplement_real_le_of_fromBlocks_le`.
5. Concrete coupled non-diagonal `Fin 2` strict monotonicity witness
   `Matrix.exists_schurComplement_strict_mono_fin_two` and sharpness counterexamples
   `Matrix.exists_not_schurComplement_le_of_not_posDef_fin_two` and
   `Matrix.exists_not_schurComplement_le_of_singular_fin_two`.

## Main declarations

- `Matrix.schurComplement`, `Matrix.schurComplement_def`, `Matrix.schurComplement_apply`,
  `Matrix.schurComplement_zero_right`, `Matrix.schurComplement_zero_left`,
  `Matrix.schurComplement_eq_sub_quadOverLin`, `Matrix.schurComplement_eq_sub_transpose`,
  `Matrix.isHermitian_schurComplement`, `Matrix.isSymm_schurComplement`.
- `Matrix.star_sumElim_dotProduct_fromBlocks_mulVec`,
  `Matrix.fromBlocks_quadratic_completion_of_squares`, `Matrix.le_fromBlocks_quadratic`,
  `Matrix.fromBlocks_quadratic_eq_schurComplement`, `Matrix.isLeast_re_fromBlocks_quadratic`.
- `Matrix.posSemidef_schurComplement_of_fromBlocks`,
  `Matrix.fromBlocks_posSemidef_iff_posDef_schurComplement`,
  `Matrix.posDef_schurComplement_of_fromBlocks`,
  `Matrix.fromBlocks_posDef_iff_posDef_schurComplement`.
- `Matrix.posSemidef_schurComplement_sub_schurComplement`,
  `Matrix.PosDef.schurComplement_le_schurComplement_of_fromBlocks_le`,
  `Matrix.PosDef.schurComplement_real_le_of_fromBlocks_le`.
- `Matrix.exists_schurComplement_strict_mono_fin_two`,
  `Matrix.exists_not_schurComplement_le_of_not_posDef_fin_two`,
  `Matrix.exists_not_schurComplement_le_of_singular_fin_two`.

## References

* Yeongjun Jang, *On the invariance of risk-sensitive LQR gain under input randomization*,
  arXiv:2609.02363 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. Definition and Algebraic API for `Matrix.schurComplement` -/

section Defs

variable {n m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] [StarRing R]

/-- The bottom-right Schur complement $A - B D^{-1} B^{\mathrm{H}}$ associated with a square block
`A : Matrix n n R`, coupling block `B : Matrix n m R`, and pivot block `D : Matrix m m R`. -/
noncomputable def schurComplement (A : Matrix n n R) (B : Matrix n m R) (D : Matrix m m R) :
    Matrix n n R :=
  A - B * D⁻¹ * Bᴴ

/-- Definitional expansion of `Matrix.schurComplement`. -/
lemma schurComplement_def (A : Matrix n n R) (B : Matrix n m R) (D : Matrix m m R) :
    schurComplement A B D = A - B * D⁻¹ * Bᴴ := by rfl

/-- Entrywise evaluation of `Matrix.schurComplement`. -/
@[simp, grind =]
lemma schurComplement_apply (A : Matrix n n R) (B : Matrix n m R) (D : Matrix m m R) (i j : n) :
    schurComplement A B D i j = A i j - (B * D⁻¹ * Bᴴ) i j := by rfl

/-- When the pivot block `D` is `0`, `schurComplement A B 0` reduces to `A`. -/
@[simp, grind =]
lemma schurComplement_zero_right (A : Matrix n n R) (B : Matrix n m R) :
    schurComplement A B (0 : Matrix m m R) = A := by
  simp [schurComplement_def]

/-- When the coupling block `B` is `0`, `schurComplement A 0 D` reduces to `A`. -/
@[simp, grind =]
lemma schurComplement_zero_left (A : Matrix n n R) (D : Matrix m m R) :
    schurComplement A (0 : Matrix n m R) D = A := by
  simp [schurComplement_def]

/-- Expresses `Matrix.schurComplement` in terms of `Matrix.quadOverLin`:
`schurComplement A B D = A - quadOverLin Bᴴ D`. -/
lemma schurComplement_eq_sub_quadOverLin (A : Matrix n n R) (B : Matrix n m R)
    (D : Matrix m m R) :
    schurComplement A B D = A - quadOverLin Bᴴ D := by
  rw [schurComplement_def, quadOverLin_def, conjTranspose_conjTranspose]

/-- Over a ring with trivial star (in particular `ℝ`), `Matrix.schurComplement` expands with the
transpose `Bᵀ` in place of `Bᴴ`. -/
lemma schurComplement_eq_sub_transpose [TrivialStar R] (A : Matrix n n R) (B : Matrix n m R)
    (D : Matrix m m R) :
    schurComplement A B D = A - B * D⁻¹ * Bᵀ := by
  rw [schurComplement_def, conjTranspose_eq_transpose_of_trivial]

/-- The Schur complement of Hermitian diagonal blocks `A` and `D` is Hermitian. -/
theorem isHermitian_schurComplement {A : Matrix n n R} (hA : A.IsHermitian) (B : Matrix n m R)
    {D : Matrix m m R} (hD : D.IsHermitian) :
    (schurComplement A B D).IsHermitian := by
  rw [schurComplement_def]
  exact hA.sub (isHermitian_mul_mul_conjTranspose B hD.inv)

/-- Over a ring with trivial star (in particular `ℝ`), the Schur complement of symmetric diagonal
blocks `A` and `D` is symmetric. -/
theorem isSymm_schurComplement [TrivialStar R] {A : Matrix n n R} (hA : A.IsSymm)
    (B : Matrix n m R) {D : Matrix m m R} (hD : D.IsSymm) :
    (schurComplement A B D).IsSymm :=
  (isHermitian_schurComplement (isHermitian_iff_isSymm.mpr hA) B
    (isHermitian_iff_isSymm.mpr hD)).isSymm

end Defs

/-! ### 2. Quadratic Completion of Squares and Variational Characterization -/

section QuadraticCompletion

/-- Block expansion of `star (Sum.elim x u) ⬝ᵥ (fromBlocks A B C D *ᵥ Sum.elim x u)` into its
four constituent pairings. -/
lemma star_sumElim_dotProduct_fromBlocks_mulVec {n m R : Type*} [Fintype n] [Fintype m]
    [Ring R] [StarRing R] (A : Matrix n n R) (B : Matrix n m R) (C : Matrix m n R)
    (D : Matrix m m R) (x : n → R) (u : m → R) :
    star (Sum.elim x u) ⬝ᵥ (fromBlocks A B C D *ᵥ Sum.elim x u) =
      star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (B *ᵥ u) + star u ⬝ᵥ (C *ᵥ x) + star u ⬝ᵥ (D *ᵥ u) := by
  rw [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, dotProduct_add, add_assoc]

/-- Quadratic completion of squares for a Hermitian block matrix around an invertible Hermitian
bottom-right block `D`. -/
theorem fromBlocks_quadratic_completion_of_squares {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [CommRing R] [StarRing R] (A : Matrix n n R) (B : Matrix n m R)
    {D : Matrix m m R} (hD : D.IsHermitian) (hDu : IsUnit D) (x : n → R) (u : m → R) :
    star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (B *ᵥ u) + star u ⬝ᵥ (Bᴴ *ᵥ x) + star u ⬝ᵥ (D *ᵥ u) =
      star x ⬝ᵥ (schurComplement A B D *ᵥ x) +
        star (u + D⁻¹ *ᵥ (Bᴴ *ᵥ x)) ⬝ᵥ (D *ᵥ (u + D⁻¹ *ᵥ (Bᴴ *ᵥ x))) := by
  let _ : Invertible D := hDu.invertible
  have h := schur_complement_eq₂₂ A B x u hD
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec] at h
  rw [← star_sumElim_dotProduct_fromBlocks_mulVec, h, add_comm (D⁻¹ *ᵥ (Bᴴ *ᵥ x)) u,
    schurComplement_def, add_comm]

end QuadraticCompletion

section Variational

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m] [DecidableEq m]

/-- Variational lower bound: for positive definite `D`, the quadratic form of
`schurComplement A B D` at `x` is bounded above by the block quadratic form at `Sum.elim x u` for
every `u`. -/
theorem le_fromBlocks_quadratic (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) {D : Matrix m m 𝕜}
    (hD : D.PosDef) (x : n → 𝕜) (u : m → 𝕜) :
    star x ⬝ᵥ (schurComplement A B D *ᵥ x) ≤
      star (Sum.elim x u) ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ Sum.elim x u) := by
  rw [star_sumElim_dotProduct_fromBlocks_mulVec,
    fromBlocks_quadratic_completion_of_squares A B hD.isHermitian hD.isUnit x u]
  exact le_add_of_nonneg_right (hD.posSemidef.dotProduct_mulVec_nonneg (u + D⁻¹ *ᵥ (Bᴴ *ᵥ x)))

/-- Exact variational attainment: evaluating the block quadratic form at
`u = -(D⁻¹ *ᵥ (Bᴴ *ᵥ x))` recovers the quadratic form of `schurComplement A B D` at `x`. -/
theorem fromBlocks_quadratic_eq_schurComplement (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    {D : Matrix m m 𝕜} (hD : D.PosDef) (x : n → 𝕜) :
    star (Sum.elim x (-(D⁻¹ *ᵥ (Bᴴ *ᵥ x)))) ⬝ᵥ
        (fromBlocks A B Bᴴ D *ᵥ Sum.elim x (-(D⁻¹ *ᵥ (Bᴴ *ᵥ x)))) =
      star x ⬝ᵥ (schurComplement A B D *ᵥ x) := by
  rw [star_sumElim_dotProduct_fromBlocks_mulVec,
    fromBlocks_quadratic_completion_of_squares A B hD.isHermitian hD.isUnit x _,
    neg_add_cancel, mulVec_zero, dotProduct_zero, add_zero]

/-- Variational `IsLeast` characterization of the real part of the Schur complement quadratic form
when `D` is positive definite. -/
theorem isLeast_re_fromBlocks_quadratic (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) {D : Matrix m m 𝕜}
    (hD : D.PosDef) (x : n → 𝕜) :
    IsLeast
      {r : ℝ | ∃ u : m → 𝕜,
        r = RCLike.re (star (Sum.elim x u) ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ Sum.elim x u))}
      (RCLike.re (star x ⬝ᵥ (schurComplement A B D *ᵥ x))) := by
  refine ⟨⟨-(D⁻¹ *ᵥ (Bᴴ *ᵥ x)), (congrArg RCLike.re
    (fromBlocks_quadratic_eq_schurComplement A B hD x)).symm⟩, ?_⟩
  rintro r ⟨u, rfl⟩
  exact RCLike.re_le_re (le_fromBlocks_quadratic A B hD x u)

end Variational

/-! ### 3. Block Schur Positivity -/

section BlockPositivity

variable {𝕜 n m : Type*} [RCLike 𝕜] [Finite n] [Fintype m] [DecidableEq m]

/-- If `fromBlocks A B Bᴴ D` is positive semidefinite and `D` is positive definite, then
`schurComplement A B D` is positive semidefinite. -/
theorem posSemidef_schurComplement_of_fromBlocks {A : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    {D : Matrix m m 𝕜} (h : (fromBlocks A B Bᴴ D).PosSemidef) (hD : D.PosDef) :
    (schurComplement A B D).PosSemidef := by
  cases nonempty_fintype n
  have hA : A.IsHermitian := (isHermitian_fromBlocks_iff.mp h.isHermitian).1
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_schurComplement hA B hD.isHermitian) fun x ↦ ?_
  rw [← fromBlocks_quadratic_eq_schurComplement A B hD x]
  exact h.dotProduct_mulVec_nonneg _

/-- Block Schur positive-semidefiniteness characterization: when `D` is positive definite,
`fromBlocks A B Bᴴ D` is positive semidefinite if and only if `schurComplement A B D` is
positive semidefinite. -/
theorem fromBlocks_posSemidef_iff_posDef_schurComplement (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    {D : Matrix m m 𝕜} (hD : D.PosDef) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ (schurComplement A B D).PosSemidef := by
  cases nonempty_fintype n
  refine ⟨fun h ↦ posSemidef_schurComplement_of_fromBlocks h hD, fun hS ↦ ?_⟩
  have hHerm : (fromBlocks A B Bᴴ D).IsHermitian :=
    (IsHermitian.fromBlocks₂₂ A B hD.isHermitian).mpr (schurComplement_def A B D ▸ hS.isHermitian)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
  rw [← Sum.elim_comp_inl_inr z, star_sumElim_dotProduct_fromBlocks_mulVec,
    fromBlocks_quadratic_completion_of_squares A B hD.isHermitian hD.isUnit]
  exact add_nonneg (hS.dotProduct_mulVec_nonneg _) (hD.posSemidef.dotProduct_mulVec_nonneg _)

/-- If `fromBlocks A B Bᴴ D` is positive definite, then `schurComplement A B D` is positive
definite. -/
theorem posDef_schurComplement_of_fromBlocks {A : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    {D : Matrix m m 𝕜} (h : (fromBlocks A B Bᴴ D).PosDef) :
    (schurComplement A B D).PosDef := by
  cases nonempty_fintype n
  have hD : D.PosDef := by
    simpa only [show (fromBlocks A B Bᴴ D).submatrix Sum.inr Sum.inr = D from rfl] using
      h.submatrix Sum.inr_injective
  have hA : A.IsHermitian := (isHermitian_fromBlocks_iff.mp h.isHermitian).1
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_schurComplement hA B hD.isHermitian)
    fun x hx ↦ ?_
  rw [← fromBlocks_quadratic_eq_schurComplement A B hD x]
  refine h.dotProduct_mulVec_pos fun hzero ↦ hx ?_
  ext i
  exact congrFun hzero (Sum.inl i)

/-- Block Schur positive-definiteness characterization: `fromBlocks A B Bᴴ D` is positive definite
if and only if both `D` and `schurComplement A B D` are positive definite. -/
theorem fromBlocks_posDef_iff_posDef_schurComplement (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (D : Matrix m m 𝕜) :
    (fromBlocks A B Bᴴ D).PosDef ↔ D.PosDef ∧ (schurComplement A B D).PosDef := by
  cases nonempty_fintype n
  refine ⟨fun h ↦ ⟨?_, posDef_schurComplement_of_fromBlocks h⟩, fun ⟨hD, hS⟩ ↦ ?_⟩
  · simpa only [show (fromBlocks A B Bᴴ D).submatrix Sum.inr Sum.inr = D from rfl] using
      h.submatrix Sum.inr_injective
  · have hHerm : (fromBlocks A B Bᴴ D).IsHermitian :=
      (IsHermitian.fromBlocks₂₂ A B hD.isHermitian).mpr (schurComplement_def A B D ▸ hS.isHermitian)
    refine PosDef.of_dotProduct_mulVec_pos hHerm fun z hz ↦ ?_
    rw [← Sum.elim_comp_inl_inr z, star_sumElim_dotProduct_fromBlocks_mulVec,
      fromBlocks_quadratic_completion_of_squares A B hD.isHermitian hD.isUnit]
    by_cases hx : z ∘ Sum.inl = 0
    · have hu : z ∘ Sum.inr + D⁻¹ *ᵥ (Bᴴ *ᵥ (z ∘ Sum.inl)) ≠ 0 := by
        simpa [hx] using fun hr ↦ hz (by ext (i | j) <;> [exact congrFun hx i; exact congrFun hr j])
      exact add_pos_of_nonneg_of_pos (hS.posSemidef.dotProduct_mulVec_nonneg _)
        (hD.dotProduct_mulVec_pos hu)
    · exact add_pos_of_pos_of_nonneg (hS.dotProduct_mulVec_pos hx)
        (hD.posSemidef.dotProduct_mulVec_nonneg _)

end BlockPositivity

/-! ### 4. Anderson–Trapp Schur-Complement Loewner Monotonicity -/

section LoewnerMonotonicity

private lemma schurComplement_sub_dotProduct_mulVec_nonneg {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype m] [DecidableEq m]
    {A₁ A₂ : Matrix n n 𝕜} {B₁ B₂ : Matrix n m 𝕜} {D₁ D₂ : Matrix m m 𝕜}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (hsub : (fromBlocks A₂ B₂ B₂ᴴ D₂ - fromBlocks A₁ B₁ B₁ᴴ D₁).PosSemidef) (x : n → 𝕜) :
    0 ≤ star x ⬝ᵥ ((schurComplement A₂ B₂ D₂ - schurComplement A₁ B₁ D₁) *ᵥ x) := by
  let u : m → 𝕜 := -(D₂⁻¹ *ᵥ (B₂ᴴ *ᵥ x))
  have h1 : star x ⬝ᵥ (schurComplement A₁ B₁ D₁ *ᵥ x) ≤
      star (Sum.elim x u) ⬝ᵥ (fromBlocks A₁ B₁ B₁ᴴ D₁ *ᵥ Sum.elim x u) :=
    le_fromBlocks_quadratic A₁ B₁ hD₁ x u
  have h2 : star (Sum.elim x u) ⬝ᵥ (fromBlocks A₂ B₂ B₂ᴴ D₂ *ᵥ Sum.elim x u) =
      star x ⬝ᵥ (schurComplement A₂ B₂ D₂ *ᵥ x) :=
    fromBlocks_quadratic_eq_schurComplement A₂ B₂ hD₂ x
  have h3 : 0 ≤ star (Sum.elim x u) ⬝ᵥ
      ((fromBlocks A₂ B₂ B₂ᴴ D₂ - fromBlocks A₁ B₁ B₁ᴴ D₁) *ᵥ Sum.elim x u) :=
    hsub.dotProduct_mulVec_nonneg (Sum.elim x u)
  rw [sub_mulVec, dotProduct_sub, sub_nonneg] at h3 ⊢
  exact h1.trans (h3.trans_eq h2)

section ComplexOrReal

variable {𝕜 n m : Type*} [RCLike 𝕜] [Finite n] [Fintype m] [DecidableEq m]

/-- Positive-semidefinite difference form of Anderson–Trapp Schur-complement monotonicity:
if `D₁` and `D₂` are positive definite and `fromBlocks A₂ B₂ B₂ᴴ D₂ - fromBlocks A₁ B₁ B₁ᴴ D₁` is
positive semidefinite, then `schurComplement A₂ B₂ D₂ - schurComplement A₁ B₁ D₁` is positive
semidefinite. -/
theorem posSemidef_schurComplement_sub_schurComplement
    {A₁ A₂ : Matrix n n 𝕜} {B₁ B₂ : Matrix n m 𝕜} {D₁ D₂ : Matrix m m 𝕜}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (hsub : (fromBlocks A₂ B₂ B₂ᴴ D₂ - fromBlocks A₁ B₁ B₁ᴴ D₁).PosSemidef) :
    (schurComplement A₂ B₂ D₂ - schurComplement A₁ B₁ D₁).PosSemidef := by
  cases nonempty_fintype n
  have hA21 : (A₂ - A₁).IsHermitian := by
    have h11 : ((fromBlocks A₂ B₂ B₂ᴴ D₂ - fromBlocks A₁ B₁ B₁ᴴ D₁).submatrix Sum.inl Sum.inl) =
        A₂ - A₁ := by
      ext i j; rfl
    exact h11 ▸ hsub.isHermitian.submatrix Sum.inl
  have hHerm : (schurComplement A₂ B₂ D₂ - schurComplement A₁ B₁ D₁).IsHermitian := by
    have hdecomp : schurComplement A₂ B₂ D₂ - schurComplement A₁ B₁ D₁ =
        (A₂ - A₁) - (B₂ * D₂⁻¹ * B₂ᴴ - B₁ * D₁⁻¹ * B₁ᴴ) := by
      rw [schurComplement_def, schurComplement_def]
      abel
    rw [hdecomp]
    exact hA21.sub ((isHermitian_mul_mul_conjTranspose B₂ hD₂.isHermitian.inv).sub
      (isHermitian_mul_mul_conjTranspose B₁ hD₁.isHermitian.inv))
  exact PosSemidef.of_dotProduct_mulVec_nonneg hHerm
    (schurComplement_sub_dotProduct_mulVec_nonneg hD₁ hD₂ hsub)

/-- **Anderson–Trapp (1975, Corollary 1) Schur-Complement Loewner Monotonicity**:
if `D₁` and `D₂` are positive definite, both block matrices `fromBlocks A₁ B₁ B₁ᴴ D₁` and
`fromBlocks A₂ B₂ B₂ᴴ D₂` are Hermitian, and `fromBlocks A₁ B₁ B₁ᴴ D₁ ≤ fromBlocks A₂ B₂ B₂ᴴ D₂`
in the Loewner order, then `schurComplement A₁ B₁ D₁ ≤ schurComplement A₂ B₂ D₂`. -/
theorem PosDef.schurComplement_le_schurComplement_of_fromBlocks_le
    {A₁ A₂ : Matrix n n 𝕜} {B₁ B₂ : Matrix n m 𝕜} {D₁ D₂ : Matrix m m 𝕜}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (h₁ : (fromBlocks A₁ B₁ B₁ᴴ D₁).IsHermitian)
    (h₂ : (fromBlocks A₂ B₂ B₂ᴴ D₂).IsHermitian)
    (hle : fromBlocks A₁ B₁ B₁ᴴ D₁ ≤ fromBlocks A₂ B₂ B₂ᴴ D₂) :
    schurComplement A₁ B₁ D₁ ≤ schurComplement A₂ B₂ D₂ := by
  cases nonempty_fintype n
  rw [Matrix.le_iff]
  have hS₁ : (schurComplement A₁ B₁ D₁).IsHermitian :=
    isHermitian_schurComplement (isHermitian_fromBlocks_iff.mp h₁).1 B₁ hD₁.isHermitian
  have hS₂ : (schurComplement A₂ B₂ D₂).IsHermitian :=
    isHermitian_schurComplement (isHermitian_fromBlocks_iff.mp h₂).1 B₂ hD₂.isHermitian
  exact PosSemidef.of_dotProduct_mulVec_nonneg (hS₂.sub hS₁)
    (schurComplement_sub_dotProduct_mulVec_nonneg hD₁ hD₂ (Matrix.le_iff.mp hle))

end ComplexOrReal

section Real

variable {n m : Type*} [Finite n] [Fintype m] [DecidableEq m]

/-- **Real symmetric Anderson–Trapp Schur-complement Loewner monotonicity**:
if `D₁` and `D₂` are positive definite real matrices, both `fromBlocks A₁ B₁ B₁ᵀ D₁` and
`fromBlocks A₂ B₂ B₂ᵀ D₂` are symmetric, and `fromBlocks A₁ B₁ B₁ᵀ D₁ ≤ fromBlocks A₂ B₂ B₂ᵀ D₂`,
then `schurComplement A₁ B₁ D₁ ≤ schurComplement A₂ B₂ D₂`. -/
theorem PosDef.schurComplement_real_le_of_fromBlocks_le
    {A₁ A₂ : Matrix n n ℝ} {B₁ B₂ : Matrix n m ℝ} {D₁ D₂ : Matrix m m ℝ}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (h₁ : (fromBlocks A₁ B₁ B₁ᵀ D₁).IsSymm)
    (h₂ : (fromBlocks A₂ B₂ B₂ᵀ D₂).IsSymm)
    (hle : fromBlocks A₁ B₁ B₁ᵀ D₁ ≤ fromBlocks A₂ B₂ B₂ᵀ D₂) :
    schurComplement A₁ B₁ D₁ ≤ schurComplement A₂ B₂ D₂ := by
  have h₁' : (fromBlocks A₁ B₁ B₁ᴴ D₁).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial, isHermitian_iff_isSymm] using h₁
  have h₂' : (fromBlocks A₂ B₂ B₂ᴴ D₂).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial, isHermitian_iff_isSymm] using h₂
  have hle' : fromBlocks A₁ B₁ B₁ᴴ D₁ ≤ fromBlocks A₂ B₂ B₂ᴴ D₂ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hle
  exact hD₁.schurComplement_le_schurComplement_of_fromBlocks_le hD₂ h₁' h₂' hle'

end Real

end LoewnerMonotonicity

/-! ### 5. Non-Vacuity and Sharpness Witnesses in Dimension Two -/

section WitnessesFinTwo

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma inv_fin_two_two_one_one :
    (Matrix.of ![![(2 : 𝕜), 1], ![1, 1]])⁻¹ = Matrix.of ![![(1 : 𝕜), -1], ![-1, 2]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma posDef_fin_two_two_one_one :
    (Matrix.of ![![(2 : 𝕜), 1], ![1, 1]]).PosDef := by
  let L : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 : 𝕜), 1], ![1, 0]]
  have hL : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, show L.det = (-1 : 𝕜) by simp [L, det_fin_two]]
    exact isUnit_one.neg
  have hmul : Lᴴ * L = Matrix.of ![![(2 : 𝕜), 1], ![1, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [L, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  exact hmul ▸ Matrix.PosDef.conjTranspose_mul_self L (Matrix.mulVec_injective_of_isUnit hL)

private lemma not_isDiag_of_entry_zero_one_ne_zero {M : Matrix (Fin 2) (Fin 2) 𝕜}
    (h : M 0 1 ≠ 0) : ¬ M.IsDiag :=
  fun hd ↦ h (hd (by decide))

private lemma posSemidef_fromBlocks_zero_diagonal {d : Fin 2 → 𝕜} (hd : ∀ i, 0 ≤ d i) :
    (fromBlocks (0 : Matrix (Fin 2) (Fin 2) 𝕜) 0 0 (diagonal d)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.fromBlocks isHermitian_zero
    conjTranspose_zero (isHermitian_diagonal_of_self_adjoint _
      (funext fun i ↦ IsSelfAdjoint.of_nonneg (hd i)))) fun z ↦ ?_
  rw [← Sum.elim_comp_inl_inr z, star_sumElim_dotProduct_fromBlocks_mulVec]
  simp only [zero_mulVec, dotProduct_zero, add_zero, zero_add]
  exact (PosSemidef.diagonal hd).dotProduct_mulVec_nonneg _

/-- **Non-vacuity and strict separation witness in dimension two**: there exist coupled
non-diagonal `2 × 2` block matrices `Γ₁ < Γ₂` with positive-definite non-diagonal blocks
`D₁, D₂` and nonzero non-diagonal couplings `B₁, B₂` such that
`schurComplement A₁ B₁ D₁ < schurComplement A₂ B₂ D₂` in the Loewner order. -/
theorem exists_schurComplement_strict_mono_fin_two :
    ∃ (A₁ A₂ B₁ B₂ D₁ D₂ : Matrix (Fin 2) (Fin 2) 𝕜),
      D₁.PosDef ∧ D₂.PosDef ∧
      (fromBlocks A₁ B₁ B₁ᴴ D₁).PosDef ∧ (fromBlocks A₂ B₂ B₂ᴴ D₂).PosDef ∧
      ¬ A₁.IsDiag ∧ ¬ A₂.IsDiag ∧ B₁ ≠ 0 ∧ B₂ ≠ 0 ∧ ¬ B₁.IsDiag ∧ ¬ B₂.IsDiag ∧
      ¬ D₁.IsDiag ∧ ¬ D₂.IsDiag ∧
      fromBlocks A₁ B₁ B₁ᴴ D₁ < fromBlocks A₂ B₂ B₂ᴴ D₂ ∧
      schurComplement A₁ B₁ D₁ < schurComplement A₂ B₂ D₂ := by
  let A₁ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![3, 1], ![1, 2]]
  let B₁ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![1, 1]]
  let D₁ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![1, 1]]
  let A₂ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![5, 2], ![2, 3]]
  let B₂ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 0], ![2, 1]]
  let D₂ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![3, 1], ![1, 1]]
  have hD₁ : D₁.PosDef := posDef_fin_two_two_one_one
  have hD₂_sum : D₂ = D₁ + vecMulVec ![1, 0] (star ![1, (0 : 𝕜)]) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [D₁, D₂, Matrix.add_apply, Matrix.of_apply, vecMulVec_apply, Pi.star_apply] <;>
      norm_num
  have hD₂ : D₂.PosDef :=
    hD₂_sum ▸ hD₁.add_posSemidef (posSemidef_vecMulVec_self_star _)
  have hS₁_eq : schurComplement A₁ B₁ D₁ = Matrix.of ![![(2 : 𝕜), 1], ![1, 1]] := by
    rw [schurComplement_def, inv_fin_two_two_one_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A₁, B₁, Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hD₂_inv : D₂⁻¹ = (2⁻¹ : 𝕜) • Matrix.of ![![(1 : 𝕜), -1], ![-1, 3]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [D₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
      norm_num
  have hS₂_eq : schurComplement A₂ B₂ D₂ = Matrix.of ![![(3 : 𝕜), 1], ![1, (3 / 2 : 𝕜)]] := by
    rw [schurComplement_def, hD₂_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A₂, B₂, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, conjTranspose_apply,
        Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul] <;>
      norm_num
  have hS₁_pos : (schurComplement A₁ B₁ D₁).PosDef := by
    rw [hS₁_eq]; exact posDef_fin_two_two_one_one
  have hS_diff : schurComplement A₂ B₂ D₂ - schurComplement A₁ B₁ D₁ =
      diagonal ![((1 : ℝ) : 𝕜), ((2⁻¹ : ℝ) : 𝕜)] := by
    rw [hS₁_eq, hS₂_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.of_apply, diagonal_apply, RCLike.ofReal_one,
        RCLike.ofReal_inv, RCLike.ofReal_ofNat] <;>
      norm_num
  have hS_diff_pos : (schurComplement A₂ B₂ D₂ - schurComplement A₁ B₁ D₁).PosDef := by
    rw [hS_diff]
    refine PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · exact RCLike.ofReal_pos.mpr one_pos
    · exact RCLike.ofReal_pos.mpr (by norm_num)
  have hS₂_pos : (schurComplement A₂ B₂ D₂).PosDef := by
    simpa only [add_sub_cancel] using hS₁_pos.add hS_diff_pos
  have hΓ₁_pos : (fromBlocks A₁ B₁ B₁ᴴ D₁).PosDef :=
    (fromBlocks_posDef_iff_posDef_schurComplement A₁ B₁ D₁).mpr ⟨hD₁, hS₁_pos⟩
  have hΓ₂_pos : (fromBlocks A₂ B₂ B₂ᴴ D₂).PosDef :=
    (fromBlocks_posDef_iff_posDef_schurComplement A₂ B₂ D₂).mpr ⟨hD₂, hS₂_pos⟩
  let w₁ : Fin 2 ⊕ Fin 2 → 𝕜 := Sum.elim ![1, 1] ![1, 0]
  let w₂ : Fin 2 ⊕ Fin 2 → 𝕜 := Sum.elim ![1, 0] ![0, 0]
  have hΓ_diff : fromBlocks A₂ B₂ B₂ᴴ D₂ - fromBlocks A₁ B₁ B₁ᴴ D₁ =
      vecMulVec w₁ (star w₁) + vecMulVec w₂ (star w₂) := by
    ext (i | i) (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [A₁, B₁, D₁, A₂, B₂, D₂, w₁, w₂, vecMulVec_apply] <;>
      norm_num
  have hΓ_le : fromBlocks A₁ B₁ B₁ᴴ D₁ ≤ fromBlocks A₂ B₂ B₂ᴴ D₂ := by
    rw [Matrix.le_iff, hΓ_diff]
    exact (posSemidef_vecMulVec_self_star w₁).add (posSemidef_vecMulVec_self_star w₂)
  have hΓ_not_ge : ¬ (fromBlocks A₂ B₂ B₂ᴴ D₂ ≤ fromBlocks A₁ B₁ B₁ᴴ D₁) := by
    intro hge
    have hdiag := (Matrix.le_iff.mp hge).diag_nonneg (i := Sum.inl 0)
    have hval : (fromBlocks A₁ B₁ B₁ᴴ D₁ - fromBlocks A₂ B₂ B₂ᴴ D₂) (Sum.inl 0) (Sum.inl 0) =
        (-2 : 𝕜) := by
      simp [A₁, A₂]; norm_num
    rw [hval] at hdiag
    norm_num at hdiag
  have hS_not_ge : ¬ (schurComplement A₂ B₂ D₂ ≤ schurComplement A₁ B₁ D₁) := by
    intro hge
    have hdiag := (Matrix.le_iff.mp hge).diag_nonneg (i := (0 : Fin 2))
    have hval : (schurComplement A₁ B₁ D₁ - schurComplement A₂ B₂ D₂) 0 0 = (-1 : 𝕜) := by
      have h00 := congrFun₂ hS_diff 0 0
      simpa [neg_eq_iff_eq_neg] using congrArg Neg.neg h00
    rw [hval] at hdiag
    norm_num at hdiag
  refine ⟨A₁, A₂, B₁, B₂, D₁, D₂, hD₁, hD₂, hΓ₁_pos, hΓ₂_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    lt_iff_le_not_ge.mpr ⟨hΓ_le, hΓ_not_ge⟩,
    lt_iff_le_not_ge.mpr ⟨Matrix.le_iff.mpr hS_diff_pos.posSemidef, hS_not_ge⟩⟩
  · exact not_isDiag_of_entry_zero_one_ne_zero (by simp [A₁])
  · exact not_isDiag_of_entry_zero_one_ne_zero (by simp [A₂])
  · intro h; exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [B₁] using congrFun₂ h 0 0)
  · intro h; exact (by norm_num : (2 : 𝕜) ≠ 0) (by simpa [B₂] using congrFun₂ h 0 0)
  · exact fun hd ↦ (one_ne_zero : (1 : 𝕜) ≠ 0)
      (by simpa [B₁] using hd (by decide : (1 : Fin 2) ≠ 0))
  · exact fun hd ↦ (by norm_num : (2 : 𝕜) ≠ 0)
      (by simpa [B₂] using hd (by decide : (1 : Fin 2) ≠ 0))
  · exact not_isDiag_of_entry_zero_one_ne_zero (by simp [D₁])
  · exact not_isDiag_of_entry_zero_one_ne_zero (by simp [D₂])

/-- **Sharpness witness against omitting positive definiteness (invertible indefinite pivot)**:
even when `D₁` is invertible and Hermitian, `D₂` is positive definite, both block matrices are
Hermitian with `fromBlocks A₁ B₁ B₁ᴴ D₁ ≤ fromBlocks A₂ B₂ B₂ᴴ D₂`, and `B₁, B₂ ≠ 0`, Loewner
monotonicity of the Schur complement fails if `D₁` is not positive definite. -/
theorem exists_not_schurComplement_le_of_not_posDef_fin_two :
    ∃ (A₁ A₂ B₁ B₂ D₁ D₂ : Matrix (Fin 2) (Fin 2) 𝕜),
      IsUnit D₁ ∧ ¬ D₁.PosDef ∧ D₂.PosDef ∧
      (fromBlocks A₁ B₁ B₁ᴴ D₁).IsHermitian ∧ (fromBlocks A₂ B₂ B₂ᴴ D₂).IsHermitian ∧
      B₁ ≠ 0 ∧ B₂ ≠ 0 ∧ ¬ D₁.IsDiag ∧ ¬ D₂.IsDiag ∧
      fromBlocks A₁ B₁ B₁ᴴ D₁ ≤ fromBlocks A₂ B₂ B₂ᴴ D₂ ∧
      ¬ (schurComplement A₁ B₁ D₁ ≤ schurComplement A₂ B₂ D₂) := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![3, 1], ![1, 2]]
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![1, 1]]
  let D₁ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![1, 0]]
  let D₂ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![1, 1]]
  have hD₁_sq : D₁ * D₁ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hD₁_unit : IsUnit D₁ :=
    (isUnit_iff_isUnit_det D₁).mpr (isUnit_det_of_left_inverse hD₁_sq)
  have hD₁_inv : D₁⁻¹ = D₁ := Matrix.inv_eq_right_inv hD₁_sq
  have hD₁_not_posDef : ¬ D₁.PosDef := by
    intro hpos
    have hq := hpos.dotProduct_mulVec_pos (x := ![(1 : 𝕜), -1])
      (fun h ↦ one_ne_zero (congrFun h 0))
    have hval : star ![(1 : 𝕜), -1] ⬝ᵥ (D₁ *ᵥ ![(1 : 𝕜), -1]) = (-2 : 𝕜) := by
      simp [D₁, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    rw [hval] at hq
    norm_num at hq
  have hD₂ : D₂.PosDef := posDef_fin_two_two_one_one
  have hHerm₁ : (fromBlocks A B Bᴴ D₁).IsHermitian := by
    refine IsHermitian.fromBlocks ?_ rfl ?_ <;> ext i j <;>
      fin_cases i <;> fin_cases j <;> simp [A, D₁]
  have hHerm₂ : (fromBlocks A B Bᴴ D₂).IsHermitian := by
    refine IsHermitian.fromBlocks ?_ rfl hD₂.isHermitian
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hle : fromBlocks A B Bᴴ D₁ ≤ fromBlocks A B Bᴴ D₂ := by
    rw [Matrix.le_iff]
    have hdiff : fromBlocks A B Bᴴ D₂ - fromBlocks A B Bᴴ D₁ =
        fromBlocks 0 0 0 (diagonal ![(2 : 𝕜), 1]) := by
      ext (i | i) (j | j) <;>
        fin_cases i <;> fin_cases j <;>
        simp [D₁, D₂]
    rw [hdiff]
    exact posSemidef_fromBlocks_zero_diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₁ : schurComplement A B D₁ = Matrix.of ![![(3 : 𝕜), 0], ![0, 0]] := by
    rw [schurComplement_def, hD₁_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, B, D₁, Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hS₂ : schurComplement A B D₂ = Matrix.of ![![(2 : 𝕜), 1], ![1, 1]] := by
    rw [schurComplement_def, inv_fin_two_two_one_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, B, Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hnot : ¬ (schurComplement A B D₁ ≤ schurComplement A B D₂) := by
    intro hleS
    have hdiag := (Matrix.le_iff.mp hleS).diag_nonneg (i := (0 : Fin 2))
    rw [hS₁, hS₂] at hdiag
    have hval : (Matrix.of ![![(2 : 𝕜), 1], ![1, 1]] - Matrix.of ![![(3 : 𝕜), 0], ![0, 0]]) 0 0 =
        (-1 : 𝕜) := by
      simp; norm_num
    rw [hval] at hdiag
    norm_num at hdiag
  refine ⟨A, A, B, B, D₁, D₂, hD₁_unit, hD₁_not_posDef, hD₂, hHerm₁, hHerm₂, ?_, ?_, ?_, ?_,
    hle, hnot⟩
  · intro h; exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [B] using congrFun₂ h 0 0)
  · intro h; exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [B] using congrFun₂ h 0 0)
  · exact not_isDiag_of_entry_zero_one_ne_zero (by simp [D₁])
  · exact not_isDiag_of_entry_zero_one_ne_zero (by simp [D₂])

/-- **Sharpness witness for a singular positive-semidefinite pivot**: even when `D₁` and both
block matrices are positive semidefinite with `D₂` positive definite and
`fromBlocks A₁ B₁ B₁ᴴ D₁ ≤ fromBlocks A₂ B₂ B₂ᴴ D₂`, Loewner monotonicity of the nonsingular-inverse
`schurComplement` fails when `D₁` is singular. -/
theorem exists_not_schurComplement_le_of_singular_fin_two :
    ∃ (A₁ A₂ B₁ B₂ D₁ D₂ : Matrix (Fin 2) (Fin 2) 𝕜),
      D₁.PosSemidef ∧ ¬ IsUnit D₁ ∧ D₂.PosDef ∧
      (fromBlocks A₁ B₁ B₁ᴴ D₁).PosSemidef ∧ (fromBlocks A₂ B₂ B₂ᴴ D₂).PosSemidef ∧
      B₁ ≠ 0 ∧ B₂ ≠ 0 ∧
      fromBlocks A₁ B₁ B₁ᴴ D₁ ≤ fromBlocks A₂ B₂ B₂ᴴ D₂ ∧
      ¬ (schurComplement A₁ B₁ D₁ ≤ schurComplement A₂ B₂ D₂) := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![0, 0]]
  let D₁ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![0, 0]]
  let D₂ : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  have hD₁_eq : D₁ = diagonal ![(1 : 𝕜), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁]
  have hD₁_psd : D₁.PosSemidef := by
    rw [hD₁_eq]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD₁_not_unit : ¬ IsUnit D₁ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : D₁.det = 0 := by simp [D₁, det_fin_two]
    simp [hdet]
  have hD₂ : D₂.PosDef := PosDef.one
  let w₁ : Fin 2 ⊕ Fin 2 → 𝕜 := Sum.elim ![1, 0] ![1, 0]
  let w₂ : Fin 2 ⊕ Fin 2 → 𝕜 := Sum.elim ![0, 1] ![0, 0]
  have hΓ₁_eq : fromBlocks A B Bᴴ D₁ = vecMulVec w₁ (star w₁) + vecMulVec w₂ (star w₂) := by
    ext (i | i) (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [A, B, D₁, w₁, w₂, vecMulVec_apply]
  have hΓ₁_psd : (fromBlocks A B Bᴴ D₁).PosSemidef := by
    rw [hΓ₁_eq]
    exact (posSemidef_vecMulVec_self_star w₁).add (posSemidef_vecMulVec_self_star w₂)
  have hS₂_eq : schurComplement A B D₂ = diagonal ![(0 : 𝕜), 1] := by
    rw [schurComplement_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, B, D₂, Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, inv_one, diagonal_apply, Fin.sum_univ_two] <;>
      norm_num
  have hS₂_psd : (schurComplement A B D₂).PosSemidef := by
    rw [hS₂_eq]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΓ₂_psd : (fromBlocks A B Bᴴ D₂).PosSemidef :=
    (fromBlocks_posSemidef_iff_posDef_schurComplement A B hD₂).mpr hS₂_psd
  have hle : fromBlocks A B Bᴴ D₁ ≤ fromBlocks A B Bᴴ D₂ := by
    rw [Matrix.le_iff]
    have hdiff : fromBlocks A B Bᴴ D₂ - fromBlocks A B Bᴴ D₁ =
        fromBlocks 0 0 0 (diagonal ![(0 : 𝕜), 1]) := by
      ext (i | i) (j | j) <;>
        fin_cases i <;> fin_cases j <;>
        simp [D₁, D₂]
    rw [hdiff]
    exact posSemidef_fromBlocks_zero_diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD₁_inv : D₁⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit D₁ (by simp [D₁, det_fin_two])
  have hS₁_eq : schurComplement A B D₁ = 1 := by
    rw [schurComplement_def, hD₁_inv, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  have hnot : ¬ (schurComplement A B D₁ ≤ schurComplement A B D₂) := by
    intro hleS
    have hdiag := (Matrix.le_iff.mp hleS).diag_nonneg (i := (0 : Fin 2))
    rw [hS₁_eq, hS₂_eq] at hdiag
    have hval : (diagonal ![(0 : 𝕜), 1] - (1 : Matrix (Fin 2) (Fin 2) 𝕜)) 0 0 = (-1 : 𝕜) := by
      simp
    rw [hval] at hdiag
    norm_num at hdiag
  refine ⟨A, A, B, B, D₁, D₂, hD₁_psd, hD₁_not_unit, hD₂, hΓ₁_psd, hΓ₂_psd, ?_, ?_, hle, hnot⟩
  · intro h; exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [B] using congrFun₂ h 0 0)
  · intro h; exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [B] using congrFun₂ h 0 0)

end WitnessesFinTwo

end Matrix
