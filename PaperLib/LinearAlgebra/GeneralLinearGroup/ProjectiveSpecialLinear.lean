module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Alternating
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Card
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ComplexTrace
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Projectivization
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Solvable
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ZMod
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.FinTwo

/-!
# Projective Special Linear Groups: Transposition, Positive-Determinant Descent, and Scaling

This module develops reusable algebraic infrastructure for special and projective special linear
groups, positive-determinant real $2 \times 2$ matrices, and diagonal scaling under standard Lean
axioms:

- **Transposition on $\mathrm{SL}(n, R)$ and $\mathrm{PSL}(n, R)$**: algebraic laws for
  `Matrix.SpecialLinearGroup.transpose` and the induced anti-involution
  `Matrix.ProjectiveSpecialLinearGroup.transpose` on $\mathrm{PSL}(n, R)$.
- **Descent $\mathrm{GL}_2^+(\mathbb{R}) \to \mathrm{PSL}_2(\mathbb{R})$**: entrywise constructor
  `Matrix.GeneralLinearGroup.ofEntries`, properties of the projective descent `Matrix.GLPos.toPSL`,
  scalar-center kernel characterization, transposition compatibility, and the center-quotient
  isomorphism `Matrix.GeneralLinearGroup.glPosQuotCenterEquivPSL2R`.
- **Diagonal scaling & witnesses**: `glPosScaleDiag`, `ProjectiveSpecialLinearGroup.scaleDiag`
  (with translation conjugation), field-polymorphic `ProjGenLinGroup.scaleDiag`, `toPGL_scaleDiag`,
  and concrete non-commutativity and scalar-kernel witnesses.

## Main declarations

* `Matrix.SpecialLinearGroup.transpose_one`, `Matrix.SpecialLinearGroup.transpose_mul`,
  `Matrix.SpecialLinearGroup.transpose_transpose`, `Matrix.SpecialLinearGroup.transpose_inv`,
  `Matrix.SpecialLinearGroup.transpose_injective`, `Matrix.SpecialLinearGroup.transpose_inj`,
  `Matrix.SpecialLinearGroup.transpose_neg`, `Matrix.SpecialLinearGroup.transpose_mem_center_iff`
* `Matrix.ProjectiveSpecialLinearGroup.transpose`, `transpose_def`, `mk_transpose`, `transpose_one`,
  `transpose_mul`, `transpose_transpose`, `transpose_inv`, `transpose_injective`, `transpose_inj`,
  `transpose_eq_one_iff`
* `Matrix.GeneralLinearGroup.ofEntries`, `ofEntries_def`, `coe_ofEntries`, `det_coe_ofEntries`,
  `glPosToPSL2R_toGLPos`, `glPosToPSL2R_eq_one_iff`,
  `mem_center_glPos_iff`, `center_glPos_eq_ker_glPosToPSL2R`, `glPosQuotCenterEquivPSL2R`,
  `glPosScaleDiag`, `glPosToPSL2R_ofEntries_transpose`,
  `ofEntries_two_scalar_ne_one_and_glPosToPSL2R_eq_one`
* `Matrix.ProjectiveSpecialLinearGroup.scaleDiag`, `scaleDiag_def`, `scaleDiag_one`,
  `scaleDiag_mul`, `scaleDiag_inv`, `scaleDiag_transpose`, `scaleDiag_mul_upperRightHom_mul_inv`,
  `scaleDiag_two_mul_upperRightHom_one_ne`
* `Matrix.ProjGenLinGroup.scaleDiag`, `scaleDiag_def`, `scaleDiag_one`, `scaleDiag_mul`,
  `scaleDiag_inv`, `toPGL_scaleDiag`, `scaleDiag_neg_one_notMem_range_toPGL`

## References

* Alexey Teplinsky, *Linear-fractional rotational interval exchange transformations*,
  arXiv:2609.40261 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped MatrixGroups

/-! ### 1. Transposition on `SL(n, R)` and `PSL(n, R)` -/

namespace Matrix.SpecialLinearGroup

section Transpose

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

/-- The transpose of the identity matrix in `SL(n, R)` is the identity. -/
theorem transpose_one : (1 : SpecialLinearGroup n R).transpose = 1 :=
  Subtype.ext Matrix.transpose_one

/-- Transposition reverses multiplication in `SL(n, R)`. -/
theorem transpose_mul (A B : SpecialLinearGroup n R) :
    (A * B).transpose = B.transpose * A.transpose := Subtype.ext (Matrix.transpose_mul _ _)

/-- Transposition on `SL(n, R)` is an involution. -/
theorem transpose_transpose (A : SpecialLinearGroup n R) : A.transpose.transpose = A :=
  Subtype.ext (Matrix.transpose_transpose _)

/-- Transposition commutes with inversion in `SL(n, R)`. -/
theorem transpose_inv (A : SpecialLinearGroup n R) : A⁻¹.transpose = A.transpose⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by rw [← transpose_mul, inv_mul_cancel, transpose_one]

/-- Transposition on `SL(n, R)` is injective. -/
theorem transpose_injective : Function.Injective (transpose (n := n) (R := R)) :=
  Function.LeftInverse.injective transpose_transpose

/-- Two elements of `SL(n, R)` have equal transposes if and only if they are equal. -/
theorem transpose_inj {A B : SpecialLinearGroup n R} : A.transpose = B.transpose ↔ A = B :=
  transpose_injective.eq_iff

/-- Transposition preserves negation in `SL(n, R)` when the dimension is even. -/
theorem transpose_neg [Fact (Even (Fintype.card n))] (A : SpecialLinearGroup n R) :
    (-A).transpose = -A.transpose := Subtype.ext (Matrix.transpose_neg _)

private lemma transpose_mem_center {A : SpecialLinearGroup n R}
    (hA : A ∈ Subgroup.center (SpecialLinearGroup n R)) :
    A.transpose ∈ Subgroup.center (SpecialLinearGroup n R) :=
  Subgroup.mem_center_iff.mpr fun B ↦ by
    have hT := congrArg transpose (Subgroup.mem_center_iff.mp hA B.transpose)
    rw [transpose_mul, transpose_mul, transpose_transpose] at hT; exact hT.symm

/-- A matrix in `SL(n, R)` has central transpose if and only if it is central. -/
theorem transpose_mem_center_iff {A : SpecialLinearGroup n R} :
    A.transpose ∈ Subgroup.center (SpecialLinearGroup n R) ↔
      A ∈ Subgroup.center (SpecialLinearGroup n R) :=
  ⟨fun h ↦ transpose_transpose A ▸ transpose_mem_center h, transpose_mem_center⟩

end Transpose

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

section Transpose

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

/-- Matrix transposition on `PSL(n, R) = SL(n, R) ⧸ Z(SL(n, R))`, descended from
`Matrix.SpecialLinearGroup.transpose`. -/
def transpose (g : ProjectiveSpecialLinearGroup n R) : ProjectiveSpecialLinearGroup n R :=
  Quotient.lift (fun A : SpecialLinearGroup n R ↦ (A.transpose : ProjectiveSpecialLinearGroup n R))
    (fun A B hab ↦ by
      have hab' := QuotientGroup.leftRel_apply.mp hab
      have hcomm : B * A⁻¹ = A⁻¹ * B := mul_inv_eq_iff_eq_mul.mpr
        ((mul_inv_cancel_left A B).symm.trans (Subgroup.mem_center_iff.mp hab' A))
      exact QuotientGroup.eq.mpr (by
        rw [← SpecialLinearGroup.transpose_inv, ← SpecialLinearGroup.transpose_mul, hcomm,
          SpecialLinearGroup.transpose_mem_center_iff]; exact hab')) g

/-- Defining quotient-lift formula for `Matrix.ProjectiveSpecialLinearGroup.transpose`. -/
theorem transpose_def (g : ProjectiveSpecialLinearGroup n R) :
    transpose g = Quotient.lift
      (fun A : SpecialLinearGroup n R ↦ (A.transpose : ProjectiveSpecialLinearGroup n R))
      (fun A B hab ↦
        let hab' := QuotientGroup.leftRel_apply.mp hab
        let hcomm : B * A⁻¹ = A⁻¹ * B := mul_inv_eq_iff_eq_mul.mpr
          ((mul_inv_cancel_left A B).symm.trans (Subgroup.mem_center_iff.mp hab' A))
        let heq : A.transpose⁻¹ * B.transpose = (A⁻¹ * B).transpose :=
          (congrArg (· * B.transpose) (SpecialLinearGroup.transpose_inv A).symm).trans
            ((SpecialLinearGroup.transpose_mul B A⁻¹).symm.trans
              (congrArg SpecialLinearGroup.transpose hcomm))
        QuotientGroup.eq.mpr (heq.symm ▸ SpecialLinearGroup.transpose_mem_center_iff.mpr hab'))
      g := by rfl

/-- Transposition on `PSL(n, R)` acts on quotient representatives by transposing the lift. -/
@[simp] theorem mk_transpose (A : SpecialLinearGroup n R) :
    transpose (A : ProjectiveSpecialLinearGroup n R) =
      (A.transpose : ProjectiveSpecialLinearGroup n R) := by rfl

/-- The transpose of the identity element of `PSL(n, R)` is the identity. -/
@[simp] theorem transpose_one : transpose (1 : ProjectiveSpecialLinearGroup n R) = 1 := by
  rw [← QuotientGroup.mk_one, mk_transpose, SpecialLinearGroup.transpose_one, QuotientGroup.mk_one]

/-- Transposition reverses multiplication in `PSL(n, R)`. -/
@[simp] theorem transpose_mul (g h : ProjectiveSpecialLinearGroup n R) :
    transpose (g * h) = transpose h * transpose g := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  induction h using QuotientGroup.induction_on with | H B => ?_
  rw [← QuotientGroup.mk_mul, mk_transpose, SpecialLinearGroup.transpose_mul,
    QuotientGroup.mk_mul, mk_transpose, mk_transpose]

/-- Transposition on `PSL(n, R)` is an involution. -/
@[simp] theorem transpose_transpose (g : ProjectiveSpecialLinearGroup n R) :
    transpose (transpose g) = g := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [mk_transpose, mk_transpose, SpecialLinearGroup.transpose_transpose]

/-- Transposition commutes with inversion in `PSL(n, R)`. -/
@[simp] theorem transpose_inv (g : ProjectiveSpecialLinearGroup n R) :
    transpose g⁻¹ = (transpose g)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by rw [← transpose_mul, inv_mul_cancel, transpose_one]

/-- Transposition on `PSL(n, R)` is injective. -/
theorem transpose_injective : Function.Injective (transpose (n := n) (R := R)) :=
  Function.LeftInverse.injective transpose_transpose

/-- Two elements of `PSL(n, R)` have equal transposes if and only if they are equal. -/
@[simp] theorem transpose_inj {g h : ProjectiveSpecialLinearGroup n R} :
    transpose g = transpose h ↔ g = h := transpose_injective.eq_iff

/-- An element of `PSL(n, R)` has trivial transpose if and only if it is trivial. -/
@[simp] theorem transpose_eq_one_iff {g : ProjectiveSpecialLinearGroup n R} :
    transpose g = 1 ↔ g = 1 :=
  ⟨fun h ↦ transpose_injective (h.trans transpose_one.symm), fun h ↦ h ▸ transpose_one⟩

end Transpose

end Matrix.ProjectiveSpecialLinearGroup

/-! ### 2. Explicit `GL(2, ℝ)⁺` Constructors and Descent to `PSL(2, ℝ)` -/

namespace Matrix.GeneralLinearGroup

private def mat2 {K : Type*} (a b c d : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

/-- Construct an element of `GL(2, ℝ)⁺` from four real entries `a, b, c, d` satisfying
`0 < a * d - b * c`. -/
noncomputable def ofEntries (a b c d : ℝ) (hdet : 0 < a * d - b * c) : GL(2, ℝ)⁺ :=
  ⟨mkOfDetNeZero (mat2 a b c d) (by rw [Matrix.det_fin_two]; exact hdet.ne'), by
    rw [Matrix.mem_glpos, val_det_apply, val_mkOfDetNeZero, Matrix.det_fin_two]; exact hdet⟩

/-- Defining subtype formula for `Matrix.GeneralLinearGroup.ofEntries`. -/
theorem ofEntries_def (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    (ofEntries a b c d hdet : GL (Fin 2) ℝ) =
      mkOfDetNeZero
        (Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)
        (by rw [Matrix.det_fin_two]; exact hdet.ne') := by rfl

/-- Defining underlying matrix formula for `Matrix.GeneralLinearGroup.ofEntries`. -/
theorem coe_ofEntries (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    ((ofEntries a b c d hdet : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := by rfl

@[simp] theorem ofEntries_apply_zero_zero (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    (ofEntries a b c d hdet : GL (Fin 2) ℝ) 0 0 = a := by rfl

@[simp] theorem ofEntries_apply_zero_one (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    (ofEntries a b c d hdet : GL (Fin 2) ℝ) 0 1 = b := by rfl

@[simp] theorem ofEntries_apply_one_zero (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    (ofEntries a b c d hdet : GL (Fin 2) ℝ) 1 0 = c := by rfl

@[simp] theorem ofEntries_apply_one_one (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    (ofEntries a b c d hdet : GL (Fin 2) ℝ) 1 1 = d := by rfl

theorem coe_ofEntries_apply_zero_zero (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    ((ofEntries a b c d hdet : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a := by rfl

theorem coe_ofEntries_apply_zero_one (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    ((ofEntries a b c d hdet : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = b := by rfl

theorem coe_ofEntries_apply_one_zero (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    ((ofEntries a b c d hdet : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c := by rfl

theorem coe_ofEntries_apply_one_one (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    ((ofEntries a b c d hdet : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d := by rfl

/-- The determinant of the matrix underlying `ofEntries a b c d hdet` is `a * d - b * c`. -/
@[simp] theorem det_coe_ofEntries (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    ((ofEntries a b c d hdet : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det =
      a * d - b * c := by
  rw [coe_ofEntries, Matrix.det_fin_two]; rfl

private lemma toSL_fin_two_coe_matrix (g : GL(2, ℝ)⁺) :
    ((Matrix.GLPos.toSL g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt (g : GL (Fin 2) ℝ).det.val)⁻¹ •
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.GLPos.toSL_coe_matrix, Real.sqrt_eq_rpow, one_div, Fintype.card_fin, Nat.cast_ofNat]

/-- `Matrix.GLPos.toPSL` restricts on `SL(2, ℝ) ≤ GL(2, ℝ)⁺` to the canonical quotient projection
into `PSL(2, ℝ)`. -/
theorem glPosToPSL2R_toGLPos (A : SL(2, ℝ)) :
    Matrix.GLPos.toPSL (SpecialLinearGroup.toGLPos A) = (A : PSL(2, ℝ)) := by
  rw [Matrix.GLPos.toPSL_apply, SpecialLinearGroup.toSL_toGLPos]

/-- An element of `GL(2, ℝ)⁺` maps to the identity in `PSL(2, ℝ)` if and only if its underlying
matrix in `GL (Fin 2) ℝ` is scalar. -/
theorem glPosToPSL2R_eq_one_iff (g : GL(2, ℝ)⁺) :
    Matrix.GLPos.toPSL g = 1 ↔ ∃ r : ℝˣ, (g : GL (Fin 2) ℝ) = scalar (Fin 2) r := by
  rw [Matrix.GLPos.toPSL_apply, QuotientGroup.eq_one_iff]; constructor
  · intro hg
    obtain ⟨ε, hε_pow, hε_scal⟩ := SpecialLinearGroup.mem_center_iff.mp hg
    have hε_sq : ε ^ 2 = 1 := by simpa [Fintype.card_fin] using hε_pow
    have hε_ne : ε ≠ 0 := fun h ↦ by simp [h] at hε_sq
    have hs_pos : 0 < Real.sqrt (g : GL (Fin 2) ℝ).det.val := Real.sqrt_pos.mpr g.property
    let r : ℝˣ := Units.mk0 (Real.sqrt (g : GL (Fin 2) ℝ).det.val * ε)
      (mul_ne_zero hs_pos.ne' hε_ne)
    refine ⟨r, Units.ext ?_⟩
    have hmat : ((Matrix.GLPos.toSL g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.scalar (Fin 2) ε := hε_scal.symm
    rw [toSL_fin_two_coe_matrix] at hmat
    have hsmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
      Real.sqrt (g : GL (Fin 2) ℝ).det.val • M) hmat
    rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul] at hsmul; rw [coe_scalar, hsmul]
    ext i j; by_cases hij : i = j <;> simp [r, Matrix.scalar_apply, hij]
  · rintro ⟨r, hr⟩
    have hmat : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.scalar (Fin 2) (r : ℝ) := by simpa [coe_scalar] using congrArg Units.val hr
    have hdet : (g : GL (Fin 2) ℝ).det.val = (r : ℝ) ^ 2 := by
      rw [val_det_apply, hmat, Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, sq]
    let ε : ℝ := (Real.sqrt (g : GL (Fin 2) ℝ).det.val)⁻¹ * (r : ℝ)
    refine SpecialLinearGroup.mem_center_iff.mpr ⟨ε, ?_, ?_⟩
    · have hsq : ε ^ 2 = 1 := by
        dsimp [ε]; rw [mul_pow, inv_pow, Real.sq_sqrt g.property.le, hdet,
          inv_mul_cancel₀ (pow_ne_zero 2 r.ne_zero)]
      simpa [Fintype.card_fin] using hsq
    · rw [toSL_fin_two_coe_matrix, hmat]
      ext i j; by_cases hij : i = j <;> simp [ε, Matrix.scalar_apply, hij]

/-- An element of `GL(2, ℝ)⁺` is central in `GL(2, ℝ)⁺` if and only if it is a scalar matrix. -/
theorem mem_center_glPos_iff (g : GL(2, ℝ)⁺) :
    g ∈ Subgroup.center GL(2, ℝ)⁺ ↔ ∃ r : ℝˣ, (g : GL (Fin 2) ℝ) = scalar (Fin 2) r := by
  constructor
  · intro hg
    have hU := congrArg (fun x : GL(2, ℝ)⁺ ↦ ((x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
      (Subgroup.mem_center_iff.mp hg (ofEntries 1 1 0 1 (by norm_num)))
    have hL := congrArg (fun x : GL(2, ℝ)⁺ ↦ ((x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
      (Subgroup.mem_center_iff.mp hg (ofEntries 1 0 1 1 (by norm_num)))
    have hU00 := congrFun (congrFun hU 0) 0
    have hU01 := congrFun (congrFun hU 0) 1
    have hL00 := congrFun (congrFun hL 0) 0
    simp only [Subgroup.coe_mul, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      coe_ofEntries_apply_zero_zero, coe_ofEntries_apply_zero_one,
      coe_ofEntries_apply_one_zero, coe_ofEntries_apply_one_one,
      one_mul, zero_mul, mul_one, mul_zero, add_zero] at hU00 hU01 hL00
    have hmem : (g : GL (Fin 2) ℝ) ∈ Subgroup.center (GL (Fin 2) ℝ) :=
      mem_center_iff_entries.mpr ⟨by linarith, by linarith, by linarith⟩
    rw [center_eq_range_scalar, MonoidHom.mem_range] at hmem
    obtain ⟨r, hr⟩ := hmem; exact ⟨r, hr.symm⟩
  · rintro ⟨r, hr⟩; refine Subgroup.mem_center_iff.mpr fun h ↦ Subtype.ext ?_
    simp only [Subgroup.coe_mul, hr]; exact (scalar_commute r (h : GL (Fin 2) ℝ)).symm

/-- The center of `GL(2, ℝ)⁺` equals the kernel of `Matrix.GLPos.toPSL`. -/
theorem center_glPos_eq_ker_glPosToPSL2R :
    Subgroup.center GL(2, ℝ)⁺ = (Matrix.GLPos.toPSL (n := Fin 2)).ker := by
  ext g; rw [MonoidHom.mem_ker, glPosToPSL2R_eq_one_iff, mem_center_glPos_iff]

/-- The first isomorphism theorem identifies `GL(2, ℝ)⁺ ⧸ Z(GL(2, ℝ)⁺)` with `PSL(2, ℝ)`. -/
noncomputable def glPosQuotCenterEquivPSL2R :
    (GL(2, ℝ)⁺ ⧸ Subgroup.center GL(2, ℝ)⁺) ≃* PSL(2, ℝ) :=
  MulEquiv.ofBijective
    (QuotientGroup.lift (Subgroup.center GL(2, ℝ)⁺) Matrix.GLPos.toPSL fun _ hx ↦
      MonoidHom.mem_ker.mp (center_glPos_eq_ker_glPosToPSL2R ▸ hx))
    ⟨(QuotientGroup.injective_lift_iff _ _ _).mpr center_glPos_eq_ker_glPosToPSL2R,
      fun y ↦ let ⟨g, hg⟩ := Matrix.GLPos.toPSL_surjective y; ⟨g, hg⟩⟩

/-- Evaluating `glPosQuotCenterEquivPSL2R` on a coset recovers `Matrix.GLPos.toPSL`. -/
@[simp] theorem glPosQuotCenterEquivPSL2R_mk (g : GL(2, ℝ)⁺) :
    glPosQuotCenterEquivPSL2R (g : GL(2, ℝ)⁺ ⧸ Subgroup.center GL(2, ℝ)⁺) =
      Matrix.GLPos.toPSL g := by rfl

/-- Applying `glPosQuotCenterEquivPSL2R.symm` to `Matrix.GLPos.toPSL g` recovers the coset of `g`.
-/
theorem glPosQuotCenterEquivPSL2R_symm_glPosToPSL2R (g : GL(2, ℝ)⁺) :
    glPosQuotCenterEquivPSL2R.symm (Matrix.GLPos.toPSL g) =
      (g : GL(2, ℝ)⁺ ⧸ Subgroup.center GL(2, ℝ)⁺) := by
  rw [← glPosQuotCenterEquivPSL2R_mk, MulEquiv.symm_apply_apply]

/-- Applying `glPosQuotCenterEquivPSL2R.symm` to the class of `A : SL(2, ℝ)` yields the coset
of `toGLPos A`. -/
@[simp] theorem glPosQuotCenterEquivPSL2R_symm_mk (A : SL(2, ℝ)) :
    glPosQuotCenterEquivPSL2R.symm (A : PSL(2, ℝ)) =
      (SpecialLinearGroup.toGLPos A : GL(2, ℝ)⁺ ⧸ Subgroup.center GL(2, ℝ)⁺) := by
  rw [← glPosToPSL2R_toGLPos A, glPosQuotCenterEquivPSL2R_symm_glPosToPSL2R]

/-- Transposing the `PSL(2, ℝ)` image of `ofEntries a b c d hdet` swaps the off-diagonal entries
`b` and `c`. -/
theorem glPosToPSL2R_ofEntries_transpose (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    ProjectiveSpecialLinearGroup.transpose (Matrix.GLPos.toPSL (ofEntries a b c d hdet)) =
      Matrix.GLPos.toPSL (ofEntries a c b d (by linarith)) := by
  rw [Matrix.GLPos.toPSL_apply, Matrix.GLPos.toPSL_apply, ProjectiveSpecialLinearGroup.mk_transpose]
  congr 1; ext i j
  rw [SpecialLinearGroup.coe_transpose, Matrix.transpose_apply, toSL_fin_two_coe_matrix,
    toSL_fin_two_coe_matrix]
  have hdet_eq : (ofEntries a b c d hdet : GL (Fin 2) ℝ).det.val =
      (ofEntries a c b d (by linarith) : GL (Fin 2) ℝ).det.val := by
    rw [val_det_apply, val_det_apply, det_coe_ofEntries, det_coe_ofEntries]; ring
  rw [hdet_eq]; fin_cases i <;> fin_cases j <;> simp [coe_ofEntries]

/-! ### 3. Diagonal Scaling in `GL(2, ℝ)⁺`, `PSL(2, ℝ)`, and `PGL(2, K)` -/

/-- The positive diagonal scaling matrix `diag(r, 1)` in `GL(2, ℝ)⁺` for `0 < r`. -/
noncomputable def glPosScaleDiag (r : ℝ) (hr : 0 < r) : GL(2, ℝ)⁺ :=
  ofEntries r 0 0 1 (by simpa using hr)

/-- Defining formula for `Matrix.GeneralLinearGroup.glPosScaleDiag`. -/
theorem glPosScaleDiag_def (r : ℝ) (hr : 0 < r) :
    glPosScaleDiag r hr = ofEntries r 0 0 1 (by simpa using hr) := by rfl

/-- Positive diagonal scaling by `1` is the identity in `GL(2, ℝ)⁺`. -/
@[simp] theorem glPosScaleDiag_one : glPosScaleDiag 1 zero_lt_one = 1 :=
  Subtype.ext <| ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [glPosScaleDiag]

/-- Positive diagonal scaling in `GL(2, ℝ)⁺` is multiplicative. -/
theorem glPosScaleDiag_mul (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    glPosScaleDiag (r * s) (mul_pos hr hs) = glPosScaleDiag r hr * glPosScaleDiag s hs :=
  Subtype.ext <| ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [glPosScaleDiag, Matrix.mul_apply, Fin.sum_univ_two]

/-- Inverting `glPosScaleDiag r` inverts the scaling factor `r`. -/
@[simp] theorem glPosScaleDiag_inv (r : ℝ) (hr : 0 < r) :
    (glPosScaleDiag r hr)⁻¹ = glPosScaleDiag r⁻¹ (inv_pos.mpr hr) :=
  inv_eq_of_mul_eq_one_right <| Subtype.ext <| ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [glPosScaleDiag, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hr.ne']

/-- Explicit nontrivial kernel witness for `Matrix.GLPos.toPSL`: `2 • I ≠ 1` in `GL(2, ℝ)⁺` while
`Matrix.GLPos.toPSL (2 • I) = 1`. -/
theorem ofEntries_two_scalar_ne_one_and_glPosToPSL2R_eq_one :
    ofEntries 2 0 0 2 (by norm_num) ≠ 1 ∧
      Matrix.GLPos.toPSL (ofEntries 2 0 0 2 (by norm_num)) = 1 := by
  refine ⟨fun h ↦ ?_, (glPosToPSL2R_eq_one_iff _).mpr ⟨Units.mk0 2 (by norm_num), Units.ext ?_⟩⟩
  · have h00 := congrArg (fun x : GL(2, ℝ)⁺ ↦ (x : GL (Fin 2) ℝ) 0 0) h
    simp only [ofEntries_apply_zero_zero, OneMemClass.coe_one, coe_one] at h00
    change (2 : ℝ) = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at h00; norm_num at h00
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

end Matrix.GeneralLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The positive diagonal scaling element of `PSL(2, ℝ)` represented by `diag(r, 1)` for `0 < r`. -/
noncomputable def scaleDiag (r : ℝ) (hr : 0 < r) : PSL(2, ℝ) :=
  Matrix.GLPos.toPSL (GeneralLinearGroup.glPosScaleDiag r hr)

/-- Defining formula for `Matrix.ProjectiveSpecialLinearGroup.scaleDiag`. -/
theorem scaleDiag_def (r : ℝ) (hr : 0 < r) :
    scaleDiag r hr = Matrix.GLPos.toPSL (GeneralLinearGroup.glPosScaleDiag r hr) := by rfl

/-- Positive diagonal scaling by `1` is the identity in `PSL(2, ℝ)`. -/
@[simp] theorem scaleDiag_one : scaleDiag 1 zero_lt_one = 1 := by
  rw [scaleDiag_def, GeneralLinearGroup.glPosScaleDiag_one, map_one]

/-- Positive diagonal scaling in `PSL(2, ℝ)` is multiplicative. -/
theorem scaleDiag_mul (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    scaleDiag (r * s) (mul_pos hr hs) = scaleDiag r hr * scaleDiag s hs := by
  rw [scaleDiag_def, GeneralLinearGroup.glPosScaleDiag_mul, map_mul, ← scaleDiag_def,
    ← scaleDiag_def]

/-- Inverting `scaleDiag r` inverts the scaling factor `r`. -/
@[simp] theorem scaleDiag_inv (r : ℝ) (hr : 0 < r) :
    (scaleDiag r hr)⁻¹ = scaleDiag r⁻¹ (inv_pos.mpr hr) := by
  rw [scaleDiag_def, ← map_inv, GeneralLinearGroup.glPosScaleDiag_inv, ← scaleDiag_def]

/-- Every positive diagonal scaling element in `PSL(2, ℝ)` is invariant under transposition. -/
@[simp] theorem scaleDiag_transpose (r : ℝ) (hr : 0 < r) :
    transpose (scaleDiag r hr) = scaleDiag r hr := by
  rw [scaleDiag_def, GeneralLinearGroup.glPosScaleDiag_def,
    GeneralLinearGroup.glPosToPSL2R_ofEntries_transpose]

/-- Conjugating a projective translation `upperRightHom x` by `scaleDiag r` rescales the
translation parameter by `r`. -/
theorem scaleDiag_mul_upperRightHom_mul_inv (r : ℝ) (hr : 0 < r) (x : ℝ) :
    scaleDiag r hr * upperRightHom x * (scaleDiag r hr)⁻¹ = upperRightHom (r * x) := by
  rw [scaleDiag_def, Matrix.GLPos.toPSL_apply]
  have h10 : Matrix.GLPos.toSL (GeneralLinearGroup.glPosScaleDiag r hr) 1 0 = 0 := by
    rw [Matrix.GLPos.toSL_coe_matrix]; simp [GeneralLinearGroup.glPosScaleDiag_def]
  rw [mk_mul_upperRightHom_mul_inv _ h10 x]
  have hs : Matrix.GLPos.toSL (GeneralLinearGroup.glPosScaleDiag r hr) 0 0 =
      (Real.sqrt r)⁻¹ * r := by
    rw [Matrix.GLPos.toSL_coe_matrix, Real.sqrt_eq_rpow, one_div, Fintype.card_fin, Nat.cast_ofNat]
    simp [GeneralLinearGroup.glPosScaleDiag_def]
  rw [hs, mul_pow, inv_pow, Real.sq_sqrt hr.le, sq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

/-- `scaleDiag 2` and `upperRightHom (1 : ℝ)` do not commute in `PSL(2, ℝ)`. -/
theorem scaleDiag_two_mul_upperRightHom_one_ne :
    scaleDiag 2 (by norm_num) * upperRightHom (1 : ℝ) ≠
      upperRightHom (1 : ℝ) * scaleDiag 2 (by norm_num) := fun hcomm ↦ by
  have hconj : scaleDiag 2 (by norm_num) * upperRightHom (1 : ℝ) *
      (scaleDiag 2 (by norm_num))⁻¹ = upperRightHom (1 : ℝ) := by rw [hcomm, mul_inv_cancel_right]
  rw [scaleDiag_mul_upperRightHom_mul_inv 2 (by norm_num) 1, mul_one] at hconj
  have h21 : (2 : ℝ) = 1 := upperRightHom_injective hconj; norm_num at h21

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjGenLinGroup

private def pglDiagMat {K : Type*} [Zero K] [One K] (v : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => v | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

/-- The diagonal scaling element `diag(v, 1)` in `PGL(2, K)` for a nonzero scalar `v ≠ 0`. -/
noncomputable def scaleDiag {K : Type*} [Field K] (v : K) (hv : v ≠ 0) : PGL(2, K) :=
  mk (GeneralLinearGroup.mkOfDetNeZero (pglDiagMat v)
    (by rw [Matrix.det_fin_two]; simpa [pglDiagMat] using hv))

/-- Defining formula for `Matrix.ProjGenLinGroup.scaleDiag`. -/
theorem scaleDiag_def {K : Type*} [Field K] (v : K) (hv : v ≠ 0) :
    scaleDiag v hv = mk (GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => v | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1)
      (by rw [Matrix.det_fin_two]; simpa using hv)) := by rfl

/-- Diagonal scaling by `1` is the identity in `PGL(2, K)`. -/
@[simp] theorem scaleDiag_one {K : Type*} [Field K] : scaleDiag (1 : K) one_ne_zero = 1 := by
  rw [scaleDiag_def, ← mk_one]; congr 1; apply GeneralLinearGroup.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Diagonal scaling in `PGL(2, K)` is multiplicative. -/
theorem scaleDiag_mul {K : Type*} [Field K] {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    scaleDiag (u * v) (mul_ne_zero hu hv) = scaleDiag u hu * scaleDiag v hv := by
  rw [scaleDiag_def, scaleDiag_def, scaleDiag_def, ← map_mul]
  congr 1; apply GeneralLinearGroup.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Inverting `scaleDiag v` inverts the scaling factor `v` in `PGL(2, K)`. -/
@[simp] theorem scaleDiag_inv {K : Type*} [Field K] {v : K} (hv : v ≠ 0) :
    (scaleDiag v hv)⁻¹ = scaleDiag v⁻¹ (inv_ne_zero hv) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [← scaleDiag_mul hv (inv_ne_zero hv), ← scaleDiag_one (K := K)]
    congr 1; exact mul_inv_cancel₀ hv

/-- The canonical inclusion `PSL(2, ℝ) →* PGL(2, ℝ)` maps `ProjectiveSpecialLinearGroup.scaleDiag r`
to `ProjGenLinGroup.scaleDiag r`. -/
@[simp] theorem toPGL_scaleDiag (r : ℝ) (hr : 0 < r) :
    ProjectiveSpecialLinearGroup.toPGL (ProjectiveSpecialLinearGroup.scaleDiag r hr) =
      scaleDiag r hr.ne' := by
  rw [ProjectiveSpecialLinearGroup.scaleDiag_def, Matrix.GLPos.toPGL_toPSL, scaleDiag_def]
  rfl

/-- Orientation-reversing scaling `scaleDiag (-1)` does not lie in the image of
`PSL(2, ℝ) →* PGL(2, ℝ)`. -/
theorem scaleDiag_neg_one_notMem_range_toPGL :
    scaleDiag (-1 : ℝ) (by norm_num) ∉
      Set.range (ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℝ) →* PGL(2, ℝ)) := by
  rintro ⟨h, hh⟩
  have : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩
  have hsign := congrArg (fun g : PGL(2, ℝ) ↦ (signDet g : SignType)) hh.symm
  have hlhs : (signDet (scaleDiag (-1 : ℝ) (by norm_num)) : SignType) = -1 := by
    rw [scaleDiag_def, val_signDet_mk, GeneralLinearGroup.val_det_apply,
      GeneralLinearGroup.val_mkOfDetNeZero, Matrix.det_fin_two]; simp
  have hrhs : (signDet (ProjectiveSpecialLinearGroup.toPGL h) : SignType) = 1 := by
    induction h using QuotientGroup.induction_on with | H A => ?_
    rw [ProjectiveSpecialLinearGroup.toPGL_mk, val_signDet_mk]; simp
  rw [hlhs, hrhs] at hsign; exact absurd hsign (by decide)

end Matrix.ProjGenLinGroup

end
