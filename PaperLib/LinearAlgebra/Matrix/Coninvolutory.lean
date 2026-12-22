module

public import PaperLib.LinearAlgebra.Matrix.JordanNormalForm
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ZPow

/-!
# Coninvolutory Complex Matrices, $c$-Reversibility, and Pascal Involution

This module develops the foundational theory of coninvolutory complex matrices
$A \in M_n(\mathbb{C})$ satisfying $A \overline{A} = I_n$, $c$-reversibility and strong
$c$-reversibility in $\mathrm{GL}_n(\mathbb{C})$, $k$-fold products of coninvolutions,
Horn–Johnson's $S \overline{S}^{-1}$ factorization, the real Pascal involution reversing
unipotent Jordan blocks, and concrete non-vacuity and sharpness witnesses. All theorems are
proved unconditionally under standard Lean axioms.

## Main declarations

- **Coninvolutory matrices (`Matrix`)**:
  `IsConinvolutory`, `isConinvolutory_def`, `isConinvolutory_iff`, `isConinvolutory_one`,
  `isConinvolutory_fin_zero`, `IsConinvolutory.isUnit`, `IsConinvolutory.inv_eq_map_star`,
  `IsConinvolutory.map_star_mul`, `IsConinvolutory.norm_det`, `IsConinvolutory.inv`,
  `IsConinvolutory.map_star`, `IsConinvolutory.consimilar`, `IsConinvolutory.reindex`,
  `isConinvolutory_reindex_iff`, `IsConinvolutory.fromBlocks`,
  `isConinvolutory_iff_exists_mul_inv_map_star` (Horn–Johnson Lemma 4.6.9).
- **$c$-Reversibility and products of coninvolutions (`Matrix`)**:
  `IsConjReversible`, `isConjReversible_def`, `isConjReversible_iff`,
  `IsConjReversible.isUnit`, `IsStronglyConjReversible`, `isStronglyConjReversible_def`,
  `isStronglyConjReversible_iff`, `IsStronglyConjReversible.isUnit`,
  `IsStronglyConjReversible.isConjReversible`, `IsProdConinvolutory`,
  `isProdConinvolutory_def`, `isProdConinvolutory_iff`, `IsProdConinvolutory.isUnit`,
  `isConjReversible_conj_iff`, `isStronglyConjReversible_conj_iff`,
  `isStronglyConjReversible_iff_isProdConinvolutory_two`, `isProdConinvolutory_two_conj_iff`,
  `isProdConinvolutory_four_iff_exists_mul_two`, `isProdConinvolutory_four_conj_iff`,
  `isConjReversible_reindex_iff`, `isStronglyConjReversible_reindex_iff`,
  `isProdConinvolutory_reindex_iff`, `isStronglyConjReversible_fromBlocks`,
  `isProdConinvolutory_fromBlocks`.
- **Real Pascal involution (`Matrix`)**:
  `pascalInvolution`, `pascalInvolution_def`, `pascalInvolution_map_star`,
  `pascalInvolution_mul_self`, `isConinvolutory_pascalInvolution`,
  `pascalInvolution_mul_jordanBlock_one_mul_self`.
- **Concrete non-vacuity and sharpness witnesses (`Matrix`)**:
  `nonUnitaryConinvolutionTwo`, `isConinvolutory_nonUnitaryConinvolutionTwo`,
  `not_unitary_nonUnitaryConinvolutionTwo`, `not_isProdConinvolutory_two_smul_one_fin_one`.

## References

* Sandipan Dutta, Krishnendu Gongopadhyay, Rahul Mondal, *On the Product of Coninvolutory Affine
  Transformations*, arXiv:2603.10719 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Coninvolutory complex matrices and Horn–Johnson factorization -/

section MapStarHelpers

private lemma map_star_map_star {m n : Type*} (A : Matrix m n ℂ) :
    (A.map star).map star = A := by
  ext i j
  simp

private lemma map_star_mul_eq {m k n : Type*} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_star_one {n : Type*} [DecidableEq n] : (1 : Matrix n n ℂ).map star = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

end MapStarHelpers

section ConinvolutoryBasic

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A complex square matrix `A : Matrix n n ℂ` is **coninvolutory** if `A * A.map star = 1`. -/
def IsConinvolutory (A : Matrix n n ℂ) : Prop :=
  A * A.map star = 1

/-- Definitional expansion of `Matrix.IsConinvolutory`. -/
theorem isConinvolutory_def (A : Matrix n n ℂ) :
    A.IsConinvolutory ↔ A * A.map star = 1 := Iff.rfl

/-- Characterization of `Matrix.IsConinvolutory`. -/
@[simp, grind =]
theorem isConinvolutory_iff {A : Matrix n n ℂ} :
    A.IsConinvolutory ↔ A * A.map star = 1 := Iff.rfl

/-- The identity matrix is coninvolutory. -/
theorem isConinvolutory_one : (1 : Matrix n n ℂ).IsConinvolutory := by
  rw [isConinvolutory_iff, map_star_one, Matrix.mul_one]

/-- Every `0 × 0` complex matrix is coninvolutory. -/
theorem isConinvolutory_fin_zero (A : Matrix (Fin 0) (Fin 0) ℂ) :
    A.IsConinvolutory := by
  rw [Subsingleton.elim A 1]
  exact isConinvolutory_one

/-- Every coninvolutory matrix is invertible in `Matrix n n ℂ`. -/
theorem IsConinvolutory.isUnit {A : Matrix n n ℂ} (hA : A.IsConinvolutory) :
    IsUnit A :=
  isUnit_iff_exists_inv.mpr ⟨A.map star, hA⟩

/-- The inverse of a coninvolutory matrix equals its entrywise complex conjugate. -/
theorem IsConinvolutory.inv_eq_map_star {A : Matrix n n ℂ} (hA : A.IsConinvolutory) :
    A⁻¹ = A.map star :=
  Matrix.inv_eq_right_inv hA

/-- A coninvolutory matrix satisfies `A.map star * A = 1`. -/
theorem IsConinvolutory.map_star_mul {A : Matrix n n ℂ} (hA : A.IsConinvolutory) :
    A.map star * A = 1 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [← hA.inv_eq_map_star, Matrix.nonsing_inv_mul A hdet]

/-- The determinant of a coninvolutory matrix has modulus `1`. -/
theorem IsConinvolutory.norm_det {A : Matrix n n ℂ} (hA : A.IsConinvolutory) :
    ‖A.det‖ = 1 := by
  have hdet : A.det * star A.det = 1 := by
    have h1 := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_one] at h1
    have hstar : (A.map star).det = star A.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (starRingEnd ℂ) A).symm
    rwa [hstar] at h1
  have hsq : ‖A.det‖ * ‖A.det‖ = 1 := by
    calc ‖A.det‖ * ‖A.det‖
        = ‖A.det‖ * ‖star A.det‖ := by rw [norm_star]
      _ = ‖A.det * star A.det‖ := (norm_mul _ _).symm
      _ = 1 := by rw [hdet, norm_one]
  nlinarith [norm_nonneg A.det]

/-- The inverse of a coninvolutory matrix is coninvolutory. -/
theorem IsConinvolutory.inv {A : Matrix n n ℂ} (hA : A.IsConinvolutory) :
    A⁻¹.IsConinvolutory := by
  rw [isConinvolutory_iff, hA.inv_eq_map_star, map_star_map_star]
  exact hA.map_star_mul

/-- The entrywise complex conjugate of a coninvolutory matrix is coninvolutory. -/
theorem IsConinvolutory.map_star {A : Matrix n n ℂ} (hA : A.IsConinvolutory) :
    (A.map star).IsConinvolutory := by
  rw [isConinvolutory_iff, map_star_map_star]
  exact hA.map_star_mul

/-- Consimilarity `K * A * K⁻¹.map star` preserves coninvolutory matrices. -/
theorem IsConinvolutory.consimilar {A : Matrix n n ℂ} (hA : A.IsConinvolutory)
    (K : GeneralLinearGroup n ℂ) :
    (K.val * A * K⁻¹.val.map star).IsConinvolutory := by
  rw [isConinvolutory_iff, map_star_mul_eq, map_star_mul_eq, map_star_map_star]
  have hKK : K⁻¹.val.map star * K.val.map star = 1 := by
    rw [← map_star_mul_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_star_one]
  calc K.val * A * K⁻¹.val.map star * (K.val.map star * A.map star * K⁻¹.val)
      = K.val * A * (K⁻¹.val.map star * K.val.map star) * A.map star * K⁻¹.val := by
        simp only [Matrix.mul_assoc]
    _ = K.val * A * A.map star * K⁻¹.val := by rw [hKK, Matrix.mul_one]
    _ = K.val * (A * A.map star) * K⁻¹.val := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hA, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Reindexing along `e : m ≃ n` preserves coninvolutory matrices. -/
theorem IsConinvolutory.reindex {A : Matrix m m ℂ} (hA : A.IsConinvolutory) (e : m ≃ n) :
    (A.reindex e e).IsConinvolutory := by
  rw [isConinvolutory_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
    Matrix.one_apply]
  have hsum : ∑ x : n, A (e.symm i) (e.symm x) * star (A (e.symm x) (e.symm j)) =
      ∑ y : m, A (e.symm i) y * star (A y (e.symm j)) :=
    Equiv.sum_comp e.symm fun y ↦ A (e.symm i) y * star (A y (e.symm j))
  rw [hsum]
  have hij := congrFun (congrFun hA (e.symm i)) (e.symm j)
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
    at hij
  exact hij

/-- Reindexing along `e : m ≃ n` preserves `Matrix.IsConinvolutory` in both directions. -/
theorem isConinvolutory_reindex_iff (e : m ≃ n) (A : Matrix m m ℂ) :
    (A.reindex e e).IsConinvolutory ↔ A.IsConinvolutory :=
  ⟨fun h ↦ by simpa using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- Block-diagonal composition of coninvolutory matrices is coninvolutory. -/
theorem IsConinvolutory.fromBlocks {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsConinvolutory) (hB : B.IsConinvolutory) :
    (Matrix.fromBlocks A 0 0 B).IsConinvolutory := by
  rw [isConinvolutory_iff]
  have hmap : (Matrix.fromBlocks A 0 0 B).map star =
      Matrix.fromBlocks (A.map star) 0 0 (B.map star) := by
    ext (i | i) (j | j) <;> simp
  rw [hmap, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hA' : A * A.map star = 1 := hA
  have hB' : B * B.map star = 1 := hB
  rw [hA', hB']
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

end ConinvolutoryBasic

/-! ### 2. Horn–Johnson Lemma 4.6.9 (`A = S * S⁻¹.map star`) -/

section HornJohnson

private lemma exp_I_mul_div_injective (n : ℕ) :
    Function.Injective fun k : Fin (n + 1) ↦
      Complex.exp (Complex.I * ((k.val : ℂ) / (n + 1 : ℂ))) := by
  intro k₁ k₂ h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨m, hm⟩
  have hre := congrArg Complex.im hm
  have hk₁ : (k₁.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast k₁.isLt
  have hk₂ : (k₂.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast k₂.isLt
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h2pi : (2 : ℝ) < 2 * Real.pi := by linarith
  have him : (k₁.val : ℝ) / ((n : ℝ) + 1) =
      (k₂.val : ℝ) / ((n : ℝ) + 1) + (m : ℝ) * (2 * Real.pi) := by
    have hre' : ((k₁.val : ℂ) / ((n : ℂ) + 1)).re =
        ((k₂.val : ℂ) / ((n : ℂ) + 1)).re + (m : ℝ) * (2 * Real.pi) := by
      simpa [mul_comm] using hre
    have hdiv : ∀ r : ℕ, ((r : ℂ) / ((n : ℂ) + 1)).re = (r : ℝ) / ((n : ℝ) + 1) := by
      intro r
      have hcast : ((r : ℂ) / ((n : ℂ) + 1)) = (((r : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re]
    rw [hdiv k₁.val, hdiv k₂.val] at hre'
    linarith
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
      have h1 : (k₁.val : ℝ) / ((n : ℝ) + 1) < 0 := by
        have : (k₂.val : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one hpos).mpr hk₂
        nlinarith
      have h0 : (0 : ℝ) ≤ (k₁.val : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hm_pos
      have h1 : (1 : ℝ) < (k₁.val : ℝ) / ((n : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (k₂.val : ℝ) / ((n : ℝ) + 1) := by positivity
        nlinarith
      have hlt : (k₁.val : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one hpos).mpr hk₁
      linarith
  subst hm0
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  have heq : (k₁.val : ℝ) = (k₂.val : ℝ) := (div_left_inj₀ hpos.ne').mp him
  exact Fin.ext (Nat.cast_injective heq)

/-- **Horn–Johnson Lemma 4.6.9**: a matrix `A : Matrix (Fin n) (Fin n) ℂ` is coninvolutory
(`A * A.map star = 1`) if and only if `A = S.val * S⁻¹.val.map star` for some invertible matrix
`S : GeneralLinearGroup (Fin n) ℂ`. -/
theorem isConinvolutory_iff_exists_mul_inv_map_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.IsConinvolutory ↔ ∃ S : GeneralLinearGroup (Fin n) ℂ, A = S.val * S⁻¹.val.map star := by
  constructor
  · intro hA
    let U : GeneralLinearGroup (Fin n) ℂ := hA.isUnit.unit
    have hUA : U.val = A := rfl
    let p : Polynomial ℂ := (-U⁻¹.val).charpoly
    have hp_ne : p ≠ 0 := (Matrix.charpoly_monic (-U⁻¹.val)).ne_zero
    let f : Fin (n + 1) → ℂ := fun k ↦ Complex.exp (Complex.I * ((k.val : ℂ) / (n + 1 : ℂ)))
    have hf_inj : Function.Injective f := exp_I_mul_div_injective n
    have hcard_lt : p.roots.toFinset.card < (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ = n := by simp [p, Matrix.charpoly_natDegree_eq_dim]
        _ < n + 1 := Nat.lt_succ_self n
    obtain ⟨z, hz_img, hz_not_root⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    rw [Finset.mem_image] at hz_img
    rcases hz_img with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne] at hz_not_root
    let θ : ℝ := (k.val : ℝ) / (2 * (n + 1 : ℝ))
    let c : ℂ := Complex.exp (Complex.I * θ)
    let Smat : Matrix (Fin n) (Fin n) ℂ := c • A + star c • 1
    have hc_star : star c = Complex.exp (-Complex.I * θ) := by
      simp [c, ← Complex.exp_conj]
    have hc_mul_star : c * star c = 1 := by
      rw [hc_star, ← Complex.exp_add]
      have harg : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
      rw [harg, Complex.exp_zero]
    have hc_sq : c * c = f k := by
      simp only [c, f, θ, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    have hSmat_eq : Smat = star c • (f k • A + 1) := by
      rw [smul_add, smul_smul, ← hc_sq, ← mul_assoc, mul_comm (star c) c,
        hc_mul_star, one_mul]
    have hdet_fk : (f k • A + 1).det ≠ 0 := by
      have hprod : A * (f k • 1 + U⁻¹.val) = f k • A + 1 := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← hUA, ← Units.val_mul,
          mul_inv_cancel, Units.val_one]
      have hdet_eq : (f k • A + 1).det = A.det * p.eval (f k) := by
        rw [← hprod, Matrix.det_mul]
        congr 1
        have heval := Matrix.eval_charpoly (-U⁻¹.val) (f k)
        have hsc : Matrix.scalar (Fin n) (f k) = f k • (1 : Matrix (Fin n) (Fin n) ℂ) := by
          ext i j
          simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]
          split_ifs <;> ring
        rw [hsc, sub_neg_eq_add] at heval
        exact heval.symm
      rw [hdet_eq]
      exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero hz_not_root
    have hstar_ne : star c ≠ 0 := by
      rw [hc_star]
      exact Complex.exp_ne_zero _
    have hSmat_unit : IsUnit Smat := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hSmat_eq, Matrix.det_smul,
        Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero n hstar_ne) hdet_fk
    let S : GeneralLinearGroup (Fin n) ℂ := hSmat_unit.unit
    have hS_conj : A * Smat.map star = Smat := by
      have hmap : Smat.map star = star c • A.map star + c • 1 := by
        ext i j
        simp only [Smat, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          star_add]
        split_ifs <;> simp [add_comm]
      rw [hmap, Matrix.mul_add, Matrix.mul_smul, hA, Matrix.mul_smul, Matrix.mul_one, add_comm]
    refine ⟨S, ?_⟩
    have hSinv_star : Smat.map star * S⁻¹.val.map star = 1 := by
      rw [← map_star_mul_eq]
      change (S.val * S⁻¹.val).map star = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_star_one]
    calc A = A * (Smat.map star * S⁻¹.val.map star) := by rw [hSinv_star, Matrix.mul_one]
      _ = (A * Smat.map star) * S⁻¹.val.map star := by rw [Matrix.mul_assoc]
      _ = S.val * S⁻¹.val.map star := by rw [hS_conj]; rfl
  · rintro ⟨S, rfl⟩
    rw [isConinvolutory_iff, map_star_mul_eq, map_star_map_star]
    have h1 : S⁻¹.val.map star * S.val.map star = 1 := by
      rw [← map_star_mul_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_star_one]
    calc S.val * S⁻¹.val.map star * (S.val.map star * S⁻¹.val)
        = S.val * (S⁻¹.val.map star * S.val.map star) * S⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = S.val * S⁻¹.val := by rw [h1, Matrix.mul_one]
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

end HornJohnson

/-! ### 3. $c$-Reversibility, strong $c$-reversibility, and coninvolution products -/

section CReversible

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A matrix `A : Matrix n n ℂ` is **$c$-reversible** in `GL n ℂ` if `A` is invertible and there
exists `B : GeneralLinearGroup n ℂ` such that `B.val * A * B⁻¹.val = A⁻¹.map star`. -/
def IsConjReversible (A : Matrix n n ℂ) : Prop :=
  IsUnit A ∧ ∃ B : GeneralLinearGroup n ℂ, B.val * A * B⁻¹.val = A⁻¹.map star

/-- Definitional expansion of `Matrix.IsConjReversible`. -/
theorem isConjReversible_def (A : Matrix n n ℂ) :
    A.IsConjReversible ↔
      IsUnit A ∧ ∃ B : GeneralLinearGroup n ℂ, B.val * A * B⁻¹.val = A⁻¹.map star :=
  Iff.rfl

/-- Characterization of `Matrix.IsConjReversible`. -/
@[simp, grind =]
theorem isConjReversible_iff {A : Matrix n n ℂ} :
    A.IsConjReversible ↔
      IsUnit A ∧ ∃ B : GeneralLinearGroup n ℂ, B.val * A * B⁻¹.val = A⁻¹.map star :=
  Iff.rfl

/-- Every $c$-reversible matrix is invertible. -/
theorem IsConjReversible.isUnit {A : Matrix n n ℂ} (hA : A.IsConjReversible) : IsUnit A :=
  hA.1

/-- A matrix `A : Matrix n n ℂ` is **strongly $c$-reversible** in `GL n ℂ` if `A` is invertible
and there exists a coninvolutory matrix `B : GeneralLinearGroup n ℂ` such that
`B.val * A * B⁻¹.val = A⁻¹.map star`. -/
def IsStronglyConjReversible (A : Matrix n n ℂ) : Prop :=
  IsUnit A ∧
    ∃ B : GeneralLinearGroup n ℂ, B.val * A * B⁻¹.val = A⁻¹.map star ∧ B.val.IsConinvolutory

/-- Definitional expansion of `Matrix.IsStronglyConjReversible`. -/
theorem isStronglyConjReversible_def (A : Matrix n n ℂ) :
    A.IsStronglyConjReversible ↔
      IsUnit A ∧
        ∃ B : GeneralLinearGroup n ℂ, B.val * A * B⁻¹.val = A⁻¹.map star ∧ B.val.IsConinvolutory :=
  Iff.rfl

/-- Characterization of `Matrix.IsStronglyConjReversible`. -/
@[simp, grind =]
theorem isStronglyConjReversible_iff {A : Matrix n n ℂ} :
    A.IsStronglyConjReversible ↔
      IsUnit A ∧
        ∃ B : GeneralLinearGroup n ℂ, B.val * A * B⁻¹.val = A⁻¹.map star ∧ B.val.IsConinvolutory :=
  Iff.rfl

/-- Every strongly $c$-reversible matrix is invertible. -/
theorem IsStronglyConjReversible.isUnit {A : Matrix n n ℂ} (hA : A.IsStronglyConjReversible) :
    IsUnit A :=
  hA.1

/-- Every strongly $c$-reversible matrix is $c$-reversible. -/
theorem IsStronglyConjReversible.isConjReversible {A : Matrix n n ℂ}
    (hA : A.IsStronglyConjReversible) : A.IsConjReversible :=
  let ⟨hunit, B, hB, _⟩ := hA
  ⟨hunit, B, hB⟩

/-- A matrix `A : Matrix n n ℂ` is a **product of `k` coninvolutory matrices** if it equals the
product of a list of `k` coninvolutory matrices. -/
def IsProdConinvolutory (k : ℕ) (A : Matrix n n ℂ) : Prop :=
  ∃ l : List (Matrix n n ℂ), l.length = k ∧ (∀ T ∈ l, T.IsConinvolutory) ∧ l.prod = A

/-- Definitional expansion of `Matrix.IsProdConinvolutory`. -/
theorem isProdConinvolutory_def (k : ℕ) (A : Matrix n n ℂ) :
    A.IsProdConinvolutory k ↔
      ∃ l : List (Matrix n n ℂ), l.length = k ∧ (∀ T ∈ l, T.IsConinvolutory) ∧ l.prod = A :=
  Iff.rfl

/-- Characterization of `Matrix.IsProdConinvolutory`. -/
@[simp, grind =]
theorem isProdConinvolutory_iff {k : ℕ} {A : Matrix n n ℂ} :
    A.IsProdConinvolutory k ↔
      ∃ l : List (Matrix n n ℂ), l.length = k ∧ (∀ T ∈ l, T.IsConinvolutory) ∧ l.prod = A :=
  Iff.rfl

/-- Every coninvolutory matrix is a `1`-fold product of coninvolutions. -/
theorem IsConinvolutory.isProdConinvolutory_one {A : Matrix n n ℂ} (hA : A.IsConinvolutory) :
    A.IsProdConinvolutory 1 :=
  ⟨[A], rfl, fun T hT ↦ by simpa [List.mem_singleton.mp hT] using hA, List.prod_singleton⟩

/-- The product of a `k₁`-fold and a `k₂`-fold product of coninvolutions is a `(k₁ + k₂)`-fold
product of coninvolutions. -/
theorem IsProdConinvolutory.mul {k₁ k₂ : ℕ} {A B : Matrix n n ℂ}
    (hA : A.IsProdConinvolutory k₁) (hB : B.IsProdConinvolutory k₂) :
    (A * B).IsProdConinvolutory (k₁ + k₂) := by
  rcases hA with ⟨l₁, hlen₁, hl₁, rfl⟩
  rcases hB with ⟨l₂, hlen₂, hl₂, rfl⟩
  refine ⟨l₁ ++ l₂, by simp [hlen₁, hlen₂], fun T hT ↦ ?_, List.prod_append⟩
  rcases List.mem_append.mp hT with h₁ | h₂
  · exact hl₁ T h₁
  · exact hl₂ T h₂

/-- A `k`-fold product of coninvolutions is also an `m`-fold product for any `k ≤ m`. -/
theorem IsProdConinvolutory.le {k m : ℕ} {A : Matrix n n ℂ} (hkm : k ≤ m)
    (hA : A.IsProdConinvolutory k) : A.IsProdConinvolutory m := by
  induction m with
  | zero =>
    rw [Nat.le_zero.mp hkm] at hA
    exact hA
  | succ m ih =>
    rcases Nat.le_succ_iff.mp hkm with h | rfl
    · rcases ih h with ⟨l, hlen, hl, rfl⟩
      refine ⟨1 :: l, by simp [hlen], fun T hT ↦ ?_, by simp⟩
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact isConinvolutory_one
      · exact hl T hT'
    · exact hA

private lemma list_prod_norm_det_eq_one (l : List (Matrix n n ℂ))
    (hl : ∀ T ∈ l, T.IsConinvolutory) : ‖l.prod.det‖ = 1 := by
  induction l with
  | nil => simp
  | cons T t ih =>
    have hT : ‖T.det‖ = 1 := (hl T List.mem_cons_self).norm_det
    have ht : ‖t.prod.det‖ = 1 := ih fun M hM ↦ hl M (List.mem_cons_of_mem T hM)
    simp [Matrix.det_mul, hT, ht]

/-- Any product of `k` coninvolutions has determinant of modulus `1`. -/
theorem IsProdConinvolutory.norm_det {k : ℕ} {A : Matrix n n ℂ}
    (hA : A.IsProdConinvolutory k) : ‖A.det‖ = 1 := by
  rcases hA with ⟨l, _, hl, rfl⟩
  exact list_prod_norm_det_eq_one l hl

/-- Any product of `k` coninvolutions is invertible. -/
theorem IsProdConinvolutory.isUnit {k : ℕ} {A : Matrix n n ℂ}
    (hA : A.IsProdConinvolutory k) : IsUnit A := by
  refine (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_)
  have hn := hA.norm_det
  rw [h0, norm_zero] at hn
  norm_num at hn

private lemma conj_inv_eq (P : GeneralLinearGroup n ℂ) (A : Matrix n n ℂ) :
    (P.val * A * P⁻¹.val)⁻¹ = P.val * A⁻¹ * P⁻¹.val := by
  by_cases hA : IsUnit A
  · have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    refine Matrix.inv_eq_right_inv ?_
    calc P.val * A * P⁻¹.val * (P.val * A⁻¹ * P⁻¹.val)
        = P.val * A * (P⁻¹.val * P.val) * A⁻¹ * P⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = P.val * (A * A⁻¹) * P⁻¹.val := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv A hdetA, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel,
            Units.val_one]
  · have hnot : ¬ IsUnit (P.val * A * P⁻¹.val) := by
      intro hunit
      apply hA
      have h1 : IsUnit (P⁻¹.val * (P.val * A * P⁻¹.val) * P.val) :=
        (P⁻¹.isUnit.mul hunit).mul P.isUnit
      simpa [Matrix.mul_assoc, ← Units.val_mul] using h1
    have hdet1 : ¬ IsUnit (P.val * A * P⁻¹.val).det := fun hd ↦
      hnot ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
    have hdet2 : ¬ IsUnit A.det := fun hd ↦ hA ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet1, Matrix.nonsing_inv_apply_not_isUnit _ hdet2]
    simp

private def conjUnit (Q : GeneralLinearGroup n ℂ) : GeneralLinearGroup n ℂ where
  val := Q.val.map star
  inv := Q⁻¹.val.map star
  val_inv := by rw [← map_star_mul_eq, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_star_one]
  inv_val := by rw [← map_star_mul_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_star_one]

/-- Conjugation in `GeneralLinearGroup n ℂ` preserves `Matrix.IsConjReversible`. -/
theorem isConjReversible_conj_iff (P : GeneralLinearGroup n ℂ) (A : Matrix n n ℂ) :
    (P.val * A * P⁻¹.val).IsConjReversible ↔ A.IsConjReversible := by
  suffices h : ∀ (Q : GeneralLinearGroup n ℂ) (M : Matrix n n ℂ),
      M.IsConjReversible → (Q.val * M * Q⁻¹.val).IsConjReversible from
    ⟨fun hP ↦ by
      have hback := h P⁻¹ (P.val * A * P⁻¹.val) hP
      simpa [Matrix.mul_assoc, ← Units.val_mul] using hback, h P A⟩
  intro Q M ⟨hMunit, B, hB⟩
  let Qstar := conjUnit Q
  refine ⟨(Q.isUnit.mul hMunit).mul Q⁻¹.isUnit, Qstar * B * Q⁻¹, ?_⟩
  rw [conj_inv_eq, map_star_mul_eq, map_star_mul_eq]
  have hQinv :
      ((Qstar * B * Q⁻¹)⁻¹ : GeneralLinearGroup n ℂ).val = Q.val * B⁻¹.val * Qstar⁻¹.val := by
    simp [mul_assoc]
  rw [Units.val_mul, Units.val_mul, hQinv]
  change (Q.val.map star * B.val * Q⁻¹.val) * (Q.val * M * Q⁻¹.val) *
      (Q.val * B⁻¹.val * Q⁻¹.val.map star) = Q.val.map star * M⁻¹.map star * Q⁻¹.val.map star
  calc (Q.val.map star * B.val * Q⁻¹.val) * (Q.val * M * Q⁻¹.val) *
        (Q.val * B⁻¹.val * Q⁻¹.val.map star)
      = Q.val.map star * B.val * (Q⁻¹.val * Q.val) * M *
          (Q⁻¹.val * Q.val) * B⁻¹.val * Q⁻¹.val.map star := by
        simp only [Matrix.mul_assoc]
    _ = Q.val.map star * (B.val * M * B⁻¹.val) * Q⁻¹.val.map star := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = Q.val.map star * M⁻¹.map star * Q⁻¹.val.map star := by rw [hB]

/-- Conjugation in `GeneralLinearGroup n ℂ` preserves `Matrix.IsStronglyConjReversible`. -/
theorem isStronglyConjReversible_conj_iff (P : GeneralLinearGroup n ℂ) (A : Matrix n n ℂ) :
    (P.val * A * P⁻¹.val).IsStronglyConjReversible ↔ A.IsStronglyConjReversible := by
  suffices h : ∀ (Q : GeneralLinearGroup n ℂ) (M : Matrix n n ℂ),
      M.IsStronglyConjReversible → (Q.val * M * Q⁻¹.val).IsStronglyConjReversible from
    ⟨fun hP ↦ by
      have hback := h P⁻¹ (P.val * A * P⁻¹.val) hP
      simpa [Matrix.mul_assoc, ← Units.val_mul] using hback, h P A⟩
  intro Q M ⟨hMunit, B, hB, hBcon⟩
  let Qstar := conjUnit Q
  refine ⟨(Q.isUnit.mul hMunit).mul Q⁻¹.isUnit, Qstar * B * Q⁻¹, ?_, ?_⟩
  · rw [conj_inv_eq, map_star_mul_eq, map_star_mul_eq]
    have hQinv :
        ((Qstar * B * Q⁻¹)⁻¹ : GeneralLinearGroup n ℂ).val = Q.val * B⁻¹.val * Qstar⁻¹.val := by
      simp [mul_assoc]
    rw [Units.val_mul, Units.val_mul, hQinv]
    change (Q.val.map star * B.val * Q⁻¹.val) * (Q.val * M * Q⁻¹.val) *
        (Q.val * B⁻¹.val * Q⁻¹.val.map star) = Q.val.map star * M⁻¹.map star * Q⁻¹.val.map star
    calc (Q.val.map star * B.val * Q⁻¹.val) * (Q.val * M * Q⁻¹.val) *
          (Q.val * B⁻¹.val * Q⁻¹.val.map star)
        = Q.val.map star * B.val * (Q⁻¹.val * Q.val) * M *
            (Q⁻¹.val * Q.val) * B⁻¹.val * Q⁻¹.val.map star := by
          simp only [Matrix.mul_assoc]
      _ = Q.val.map star * (B.val * M * B⁻¹.val) * Q⁻¹.val.map star := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Q.val.map star * M⁻¹.map star * Q⁻¹.val.map star := by rw [hB]
  · have hcon := hBcon.consimilar Qstar
    have hQstarInv : Qstar⁻¹.val.map star = Q⁻¹.val := map_star_map_star Q⁻¹.val
    rw [Units.val_mul, Units.val_mul, ← hQstarInv]
    exact hcon

private lemma gl_coe_inv_eq_inv {U : GeneralLinearGroup n ℂ} :
    (U⁻¹ : GeneralLinearGroup n ℂ).val = (U.val)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])).symm

/-- A complex square matrix `A : Matrix n n ℂ` is strongly $c$-reversible in `GL n ℂ` if and
only if it is a product of two coninvolutory matrices. -/
theorem isStronglyConjReversible_iff_isProdConinvolutory_two (A : Matrix n n ℂ) :
    A.IsStronglyConjReversible ↔ A.IsProdConinvolutory 2 := by
  constructor
  · rintro ⟨hA, B, hB, hBcon⟩
    have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hBinv : (B⁻¹ : GeneralLinearGroup n ℂ).val = B.val.map star := by
      rw [gl_coe_inv_eq_inv]
      exact hBcon.inv_eq_map_star
    have hBA : B.val * A = A⁻¹.map star * B.val := by
      calc B.val * A = B.val * A * (B⁻¹.val * B.val) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
        _ = (B.val * A * B⁻¹.val) * B.val := by simp only [Matrix.mul_assoc]
        _ = A⁻¹.map star * B.val := by rw [hB]
    refine ⟨[B⁻¹.val, A⁻¹.map star * B.val], rfl, ?_, ?_⟩
    · intro T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · rw [hBinv]
        exact hBcon.map_star
      · rw [isConinvolutory_iff, map_star_mul_eq, map_star_map_star]
        have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdetA
        calc A⁻¹.map star * B.val * (A⁻¹ * B.val.map star)
            = (A⁻¹.map star * B.val) * A⁻¹ * B.val.map star := by simp only [Matrix.mul_assoc]
          _ = (B.val * A) * A⁻¹ * B.val.map star := by rw [← hBA]
          _ = B.val * (A * A⁻¹) * B.val.map star := by simp only [Matrix.mul_assoc]
          _ = B.val * B.val.map star := by rw [hAA, Matrix.mul_one]
          _ = 1 := hBcon
    · simp only [List.prod_cons, List.prod_nil, Matrix.mul_one, ← hBA, ← Matrix.mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  · rintro ⟨l, hlen, hl, rfl⟩
    rcases l with _ | ⟨T₁, _ | ⟨T₂, _ | ⟨T₃, l'⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hlen <;> try omega
    have hT₁ : T₁.IsConinvolutory := hl T₁ (by simp)
    have hT₂ : T₂.IsConinvolutory := hl T₂ (by simp)
    simp only [List.prod_cons, List.prod_nil, Matrix.mul_one]
    let U₁ : GeneralLinearGroup n ℂ := hT₁.isUnit.unit
    let U₂ : GeneralLinearGroup n ℂ := hT₂.isUnit.unit
    have hT₁_inv : (U₁⁻¹ : GeneralLinearGroup n ℂ).val = T₁.map star := by
      rw [gl_coe_inv_eq_inv]
      exact hT₁.inv_eq_map_star
    have hT₂_inv : (U₂⁻¹ : GeneralLinearGroup n ℂ).val = T₂.map star := by
      rw [gl_coe_inv_eq_inv]
      exact hT₂.inv_eq_map_star
    refine ⟨hT₁.isUnit.mul hT₂.isUnit, U₁⁻¹, ?_, ?_⟩
    · have hprod_inv : (T₁ * T₂)⁻¹ = U₂⁻¹.val * U₁⁻¹.val := by
        refine Matrix.inv_eq_right_inv ?_
        calc T₁ * T₂ * (U₂⁻¹.val * U₁⁻¹.val)
            = T₁ * (T₂ * U₂⁻¹.val) * U₁⁻¹.val := by simp only [Matrix.mul_assoc]
          _ = T₁ * U₁⁻¹.val := by
              have : T₂ * U₂⁻¹.val = 1 := by
                change U₂.val * U₂⁻¹.val = 1
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
              rw [this, Matrix.mul_one]
          _ = 1 := by
              change U₁.val * U₁⁻¹.val = 1
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hprod_inv, map_star_mul_eq, hT₁_inv, hT₂_inv, map_star_map_star, map_star_map_star,
        inv_inv]
      change T₁.map star * (T₁ * T₂) * T₁ = T₂ * T₁
      rw [← Matrix.mul_assoc, hT₁.map_star_mul, Matrix.one_mul]
    · rw [hT₁_inv]
      exact hT₁.map_star

end CReversible

/-! ### 4. Real Pascal involution on unipotent Jordan blocks -/

section PascalInvolution

/-- The `m × m` upper-triangular real Pascal involution `B_m` with entries
`(B_m)_{i,j} = (-1)^j * Nat.choose j i` for `i ≤ j` and `0` for `i > j`. -/
def pascalInvolution (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ if i.val ≤ j.val then (-1 : ℂ) ^ j.val * (Nat.choose j.val i.val : ℂ) else 0

/-- Definitional expansion of `Matrix.pascalInvolution`. -/
theorem pascalInvolution_def (m : ℕ) :
    pascalInvolution m = Matrix.of fun i j ↦
      if i.val ≤ j.val then (-1 : ℂ) ^ j.val * (Nat.choose j.val i.val : ℂ) else 0 := rfl

/-- `Matrix.pascalInvolution m` has real entries and is fixed under entrywise conjugation. -/
theorem pascalInvolution_map_star (m : ℕ) :
    (pascalInvolution m).map star = pascalInvolution m := by
  ext i j
  simp only [pascalInvolution, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- `Matrix.pascalInvolution m` is an involution (`B_m * B_m = 1`). -/
@[simp]
theorem pascalInvolution_mul_self (m : ℕ) :
    pascalInvolution m * pascalInvolution m = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hik : i.val ≤ k.val
  · have hfilt : ∑ j : Fin m, pascalInvolution m i j * pascalInvolution m j k =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.val ≤ j.val ∧ j.val ≤ k.val),
          pascalInvolution m i j * pascalInvolution m j k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin m ↦ i.val ≤ j.val ∧ j.val ≤ k.val)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ (i.val ≤ j.val ∧ j.val ≤ k.val)),
          pascalInvolution m i j * pascalInvolution m j k = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : ¬ (i.val ≤ j.val ∧ j.val ≤ k.val) := (Finset.mem_filter.mp hj).2
        simp only [pascalInvolution, Matrix.of_apply]
        by_cases hij : i.val ≤ j.val
        · have hjk : ¬ j.val ≤ k.val := fun h ↦ hnot ⟨hij, h⟩
          simp [hij, hjk]
        · simp [hij]
      rw [hzero, add_zero]
    rw [hfilt]
    have hreindex : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.val ≤ j.val ∧ j.val ≤ k.val),
        pascalInvolution m i j * pascalInvolution m j k =
        (-1 : ℂ) ^ k.val * (Nat.choose k.val i.val : ℂ) *
          ∑ r ∈ Finset.range (k.val - i.val + 1),
            (-1 : ℂ) ^ (i.val + r) * (Nat.choose (k.val - i.val) r : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun j : Fin m ↦ j.val - i.val)
        (fun r ↦ ⟨min (i.val + r) (m - 1), by have := k.isLt; omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have hbounds := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro r hr
        have hr' : r < k.val - i.val + 1 := Finset.mem_range.mp hr
        have hk := k.isLt
        have hi := i.isLt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      · intro j hj
        have hbounds := (Finset.mem_filter.mp hj).2
        have hj_lt := j.isLt
        exact Fin.ext (by dsimp only; omega)
      · intro r hr
        have hr' : r < k.val - i.val + 1 := Finset.mem_range.mp hr
        have hk := k.isLt
        dsimp only
        omega
      · intro j hj
        have hbounds := (Finset.mem_filter.mp hj).2
        simp only [pascalInvolution, Matrix.of_apply, ite_eq_left hbounds.1, ite_eq_left hbounds.2]
        have hch : Nat.choose k.val j.val * Nat.choose j.val i.val =
            Nat.choose k.val i.val * Nat.choose (k.val - i.val) (j.val - i.val) :=
          Nat.choose_mul (n := k.val) hbounds.1
        have hchC : (Nat.choose k.val j.val : ℂ) * (Nat.choose j.val i.val : ℂ) =
            (Nat.choose k.val i.val : ℂ) * (Nat.choose (k.val - i.val) (j.val - i.val) : ℂ) := by
          exact_mod_cast hch
        have hexp : i.val + (j.val - i.val) = j.val := by omega
        rw [hexp]
        calc (-1 : ℂ) ^ j.val * (Nat.choose j.val i.val : ℂ) *
              ((-1 : ℂ) ^ k.val * (Nat.choose k.val j.val : ℂ))
            = (-1 : ℂ) ^ k.val * ((-1 : ℂ) ^ j.val *
                ((Nat.choose k.val j.val : ℂ) * (Nat.choose j.val i.val : ℂ))) := by ring
          _ = (-1 : ℂ) ^ k.val * (Nat.choose k.val i.val : ℂ) *
                ((-1 : ℂ) ^ j.val * (Nat.choose (k.val - i.val) (j.val - i.val) : ℂ)) := by
              rw [hchC]; ring
    rw [hreindex]
    rcases eq_or_ne i k with rfl | hne
    · simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, mul_one, zero_add,
        Finset.sum_range_one, add_zero, ite_true]
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    · have hlt : i.val < k.val := lt_of_le_of_ne hik (fun h ↦ hne (Fin.ext h))
      have halt : ∑ r ∈ Finset.range (k.val - i.val + 1),
          (-1 : ℂ) ^ (i.val + r) * (Nat.choose (k.val - i.val) r : ℂ) = 0 := by
        have hfactor : ∑ r ∈ Finset.range (k.val - i.val + 1),
            (-1 : ℂ) ^ (i.val + r) * (Nat.choose (k.val - i.val) r : ℂ) =
            (-1 : ℂ) ^ i.val * ∑ r ∈ Finset.range (k.val - i.val + 1),
              (-1 : ℂ) ^ r * (Nat.choose (k.val - i.val) r : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [pow_add]
          ring
        rw [hfactor]
        have hbin : ∑ r ∈ Finset.range (k.val - i.val + 1),
            (-1 : ℤ) ^ r * (Nat.choose (k.val - i.val) r : ℤ) = 0 :=
          Int.alternating_sum_range_choose_of_ne (by omega)
        have hbinC : ∑ r ∈ Finset.range (k.val - i.val + 1),
            (-1 : ℂ) ^ r * (Nat.choose (k.val - i.val) r : ℂ) = 0 := by
          exact_mod_cast hbin
        rw [hbinC, mul_zero]
      rw [halt, mul_zero, ite_eq_right hne]
  · have hne : i ≠ k := fun h ↦ hik (by subst h; exact le_rfl)
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [pascalInvolution, Matrix.of_apply]
    by_cases hij : i.val ≤ j.val
    · have hjk : ¬ j.val ≤ k.val := by omega
      simp [hij, hjk]
    · simp [hij]

/-- `Matrix.pascalInvolution m` is coninvolutory (`B_m * B_m.map star = 1`). -/
theorem isConinvolutory_pascalInvolution (m : ℕ) :
    (pascalInvolution m).IsConinvolutory := by
  rw [isConinvolutory_iff, pascalInvolution_map_star, pascalInvolution_mul_self]

private lemma jordanBlock_zero_mul_apply (m : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) (i k : Fin m) :
    (jordanBlock 0 m * M) i k = if h : i.val + 1 < m then M ⟨i.val + 1, h⟩ k else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val + 1 < m
  · rw [dite_eq_left hi]
    rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · have hne : i ≠ ⟨i.val + 1, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h
        dsimp only at this
        omega
      simp [jordanBlock_apply, hne]
    · intro j _ hj
      have hne : i.val + 1 ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
      simp [jordanBlock_apply, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i.val + 1 ≠ j.val := by have := j.isLt; omega
    simp [jordanBlock_apply, hne]

private lemma mul_jordanBlock_zero_apply (m : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) (i k : Fin m) :
    (M * jordanBlock 0 m) i k = if h : 0 < k.val then M i ⟨k.val - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hk : 0 < k.val
  · rw [dite_eq_left hk]
    rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
    · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ k := fun h ↦ by
        have := congrArg Fin.val h
        dsimp only at this
        omega
      simp [jordanBlock_apply, hne, show k.val - 1 + 1 = k.val by omega]
    · intro j _ hj
      have hne : j.val + 1 ≠ k.val := fun h ↦ hj (Fin.ext (by dsimp only; omega))
      simp [jordanBlock_apply, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.val + 1 ≠ k.val := by omega
    simp [jordanBlock_apply, hne]

/-- Conjugating `jordanBlock 1 m` by `pascalInvolution m` yields `(jordanBlock 1 m)⁻¹`. -/
theorem pascalInvolution_mul_jordanBlock_one_mul_self (m : ℕ) :
    pascalInvolution m * jordanBlock 1 m * pascalInvolution m = (jordanBlock 1 m)⁻¹ := by
  have hJ1 : jordanBlock 1 m = 1 + jordanBlock 0 m := by
    rw [← jordanBlock_zero_add_smul_one 1 m, one_smul, add_comm]
  have hJ1_unit : IsUnit (jordanBlock 1 m) := by
    rcases m with _ | m
    · rw [Subsingleton.elim (jordanBlock 1 0) 1]
      exact isUnit_one
    · exact (isUnit_jordanBlock_iff (by omega)).mpr one_ne_zero
  have hdet : IsUnit (jordanBlock 1 m).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ1_unit
  let B := pascalInvolution m
  let N := jordanBlock 0 m
  have hNBN : N * B + B * N + N * B * N = 0 := by
    ext i k
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.zero_apply,
      mul_jordanBlock_zero_apply m (N * B), jordanBlock_zero_mul_apply,
      mul_jordanBlock_zero_apply]
    by_cases hk : 0 < k.val
    · rw [dite_eq_left hk, dite_eq_left hk, jordanBlock_zero_mul_apply]
      by_cases hi : i.val + 1 < m
      · rw [dite_eq_left hi, dite_eq_left hi]
        simp only [B, pascalInvolution, Matrix.of_apply]
        by_cases h1 : i.val + 1 ≤ k.val
        · have hi_lt := i.isLt
          have hk_lt := k.isLt
          have h2 : i.val ≤ k.val - 1 := by omega
          have hk_eq : k.val = (k.val - 1) + 1 := by omega
          by_cases h3 : i.val + 1 ≤ k.val - 1
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
            have hch : Nat.choose k.val (i.val + 1) =
                Nat.choose (k.val - 1) i.val + Nat.choose (k.val - 1) (i.val + 1) := by
              conv_lhs => rw [hk_eq]
              exact Nat.choose_succ_succ (k.val - 1) i.val
            have hchC : (Nat.choose k.val (i.val + 1) : ℂ) =
                (Nat.choose (k.val - 1) i.val : ℂ) + (Nat.choose (k.val - 1) (i.val + 1) : ℂ) := by
              exact_mod_cast hch
            rw [hchC]
            conv_lhs => rw [hk_eq, pow_succ']
            simp only [Nat.add_sub_cancel]
            ring
          · have heq : k.val = i.val + 1 := by omega
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, heq]
            simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, mul_one, add_zero,
              pow_succ']
            ring
        · have h2 : ¬ i.val ≤ k.val - 1 := by omega
          have h3 : ¬ i.val + 1 ≤ k.val - 1 := by omega
          simp [h1, h2, h3]
      · rw [dite_eq_right hi, dite_eq_right hi]
        simp only [B, pascalInvolution, Matrix.of_apply, zero_add, add_zero]
        have hi_lt := i.isLt
        have hk_lt := k.isLt
        have hnot : ¬ i.val ≤ k.val - 1 := by omega
        rw [ite_eq_right hnot]
    · rw [dite_eq_right hk, dite_eq_right hk]
      by_cases hi : i.val + 1 < m
      · rw [dite_eq_left hi]
        simp only [B, pascalInvolution, Matrix.of_apply, add_zero]
        have hnot : ¬ i.val + 1 ≤ k.val := by omega
        simp [hnot]
      · simp [hi]
  have hJBJ : jordanBlock 1 m * B * jordanBlock 1 m = B := by
    calc jordanBlock 1 m * B * jordanBlock 1 m
        = (1 + N) * B * (1 + N) := by rw [hJ1]
      _ = (B + N * B) * (1 + N) := by rw [add_mul, Matrix.one_mul]
      _ = B + (N * B + B * N + N * B * N) := by
          rw [mul_add, Matrix.mul_one, add_mul]
          abel
      _ = B := by rw [hNBN, add_zero]
  have hBB : B * B = 1 := pascalInvolution_mul_self m
  calc B * jordanBlock 1 m * B
      = (jordanBlock 1 m)⁻¹ * (jordanBlock 1 m * B * jordanBlock 1 m) * B := by
        simp only [← Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (jordanBlock 1 m)⁻¹ * B * B := by rw [hJBJ]
    _ = (jordanBlock 1 m)⁻¹ * (B * B) := by simp only [Matrix.mul_assoc]
    _ = (jordanBlock 1 m)⁻¹ := by rw [hBB, Matrix.mul_one]

end PascalInvolution

/-! ### 5. Invariance of coninvolution products and Jordan-block reductions -/

section ProductClosure

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Being a product of two coninvolutions is invariant under `GL` conjugation. -/
theorem isProdConinvolutory_two_conj_iff (P : GeneralLinearGroup n ℂ) (A : Matrix n n ℂ) :
    (P.val * A * P⁻¹.val).IsProdConinvolutory 2 ↔ A.IsProdConinvolutory 2 := by
  rw [← isStronglyConjReversible_iff_isProdConinvolutory_two,
    ← isStronglyConjReversible_iff_isProdConinvolutory_two, isStronglyConjReversible_conj_iff]

/-- A matrix is a product of four coninvolutions if and only if it is a product of two
two-coninvolution products. -/
theorem isProdConinvolutory_four_iff_exists_mul_two (A : Matrix n n ℂ) :
    A.IsProdConinvolutory 4 ↔
      ∃ A₁ A₂ : Matrix n n ℂ,
        A₁.IsProdConinvolutory 2 ∧ A₂.IsProdConinvolutory 2 ∧ A = A₁ * A₂ := by
  constructor
  · rintro ⟨l, hlen, hl, rfl⟩
    rcases l with _ | ⟨T₁, _ | ⟨T₂, _ | ⟨T₃, _ | ⟨T₄, _ | l'⟩⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hlen <;> try omega
    refine ⟨T₁ * T₂, T₃ * T₄, ?_, ?_, ?_⟩
    · refine ⟨[T₁, T₂], rfl, fun T hT ↦ ?_, by simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> exact hl _ (by simp)
    · refine ⟨[T₃, T₄], rfl, fun T hT ↦ ?_, by simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> exact hl _ (by simp)
    · simp only [List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]
  · rintro ⟨A₁, A₂, h₁, h₂, rfl⟩
    exact h₁.mul h₂

/-- Being a product of four coninvolutions is invariant under `GL` conjugation. -/
theorem isProdConinvolutory_four_conj_iff (P : GeneralLinearGroup n ℂ) (A : Matrix n n ℂ) :
    (P.val * A * P⁻¹.val).IsProdConinvolutory 4 ↔ A.IsProdConinvolutory 4 := by
  rw [isProdConinvolutory_four_iff_exists_mul_two, isProdConinvolutory_four_iff_exists_mul_two]
  constructor
  · rintro ⟨B₁, B₂, h₁, h₂, hEq⟩
    refine ⟨P⁻¹.val * B₁ * P.val, P⁻¹.val * B₂ * P.val, ?_, ?_, ?_⟩
    · simpa [inv_inv] using (isProdConinvolutory_two_conj_iff P⁻¹ B₁).mpr h₁
    · simpa [inv_inv] using (isProdConinvolutory_two_conj_iff P⁻¹ B₂).mpr h₂
    · calc A = (P⁻¹.val * P.val) * A * (P⁻¹.val * P.val) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]
        _ = P⁻¹.val * (P.val * A * P⁻¹.val) * P.val := by simp only [Matrix.mul_assoc]
        _ = P⁻¹.val * (B₁ * B₂) * P.val := by rw [hEq]
        _ = (P⁻¹.val * B₁ * P.val) * (P⁻¹.val * B₂ * P.val) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P.val P⁻¹.val, Units.mul_inv,
                Matrix.one_mul]
  · rintro ⟨A₁, A₂, h₁, h₂, rfl⟩
    refine ⟨P.val * A₁ * P⁻¹.val, P.val * A₂ * P⁻¹.val,
      (isProdConinvolutory_two_conj_iff P A₁).mpr h₁,
      (isProdConinvolutory_two_conj_iff P A₂).mpr h₂, ?_⟩
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹.val P.val, Units.inv_mul, Matrix.one_mul]

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
private lemma reindex_map_star (e : m ≃ n) (A : Matrix m m ℂ) :
    (A.reindex e e).map star = (A.map star).reindex e e := by
  ext i j
  rfl

private lemma reindex_inv_eq (e : m ≃ n) (A : Matrix m m ℂ) :
    (A.reindex e e)⁻¹ = A⁻¹.reindex e e := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  change (φ A)⁻¹ = φ A⁻¹
  by_cases hdet : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [← map_mul, Matrix.mul_nonsing_inv A hdet, map_one]
  · have hdet' : ¬ IsUnit (φ A).det := by
      simpa [φ, Matrix.det_reindex_self] using hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.nonsing_inv_apply_not_isUnit _ hdet',
      map_zero]

/-- Reindexing along an equivalence `e : m ≃ n` preserves $c$-reversibility. -/
theorem isConjReversible_reindex_iff (e : m ≃ n) (A : Matrix m m ℂ) :
    (A.reindex e e).IsConjReversible ↔ A.IsConjReversible := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  let φGL : GeneralLinearGroup m ℂ ≃* GeneralLinearGroup n ℂ := Units.mapEquiv φ.toMulEquiv
  constructor
  · rintro ⟨hunit, B, hB⟩
    have hAunit : IsUnit A := by
      have h1 : IsUnit (φ.symm (φ A)) := hunit.map φ.symm
      simpa using h1
    refine ⟨hAunit, φGL.symm B, ?_⟩
    apply φ.injective
    have hBval : φ (φGL.symm B).val = B.val := by
      change (φGL (φGL.symm B)).val = B.val
      rw [MulEquiv.apply_symm_apply]
    have hBinv : φ (φGL.symm B)⁻¹.val = B⁻¹.val := by
      change (φGL (φGL.symm B)⁻¹).val = B⁻¹.val
      rw [map_inv, MulEquiv.apply_symm_apply]
    rw [map_mul, map_mul, hBval, hBinv]
    change B.val * A.reindex e e * B⁻¹.val = (A⁻¹.map star).reindex e e
    rw [hB, reindex_inv_eq, reindex_map_star]
  · rintro ⟨hunit, B, hB⟩
    refine ⟨hunit.map φ, φGL B, ?_⟩
    change φ B.val * φ A * φ B⁻¹.val = (φ A)⁻¹.map star
    rw [← map_mul, ← map_mul, hB]
    change (A⁻¹.map star).reindex e e = (A.reindex e e)⁻¹.map star
    rw [reindex_inv_eq, reindex_map_star]

/-- Reindexing along an equivalence `e : m ≃ n` preserves strong $c$-reversibility. -/
theorem isStronglyConjReversible_reindex_iff (e : m ≃ n) (A : Matrix m m ℂ) :
    (A.reindex e e).IsStronglyConjReversible ↔ A.IsStronglyConjReversible := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  let φGL : GeneralLinearGroup m ℂ ≃* GeneralLinearGroup n ℂ := Units.mapEquiv φ.toMulEquiv
  constructor
  · rintro ⟨hunit, B, hB, hBcon⟩
    have hAunit : IsUnit A := by
      have h1 : IsUnit (φ.symm (φ A)) := hunit.map φ.symm
      simpa using h1
    refine ⟨hAunit, φGL.symm B, ?_, ?_⟩
    · apply φ.injective
      have hBval : φ (φGL.symm B).val = B.val := by
        change (φGL (φGL.symm B)).val = B.val
        rw [MulEquiv.apply_symm_apply]
      have hBinv : φ (φGL.symm B)⁻¹.val = B⁻¹.val := by
        change (φGL (φGL.symm B)⁻¹).val = B⁻¹.val
        rw [map_inv, MulEquiv.apply_symm_apply]
      rw [map_mul, map_mul, hBval, hBinv]
      change B.val * A.reindex e e * B⁻¹.val = (A⁻¹.map star).reindex e e
      rw [hB, reindex_inv_eq, reindex_map_star]
    · have hBval : ((φGL.symm B).val).reindex e e = B.val := by
        change (φGL (φGL.symm B)).val = B.val
        rw [MulEquiv.apply_symm_apply]
      have hBcon' : (((φGL.symm B).val).reindex e e).IsConinvolutory := by rwa [hBval]
      exact (isConinvolutory_reindex_iff e _).mp hBcon'
  · rintro ⟨hunit, B, hB, hBcon⟩
    refine ⟨hunit.map φ, φGL B, ?_, (isConinvolutory_reindex_iff e B.val).mpr hBcon⟩
    change φ B.val * φ A * φ B⁻¹.val = (φ A)⁻¹.map star
    rw [← map_mul, ← map_mul, hB]
    change (A⁻¹.map star).reindex e e = (A.reindex e e)⁻¹.map star
    rw [reindex_inv_eq, reindex_map_star]

/-- Reindexing along an equivalence `e : m ≃ n` preserves `IsProdConinvolutory k`. -/
theorem isProdConinvolutory_reindex_iff (e : m ≃ n) (k : ℕ) (A : Matrix m m ℂ) :
    (A.reindex e e).IsProdConinvolutory k ↔ A.IsProdConinvolutory k := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  constructor
  · rintro ⟨l, hlen, hl, hprod⟩
    refine ⟨l.map (fun T ↦ T.reindex e.symm e.symm), by simp [hlen], ?_, ?_⟩
    · intro T hT
      rcases List.mem_map.mp hT with ⟨S, hS, rfl⟩
      exact (hl S hS).reindex e.symm
    · have hmap_prod :
          φ ((l.map (fun T ↦ T.reindex e.symm e.symm)).prod) = l.prod := by
        clear hlen hl hprod
        induction l with
        | nil => simp [φ]
        | cons S l ih =>
          simp only [List.map_cons, List.prod_cons, map_mul, ih]
          congr 1
          ext i j
          simp [φ]
      apply φ.injective
      exact hmap_prod.trans hprod
  · rintro ⟨l, hlen, hl, rfl⟩
    refine ⟨l.map (fun T ↦ T.reindex e e), by simp [hlen], ?_, ?_⟩
    · intro T hT
      rcases List.mem_map.mp hT with ⟨S, hS, rfl⟩
      exact (hl S hS).reindex e
    · clear hlen hl
      change (l.map (fun T ↦ φ T)).prod = φ l.prod
      induction l with
      | nil => simp [φ]
      | cons S l ih => simp [ih]

/-- Block-diagonal direct sum of strongly $c$-reversible matrices is strongly $c$-reversible. -/
theorem isStronglyConjReversible_fromBlocks {A : Matrix m m ℂ} {D : Matrix n n ℂ}
    (hA : A.IsStronglyConjReversible) (hD : D.IsStronglyConjReversible) :
    (Matrix.fromBlocks A 0 0 D).IsStronglyConjReversible := by
  rcases hA with ⟨hAunit, B₁, hB₁, hB₁con⟩
  rcases hD with ⟨hDunit, B₂, hB₂, hB₂con⟩
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAunit
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hDunit
  have hblock_unit : IsUnit (Matrix.fromBlocks A 0 0 D) := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact hAdet.mul hDdet
  have hinv_block : (Matrix.fromBlocks A 0 0 D)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv A hAdet, Matrix.mul_nonsing_inv D hDdet, Matrix.fromBlocks_one]
  let Bmat := Matrix.fromBlocks B₁.val 0 0 B₂.val
  let Binv := Matrix.fromBlocks B₁⁻¹.val 0 0 B₂⁻¹.val
  have hBB : Bmat * Binv = 1 := by
    simp [Bmat, Binv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hBB' : Binv * Bmat = 1 := by
    simp [Bmat, Binv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  let B : GeneralLinearGroup (m ⊕ n) ℂ := ⟨Bmat, Binv, hBB, hBB'⟩
  refine ⟨hblock_unit, B, ?_, hB₁con.fromBlocks hB₂con⟩
  rw [hinv_block]
  have hmap : (Matrix.fromBlocks A⁻¹ 0 0 D⁻¹).map star =
      Matrix.fromBlocks (A⁻¹.map star) 0 0 (D⁻¹.map star) := by
    ext (i | i) (j | j) <;> simp
  rw [hmap]
  change Bmat * Matrix.fromBlocks A 0 0 D * Binv =
    Matrix.fromBlocks (A⁻¹.map star) 0 0 (D⁻¹.map star)
  simp only [Bmat, Binv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, hB₁, hB₂]

/-- Block-diagonal direct sum of two `k`-fold products of coninvolutions is a `k`-fold product
of coninvolutions. -/
theorem isProdConinvolutory_fromBlocks {k : ℕ} {A : Matrix m m ℂ} {D : Matrix n n ℂ}
    (hA : A.IsProdConinvolutory k) (hD : D.IsProdConinvolutory k) :
    (Matrix.fromBlocks A 0 0 D).IsProdConinvolutory k := by
  rcases hA with ⟨l₁, hlen₁, hl₁, rfl⟩
  rcases hD with ⟨l₂, hlen₂, hl₂, rfl⟩
  have hzip : ∀ (u : List (Matrix m m ℂ)) (v : List (Matrix n n ℂ)),
      u.length = v.length →
      (∀ T ∈ u, T.IsConinvolutory) →
      (∀ S ∈ v, S.IsConinvolutory) →
      (Matrix.fromBlocks u.prod 0 0 v.prod).IsProdConinvolutory u.length := by
    intro u
    induction u with
    | nil =>
      intro v hlen _ _
      rw [List.length_eq_zero_iff.mp hlen.symm]
      refine ⟨[], rfl, fun _ h ↦ by simp at h, ?_⟩
      simp [Matrix.fromBlocks_one]
    | cons T u ih =>
      intro v hlen hu hv
      rcases v with _ | ⟨S, v⟩
      · simp at hlen
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        rcases ih v hlen (fun X hX ↦ hu X (List.mem_cons_of_mem T hX))
            (fun Y hY ↦ hv Y (List.mem_cons_of_mem S hY)) with ⟨l, hl_len, hl_con, hl_prod⟩
        refine ⟨Matrix.fromBlocks T 0 0 S :: l, by simp [hl_len], fun M hM ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hM with rfl | hM'
          · exact (hu T List.mem_cons_self).fromBlocks (hv S List.mem_cons_self)
          · exact hl_con M hM'
        · rw [List.prod_cons, hl_prod, List.prod_cons, List.prod_cons, Matrix.fromBlocks_multiply]
          simp
  have hres := hzip l₁ l₂ (hlen₁.trans hlen₂.symm) hl₁ hl₂
  rwa [hlen₁] at hres

end ProductClosure

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- An explicit `2 × 2` real involutory (hence coninvolutory) matrix that is not unitary. -/
def nonUnitaryConinvolutionTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 2
    | 0, 1 => 3
    | 1, 0 => -1
    | _, _ => -2

/-- `nonUnitaryConinvolutionTwo` satisfies `W * W.map star = 1`. -/
theorem isConinvolutory_nonUnitaryConinvolutionTwo :
    nonUnitaryConinvolutionTwo.IsConinvolutory := by
  rw [isConinvolutory_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonUnitaryConinvolutionTwo, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
    norm_num

/-- `nonUnitaryConinvolutionTwo` is not unitary (`Wᴴ * W ≠ 1`). -/
theorem not_unitary_nonUnitaryConinvolutionTwo :
    nonUnitaryConinvolutionTwo.conjTranspose * nonUnitaryConinvolutionTwo ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [nonUnitaryConinvolutionTwo, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, map_ofNat] at h00

/-- Sharpness witness: `2 • (1 : Matrix (Fin 1) (Fin 1) ℂ)` has determinant modulus `2 ≠ 1` and
cannot be written as a product of `k` coninvolutory matrices for any `k : ℕ`. -/
theorem not_isProdConinvolutory_two_smul_one_fin_one (k : ℕ) :
    ¬ ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).IsProdConinvolutory k := by
  intro h
  have hdet := h.norm_det
  simp at hdet

end Witnesses

end Matrix

