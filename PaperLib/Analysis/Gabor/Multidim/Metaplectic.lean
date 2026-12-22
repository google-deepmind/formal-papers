module

public import PaperLib.Analysis.Gabor.Multidim.ShortTimeFourier
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.SymplecticGroup

import PaperLib.Analysis.Gabor.Multidim.Witnesses
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

/-!
# Multidimensional Metaplectic Operators and Symplectic STFT Covariance

This module constructs the multidimensional metaplectic representation on
$L^2(\mathbb{R}^d, \mathbb{C})$ (`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`) for the
full real symplectic group $\mathrm{Sp}_{2d}(\mathbb{R})$ (`Matrix.symplecticGroup (Fin d) ℝ`),
proves its intertwining laws with symmetric (Weyl) time-frequency shifts and coordinate
reflection, establishes the short-time Fourier transform (STFT) symplectic phase-space interaction
formula, derives projective uniqueness and group homomorphism laws up to unimodular phase via
Schur's lemma, and proves symplectic invariance of multidimensional Gabor Hilbert frames together
with concrete planar ($d = 2$) witnesses. All results are proved constructively from `Mathlib`
and `TauCeti` under standard Lean axioms.

## Main declarations

- Matrix actions & generators (`Gabor`): `euclidMatrixAct`, `inner_euclidMatrixAct`,
  `euclidPhaseAct`, `euclidPhaseAct_fromBlocks`, `euclidPhaseAct_J`, `euclidPhaseAct_neg_J`,
  `euclidPhaseAct_symplectic_injective`, `symplecticBlockDiag`, `symplecticBlockDiag_injective`,
  `symplecticNegJ`, `symplecticLowerShear`, `symplecticUpperShear`,
  `symplecticUpperShear_eq_conj`.
- Symmetric shifts (`Gabor`): `euclidSymmetricShiftLp`, `euclidSymmetricShiftLp_zero_right`,
  `euclidSymmetricShiftLp_zero_left`, `euclidSymmetricShiftLp_comp`,
  `euclidSymmetricShiftLp_symm`, `euclidReflectLp_euclidSymmetricShiftLp`,
  `inner_euclidSymmetricShiftLp_eq_stft`.
- Metaplectic generators & existence (`Gabor`): `IsMetaplecticIntertwiner`,
  `metaplecticBlockDiag`, `coeFn_metaplecticBlockDiag`, `metaplecticBlockDiag_one`,
  `metaplecticBlockDiag_neg_one`, `isMetaplecticIntertwiner_metaplecticBlockDiag`,
  `isMetaplecticIntertwiner_fourierTransform`, `metaplecticChirp`, `coeFn_metaplecticChirp`,
  `isMetaplecticIntertwiner_metaplecticChirp`, `exists_metaplecticIntertwiner`.
- Canonical operator, STFT covariance & frames (`Gabor`): `metaplecticOp`,
  `metaplecticOp_symplecticBlockDiag`, `metaplecticOp_one`, `metaplecticOp_neg_one`,
  `metaplecticOp_symplecticNegJ`, `metaplecticOp_euclidSymmetricShiftLp`,
  `metaplecticOp_symm_euclidSymmetricShiftLp`, `metaplecticOp_euclidReflectLp`,
  `metaplecticOp_symm_euclidReflectLp`, `exists_sign_metaplecticOp_symm_reflect`,
  `euclidStft_euclidPhaseAct_symplectic`, `norm_euclidStft_euclidPhaseAct_symplectic`,
  `exists_unit_smul_of_intertwines_symmetricShift`, `exists_unit_smul_metaplecticOp_mul`,
  `exists_unit_smul_metaplecticOp_inv`, `exists_eq_smul_metaplecticOp_iff`,
  `isHilbertFrame_gabor_symplectic_iff`, `isParsevalFrame_planarUnitSquareWindowLp_symplectic`,
  `not_exists_eq_smul_metaplecticOp_planarShear`.

References: K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001, §9.4;
G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton University Press, 1989, Chapter 4.

## References

* Philipp Grohs, Lukas Liehr, *Non-uniqueness theory in sampled STFT phase retrieval*,
  arXiv:2207.05628 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace ComplexConjugate
  SchwartzMap

namespace Gabor

/-! ### 1. Euclidean & Phase-Space Matrix Actions and Elementary Symplectic Matrices -/

section MatrixAndSymplectic

/-- Scoped `HasDistribNeg` instance on `Matrix.symplecticGroup l R` via
`SymplecticGroup.neg_mem`. -/
scoped instance instHasDistribNegSymplecticGroup {l R : Type*} [DecidableEq l] [Fintype l]
    [CommRing R] : HasDistribNeg (Matrix.symplecticGroup l R) where
  neg S := ⟨-S.val, SymplecticGroup.neg_mem S.property⟩
  neg_neg S := Subtype.ext (neg_neg S.val)
  neg_mul S T := Subtype.ext (neg_mul S.val T.val)
  mul_neg S T := Subtype.ext (mul_neg S.val T.val)

@[simp] theorem coe_neg_symplecticGroup {l R : Type*} [DecidableEq l] [Fintype l] [CommRing R]
    (S : Matrix.symplecticGroup l R) :
    ((-S : Matrix.symplecticGroup l R) : Matrix (l ⊕ l) (l ⊕ l) R) = -S.val := rfl

variable {d : ℕ}

/-- Linear matrix action `x ↦ A x` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def euclidMatrixAct (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

theorem euclidMatrixAct_def (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

@[simp, grind =] theorem euclidMatrixAct_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : euclidMatrixAct A x i = (A *ᵥ x.ofLp) i := rfl

@[simp, grind =] theorem euclidMatrixAct_zero_right (A : Matrix (Fin d) (Fin d) ℝ) :
    euclidMatrixAct A 0 = 0 := by ext i; simp

@[simp, grind =] theorem euclidMatrixAct_zero_left (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct (0 : Matrix (Fin d) (Fin d) ℝ) x = 0 := by ext i; simp

/-- Additivity of `euclidMatrixAct A` in the vector argument. -/
theorem euclidMatrixAct_add (A : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct A (x + y) = euclidMatrixAct A x + euclidMatrixAct A y := by
  ext i; simp [mulVec_add]

/-- Negation equivariance of `euclidMatrixAct A`. -/
theorem euclidMatrixAct_neg (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct A (-x) = -euclidMatrixAct A x := by ext i; simp [mulVec_neg]

/-- Subtraction linearity of `euclidMatrixAct A`. -/
theorem euclidMatrixAct_sub (A : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct A (x - y) = euclidMatrixAct A x - euclidMatrixAct A y := by
  rw [sub_eq_add_neg, euclidMatrixAct_add, euclidMatrixAct_neg, ← sub_eq_add_neg]

/-- Real scalar homogeneity of `euclidMatrixAct A`. -/
theorem euclidMatrixAct_smul (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : euclidMatrixAct A (c • x) = c • euclidMatrixAct A x := by
  ext i; simp [mulVec_smul]

/-- Additivity of `euclidMatrixAct` in the matrix argument. -/
theorem euclidMatrixAct_add_left (A B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct (A + B) x = euclidMatrixAct A x + euclidMatrixAct B x := by
  ext i; simp [add_mulVec]

/-- Negation in the matrix argument of `euclidMatrixAct`. -/
theorem euclidMatrixAct_neg_left (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct (-A) x = -euclidMatrixAct A x := by ext i; simp [neg_mulVec]

@[simp, grind =] theorem euclidMatrixAct_one (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by ext i; simp

/-- Action of `-1 : Matrix (Fin d) (Fin d) ℝ` negates vectors in `EuclideanSpace ℝ (Fin d)`. -/
theorem euclidMatrixAct_neg_one (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct (-1 : Matrix (Fin d) (Fin d) ℝ) x = -x := by
  rw [euclidMatrixAct_neg_left, euclidMatrixAct_one]

/-- Associativity `(A * B) x = A (B x)` of `euclidMatrixAct`. -/
theorem euclidMatrixAct_mul (A B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct (A * B) x = euclidMatrixAct A (euclidMatrixAct B x) := by
  ext i; simp [euclidMatrixAct_def, mulVec_mulVec]

private lemma mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) (u : m → ℝ) : (M *ᵥ v) ⬝ᵥ u = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Euclidean inner-product adjointness
`⟪euclidMatrixAct A x, y⟫_ℝ = ⟪x, euclidMatrixAct Aᵀ y⟫_ℝ`. -/
theorem inner_euclidMatrixAct (A : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪euclidMatrixAct A x, y⟫_ℝ = ⟪x, euclidMatrixAct Aᵀ y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, euclidMatrixAct_def]
  rw [dotProduct_comm y.ofLp, mulVec_dotProduct, dotProduct_comm]

/-- Phase-space action of a `2d × 2d` block matrix `M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ`
on `ℝᵈ × ℝᵈ` (`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`). -/
@[expose] def euclidPhaseAct (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (WithLp.toLp 2 ((M *ᵥ Sum.elim p.1.ofLp p.2.ofLp) ∘ Sum.inl),
    WithLp.toLp 2 ((M *ᵥ Sum.elim p.1.ofLp p.2.ofLp) ∘ Sum.inr))

theorem euclidPhaseAct_def (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclidPhaseAct M p =
      (WithLp.toLp 2 ((M *ᵥ Sum.elim p.1.ofLp p.2.ofLp) ∘ Sum.inl),
        WithLp.toLp 2 ((M *ᵥ Sum.elim p.1.ofLp p.2.ofLp) ∘ Sum.inr)) := rfl

private lemma sumElim_euclidPhaseAct (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Sum.elim (euclidPhaseAct M p).1.ofLp (euclidPhaseAct M p).2.ofLp =
      M *ᵥ Sum.elim p.1.ofLp p.2.ofLp := by ext (i | i) <;> rfl

/-- Explicit block formula for `euclidPhaseAct` on `Matrix.fromBlocks A B C D`. -/
theorem euclidPhaseAct_fromBlocks (A B C D : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclidPhaseAct (Matrix.fromBlocks A B C D) p =
      (euclidMatrixAct A p.1 + euclidMatrixAct B p.2,
        euclidMatrixAct C p.1 + euclidMatrixAct D p.2) := by
  ext i <;> simp [euclidPhaseAct_def, fromBlocks_mulVec, euclidMatrixAct_apply]

@[simp, grind =] theorem euclidPhaseAct_fst (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (euclidPhaseAct M p).1 =
      euclidMatrixAct M.toBlocks₁₁ p.1 + euclidMatrixAct M.toBlocks₁₂ p.2 := by
  conv_lhs => rw [← M.fromBlocks_toBlocks, euclidPhaseAct_fromBlocks]

@[simp, grind =] theorem euclidPhaseAct_snd (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (euclidPhaseAct M p).2 =
      euclidMatrixAct M.toBlocks₂₁ p.1 + euclidMatrixAct M.toBlocks₂₂ p.2 := by
  conv_lhs => rw [← M.fromBlocks_toBlocks, euclidPhaseAct_fromBlocks]

@[simp, grind =] theorem euclidPhaseAct_zero (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    euclidPhaseAct M 0 = 0 := by ext i <;> simp

@[simp, grind =] theorem euclidPhaseAct_one
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclidPhaseAct (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) p = p := by
  rw [← fromBlocks_one, euclidPhaseAct_fromBlocks]; simp

/-- Associativity `(M * N) p = M (N p)` of `euclidPhaseAct`. -/
theorem euclidPhaseAct_mul (M N : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclidPhaseAct (M * N) p = euclidPhaseAct M (euclidPhaseAct N p) := by
  simp only [euclidPhaseAct_def, Sum.elim_comp_inl_inr, mulVec_mulVec]

/-- Additivity of `euclidPhaseAct M` on `ℝᵈ × ℝᵈ`. -/
theorem euclidPhaseAct_add (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclidPhaseAct M (p + q) = euclidPhaseAct M p + euclidPhaseAct M q := by
  ext i <;> simp [euclidMatrixAct_add] <;> abel

/-- Negation equivariance of `euclidPhaseAct M`. -/
theorem euclidPhaseAct_neg (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclidPhaseAct M (-p) = -euclidPhaseAct M p := by
  ext i <;> simp [euclidMatrixAct_neg] <;> abel

/-- Subtraction linearity of `euclidPhaseAct M`. -/
theorem euclidPhaseAct_sub (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclidPhaseAct M (p - q) = euclidPhaseAct M p - euclidPhaseAct M q := by
  rw [sub_eq_add_neg, euclidPhaseAct_add, euclidPhaseAct_neg, ← sub_eq_add_neg]

/-- Real scalar homogeneity of `euclidPhaseAct M`. -/
theorem euclidPhaseAct_smul (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclidPhaseAct M (c • p) = c • euclidPhaseAct M p := by
  ext i <;> simp [euclidMatrixAct_smul, smul_add]

@[simp] theorem euclidPhaseAct_J (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidPhaseAct (Matrix.J (Fin d) ℝ) (x, ω) = (-ω, x) := by
  rw [Matrix.J, euclidPhaseAct_fromBlocks]; simp [euclidMatrixAct_neg_one]

@[simp] theorem euclidPhaseAct_neg_J (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidPhaseAct (-Matrix.J (Fin d) ℝ) (x, ω) = (ω, -x) := by
  have hneg : (-Matrix.J (Fin d) ℝ) = Matrix.fromBlocks 0 1 (-1) 0 := by
    simp [Matrix.J, fromBlocks_neg]
  rw [hneg, euclidPhaseAct_fromBlocks]; simp [euclidMatrixAct_neg_one]

/-- Every symplectic matrix `S : Matrix.symplecticGroup (Fin d) ℝ` acts injectively on phase
space via `euclidPhaseAct S.1`. -/
theorem euclidPhaseAct_symplectic_injective (S : Matrix.symplecticGroup (Fin d) ℝ) :
    Function.Injective (euclidPhaseAct S.val) := fun p q hpq ↦ by
  have hinv : (S⁻¹ : Matrix.symplecticGroup (Fin d) ℝ).val * S.val = 1 :=
    congrArg Subtype.val (inv_mul_cancel S)
  rw [← euclidPhaseAct_one p, ← hinv, euclidPhaseAct_mul, hpq, ← euclidPhaseAct_mul, hinv,
    euclidPhaseAct_one]

private lemma symplecticForm_euclidPhaseAct (S : Matrix.symplecticGroup (Fin d) ℝ)
    (p q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ⟪(euclidPhaseAct S.val q).1, (euclidPhaseAct S.val p).2⟫_ℝ -
        ⟪(euclidPhaseAct S.val p).1, (euclidPhaseAct S.val q).2⟫_ℝ =
      ⟪q.1, p.2⟫_ℝ - ⟪p.1, q.2⟫_ℝ := by
  have hdot : ∀ u v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (Sum.elim u.1.ofLp u.2.ofLp) ⬝ᵥ (Matrix.J (Fin d) ℝ *ᵥ Sum.elim v.1.ofLp v.2.ofLp) =
        ⟪v.1, u.2⟫_ℝ - ⟪u.1, v.2⟫_ℝ := fun u v ↦ by
    rw [Matrix.J, fromBlocks_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, zero_add, add_zero,
      star_trivial, dotProduct, Fintype.sum_sum_type, Function.comp_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_comm (v.2.ofLp _)]
    ring
  rw [← hdot (euclidPhaseAct S.val p) (euclidPhaseAct S.val q), ← hdot p q,
    sumElim_euclidPhaseAct, sumElim_euclidPhaseAct, mulVec_dotProduct,
    mulVec_mulVec, mulVec_mulVec, SymplecticGroup.mem_iff'.mp S.property]

private lemma gl_transpose_nonsing_inv (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (A.valᵀ)⁻¹ = ((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).val)ᵀ :=
  Matrix.inv_eq_right_inv (by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one])

/-- Block-diagonal symplectic matrix `diag(A, (Aᵀ)⁻¹) ∈ Sp_{2d}(ℝ)` for `A ∈ GL_d(ℝ)`. -/
@[expose] def symplecticBlockDiag (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Matrix.symplecticGroup (Fin d) ℝ :=
  ⟨Matrix.fromBlocks A.val 0 0 (A.valᵀ)⁻¹,
    SymplecticGroup.fromBlocks_diagonal_mem_iff.mpr (by
      rw [gl_transpose_nonsing_inv, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one])⟩

@[simp] theorem coe_symplecticBlockDiag (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (symplecticBlockDiag A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) =
      Matrix.fromBlocks A.val 0 0 (A.valᵀ)⁻¹ := rfl

@[simp] theorem symplecticBlockDiag_one :
    symplecticBlockDiag (1 : Matrix.GeneralLinearGroup (Fin d) ℝ) = 1 :=
  Subtype.ext (by simp [coe_symplecticBlockDiag, ← fromBlocks_one])

/-- `symplecticBlockDiag (-1) = -1` in `Matrix.symplecticGroup (Fin d) ℝ`. -/
theorem symplecticBlockDiag_neg_one :
    symplecticBlockDiag (-1 : Matrix.GeneralLinearGroup (Fin d) ℝ) = -1 := by
  have hinv : ((-1 : Matrix.GeneralLinearGroup (Fin d) ℝ)⁻¹ :
      Matrix.GeneralLinearGroup (Fin d) ℝ) = -1 :=
    inv_eq_of_mul_eq_one_left ((neg_one_mul (-1 : Matrix.GeneralLinearGroup (Fin d) ℝ)).trans
      (neg_neg 1))
  apply Subtype.ext
  rw [coe_symplecticBlockDiag, coe_neg_symplecticGroup, Submonoid.coe_one,
    gl_transpose_nonsing_inv, hinv, Units.val_neg, Units.val_one, transpose_neg, transpose_one,
    ← fromBlocks_one (l := Fin d) (α := ℝ), fromBlocks_neg, neg_zero]

/-- Multiplicativity
`symplecticBlockDiag (A * B) = symplecticBlockDiag A * symplecticBlockDiag B`. -/
theorem symplecticBlockDiag_mul (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    symplecticBlockDiag (A * B) = symplecticBlockDiag A * symplecticBlockDiag B := by
  apply Subtype.ext
  rw [coe_symplecticBlockDiag, Submonoid.coe_mul, coe_symplecticBlockDiag,
    coe_symplecticBlockDiag, gl_transpose_nonsing_inv (A * B), gl_transpose_nonsing_inv A,
    gl_transpose_nonsing_inv B, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, transpose_mul,
    fromBlocks_multiply]; simp

/-- Inversion law `symplecticBlockDiag A⁻¹ = (symplecticBlockDiag A)⁻¹`. -/
theorem symplecticBlockDiag_inv (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    symplecticBlockDiag A⁻¹ = (symplecticBlockDiag A)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← symplecticBlockDiag_mul, inv_mul_cancel, symplecticBlockDiag_one])

/-- Injectivity of the block-diagonal embedding `GL_d(ℝ) → Sp_{2d}(ℝ)`. -/
theorem symplecticBlockDiag_injective : Function.Injective (symplecticBlockDiag (d := d)) :=
  fun _ _ hAB ↦ Units.ext (fromBlocks_inj.mp (congrArg Subtype.val hAB)).1

@[simp] theorem symplecticBlockDiag_eq_iff {A B : Matrix.GeneralLinearGroup (Fin d) ℝ} :
    symplecticBlockDiag A = symplecticBlockDiag B ↔ A = B :=
  symplecticBlockDiag_injective.eq_iff

/-- Symplectic Fourier generator `-J ∈ Sp_{2d}(ℝ)` with matrix `-Matrix.J (Fin d) ℝ`. -/
@[expose] def symplecticNegJ (d : ℕ) : Matrix.symplecticGroup (Fin d) ℝ :=
  -SymplecticGroup.symJ (Fin d) ℝ

@[simp] theorem coe_symplecticNegJ (d : ℕ) :
    (symplecticNegJ d : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) = -Matrix.J (Fin d) ℝ := rfl

/-- Lower-triangular symplectic chirp shear `fromBlocks 1 0 C 1 ∈ Sp_{2d}(ℝ)` for symmetric `C`. -/
@[expose] def symplecticLowerShear (C : Matrix (Fin d) (Fin d) ℝ) (hC : C.IsSymm) :
    Matrix.symplecticGroup (Fin d) ℝ :=
  ⟨Matrix.fromBlocks 1 0 C 1, SymplecticGroup.fromBlocks_lower_mem_iff.mpr hC.eq⟩

@[simp] theorem coe_symplecticLowerShear (C : Matrix (Fin d) (Fin d) ℝ) (hC : C.IsSymm) :
    (symplecticLowerShear C hC : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) =
      Matrix.fromBlocks 1 0 C 1 := rfl

/-- Upper-triangular symplectic shear `fromBlocks 1 B 0 1 ∈ Sp_{2d}(ℝ)` for symmetric `B`. -/
@[expose] def symplecticUpperShear (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) :
    Matrix.symplecticGroup (Fin d) ℝ :=
  ⟨Matrix.fromBlocks 1 B 0 1, SymplecticGroup.fromBlocks_upper_mem_iff.mpr hB.eq⟩

@[simp] theorem coe_symplecticUpperShear (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) :
    (symplecticUpperShear B hB : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) =
      Matrix.fromBlocks 1 B 0 1 := rfl

/-- Conjugation factorization of an upper symplectic shear via `-J` and a lower symplectic shear:
`symplecticUpperShear B hB =
  symplecticNegJ d * symplecticLowerShear (-B) hB.neg * (symplecticNegJ d)⁻¹`. -/
theorem symplecticUpperShear_eq_conj (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) :
    symplecticUpperShear B hB =
      symplecticNegJ d * symplecticLowerShear (-B) hB.neg * (symplecticNegJ d)⁻¹ := by
  apply Subtype.ext
  have hinv : ((symplecticNegJ d)⁻¹ : Matrix.symplecticGroup (Fin d) ℝ).val =
      Matrix.J (Fin d) ℝ := by
    rw [SymplecticGroup.coe_inv]; simp [coe_symplecticNegJ, Matrix.J_transpose, Matrix.J_squared]
  rw [coe_symplecticUpperShear, Submonoid.coe_mul, Submonoid.coe_mul, coe_symplecticNegJ,
    coe_symplecticLowerShear, hinv, Matrix.J, fromBlocks_neg, fromBlocks_multiply,
    fromBlocks_multiply]
  simp

end MatrixAndSymplectic

/-! ### 2. Symmetric (Weyl) Time-Frequency Shifts -/

section SymmetricShift

variable {d : ℕ}

private lemma norm_euclidSymmetricShiftLp_aux (x ω : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖Complex.exp (-(Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))) •
      euclidTimeFreqShiftLp x ω f‖ = ‖f‖ := by
  have hnorm : ‖Complex.exp (-(Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)))‖ = 1 := by
    rw [show -(Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) =
      ((-(Real.pi * ⟪x, ω⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_smul, hnorm, one_mul, (euclidTimeFreqShiftLp x ω).norm_map]

/-- Symmetric (Weyl) time-frequency shift
`ρ(x, ω) f = exp (-π i ⟪x, ω⟫_ℝ) • M_ω T_x f` as a unitary equivalence on `L²(ℝᵈ, ℂ)`. -/
def euclidSymmetricShiftLp (x ω : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun f := Complex.exp (-(Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))) • euclidTimeFreqShiftLp x ω f
  invFun f := (euclidTimeFreqShiftLp x ω).symm
    (Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) • f)
  left_inv f := by
    dsimp only; rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul,
      LinearIsometryEquiv.symm_apply_apply]
  right_inv f := by
    dsimp only; rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_smul]
  map_add' f g := by rw [map_add, smul_add]
  map_smul' c f := by rw [map_smul, smul_comm]; rfl
  norm_map' := norm_euclidSymmetricShiftLp_aux x ω

theorem euclidSymmetricShiftLp_def (x ω : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidSymmetricShiftLp x ω f =
      Complex.exp (-(Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))) •
        euclidTimeFreqShiftLp x ω f := by rfl

@[simp, grind =] theorem euclidSymmetricShiftLp_apply (x ω : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidSymmetricShiftLp x ω f =
      Complex.exp (-(Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))) •
        euclidTimeFreqShiftLp x ω f := by rfl

/-- At `ω = 0`, `euclidSymmetricShiftLp x 0` reduces to `euclidTranslateLp x`. -/
theorem euclidSymmetricShiftLp_zero_right (x : EuclideanSpace ℝ (Fin d)) :
    euclidSymmetricShiftLp x 0 = euclidTranslateLp x := by ext f; simp

/-- At `x = 0`, `euclidSymmetricShiftLp 0 ω` reduces to `euclidModulateLp ω`. -/
theorem euclidSymmetricShiftLp_zero_left (ω : EuclideanSpace ℝ (Fin d)) :
    euclidSymmetricShiftLp 0 ω = euclidModulateLp ω := by ext f; simp

/-- Weyl symplectic projective group law for `euclidSymmetricShiftLp`:
`ρ(x₁, ω₁) (ρ(x₂, ω₂) f) = exp (π i (⟪x₂, ω₁⟫_ℝ - ⟪x₁, ω₂⟫_ℝ)) • ρ(x₁ + x₂, ω₁ + ω₂) f`. -/
theorem euclidSymmetricShiftLp_comp (x₁ ω₁ x₂ ω₂ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidSymmetricShiftLp x₁ ω₁ (euclidSymmetricShiftLp x₂ ω₂ f) =
      Complex.exp (Real.pi * Complex.I * ((⟪x₂, ω₁⟫_ℝ : ℂ) - (⟪x₁, ω₂⟫_ℝ : ℂ))) •
        euclidSymmetricShiftLp (x₁ + x₂) (ω₁ + ω₂) f := by
  simp only [euclidSymmetricShiftLp_apply, euclidTimeFreqShiftLp_apply, map_smul]
  rw [euclidTranslateLp_euclidModulateLp_comm x₁ ω₂ (euclidTranslateLp x₂ f),
    euclidTimeFreqShiftLp_apply, map_smul, ← euclidModulateLp_add, ← euclidTranslateLp_add,
    smul_smul, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm ω₂ x₁]
  push_cast; ring

/-- Inverse of `euclidSymmetricShiftLp x ω` is `euclidSymmetricShiftLp (-x) (-ω)`. -/
@[simp, grind =] theorem euclidSymmetricShiftLp_symm (x ω : EuclideanSpace ℝ (Fin d)) :
    (euclidSymmetricShiftLp x ω).symm = euclidSymmetricShiftLp (-x) (-ω) := by
  refine LinearIsometryEquiv.ext fun f ↦ (euclidSymmetricShiftLp x ω).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, euclidSymmetricShiftLp_comp]
  simp [inner_neg_left, inner_neg_right]

/-- Intertwining of coordinate reflection `euclidReflectLp` with `euclidSymmetricShiftLp`. -/
theorem euclidReflectLp_euclidSymmetricShiftLp (x ω : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidReflectLp (euclidSymmetricShiftLp x ω f) =
      euclidSymmetricShiftLp (-x) (-ω) (euclidReflectLp f) := by
  simp only [euclidSymmetricShiftLp_apply, euclidTimeFreqShiftLp_apply, map_smul,
    euclidReflectLp_euclidModulateLp, euclidReflectLp_euclidTranslateLp,
    inner_neg_left, inner_neg_right, neg_neg]

/-- Inner-product bridge between `euclidSymmetricShiftLp` and `euclidStft`:
`⟪euclidSymmetricShiftLp x ω g, f⟫_ℂ = exp (π i ⟪x, ω⟫_ℝ) * euclidStft g f x ω`. -/
theorem inner_euclidSymmetricShiftLp_eq_stft
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    ⟪euclidSymmetricShiftLp x ω g, f⟫_ℂ =
      Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) * euclidStft g f x ω := by
  rw [euclidSymmetricShiftLp_apply, inner_smul_left, starRingEnd_apply, Complex.star_def,
    ← Complex.exp_conj, euclidStft_apply]
  congr 2; simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

end SymmetricShift

/-! ### 3. Explicit Metaplectic Generators & Constructive Existence on `Sp_{2d}(ℝ)` -/

section MetaplecticGenerators

variable {d : ℕ}

/-- Predicate stating that a unitary equivalence `U` on `L²(ℝᵈ, ℂ)` intertwines symmetric
time-frequency shifts along `S ∈ Sp_{2d}(ℝ)` and commutes with coordinate reflection
`euclidReflectLp`. -/
def IsMetaplecticIntertwiner (S : Matrix.symplecticGroup (Fin d) ℝ)
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (∀ (x ω : EuclideanSpace ℝ (Fin d))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      U (euclidSymmetricShiftLp x ω f) =
        euclidSymmetricShiftLp (euclidPhaseAct S.val (x, ω)).1
          (euclidPhaseAct S.val (x, ω)).2 (U f)) ∧
    ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      U (euclidReflectLp f) = euclidReflectLp (U f)

theorem isMetaplecticIntertwiner_def (S : Matrix.symplecticGroup (Fin d) ℝ)
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IsMetaplecticIntertwiner S U =
      ((∀ (x ω : EuclideanSpace ℝ (Fin d))
          (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
          U (euclidSymmetricShiftLp x ω f) =
            euclidSymmetricShiftLp (euclidPhaseAct S.val (x, ω)).1
              (euclidPhaseAct S.val (x, ω)).2 (U f)) ∧
        ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
          U (euclidReflectLp f) = euclidReflectLp (U f)) := by rfl

@[simp, grind =] theorem isMetaplecticIntertwiner_iff {S : Matrix.symplecticGroup (Fin d) ℝ}
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} :
    IsMetaplecticIntertwiner S U ↔
      (∀ (x ω : EuclideanSpace ℝ (Fin d))
          (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
          U (euclidSymmetricShiftLp x ω f) =
            euclidSymmetricShiftLp (euclidPhaseAct S.val (x, ω)).1
              (euclidPhaseAct S.val (x, ω)).2 (U f)) ∧
        ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
          U (euclidReflectLp f) = euclidReflectLp (U f) := by rfl

/-- The identity unitary equivalence intertwines `1 : Matrix.symplecticGroup (Fin d) ℝ`. -/
theorem IsMetaplecticIntertwiner.one :
    IsMetaplecticIntertwiner (1 : Matrix.symplecticGroup (Fin d) ℝ)
      (LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
  ⟨fun _ _ _ ↦ by simp, fun _ ↦ rfl⟩

/-- Composition law: if `U₁` intertwines `S₁` and `U₂` intertwines `S₂`, then `U₂.trans U₁`
(`f ↦ U₁ (U₂ f)`) intertwines `S₁ * S₂`. -/
theorem IsMetaplecticIntertwiner.mul {S₁ S₂ : Matrix.symplecticGroup (Fin d) ℝ}
    {U₁ U₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h₁ : IsMetaplecticIntertwiner S₁ U₁) (h₂ : IsMetaplecticIntertwiner S₂ U₂) :
    IsMetaplecticIntertwiner (S₁ * S₂) (U₂.trans U₁) :=
  ⟨fun x ω f ↦ by simp only [LinearIsometryEquiv.trans_apply, Submonoid.coe_mul,
    euclidPhaseAct_mul]; rw [h₂.1 x ω f, h₁.1],
   fun f ↦ by simp only [LinearIsometryEquiv.trans_apply, h₂.2, h₁.2]⟩

/-- Inversion law: if `U` intertwines `S`, then `U.symm` intertwines `S⁻¹`. -/
theorem IsMetaplecticIntertwiner.inv {S : Matrix.symplecticGroup (Fin d) ℝ}
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : IsMetaplecticIntertwiner S U) : IsMetaplecticIntertwiner S⁻¹ U.symm := by
  refine ⟨fun x ω f ↦ U.injective ?_, fun f ↦ U.injective ?_⟩
  · rw [U.apply_symm_apply, h.1, U.apply_symm_apply, ← euclidPhaseAct_mul,
      show S.val * (S⁻¹ : Matrix.symplecticGroup (Fin d) ℝ).val = 1 from
        congrArg Subtype.val (mul_inv_cancel S), euclidPhaseAct_one]
  · rw [U.apply_symm_apply, h.2, U.apply_symm_apply]

private lemma isMetaplecticIntertwiner_of_translate_modulate
    (S : Matrix.symplecticGroup (Fin d) ℝ)
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (htr : ∀ x f, U (euclidTranslateLp x f) =
      euclidSymmetricShiftLp (euclidPhaseAct S.val (x, 0)).1 (euclidPhaseAct S.val (x, 0)).2 (U f))
    (hmod : ∀ ω f, U (euclidModulateLp ω f) =
      euclidSymmetricShiftLp (euclidPhaseAct S.val (0, ω)).1 (euclidPhaseAct S.val (0, ω)).2 (U f))
    (href : ∀ f, U (euclidReflectLp f) = euclidReflectLp (U f)) :
    IsMetaplecticIntertwiner S U := by
  refine ⟨fun x ω f ↦ ?_, href⟩
  rw [euclidSymmetricShiftLp_apply, euclidTimeFreqShiftLp_apply, map_smul, hmod ω, htr x,
    euclidSymmetricShiftLp_comp, smul_smul, ← Complex.exp_add]
  have hsymp := symplecticForm_euclidPhaseAct S ((0 : EuclideanSpace ℝ (Fin d)), ω) (x, 0)
  simp only [inner_zero_right, sub_zero] at hsymp
  have hsum : euclidPhaseAct S.val (0, ω) + euclidPhaseAct S.val (x, 0) =
      euclidPhaseAct S.val (x, ω) := by rw [← euclidPhaseAct_add]; simp
  have hfst : (euclidPhaseAct S.val (0, ω)).1 + (euclidPhaseAct S.val (x, 0)).1 =
      (euclidPhaseAct S.val (x, ω)).1 := congrArg Prod.fst hsum
  have hsnd : (euclidPhaseAct S.val (0, ω)).2 + (euclidPhaseAct S.val (x, 0)).2 =
      (euclidPhaseAct S.val (x, ω)).2 := congrArg Prod.snd hsum
  have hexp : -(Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) +
      Real.pi * Complex.I *
        ((⟪(euclidPhaseAct S.val (x, 0)).1, (euclidPhaseAct S.val (0, ω)).2⟫_ℝ : ℂ) -
          (⟪(euclidPhaseAct S.val (0, ω)).1, (euclidPhaseAct S.val (x, 0)).2⟫_ℝ : ℂ)) = 0 := by
    rw [← Complex.ofReal_sub, hsymp]; ring
  rw [hfst, hsnd, hexp, Complex.exp_zero, one_smul]

/-! #### (a) Block-diagonal normalization `metaplecticBlockDiag` -/

private def euclidMatrixLinearMap (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := euclidMatrixAct M
  map_add' := euclidMatrixAct_add M
  map_smul' := euclidMatrixAct_smul M

private lemma det_euclidMatrixLinearMap (M : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.det (euclidMatrixLinearMap M) = M.det := by
  have hlin : euclidMatrixLinearMap M = Matrix.toEuclideanLin M := by ext x i; rfl
  rw [hlin, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private def euclidGLContinuousLinearEquiv (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { euclidMatrixLinearMap A.val with
      invFun := euclidMatrixAct (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).val
      left_inv := fun x ↦ by simp [euclidMatrixLinearMap, ← euclidMatrixAct_mul]
      right_inv := fun x ↦ by simp [euclidMatrixLinearMap, ← euclidMatrixAct_mul] }

private lemma coe_euclidGLContinuousLinearEquiv (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (euclidGLContinuousLinearEquiv A :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      euclidMatrixLinearMap A.val := rfl

private lemma gl_det_ne_zero (A : Matrix.GeneralLinearGroup (Fin d) ℝ) : A.val.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det (Units.mul_inv A)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h; exact zero_ne_one h

private lemma det_coe_euclidGL (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    LinearMap.det (euclidGLContinuousLinearEquiv A :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = A.val.det := by
  rw [coe_euclidGLContinuousLinearEquiv, det_euclidMatrixLinearMap]

private lemma map_volume_euclidGL_le (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).map (euclidGLContinuousLinearEquiv A) ≤
      ENNReal.ofReal |(LinearMap.det (euclidGLContinuousLinearEquiv A :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹| • volume :=
  (Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (det_coe_euclidGL A ▸ gl_det_ne_zero A)).le

private lemma map_volume_euclidGL_symm_le (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).map (euclidGLContinuousLinearEquiv A).symm ≤
      ENNReal.ofReal |(LinearMap.det ((euclidGLContinuousLinearEquiv A).symm :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹| • volume :=
  (Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (det_coe_euclidGL A⁻¹ ▸ gl_det_ne_zero A⁻¹)).le

/-- Normalized dilation-change-of-variables metaplectic operator
`(D_A f)(x) = |det A|^{-1/2} f(A⁻¹ x)` on `L²(ℝᵈ, ℂ)` for `A ∈ GL_d(ℝ)`. -/
def metaplecticBlockDiag (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  let e := euclidGLContinuousLinearEquiv A⁻¹
  let P : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Lp.compEquivOfMapLeSmul ℂ e.continuous.aemeasurable ENNReal.ofReal_ne_top
      (map_volume_euclidGL_le A⁻¹) e.symm.continuous.aemeasurable ENNReal.ofReal_ne_top
      (map_volume_euclidGL_symm_le A⁻¹) e.symm_apply_apply e.apply_symm_apply
  { P.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℂ _
      ((|A.val.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (abs_pos.mpr (gl_det_ne_zero A)) _).ne')) with
    norm_map' f := by
      have habs_pos : 0 < |A.val.det| := abs_pos.mpr (gl_det_ne_zero A)
      have hc_pos : 0 < |A.val.det| ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos habs_pos _
      have hae : (P f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] f ∘ e := by
        dsimp only [P]; rw [Lp.compEquivOfMapLeSmul_apply]
        exact Lp.coeFn_compOfMapLeSmul e.continuous.aemeasurable ENNReal.ofReal_ne_top
          (map_volume_euclidGL_le A⁻¹) f
      have hdet_inv : (LinearMap.det (e :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹ = A.val.det := by
        rw [det_coe_euclidGL A⁻¹]
        exact inv_eq_of_mul_eq_one_right (by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one])
      have hPf : ‖P f‖ = |A.val.det| ^ (1 / 2 : ℝ) * ‖f‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae,
          Measure.eLpNorm_comp_continuousLinearEquiv volume f e 2, hdet_inv,
          show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ENNReal.toReal_mul,
          ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal habs_pos.le]
      simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearEquiv.smulOfNeZero_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        hPf, ← mul_assoc, ← Real.rpow_add habs_pos, neg_add_cancel, Real.rpow_zero, one_mul] }

/-- Almost-everywhere evaluation formula for `Gabor.metaplecticBlockDiag`. -/
theorem coeFn_metaplecticBlockDiag (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (metaplecticBlockDiag A f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ ((|A.val.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        f (euclidMatrixAct (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).val x) := by
  let e := euclidGLContinuousLinearEquiv A⁻¹
  let Q : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Lp.compOfMapLeSmul ℂ e.continuous.aemeasurable ENNReal.ofReal_ne_top
      (map_volume_euclidGL_le A⁻¹)
  let c : ℂ := ((|A.val.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have h : metaplecticBlockDiag A f = c • Q f := by
    simp only [metaplecticBlockDiag, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, Lp.compEquivOfMapLeSmul_apply,
      LinearEquiv.smulOfNeZero_apply, Q, c]
  rw [h]
  filter_upwards [Lp.coeFn_smul c (Q f), Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
    e.continuous.aemeasurable ENNReal.ofReal_ne_top (map_volume_euclidGL_le A⁻¹) f] with x hx hq
  rw [hx, Pi.smul_apply, smul_eq_mul, hq]; rfl

private lemma quasiMeasurePreserving_euclidGL (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    QuasiMeasurePreserving (euclidMatrixAct A.val)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Measure.LinearMap.quasiMeasurePreserving volume (euclidMatrixLinearMap A.val)
    (det_euclidMatrixLinearMap A.val ▸ gl_det_ne_zero A)

@[simp] theorem metaplecticBlockDiag_one :
    metaplecticBlockDiag (1 : Matrix.GeneralLinearGroup (Fin d) ℝ) =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  LinearIsometryEquiv.ext fun f ↦ Lp.ext
    ((coeFn_metaplecticBlockDiag 1 f).mono fun _ hx ↦ by simpa using hx)

/-- Evaluating `metaplecticBlockDiag` at `-1` yields `euclidReflectLp`. -/
theorem metaplecticBlockDiag_neg_one :
    metaplecticBlockDiag (-1 : Matrix.GeneralLinearGroup (Fin d) ℝ) = euclidReflectLp := by
  have hinv : ((-1 : Matrix.GeneralLinearGroup (Fin d) ℝ)⁻¹ :
      Matrix.GeneralLinearGroup (Fin d) ℝ) = -1 :=
    inv_eq_of_mul_eq_one_left ((neg_one_mul (-1 : Matrix.GeneralLinearGroup (Fin d) ℝ)).trans
      (neg_neg 1))
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_metaplecticBlockDiag (-1) f, coeFn_euclidReflectLp f] with x h1 h2
  rw [h1, h2, show |(-1 : Matrix.GeneralLinearGroup (Fin d) ℝ).val.det| =
      1 by simp [Matrix.det_neg],
    hinv, Real.one_rpow, Complex.ofReal_one, one_mul, Units.val_neg, Units.val_one,
    euclidMatrixAct_neg_one, euclidReflectFun_apply]

/-- Multiplicativity
`metaplecticBlockDiag (A * B) = (metaplecticBlockDiag B).trans (metaplecticBlockDiag A)`. -/
theorem metaplecticBlockDiag_mul (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    metaplecticBlockDiag (A * B) = (metaplecticBlockDiag B).trans (metaplecticBlockDiag A) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_metaplecticBlockDiag (A * B) f,
    coeFn_metaplecticBlockDiag A (metaplecticBlockDiag B f),
    (quasiMeasurePreserving_euclidGL A⁻¹).ae_eq_comp
      (coeFn_metaplecticBlockDiag B f)] with x hAB hA hB
  simp only [Function.comp_apply, LinearIsometryEquiv.trans_apply] at hB ⊢
  rw [hAB, hA, hB, _root_.mul_inv_rev, Units.val_mul B⁻¹ A⁻¹, euclidMatrixAct_mul,
    Units.val_mul A B, Matrix.det_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    Complex.ofReal_mul, mul_assoc]

@[simp] theorem metaplecticBlockDiag_symm (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (metaplecticBlockDiag A).symm = metaplecticBlockDiag A⁻¹ := by
  refine LinearIsometryEquiv.ext fun f ↦ (metaplecticBlockDiag A).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply,
    ← metaplecticBlockDiag_mul, mul_inv_cancel, metaplecticBlockDiag_one]; rfl

/-- `metaplecticBlockDiag A` is a metaplectic intertwiner for `symplecticBlockDiag A`. -/
theorem isMetaplecticIntertwiner_metaplecticBlockDiag (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    IsMetaplecticIntertwiner (symplecticBlockDiag A) (metaplecticBlockDiag A) := by
  refine isMetaplecticIntertwiner_of_translate_modulate (symplecticBlockDiag A)
    (metaplecticBlockDiag A) (fun x f ↦ ?_) (fun ω f ↦ ?_) (fun f ↦ ?_)
  · simp only [coe_symplecticBlockDiag, euclidPhaseAct_fromBlocks, euclidMatrixAct_zero_left,
      euclidMatrixAct_zero_right, add_zero, euclidSymmetricShiftLp_zero_right]
    apply Lp.ext
    filter_upwards [coeFn_metaplecticBlockDiag A (euclidTranslateLp x f),
      (quasiMeasurePreserving_euclidGL A⁻¹).ae_eq_comp (coeFn_euclidTranslateLp x f),
      coeFn_euclidTranslateLp (euclidMatrixAct A.val x) (metaplecticBlockDiag A f),
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (euclidMatrixAct A.val x)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_metaplecticBlockDiag A f)] with t h1 h2 h3 h4
    simp only [Function.comp_apply, euclidTranslateFun_apply] at h2 h3 h4
    rw [h1, h2, h3, h4, euclidMatrixAct_sub, ← euclidMatrixAct_mul, Units.inv_mul,
      euclidMatrixAct_one]
  · simp only [coe_symplecticBlockDiag, euclidPhaseAct_fromBlocks, euclidMatrixAct_zero_left,
      euclidMatrixAct_zero_right, add_zero, zero_add, euclidSymmetricShiftLp_zero_left]
    apply Lp.ext
    filter_upwards [coeFn_metaplecticBlockDiag A (euclidModulateLp ω f),
      (quasiMeasurePreserving_euclidGL A⁻¹).ae_eq_comp (coeFn_euclidModulateLp ω f),
      coeFn_euclidModulateLp (euclidMatrixAct (A.valᵀ)⁻¹ ω) (metaplecticBlockDiag A f),
      coeFn_metaplecticBlockDiag A f] with t h1 h2 h3 h4
    simp only [Function.comp_apply, euclidModulateFun_apply] at h2 h3
    rw [h1, h2, h3, h4, inner_euclidMatrixAct, gl_transpose_nonsing_inv A, transpose_transpose]
    ring
  · apply Lp.ext
    filter_upwards [coeFn_metaplecticBlockDiag A (euclidReflectLp f),
      (quasiMeasurePreserving_euclidGL A⁻¹).ae_eq_comp (coeFn_euclidReflectLp f),
      coeFn_euclidReflectLp (metaplecticBlockDiag A f),
      (Measure.measurePreserving_neg
        (volume : Measure (EuclideanSpace ℝ (Fin d)))).quasiMeasurePreserving.ae_eq_comp
        (coeFn_metaplecticBlockDiag A f)] with t h1 h2 h3 h4
    simp only [Function.comp_apply, euclidReflectFun_apply] at h2 h3 h4
    rw [h1, h2, h3, h4, euclidMatrixAct_neg]

/-! #### (b) Fourier transform generator on `-J` -/

/-- The `L²` Fourier transform `Lp.fourierTransformₗᵢ` is a metaplectic intertwiner for
`symplecticNegJ d` (`-Matrix.J (Fin d) ℝ`). -/
theorem isMetaplecticIntertwiner_fourierTransform (d : ℕ) :
    IsMetaplecticIntertwiner (symplecticNegJ d)
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ) := by
  refine isMetaplecticIntertwiner_of_translate_modulate (symplecticNegJ d)
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ)
    (fun x f ↦ ?_) (fun ω f ↦ ?_) fourierTransform_euclidReflectLp
  · simp only [coe_symplecticNegJ, euclidPhaseAct_neg_J, euclidSymmetricShiftLp_zero_left]
    exact fourierTransform_euclidTranslateLp x f
  · simp only [coe_symplecticNegJ, euclidPhaseAct_neg_J, neg_zero,
      euclidSymmetricShiftLp_zero_right]
    exact fourierTransform_euclidModulateLp ω f

/-! #### (c) Chirp multiplication generator `metaplecticChirp` -/

private def chirpFun (C : Matrix (Fin d) (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (⟪euclidMatrixAct C t, t⟫_ℝ : ℂ))

private lemma norm_chirpFun (C : Matrix (Fin d) (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    ‖chirpFun C t‖ = 1 := by
  rw [chirpFun, show Real.pi * Complex.I * (⟪euclidMatrixAct C t, t⟫_ℝ : ℂ) =
    ((Real.pi * ⟪euclidMatrixAct C t, t⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma memLp_top_chirpFun (C : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (chirpFun C) ⊤ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous (chirpFun C) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (((euclidMatrixLinearMap C).continuous_of_finiteDimensional).inner continuous_id)))
  exact memLp_top_of_bound hcont.aestronglyMeasurable 1
    (.of_forall fun t ↦ (norm_chirpFun C t).le)

private def chirpSymbol (C : Matrix (Fin d) (Fin d) ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_top_chirpFun C).toLp (chirpFun C)

private lemma coeFn_chirpSymbol (C : Matrix (Fin d) (Fin d) ℝ) :
    (⇑(chirpSymbol C) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] chirpFun C :=
  (memLp_top_chirpFun C).coeFn_toLp

private lemma chirpSymbol_comp_cancel (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ) (h : C₁ + C₂ = 0) :
    Lp.multiplicationOperator (E := ℂ) (p := 2) (chirpSymbol C₁) ∘L
      Lp.multiplicationOperator (E := ℂ) (p := 2) (chirpSymbol C₂) =
        ContinuousLinearMap.id ℂ _ := by
  rw [Lp.multiplicationOperator_comp_multiplicationOperator]
  have hm : (⇑(chirpSymbol C₁ * chirpSymbol C₂) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul (chirpSymbol C₁) (chirpSymbol C₂),
      coeFn_chirpSymbol C₁, coeFn_chirpSymbol C₂] with t hmul h1 h2
    rw [hmul, Pi.mul_apply, h1, h2, chirpFun, chirpFun, ← Complex.exp_add, ← mul_add,
      ← Complex.ofReal_add, ← inner_add_left, ← euclidMatrixAct_add_left, h,
      euclidMatrixAct_zero_left, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [Lp.multiplicationOperator_of_ae_eq_const hm, one_smul]

/-- Unitary chirp multiplication operator
`(U_C f)(t) = exp (π i ⟪euclidMatrixAct C t, t⟫_ℝ) * f(t)` on `L²(ℝᵈ, ℂ)` for symmetric `C`. -/
def metaplecticChirp (C : Matrix (Fin d) (Fin d) ℝ) (_hC : C.IsSymm) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.multiplicationOperator (E := ℂ) (chirpSymbol C)).toLinearMap
      norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        ((coeFn_chirpSymbol C).mono fun t ht ↦ by rw [ht, norm_chirpFun]) }
    (Lp.multiplicationOperator (E := ℂ) (chirpSymbol (-C))).toLinearMap
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (chirpSymbol_comp_cancel C (-C) (add_neg_cancel C))) f)
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (chirpSymbol_comp_cancel (-C) C (neg_add_cancel C))) f)

/-- Almost-everywhere evaluation formula for `Gabor.metaplecticChirp`. -/
theorem coeFn_metaplecticChirp (C : Matrix (Fin d) (Fin d) ℝ) (hC : C.IsSymm)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (metaplecticChirp C hC f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ Complex.exp (Real.pi * Complex.I * (⟪euclidMatrixAct C t, t⟫_ℝ : ℂ)) * f t := by
  filter_upwards [Lp.multiplicationOperator_ae (chirpSymbol C) f,
    coeFn_chirpSymbol C] with t ht hc
  simpa only [metaplecticChirp, LinearIsometryEquiv.coe_ofLinearIsometry, LinearIsometry.coe_mk,
    LinearMap.coe_mk, ContinuousLinearMap.coe_coe, smul_eq_mul, hc, chirpFun] using ht

@[simp] theorem metaplecticChirp_zero :
    metaplecticChirp (0 : Matrix (Fin d) (Fin d) ℝ) Matrix.isSymm_zero =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  LinearIsometryEquiv.ext fun f ↦ Lp.ext
    ((coeFn_metaplecticChirp 0 Matrix.isSymm_zero f).mono fun _ ht ↦ by simpa using ht)

/-- Additivity
`metaplecticChirp (C₁ + C₂) = (metaplecticChirp C₂).trans (metaplecticChirp C₁)`. -/
theorem metaplecticChirp_add {C₁ C₂ : Matrix (Fin d) (Fin d) ℝ}
    (hC₁ : C₁.IsSymm) (hC₂ : C₂.IsSymm) :
    metaplecticChirp (C₁ + C₂) (hC₁.add hC₂) =
      (metaplecticChirp C₂ hC₂).trans (metaplecticChirp C₁ hC₁) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_metaplecticChirp (C₁ + C₂) (hC₁.add hC₂) f,
    coeFn_metaplecticChirp C₁ hC₁ (metaplecticChirp C₂ hC₂ f),
    coeFn_metaplecticChirp C₂ hC₂ f] with t h12 h1 h2
  simp only [LinearIsometryEquiv.trans_apply]
  rw [h12, h1, h2, ← mul_assoc, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
    ← inner_add_left, euclidMatrixAct_add_left]

@[simp] theorem metaplecticChirp_symm (C : Matrix (Fin d) (Fin d) ℝ) (hC : C.IsSymm) :
    (metaplecticChirp C hC).symm = metaplecticChirp (-C) hC.neg := by
  refine LinearIsometryEquiv.ext fun f ↦ (metaplecticChirp C hC).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply,
    ← metaplecticChirp_add hC hC.neg,
    show metaplecticChirp (C + -C) (hC.add hC.neg) = metaplecticChirp 0 Matrix.isSymm_zero by
      congr 1; exact add_neg_cancel C,
    metaplecticChirp_zero]; rfl

/-- `metaplecticChirp C hC` is a metaplectic intertwiner for `symplecticLowerShear C hC`. -/
theorem isMetaplecticIntertwiner_metaplecticChirp
    (C : Matrix (Fin d) (Fin d) ℝ) (hC : C.IsSymm) :
    IsMetaplecticIntertwiner (symplecticLowerShear C hC) (metaplecticChirp C hC) := by
  refine isMetaplecticIntertwiner_of_translate_modulate (symplecticLowerShear C hC)
    (metaplecticChirp C hC) (fun x f ↦ ?_) (fun ω f ↦ ?_) (fun f ↦ ?_)
  · simp only [coe_symplecticLowerShear, euclidPhaseAct_fromBlocks, euclidMatrixAct_one,
      euclidMatrixAct_zero_right, add_zero]
    apply Lp.ext
    filter_upwards [coeFn_metaplecticChirp C hC (euclidTranslateLp x f),
      coeFn_euclidTranslateLp x f,
      Lp.coeFn_smul (Complex.exp (-(Real.pi * Complex.I * (⟪x, euclidMatrixAct C x⟫_ℝ : ℂ))))
        (euclidTimeFreqShiftLp x (euclidMatrixAct C x) (metaplecticChirp C hC f)),
      coeFn_euclidTimeFreqShiftLp x (euclidMatrixAct C x) (metaplecticChirp C hC f),
      (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp
        (coeFn_metaplecticChirp C hC f)] with t h1 h2 h3 h4 h5
    simp only [euclidSymmetricShiftLp_apply]
    simp only [euclidTranslateFun_apply, Pi.smul_apply, smul_eq_mul,
      euclidTimeFreqShiftFun_apply, Function.comp_apply] at h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    have hsym : ⟪euclidMatrixAct C t, x⟫_ℝ = ⟪euclidMatrixAct C x, t⟫_ℝ := by
      rw [inner_euclidMatrixAct, hC.eq, real_inner_comm]
    rw [euclidMatrixAct_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym,
      real_inner_comm x (euclidMatrixAct C x)]
    push_cast; ring
  · simp only [coe_symplecticLowerShear, euclidPhaseAct_fromBlocks, euclidMatrixAct_one,
      euclidMatrixAct_zero_left, euclidMatrixAct_zero_right, add_zero, zero_add,
      euclidSymmetricShiftLp_zero_left]
    apply Lp.ext
    filter_upwards [coeFn_metaplecticChirp C hC (euclidModulateLp ω f),
      coeFn_euclidModulateLp ω f, coeFn_euclidModulateLp ω (metaplecticChirp C hC f),
      coeFn_metaplecticChirp C hC f] with t h1 h2 h3 h4
    simp only [euclidModulateFun_apply] at h2 h3; rw [h1, h2, h3, h4]; ring
  · apply Lp.ext
    filter_upwards [coeFn_metaplecticChirp C hC (euclidReflectLp f), coeFn_euclidReflectLp f,
      coeFn_euclidReflectLp (metaplecticChirp C hC f),
      (Measure.measurePreserving_neg
        (volume : Measure (EuclideanSpace ℝ (Fin d)))).quasiMeasurePreserving.ae_eq_comp
        (coeFn_metaplecticChirp C hC f)] with t h1 h2 h3 h4
    simp only [euclidReflectFun_apply, Function.comp_apply] at h2 h3 h4
    rw [h1, h2, h3, h4, euclidMatrixAct_neg, inner_neg_left, inner_neg_right, neg_neg]

/-! #### Constructive existence on all of `Sp_{2d}(ℝ)` -/

private theorem exists_metaplecticIntertwiner_upperShear
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) :
    ∃ U, IsMetaplecticIntertwiner (symplecticUpperShear B hB) U := by
  rw [symplecticUpperShear_eq_conj B hB]
  exact ⟨_, ((isMetaplecticIntertwiner_fourierTransform d).mul
    (isMetaplecticIntertwiner_metaplecticChirp (-B) hB.neg)).mul
    (isMetaplecticIntertwiner_fourierTransform d).inv⟩

private theorem exists_metaplecticIntertwiner_of_isUnit_toBlocks₁₁
    (M : Matrix.symplecticGroup (Fin d) ℝ) (hdet : IsUnit M.val.toBlocks₁₁.det) :
    ∃ U, IsMetaplecticIntertwiner M U := by
  let A : Matrix.GeneralLinearGroup (Fin d) ℝ :=
    Matrix.GeneralLinearGroup.mk'' M.val.toBlocks₁₁ hdet
  have hright : M.val.toBlocks₁₁ * (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).val = 1 :=
    Units.mul_inv A
  have hQ₁ := SymplecticGroup.isSymm_toBlocks₂₁_mul M.property hright
  have hQ₂ := SymplecticGroup.isSymm_mul_toBlocks₁₂ M.property hright
  have hD := SymplecticGroup.toBlocks₂₂_eq_add_transpose M.property hright
  set Q₁ := M.val.toBlocks₂₁ * (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).val
  set Q₂ := (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).val * M.val.toBlocks₁₂
  have hQ₁A : Q₁ * A.val = M.val.toBlocks₂₁ := by
    rw [Matrix.mul_assoc, Units.inv_mul A, Matrix.mul_one]
  have hAQ₂ : A.val * Q₂ = M.val.toBlocks₁₂ := by
    rw [← Matrix.mul_assoc, Units.mul_inv A, Matrix.one_mul]
  have hfact : M =
      symplecticLowerShear Q₁ hQ₁ * symplecticBlockDiag A * symplecticUpperShear Q₂ hQ₂ := by
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_symplecticLowerShear, coe_symplecticBlockDiag,
      coe_symplecticUpperShear, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero,
      zero_add, hQ₁A, hAQ₂]
    have h22 : M.val.toBlocks₂₁ * Q₂ + (A.valᵀ)⁻¹ = M.val.toBlocks₂₂ := by
      rw [gl_transpose_nonsing_inv A, hD, Matrix.mul_assoc]
    rw [h22]; exact M.val.fromBlocks_toBlocks.symm
  obtain ⟨U_up, hU_up⟩ := exists_metaplecticIntertwiner_upperShear Q₂ hQ₂
  rw [hfact]
  exact ⟨_, ((isMetaplecticIntertwiner_metaplecticChirp Q₁ hQ₁).mul
    (isMetaplecticIntertwiner_metaplecticBlockDiag A)).mul hU_up⟩

private lemma exists_real_isUnit_det_add_smul (S : Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ t : ℝ, IsUnit (S.val.toBlocks₁₁ + t • S.val.toBlocks₁₂).det := by
  set A := S.val.toBlocks₁₁; set B := S.val.toBlocks₁₂
  set C := S.val.toBlocks₂₁; set D := S.val.toBlocks₂₂
  have hSblocks : Matrix.fromBlocks A B C D = S.val := S.val.fromBlocks_toBlocks
  have hAB : A * Bᵀ = B * Aᵀ := by
    have hSt : Matrix.fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ ∈ Matrix.symplecticGroup (Fin d) ℝ := by
      rw [← Matrix.fromBlocks_transpose, hSblocks]; exact SymplecticGroup.transpose_mem S.property
    simpa only [Matrix.transpose_transpose] using (SymplecticGroup.fromBlocks_mem_iff.mp hSt).1
  have hpos_inj : Function.Injective (A * Aᵀ + B * Bᵀ).mulVec := by
    rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx; change (A * Aᵀ + B * Bᵀ) *ᵥ x = 0 at hx
    have hdot : (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) + (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) = 0 := by
      have h0 : ((A * Aᵀ + B * Bᵀ) *ᵥ x) ⬝ᵥ x = 0 := by rw [hx, zero_dotProduct]
      rwa [add_mulVec, add_dotProduct, ← mulVec_mulVec, ← mulVec_mulVec,
        mulVec_dotProduct A, mulVec_dotProduct B] at h0
    have hnn : ∀ v : Fin d → ℝ, 0 ≤ v ⬝ᵥ v := fun v ↦
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hv0 : ∀ v : Fin d → ℝ, v ⬝ᵥ v = 0 → v = 0 := fun v hv ↦ funext fun i ↦
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_self_nonneg (v j))).mp hv i (Finset.mem_univ i))
    have hAx : Aᵀ *ᵥ x = 0 := hv0 _ (le_antisymm (by linarith [hnn (Bᵀ *ᵥ x)]) (hnn (Aᵀ *ᵥ x)))
    have hBx : Bᵀ *ᵥ x = 0 := hv0 _ (le_antisymm (by linarith [hnn (Aᵀ *ᵥ x)]) (hnn (Bᵀ *ᵥ x)))
    have hSt_unit : IsUnit S.valᵀ := (S.valᵀ.isUnit_iff_isUnit_det).mpr
      (SymplecticGroup.symplectic_det (SymplecticGroup.transpose_mem S.property))
    have hSt_vec : S.valᵀ *ᵥ Sum.elim x 0 = S.valᵀ *ᵥ Sum.elim 0 0 := by
      rw [← hSblocks, Matrix.fromBlocks_transpose, fromBlocks_mulVec, fromBlocks_mulVec]
      simp [hAx, hBx]
    exact (Sum.elim_eq_iff.mp ((Matrix.mulVec_injective_iff_isUnit.mpr hSt_unit) hSt_vec)).1
  have hAA_BB_det : (A * Aᵀ + B * Bᵀ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hpos_inj)).ne_zero
  let φ := algebraMap ℝ ℂ
  let Aℂ : Matrix (Fin d) (Fin d) ℂ := φ.mapMatrix A
  let Bℂ : Matrix (Fin d) (Fin d) ℂ := φ.mapMatrix B
  have hABℂ : Aℂ * Bℂᵀ = Bℂ * Aℂᵀ := by
    dsimp only [Aℂ, Bℂ]; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, ← map_mul, ← map_sum]
    exact congrArg φ (congrFun (congrFun hAB i) j)
  have hprodℂ : (Aℂ + (-Complex.I) • Bℂ) * (Aℂᵀ + Complex.I • Bℂᵀ) =
      φ.mapMatrix (A * Aᵀ + B * Bᵀ) := by
    calc (Aℂ + (-Complex.I) • Bℂ) * (Aℂᵀ + Complex.I • Bℂᵀ)
        = Aℂ * Aℂᵀ + Complex.I • (Aℂ * Bℂᵀ) + (-Complex.I) • (Bℂ * Aℂᵀ) +
            ((-Complex.I) * Complex.I) • (Bℂ * Bℂᵀ) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
      _ = Aℂ * Aℂᵀ + Bℂ * Bℂᵀ := by
          rw [hABℂ, neg_smul, add_neg_cancel_right, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = φ.mapMatrix (A * Aᵀ + B * Bᵀ) := by
          dsimp only [Aℂ, Bℂ]; ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.map_apply, map_add, map_mul]
  have hdet_negI : (Aℂ + (-Complex.I) • Bℂ).det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hprodℂ
    rw [Matrix.det_mul, h0, zero_mul, ← RingHom.map_det] at h1
    exact hAA_BB_det ((injective_iff_map_eq_zero φ).mp Complex.ofReal_injective _ h1.symm)
  let P : Polynomial ℂ :=
    (Matrix.of fun i j ↦ Polynomial.C (Aℂ i j) + Polynomial.X * Polynomial.C (Bℂ i j)).det
  have heval : ∀ z : ℂ, P.eval z = (Aℂ + z • Bℂ).det := fun z ↦ by
    change Polynomial.evalRingHom z P = _
    rw [RingHom.map_det (f := Polynomial.evalRingHom z)]
    congr 1; ext i j; simp [RingHom.mapMatrix_apply]; ring
  have hP_ne : P ≠ 0 := fun hP0 ↦
    hdet_negI (by rw [← heval (-Complex.I), hP0, Polynomial.eval_zero])
  classical
  let s : Finset ℂ := (Finset.range (P.roots.card + 1)).image (fun n : ℕ ↦ (n : ℂ))
  have hs_card : s.card = P.roots.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hnot_sub : ¬ s ⊆ P.roots.toFinset := fun hsub ↦ by
    have := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots); omega
  obtain ⟨_, hzs, hznot⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hzs
  refine ⟨(n : ℝ), isUnit_iff_ne_zero.mpr fun hdet0 ↦ hznot ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
    show (n : ℂ) = ((n : ℝ) : ℂ) by simp, heval]
  have hmap : Aℂ + ((n : ℝ) : ℂ) • Bℂ = φ.mapMatrix (A + (n : ℝ) • B) := by
    ext i j; simp [Aℂ, Bℂ, φ]
  rw [hmap, ← RingHom.map_det, hdet0, map_zero]

/-- **Constructive existence of metaplectic intertwiners** on `L²(ℝᵈ, ℂ)` for every
`S : Matrix.symplecticGroup (Fin d) ℝ`. -/
theorem exists_metaplecticIntertwiner (S : Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      IsMetaplecticIntertwiner S U := by
  obtain ⟨t, ht⟩ := exists_real_isUnit_det_add_smul S
  have ht_symm : (t • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := Matrix.isSymm_one.smul t
  let L := symplecticLowerShear (t • (1 : Matrix (Fin d) (Fin d) ℝ)) ht_symm
  let M := S * L
  have hM_blk : M.val.toBlocks₁₁ = S.val.toBlocks₁₁ + t • S.val.toBlocks₁₂ := by
    rw [show M.val = S.val * Matrix.fromBlocks 1 0 (t • 1) 1 from by
      simp [M, L, Submonoid.coe_mul, coe_symplecticLowerShear],
      ← S.val.fromBlocks_toBlocks, fromBlocks_multiply]; simp
  obtain ⟨U_M, hU_M⟩ := exists_metaplecticIntertwiner_of_isUnit_toBlocks₁₁ M (hM_blk ▸ ht)
  rw [show S = M * L⁻¹ by simp [M]]
  exact ⟨_, hU_M.mul (isMetaplecticIntertwiner_metaplecticChirp _ ht_symm).inv⟩

end MetaplecticGenerators

/-! ### 4. Canonical `metaplecticOp`, STFT Covariance, Projective Uniqueness & Gabor Frames -/

section MetaplecticOperator

variable {d : ℕ}

/-- Canonical metaplectic unitary operator `metaplecticOp S` on `L²(ℝᵈ, ℂ)` associated to
`S : Matrix.symplecticGroup (Fin d) ℝ`, normalized so that
`metaplecticOp (symplecticBlockDiag A) = metaplecticBlockDiag A` (hence `1 ↦ id` and
`-1 ↦ euclidReflectLp`) and `metaplecticOp (symplecticNegJ d) = Lp.fourierTransformₗᵢ`. -/
def metaplecticOp (S : Matrix.symplecticGroup (Fin d) ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical exact
    if h : ∃ A : Matrix.GeneralLinearGroup (Fin d) ℝ, S = symplecticBlockDiag A then
      metaplecticBlockDiag h.choose
    else if S = symplecticNegJ d then
      Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
    else (exists_metaplecticIntertwiner S).choose

/-- `metaplecticOp S` satisfies `IsMetaplecticIntertwiner S (metaplecticOp S)` for every
`S : Matrix.symplecticGroup (Fin d) ℝ`. -/
theorem isMetaplecticIntertwiner_metaplecticOp (S : Matrix.symplecticGroup (Fin d) ℝ) :
    IsMetaplecticIntertwiner S (metaplecticOp S) := by
  rw [metaplecticOp]; split_ifs with h₁ h₂
  · obtain ⟨A, hSA, hUA⟩ : ∃ A, S = symplecticBlockDiag A ∧
        metaplecticBlockDiag h₁.choose = metaplecticBlockDiag A := ⟨h₁.choose, h₁.choose_spec, rfl⟩
    rw [hUA, hSA]; exact isMetaplecticIntertwiner_metaplecticBlockDiag A
  · rw [h₂]; exact isMetaplecticIntertwiner_fourierTransform d
  · exact (exists_metaplecticIntertwiner S).choose_spec

/-- Canonical normalization of `metaplecticOp` on block-diagonal symplectic matrices. -/
theorem metaplecticOp_symplecticBlockDiag (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    metaplecticOp (symplecticBlockDiag A) = metaplecticBlockDiag A := by
  rw [metaplecticOp]; split_ifs with h₁
  · exact congrArg metaplecticBlockDiag (symplecticBlockDiag_injective h₁.choose_spec).symm
  · exact False.elim (h₁ ⟨A, rfl⟩)
  · exact False.elim (h₁ ⟨A, rfl⟩)

@[simp] theorem metaplecticOp_one :
    metaplecticOp (1 : Matrix.symplecticGroup (Fin d) ℝ) =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [← symplecticBlockDiag_one, metaplecticOp_symplecticBlockDiag, metaplecticBlockDiag_one]

/-- Evaluating `metaplecticOp` at `-1` gives `euclidReflectLp`. -/
theorem metaplecticOp_neg_one :
    metaplecticOp (-1 : Matrix.symplecticGroup (Fin d) ℝ) = euclidReflectLp := by
  rw [← symplecticBlockDiag_neg_one, metaplecticOp_symplecticBlockDiag,
    metaplecticBlockDiag_neg_one]

private lemma fourierTransform_euclideanFinZero :
    Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 0)) ℂ =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 0)))) := by
  let E0 := EuclideanSpace ℝ (Fin 0)
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  change Lp.fourierTransformₗᵢ E0 ℂ f = f
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure E0) ↦ Lp.fourierTransformₗᵢ E0 ℂ g = g)
    (SchwartzMap.denseRange_toLpCLM (E := E0) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top)
    f (isClosed_eq (by fun_prop) continuous_id) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : E0 → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : E0 → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  have huniv : (Set.univ : Set E0) = unitCubeIco 0 := by
    ext x; simp only [Set.mem_univ, unitCubeIco_def, true_iff]; exact fun i ↦ Fin.elim0 i
  have hvol : (volume : Measure E0).real Set.univ = 1 := by
    rw [Measure.real, huniv, volume_unitCubeIco, ENNReal.toReal_one]
  apply Lp.ext
  rw [show φ.toLp 2 volume = hφ2.toLp φ from φ.toLp_of_ne_zero two_ne_zero]
  filter_upwards [hφ1.coeFn_fourier_toLp hφ2, hφ2.coeFn_toLp] with ξ hξ1 hξ2
  change ⇑(𝓕 (hφ2.toLp φ) : Lp ℂ 2 (volume : Measure E0)) ξ = _
  rw [hξ1, hξ2, Real.fourier_eq',
    show (fun x : E0 ↦ Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) • (φ : E0 → ℂ) x) =
      fun _ : E0 ↦ (φ : E0 → ℂ) ξ by
        funext x; rw [Subsingleton.elim x ξ, Subsingleton.elim ξ 0]; simp,
    MeasureTheory.integral_const, hvol, one_smul]

/-- Canonical normalization `metaplecticOp (symplecticNegJ d) = Lp.fourierTransformₗᵢ` for every
`d : ℕ` (including `d = 0`). -/
theorem metaplecticOp_symplecticNegJ (d : ℕ) :
    metaplecticOp (symplecticNegJ d) = Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim (symplecticNegJ 0) 1, metaplecticOp_one,
      fourierTransform_euclideanFinZero]
  · have hnot : ¬ ∃ A : Matrix.GeneralLinearGroup (Fin d) ℝ,
        symplecticNegJ d = symplecticBlockDiag A := by
      rintro ⟨A, hA⟩
      have hmat := congrArg Subtype.val hA
      rw [coe_symplecticNegJ, coe_symplecticBlockDiag,
        show -Matrix.J (Fin d) ℝ = Matrix.fromBlocks 0 1 (-1) 0 by
          simp [Matrix.J, fromBlocks_neg]] at hmat
      have hA0 : (0 : Matrix (Fin d) (Fin d) ℝ) = A.val := (fromBlocks_inj.mp hmat).1
      have hmul : A.val * (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).val = 1 := Units.mul_inv A
      rw [← hA0, Matrix.zero_mul] at hmul
      exact zero_ne_one (congrFun (congrFun hmul ⟨0, hd⟩) ⟨0, hd⟩)
    simp only [metaplecticOp, hnot, ↓reduceDIte, ↓reduceIte]

/-- Exact intertwining of `metaplecticOp S` with `euclidSymmetricShiftLp`. -/
theorem metaplecticOp_euclidSymmetricShiftLp (S : Matrix.symplecticGroup (Fin d) ℝ)
    (x ω : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    metaplecticOp S (euclidSymmetricShiftLp x ω f) =
      euclidSymmetricShiftLp (euclidPhaseAct S.val (x, ω)).1
        (euclidPhaseAct S.val (x, ω)).2 (metaplecticOp S f) :=
  (isMetaplecticIntertwiner_metaplecticOp S).1 x ω f

/-- Inverse intertwining of `(metaplecticOp S).symm` with `euclidSymmetricShiftLp`. -/
theorem metaplecticOp_symm_euclidSymmetricShiftLp (S : Matrix.symplecticGroup (Fin d) ℝ)
    (x ω : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (metaplecticOp S).symm (euclidSymmetricShiftLp x ω f) =
      euclidSymmetricShiftLp (euclidPhaseAct (S⁻¹ : Matrix.symplecticGroup (Fin d) ℝ).val (x, ω)).1
        (euclidPhaseAct (S⁻¹ : Matrix.symplecticGroup (Fin d) ℝ).val (x, ω)).2
        ((metaplecticOp S).symm f) :=
  (isMetaplecticIntertwiner_metaplecticOp S).inv.1 x ω f

/-- Exact commutation of `metaplecticOp S` with coordinate reflection `euclidReflectLp`. -/
theorem metaplecticOp_euclidReflectLp (S : Matrix.symplecticGroup (Fin d) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    metaplecticOp S (euclidReflectLp f) = euclidReflectLp (metaplecticOp S f) :=
  (isMetaplecticIntertwiner_metaplecticOp S).2 f

/-- Exact commutation of `(metaplecticOp S).symm` with coordinate reflection `euclidReflectLp`. -/
theorem metaplecticOp_symm_euclidReflectLp (S : Matrix.symplecticGroup (Fin d) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (metaplecticOp S).symm (euclidReflectLp f) = euclidReflectLp ((metaplecticOp S).symm f) :=
  (isMetaplecticIntertwiner_metaplecticOp S).inv.2 f

/-- Sign-commutation corollary for `(metaplecticOp S).symm` and `euclidReflectLp` with
`ν ∈ ({1, -1} : Set ℂ)` (witnessed constructively by `ν = 1`). -/
theorem exists_sign_metaplecticOp_symm_reflect (S : Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ ν ∈ ({1, -1} : Set ℂ),
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        (metaplecticOp S).symm (euclidReflectLp f) =
          ν • euclidReflectLp ((metaplecticOp S).symm f) :=
  ⟨1, Set.mem_insert 1 {-1}, fun f ↦ by simp [metaplecticOp_symm_euclidReflectLp]⟩

/-- **STFT–Metaplectic Interaction Formula** (Gröchenig §9.4):
`V_g f (S(x, ω)) =
  exp (π i (⟪x, ω⟫_ℝ - ⟪(S(x, ω)).1, (S(x, ω)).2⟫_ℝ)) * V_{U_S⁻¹ g} (U_S⁻¹ f) (x, ω)`. -/
theorem euclidStft_euclidPhaseAct_symplectic
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g f (euclidPhaseAct S.val (x, ω)).1 (euclidPhaseAct S.val (x, ω)).2 =
      Complex.exp (Real.pi * Complex.I *
        ((⟪x, ω⟫_ℝ : ℂ) -
          (⟪(euclidPhaseAct S.val (x, ω)).1, (euclidPhaseAct S.val (x, ω)).2⟫_ℝ : ℂ))) *
        euclidStft ((metaplecticOp S).symm g) ((metaplecticOp S).symm f) x ω := by
  set p' := euclidPhaseAct S.val (x, ω)
  have h1 := inner_euclidSymmetricShiftLp_eq_stft g f p'.1 p'.2
  have h2 : ⟪euclidSymmetricShiftLp p'.1 p'.2 g, f⟫_ℂ =
      Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
        euclidStft ((metaplecticOp S).symm g) ((metaplecticOp S).symm f) x ω := by
    calc ⟪euclidSymmetricShiftLp p'.1 p'.2 g, f⟫_ℂ
        = ⟪euclidSymmetricShiftLp p'.1 p'.2 (metaplecticOp S ((metaplecticOp S).symm g)),
            metaplecticOp S ((metaplecticOp S).symm f)⟫_ℂ := by simp
      _ = ⟪metaplecticOp S (euclidSymmetricShiftLp x ω ((metaplecticOp S).symm g)),
            metaplecticOp S ((metaplecticOp S).symm f)⟫_ℂ := by
          rw [metaplecticOp_euclidSymmetricShiftLp]
      _ = ⟪euclidSymmetricShiftLp x ω ((metaplecticOp S).symm g),
            (metaplecticOp S).symm f⟫_ℂ := (metaplecticOp S).inner_map_map _ _
      _ = Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
            euclidStft ((metaplecticOp S).symm g) ((metaplecticOp S).symm f) x ω :=
          inner_euclidSymmetricShiftLp_eq_stft _ _ x ω
  have hcancel : euclidStft g f p'.1 p'.2 =
      Complex.exp (-(Real.pi * Complex.I * (⟪p'.1, p'.2⟫_ℝ : ℂ))) *
        (Complex.exp (Real.pi * Complex.I * (⟪p'.1, p'.2⟫_ℝ : ℂ)) *
          euclidStft g f p'.1 p'.2) := by
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hcancel, ← h1, h2, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- Modulus covariance of the STFT under symplectic phase-space transformations:
`‖V_g f (S z)‖ = ‖V_{U_S⁻¹ g} (U_S⁻¹ f) z‖`. -/
theorem norm_euclidStft_euclidPhaseAct_symplectic
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖euclidStft g f (euclidPhaseAct S.val z).1 (euclidPhaseAct S.val z).2‖ =
      ‖euclidStft ((metaplecticOp S).symm g) ((metaplecticOp S).symm f) z.1 z.2‖ := by
  rcases z with ⟨x, ω⟩
  rw [euclidStft_euclidPhaseAct_symplectic, norm_mul,
    show Real.pi * Complex.I * ((⟪x, ω⟫_ℝ : ℂ) -
        (⟪(euclidPhaseAct S.val (x, ω)).1, (euclidPhaseAct S.val (x, ω)).2⟫_ℝ : ℂ)) =
      ((Real.pi * (⟪x, ω⟫_ℝ - ⟪(euclidPhaseAct S.val (x, ω)).1,
        (euclidPhaseAct S.val (x, ω)).2⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Projective uniqueness** of metaplectic operators: any two unitary equivalences on
`L²(ℝᵈ, ℂ)` intertwining `euclidSymmetricShiftLp` along the same `S ∈ Sp_{2d}(ℝ)` differ by a
unimodular complex scalar `‖c‖ = 1`. -/
theorem exists_unit_smul_of_intertwines_symmetricShift
    (S : Matrix.symplecticGroup (Fin d) ℝ)
    (U₁ U₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (h₁ : ∀ (x ω : EuclideanSpace ℝ (Fin d))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      U₁ (euclidSymmetricShiftLp x ω f) =
        euclidSymmetricShiftLp (euclidPhaseAct S.val (x, ω)).1
          (euclidPhaseAct S.val (x, ω)).2 (U₁ f))
    (h₂ : ∀ (x ω : EuclideanSpace ℝ (Fin d))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      U₂ (euclidSymmetricShiftLp x ω f) =
        euclidSymmetricShiftLp (euclidPhaseAct S.val (x, ω)).1
          (euclidPhaseAct S.val (x, ω)).2 (U₂ f)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))), U₁ f = c • U₂ f := by
  have hcomm : ∀ x ω f, (U₁.trans U₂.symm) (euclidTimeFreqShiftLp x ω f) =
      euclidTimeFreqShiftLp x ω ((U₁.trans U₂.symm) f) := fun x ω f ↦ by
    have hsym : (U₁.trans U₂.symm) (euclidSymmetricShiftLp x ω f) =
        euclidSymmetricShiftLp x ω ((U₁.trans U₂.symm) f) :=
      U₂.injective (by simp only [LinearIsometryEquiv.trans_apply]; rw [U₂.apply_symm_apply, h₁,
        h₂, U₂.apply_symm_apply])
    have hphase : ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        euclidTimeFreqShiftLp x ω g =
          Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) • euclidSymmetricShiftLp x ω g :=
      fun g ↦ by rw [euclidSymmetricShiftLp_apply, smul_smul, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, one_smul]
    rw [hphase f, map_smul, hsym, ← hphase]
  obtain ⟨c, hc_norm, hc_eq⟩ :=
    exists_unit_smul_of_unitary_comm_euclidTimeFreqShiftLp (U₁.trans U₂.symm) hcomm
  exact ⟨c, hc_norm, fun f ↦ by
    simpa [LinearIsometryEquiv.trans_apply] using congrArg U₂ (hc_eq f)⟩

/-- **Projective homomorphism law** for `metaplecticOp`: for all `S₁, S₂ ∈ Sp_{2d}(ℝ)`,
`metaplecticOp (S₁ * S₂)` agrees with `metaplecticOp S₁ ∘ metaplecticOp S₂` up to a unimodular
scalar `‖c‖ = 1`. -/
theorem exists_unit_smul_metaplecticOp_mul (S₁ S₂ : Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        metaplecticOp (S₁ * S₂) f = c • metaplecticOp S₁ (metaplecticOp S₂ f) :=
  exists_unit_smul_of_intertwines_symmetricShift (S₁ * S₂) (metaplecticOp (S₁ * S₂))
    ((metaplecticOp S₂).trans (metaplecticOp S₁))
    (isMetaplecticIntertwiner_metaplecticOp (S₁ * S₂)).1
    ((isMetaplecticIntertwiner_metaplecticOp S₁).mul
      (isMetaplecticIntertwiner_metaplecticOp S₂)).1

/-- **Projective inversion law** for `metaplecticOp`: for every `S ∈ Sp_{2d}(ℝ)`,
`metaplecticOp S⁻¹` agrees with `(metaplecticOp S).symm` up to a unimodular scalar `‖c‖ = 1`. -/
theorem exists_unit_smul_metaplecticOp_inv (S : Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        metaplecticOp S⁻¹ f = c • (metaplecticOp S).symm f :=
  exists_unit_smul_of_intertwines_symmetricShift S⁻¹ (metaplecticOp S⁻¹) (metaplecticOp S).symm
    (isMetaplecticIntertwiner_metaplecticOp S⁻¹).1
    (isMetaplecticIntertwiner_metaplecticOp S).inv.1

/-- **Projective faithfulness** of `metaplecticOp`: `metaplecticOp S` is a scalar multiple of the
identity on `L²(ℝᵈ, ℂ)` if and only if `S = 1`. -/
theorem exists_eq_smul_metaplecticOp_iff (S : Matrix.symplecticGroup (Fin d) ℝ) :
    (∃ c : ℂ, ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      metaplecticOp S f = c • f) ↔ S = 1 := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hS ↦ ⟨1, fun f ↦ by simp [hS]⟩⟩
  let g₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    indicatorConstLp 2 (measurableSet_unitCubeIco d) (by simp) (1 : ℂ)
  have hg₀_norm : ‖g₀‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]; simp [Measure.real]
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have h1 := congrArg norm (hc g₀)
    rw [hc0, zero_smul, norm_zero, (metaplecticOp S).norm_map, hg₀_norm] at h1
    exact one_ne_zero h1
  have hshift_eq : ∀ (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      euclidSymmetricShiftLp p.1 p.2 f =
        euclidSymmetricShiftLp (euclidPhaseAct S.val p).1 (euclidPhaseAct S.val p).2 f :=
            fun p f ↦ by
    have hint := metaplecticOp_euclidSymmetricShiftLp S p.1 p.2 f
    rw [hc, hc, map_smul, smul_right_inj hc_ne] at hint; exact hint
  have hphase_id : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      euclidPhaseAct S.val p = p := fun p ↦ by
    set w := euclidPhaseAct S.val p - p
    suffices hw_zero : w = 0 from sub_eq_zero.mp hw_zero
    by_contra hw
    set α : ℂ := Real.pi * Complex.I *
      ((⟪(euclidPhaseAct S.val p).1, p.2⟫_ℝ : ℂ) - (⟪p.1, (euclidPhaseAct S.val p).2⟫_ℝ : ℂ))
    have hscalar : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        euclidSymmetricShiftLp w.1 w.2 f = Complex.exp α • f := fun f ↦ by
      have h1 := congrArg (euclidSymmetricShiftLp (-p.1) (-p.2)) (hshift_eq p f)
      rw [euclidSymmetricShiftLp_comp, euclidSymmetricShiftLp_comp] at h1
      simp only [inner_neg_left, inner_neg_right, neg_add_cancel,
        euclidSymmetricShiftLp_zero_right, euclidTranslateLp_zero] at h1
      have hw1 : -p.1 + (euclidPhaseAct S.val p).1 = w.1 := by simp [w, sub_eq_add_neg, add_comm]
      have hw2 : -p.2 + (euclidPhaseAct S.val p).2 = w.2 := by simp [w, sub_eq_add_neg, add_comm]
      have hlhs1 : Complex.exp (Real.pi * Complex.I *
          (((-⟪p.1, p.2⟫_ℝ : ℝ) : ℂ) - ((-⟪p.1, p.2⟫_ℝ : ℝ) : ℂ))) • f = f := by simp
      rw [hlhs1, hw1, hw2] at h1
      have h1' : f = Complex.exp (-α) • euclidSymmetricShiftLp w.1 w.2 f := by
        rw [h1]; congr 2; dsimp only [α]; push_cast; ring
      simpa [smul_smul, ← Complex.exp_add] using
        (congrArg (fun u ↦ Complex.exp α • u) h1').symm
    have hcomm_w : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Complex.exp (2 * Real.pi * Complex.I *
          ((⟪w.1, q.2⟫_ℝ : ℂ) - (⟪q.1, w.2⟫_ℝ : ℂ))) = 1 := fun q ↦ by
      have hlhs := euclidSymmetricShiftLp_comp q.1 q.2 w.1 w.2 g₀
      have hrhs := euclidSymmetricShiftLp_comp w.1 w.2 q.1 q.2 g₀
      rw [hscalar g₀, map_smul] at hlhs
      rw [hscalar (euclidSymmetricShiftLp q.1 q.2 g₀), add_comm w.1 q.1, add_comm w.2 q.2] at hrhs
      have hg_ne : euclidSymmetricShiftLp (q.1 + w.1) (q.2 + w.2) g₀ ≠ 0 := fun h0 ↦ by
        have hn := congrArg norm h0
        rw [(euclidSymmetricShiftLp _ _).norm_map, hg₀_norm, norm_zero] at hn
        exact one_ne_zero hn
      have hexp_eq := smul_left_injective ℂ hg_ne (hlhs.symm.trans hrhs)
      calc Complex.exp (2 * Real.pi * Complex.I * ((⟪w.1, q.2⟫_ℝ : ℂ) - (⟪q.1, w.2⟫_ℝ : ℂ)))
          = Complex.exp (Real.pi * Complex.I * ((⟪w.1, q.2⟫_ℝ : ℂ) - (⟪q.1, w.2⟫_ℝ : ℂ))) *
              Complex.exp (Real.pi * Complex.I * ((⟪w.1, q.2⟫_ℝ : ℂ) - (⟪q.1, w.2⟫_ℝ : ℂ))) := by
            rw [← Complex.exp_add]; congr 1; ring
        _ = Complex.exp (Real.pi * Complex.I * ((⟪q.1, w.2⟫_ℝ : ℂ) - (⟪w.1, q.2⟫_ℝ : ℂ))) *
              Complex.exp (Real.pi * Complex.I * ((⟪w.1, q.2⟫_ℝ : ℂ) - (⟪q.1, w.2⟫_ℝ : ℂ))) := by
            rw [hexp_eq]
        _ = 1 := by
            rw [← Complex.exp_add, show Real.pi * Complex.I *
                ((⟪q.1, w.2⟫_ℝ : ℂ) - (⟪w.1, q.2⟫_ℝ : ℂ)) +
              Real.pi * Complex.I * ((⟪w.1, q.2⟫_ℝ : ℂ) - (⟪q.1, w.2⟫_ℝ : ℂ)) = 0 by ring,
              Complex.exp_zero]
    have hex_half : ∃ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪w.1, q.2⟫_ℝ - ⟪q.1, w.2⟫_ℝ = 1 / 2 := by
      by_cases hw1 : w.1 ≠ 0
      · have hp1 : 0 < ⟪w.1, w.1⟫_ℝ := real_inner_self_pos.mpr hw1
        refine ⟨(0, ((1 / (2 * ⟪w.1, w.1⟫_ℝ)) : ℝ) • w.1), ?_⟩
        rw [inner_zero_left, sub_zero, real_inner_smul_right]; field_simp [hp1.ne']
      · push Not at hw1
        have hp2 : 0 < ⟪w.2, w.2⟫_ℝ := real_inner_self_pos.mpr (fun hw2 ↦ hw (Prod.ext hw1 hw2))
        refine ⟨((-(1 / (2 * ⟪w.2, w.2⟫_ℝ)) : ℝ) • w.2, 0), ?_⟩
        rw [inner_zero_right, zero_sub, real_inner_smul_left]; field_simp [hp2.ne']
    obtain ⟨q, hq⟩ := hex_half
    have h1 := hcomm_w q
    rw [← Complex.ofReal_sub, hq,
      show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I] at h1
    norm_num at h1
  apply Subtype.ext; ext i j
  let p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (WithLp.toLp 2 (Pi.single j (1 : ℝ) ∘ Sum.inl), WithLp.toLp 2 (Pi.single j (1 : ℝ) ∘ Sum.inr))
  have hp : Sum.elim p.1.ofLp p.2.ofLp = Pi.single j 1 := by ext (k | k) <;> rfl
  have heq := congrArg (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    Sum.elim z.1.ofLp z.2.ofLp) (hphase_id p)
  have hcol : S.val *ᵥ Pi.single j 1 = (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) *ᵥ
      Pi.single j 1 := by simpa only [sumElim_euclidPhaseAct, hp, one_mulVec] using heq
  simpa [mulVec_single] using congrFun hcol i

/-- **Symplectic invariance of multidimensional Gabor Hilbert frames** (Gröchenig, Theorem 9.4.4):
for any `S ∈ Sp_{2d}(ℝ)`, window `g ∈ L²(ℝᵈ, ℂ)`, index set `ℒ ⊆ ℝᵈ × ℝᵈ`, and frame bounds
`A, B : ℝ`, the Gabor system of `g` over `euclidPhaseAct S.1 '' ℒ` is an `(A, B)`-Hilbert frame
if and only if the Gabor system of `(metaplecticOp S).symm g` over `ℒ` is an `(A, B)`-Hilbert
frame. -/
theorem isHilbertFrame_gabor_symplectic_iff
    (S : Matrix.symplecticGroup (Fin d) ℝ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun w : ↥(euclidPhaseAct S.val '' ℒ) ↦ euclidTimeFreqShiftLp w.val.1 w.val.2 g) A B ↔
    InnerProductSpace.IsHilbertFrame ℂ
      (fun z : ↥ℒ ↦ euclidTimeFreqShiftLp z.val.1 z.val.2 ((metaplecticOp S).symm g)) A B := by
  let σ : ↥ℒ ≃ ↥(euclidPhaseAct S.val '' ℒ) :=
    Equiv.Set.image (euclidPhaseAct S.val) ℒ (euclidPhaseAct_symplectic_injective S)
  rw [← InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]
  simp only [InnerProductSpace.isHilbertFrame_iff, Function.comp_apply, σ, Equiv.Set.image_apply]
  have hterm : ∀ (z : ↥ℒ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      ‖⟪euclidTimeFreqShiftLp (euclidPhaseAct S.val z.val).1
          (euclidPhaseAct S.val z.val).2 g, f⟫_ℂ‖ ^ 2 =
        ‖⟪euclidTimeFreqShiftLp z.val.1 z.val.2 ((metaplecticOp S).symm g),
          (metaplecticOp S).symm f⟫_ℂ‖ ^ 2 := fun z f ↦ by
    rw [← euclidStft_apply, ← euclidStft_apply, norm_euclidStft_euclidPhaseAct_symplectic]
  simp_rw [hterm]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · simpa [(metaplecticOp S).norm_map] using h (metaplecticOp S f)
  · simpa [(metaplecticOp S).symm.norm_map] using h ((metaplecticOp S).symm f)

/-! ### 5. Concrete Planar (`d = 2`) Non-Vacuity Witnesses on `planarUnitSquareWindowLp` -/

/-- Concrete planar (`d = 2`) witness: for every `S : Matrix.symplecticGroup (Fin 2) ℝ`,
`metaplecticOp S planarUnitSquareWindowLp` generates a `(1, 1)`-Hilbert (Parseval) Gabor frame
over the symplectically deformed lattice `euclidPhaseAct S.1 '' (ℤ² × ℤ²)`. -/
theorem isParsevalFrame_planarUnitSquareWindowLp_symplectic
    (S : Matrix.symplecticGroup (Fin 2) ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun w : ↥(euclidPhaseAct S.val ''
          (Set.range (zLatticeVec (d := 2)) ×ˢ Set.range (zLatticeVec (d := 2)))) ↦
        euclidTimeFreqShiftLp w.val.1 w.val.2 (metaplecticOp S planarUnitSquareWindowLp)) 1 1 := by
  rw [isHilbertFrame_gabor_symplectic_iff, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨hg, honb⟩ :=
    isGaborOrthonormalBasis_iff.mp (isGaborOrthonormalBasis_indicator_unitCubeIco 2)
  have hwin : hg.toLp (Set.indicator (unitCubeIco 2) (fun _ ↦ (1 : ℂ))) =
      planarUnitSquareWindowLp := by
    rw [planarUnitSquareWindowLp_def]
    exact Lp.ext (hg.coeFn_toLp.trans indicatorConstLp_coeFn.symm)
  rw [hwin] at honb
  let e : (↥(Set.range (zLatticeVec (d := 2))) × ↥(Set.range (zLatticeVec (d := 2)))) ≃
      ↥(Set.range (zLatticeVec (d := 2)) ×ˢ Set.range (zLatticeVec (d := 2))) :=
    (Equiv.Set.prod (Set.range (zLatticeVec (d := 2))) (Set.range (zLatticeVec (d := 2)))).symm
  rw [← InnerProductSpace.isHilbertFrame_comp_equiv_iff e]
  have hfun : ((fun z : ↥(Set.range (zLatticeVec (d := 2)) ×ˢ Set.range (zLatticeVec (d := 2))) ↦
      euclidTimeFreqShiftLp z.val.1 z.val.2 planarUnitSquareWindowLp) ∘ e) = ⇑honb.hilbertBasis :=
    funext fun ts ↦ by
      simp only [Function.comp_apply, honb.hilbertBasis_apply, gaborSetSystemLp_apply,
        euclidTimeFreqShiftLp_apply]; rfl
  rw [hfun]
  exact InnerProductSpace.isParsevalFrame_iff.mp honb.hilbertBasis.isParsevalFrame

/-- Concrete planar (`d = 2`) non-degeneracy witness: the metaplectic operator of the unit
lower chirp shear `symplecticLowerShear 1 Matrix.isSymm_one` on `L²(ℝ², ℂ)` is not a scalar
multiple of the identity, while preserving unit `L²` norm and unit origin STFT on
`planarUnitSquareWindowLp`. -/
theorem not_exists_eq_smul_metaplecticOp_planarShear :
    (¬ ∃ c : ℂ, ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      metaplecticOp (symplecticLowerShear (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one) f =
        c • f) ∧
    euclidStft
      (metaplecticOp (symplecticLowerShear (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one)
        planarUnitSquareWindowLp)
      (metaplecticOp (symplecticLowerShear (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one)
        planarUnitSquareWindowLp) 0 0 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [exists_eq_smul_metaplecticOp_iff]
    intro h1
    have hmat :
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
          (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simpa [coe_symplecticLowerShear, ← fromBlocks_one] using congrArg Subtype.val h1
    exact one_ne_zero (congrFun (congrFun (fromBlocks_inj.mp hmat).2.2.1 0) 0)
  · rw [euclidStft_apply, euclidTimeFreqShiftLp_zero_zero, inner_self_eq_norm_sq_to_K,
      LinearIsometryEquiv.norm_map, norm_planarUnitSquareWindowLp]
    simp

end MetaplecticOperator

end Gabor
