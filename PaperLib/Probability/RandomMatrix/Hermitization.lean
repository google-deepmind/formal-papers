/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.SingularValues
public import TauCeti.Probability.Distributions.QuarterCircle

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Girko Hermitization, Chiral Symmetry, and Singular-Value Equivalence

This module develops Girko's block hermitization `PaperLib.Matrix.hermitize` and the accompanying
block-diagonal chiral grading involution `PaperLib.Matrix.chiralGrading` for arbitrary rectangular
matrices `A : Matrix m n R`, connecting the algebraic, norm-theoretic, resolvent, and empirical
spectral properties of rectangular or non-Hermitian matrices to those of Hermitian block matrices on
`m ⊕ n`.

## Main declarations

* `PaperLib.Matrix.hermitize`, `PaperLib.Matrix.chiralGrading`: Girko's block-antidiagonal
  hermitization `Matrix.fromBlocks 0 A Aᴴ 0` and the block-diagonal chiral grading matrix
  `Matrix.fromBlocks 1 0 0 (-1)` on `m ⊕ n`, together with `_def` and `@[simp, grind =]` block
  evaluation lemmas.
* `PaperLib.Matrix.hermitize_injective`, `PaperLib.Matrix.isHermitian_hermitize`,
  `PaperLib.Matrix.hermitize_pow_two_mul`, `PaperLib.Matrix.hermitize_pow_two_mul_add_one`,
  `PaperLib.Matrix.trace_hermitize_pow_two_mul_add_one`,
  `PaperLib.Matrix.trace_hermitize_pow_two_mul_succ`: linearity, Hermiticity, even/odd block power
  formulas, vanishing odd traces, and doubled positive even Gram traces.
* `PaperLib.Matrix.chiralGrading_mul_self`, `PaperLib.Matrix.chiralGrading_mul_hermitize`,
  `PaperLib.Matrix.chiralGrading_mul_hermitize_mul_chiralGrading`,
  `PaperLib.Matrix.charpoly_neg_hermitize`, `PaperLib.Matrix.map_neg_spectralMeasure_hermitize`:
  chiral anticommutation, characteristic-polynomial parity, and negation symmetry of the empirical
  spectral measure.
* `PaperLib.Matrix.frobenius_norm_hermitize_sq`, `PaperLib.Matrix.frobenius_norm_hermitize`,
  `PaperLib.Matrix.l2_opNorm_hermitize`: Frobenius norm scaling by `√2` and exact Euclidean
  operator-norm isometry (including empty index types).
* `PaperLib.Matrix.notMem_Ici_zero_sq_of_im_ne_zero`,
  `PaperLib.Matrix.notMem_spectrum_mul_conjTranspose_self_sq_of_im_ne_zero`,
  `PaperLib.Matrix.inv_hermitize_sub_smul_one`,
  `PaperLib.Matrix.trace_inv_hermitize_sub_smul_one`,
  `PaperLib.Matrix.resolventTransform_spectralMeasure_hermitize`,
  `PaperLib.Matrix.resolventTransform_spectralMeasure_hermitize_square`:
  off-real spectrum exclusion, block Schur resolvent, and Girko Stieltjes transform identities.
* `PaperLib.Matrix.map_sq_spectralMeasure`, `PaperLib.Matrix.map_sq_spectralMeasure_hermitize`,
  `PaperLib.Matrix.map_sq_spectralMeasure_hermitize_square`,
  `PaperLib.Matrix.map_abs_spectralMeasure_hermitize_square`,
  `PaperLib.Matrix.tendsto_singularValueMeasure_quarterCircle_of_hermitize`,
  `PaperLib.Matrix.tendsto_spectralMeasure_conjTranspose_mul_self_marchenkoPastur_one_of_hermitize`
  : spectral-measure and singular-value pushforwards, and weak-convergence transfer to the
  quarter-circle and aspect-ratio-one Marchenko–Pastur laws.

## References

* Neophytos Charalambides, Mert Pilanci, Alfred O. Hero III, *Approximate Matrix Multiplication
  through Joint Leverage Score Sampling*, arXiv:2610.29466 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Polynomial TauCeti.Probability Topology WithLp
open scoped ComplexOrder ENNReal _root_.Matrix NNReal

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Block construction and chiral grading -/

section Defs

variable {m n R : Type*}

/-- The Girko hermitization of a rectangular matrix `A : Matrix m n R`, defined as the
block-antidiagonal `(m ⊕ n) × (m ⊕ n)` matrix `Matrix.fromBlocks 0 A Aᴴ 0`. -/
def hermitize [Zero R] [Star R] (A : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks 0 A Aᴴ 0

/-- Explicit block-matrix formula for `Matrix.hermitize`. -/
theorem hermitize_def [Zero R] [Star R] (A : Matrix m n R) :
    hermitize A = fromBlocks 0 A Aᴴ 0 :=
  (rfl)

/-- Top-left `(m × m)` block of `Matrix.hermitize A` vanishes. -/
@[simp, grind =]
theorem hermitize_inl_inl [Zero R] [Star R] (A : Matrix m n R) (i i' : m) :
    hermitize A (Sum.inl i) (Sum.inl i') = 0 :=
  (rfl)

/-- Top-right `(m × n)` block of `Matrix.hermitize A` equals `A`. -/
@[simp, grind =]
theorem hermitize_inl_inr [Zero R] [Star R] (A : Matrix m n R) (i : m) (j : n) :
    hermitize A (Sum.inl i) (Sum.inr j) = A i j :=
  (rfl)

/-- Bottom-left `(n × m)` block of `Matrix.hermitize A` equals `Aᴴ`. -/
@[simp, grind =]
theorem hermitize_inr_inl [Zero R] [Star R] (A : Matrix m n R) (j : n) (i : m) :
    hermitize A (Sum.inr j) (Sum.inl i) = star (A i j) :=
  (rfl)

/-- Bottom-right `(n × n)` block of `Matrix.hermitize A` vanishes. -/
@[simp, grind =]
theorem hermitize_inr_inr [Zero R] [Star R] (A : Matrix m n R) (j j' : n) :
    hermitize A (Sum.inr j) (Sum.inr j') = 0 :=
  (rfl)

/-- The chiral grading matrix `Matrix.fromBlocks 1 0 0 (-1)` on `m ⊕ n`, acting as `+1` on the
`m`-block and `-1` on the `n`-block. -/
def chiralGrading (m n R : Type*) [Zero R] [One R] [Neg R] [DecidableEq m] [DecidableEq n] :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks 1 0 0 (-1)

/-- Explicit block-matrix formula for `Matrix.chiralGrading`. -/
theorem chiralGrading_def (m n R : Type*) [Zero R] [One R] [Neg R]
    [DecidableEq m] [DecidableEq n] :
    chiralGrading m n R = fromBlocks 1 0 0 (-1) :=
  (rfl)

/-- Top-left `(m × m)` block of `Matrix.chiralGrading m n R` is the identity matrix. -/
@[simp, grind =]
theorem chiralGrading_inl_inl [Zero R] [One R] [Neg R] [DecidableEq m] [DecidableEq n]
    (i i' : m) :
    chiralGrading m n R (Sum.inl i) (Sum.inl i') = (1 : Matrix m m R) i i' :=
  (rfl)

/-- Top-right `(m × n)` block of `Matrix.chiralGrading m n R` vanishes. -/
@[simp, grind =]
theorem chiralGrading_inl_inr [Zero R] [One R] [Neg R] [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) :
    chiralGrading m n R (Sum.inl i) (Sum.inr j) = 0 :=
  (rfl)

/-- Bottom-left `(n × m)` block of `Matrix.chiralGrading m n R` vanishes. -/
@[simp, grind =]
theorem chiralGrading_inr_inl [Zero R] [One R] [Neg R] [DecidableEq m] [DecidableEq n]
    (j : n) (i : m) :
    chiralGrading m n R (Sum.inr j) (Sum.inl i) = 0 :=
  (rfl)

/-- Bottom-right `(n × n)` block of `Matrix.chiralGrading m n R` is the negated identity matrix. -/
@[simp, grind =]
theorem chiralGrading_inr_inr [Zero R] [One R] [Neg R] [DecidableEq m] [DecidableEq n]
    (j j' : n) :
    chiralGrading m n R (Sum.inr j) (Sum.inr j') = (-1 : Matrix n n R) j j' :=
  (rfl)

end Defs

/-! ### Linearity, block powers, trace vanishing, and chiral symmetry -/

section Linearity

variable {m n S R : Type*}

/-- Girko hermitization is injective on `Matrix m n R`. -/
theorem hermitize_injective [Zero R] [Star R] :
    Function.Injective (hermitize : Matrix m n R → Matrix (m ⊕ n) (m ⊕ n) R) := by
  intro A B h
  ext i j
  exact congr($h (Sum.inl i) (Sum.inr j))

/-- Two matrices have equal Girko hermitizations if and only if they are equal. -/
@[simp]
theorem hermitize_eq_iff [Zero R] [Star R] {A B : Matrix m n R} :
    hermitize A = hermitize B ↔ A = B :=
  hermitize_injective.eq_iff

/-- The Girko hermitization of the zero matrix is zero. -/
@[simp]
theorem hermitize_zero [AddMonoid R] [StarAddMonoid R] :
    hermitize (0 : Matrix m n R) = 0 := by
  simp [hermitize_def]

/-- `Matrix.hermitize A = 0` if and only if `A = 0`. -/
@[simp]
theorem hermitize_eq_zero_iff [AddMonoid R] [StarAddMonoid R] {A : Matrix m n R} :
    hermitize A = 0 ↔ A = 0 := by
  rw [← hermitize_zero, hermitize_eq_iff]

/-- Girko hermitization preserves matrix addition. -/
theorem hermitize_add [AddMonoid R] [StarAddMonoid R] (A B : Matrix m n R) :
    hermitize (A + B) = hermitize A + hermitize B := by
  simp [hermitize_def, fromBlocks_add]

/-- Girko hermitization commutes with negation. -/
theorem hermitize_neg [AddGroup R] [StarAddMonoid R] (A : Matrix m n R) :
    hermitize (-A) = -hermitize A := by
  simp [hermitize_def, fromBlocks_neg]

/-- Girko hermitization preserves matrix subtraction. -/
theorem hermitize_sub [AddGroup R] [StarAddMonoid R] (A B : Matrix m n R) :
    hermitize (A - B) = hermitize A - hermitize B := by
  rw [sub_eq_add_neg, hermitize_add, hermitize_neg, ← sub_eq_add_neg]

/-- Girko hermitization commutes with scalar multiplication by self-adjoint scalars. -/
theorem hermitize_smul_of_isSelfAdjoint [Star S] [AddMonoid R] [StarAddMonoid R]
    [SMulZeroClass S R] [StarModule S R] {c : S} (hc : IsSelfAdjoint c) (A : Matrix m n R) :
    hermitize (c • A) = c • hermitize A := by
  ext (i | i) (j | j) <;> simp [hc.star_eq]

/-- Girko hermitization is `ℝ`-linear when `ℝ` acts via a `StarModule ℝ R` structure. -/
theorem hermitize_real_smul [AddCommMonoid R] [StarAddMonoid R] [Module ℝ R] [StarModule ℝ R]
    (c : ℝ) (A : Matrix m n R) :
    hermitize (c • A) = c • hermitize A :=
  hermitize_smul_of_isSelfAdjoint (IsSelfAdjoint.all c) A

/-- Every Girko hermitization has trace zero because its diagonal blocks vanish. -/
@[simp]
theorem trace_hermitize [Fintype m] [Fintype n] [AddCommMonoid R] [Star R] (A : Matrix m n R) :
    (hermitize A).trace = 0 := by
  simp [trace, Fintype.sum_sum_type]

/-- Every Girko hermitization is Hermitian (`(hermitize A)ᴴ = hermitize A`). -/
theorem isHermitian_hermitize [AddMonoid R] [StarAddMonoid R] (A : Matrix m n R) :
    (hermitize A).IsHermitian :=
  IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero

/-- Over any star ring, the chiral grading matrix is Hermitian. -/
theorem isHermitian_chiralGrading (m n R : Type*) [DecidableEq m] [DecidableEq n]
    [Ring R] [StarRing R] :
    (chiralGrading m n R).IsHermitian :=
  IsHermitian.fromBlocks isHermitian_one (by simp) isHermitian_one.neg

end Linearity

section PowersAndChiral

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The square of `Matrix.hermitize A` is the block-diagonal matrix of the two Gram matrices
`A * Aᴴ` and `Aᴴ * A`. -/
theorem hermitize_sq [Semiring R] [Star R] (A : Matrix m n R) :
    hermitize A ^ 2 = fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A) := by
  simp [sq, hermitize_def, fromBlocks_multiply]

/-- Even powers `Matrix.hermitize A ^ (2 * k)` decouple into `(A * Aᴴ) ^ k` and `(Aᴴ * A) ^ k`
along the diagonal blocks. -/
theorem hermitize_pow_two_mul [Semiring R] [Star R] (A : Matrix m n R) (k : ℕ) :
    hermitize A ^ (2 * k) = fromBlocks ((A * Aᴴ) ^ k) 0 0 ((Aᴴ * A) ^ k) := by
  rw [pow_mul, hermitize_sq, fromBlocks_diagonal_pow]

/-- Odd powers `Matrix.hermitize A ^ (2 * k + 1)` remain block-antidiagonal with blocks
`(A * Aᴴ) ^ k * A` and `(Aᴴ * A) ^ k * Aᴴ`. -/
theorem hermitize_pow_two_mul_add_one [Semiring R] [Star R] (A : Matrix m n R) (k : ℕ) :
    hermitize A ^ (2 * k + 1) =
      fromBlocks 0 ((A * Aᴴ) ^ k * A) ((Aᴴ * A) ^ k * Aᴴ) 0 := by
  rw [pow_succ, hermitize_pow_two_mul, hermitize_def, fromBlocks_multiply]
  simp

/-- All odd powers of `Matrix.hermitize A` have trace zero. -/
@[simp]
theorem trace_hermitize_pow_two_mul_add_one [Semiring R] [Star R] (A : Matrix m n R) (k : ℕ) :
    (hermitize A ^ (2 * k + 1)).trace = 0 := by
  rw [hermitize_pow_two_mul_add_one]
  simp [trace, Fintype.sum_sum_type]

/-- Over a commutative semiring, positive even powers `Matrix.hermitize A ^ (2 * (k + 1))` have
trace `2 * ((A * Aᴴ) ^ (k + 1)).trace`. -/
theorem trace_hermitize_pow_two_mul_succ [CommSemiring R] [Star R] (A : Matrix m n R) (k : ℕ) :
    (hermitize A ^ (2 * (k + 1))).trace = 2 * ((A * Aᴴ) ^ (k + 1)).trace := by
  have htr : ∀ (B₁ : Matrix m m R) (B₂ : Matrix n n R),
      (fromBlocks B₁ 0 0 B₂).trace = B₁.trace + B₂.trace := fun B₁ B₂ ↦ by
    simp [trace, Fintype.sum_sum_type]
  rw [hermitize_pow_two_mul, htr, trace_mul_pow_comm_of_ne_zero Aᴴ A (Nat.succ_ne_zero k), two_mul]

variable (m n R) in
/-- The chiral grading matrix is an involution (`J * J = 1`). -/
@[simp]
theorem chiralGrading_mul_self [Ring R] :
    chiralGrading m n R * chiralGrading m n R = 1 := by
  simp [chiralGrading_def, fromBlocks_multiply]

/-- Chiral anticommutation: `J * hermitize A = -(hermitize A * J)`. -/
theorem chiralGrading_mul_hermitize [Ring R] [Star R] (A : Matrix m n R) :
    chiralGrading m n R * hermitize A = -(hermitize A * chiralGrading m n R) := by
  simp [chiralGrading_def, hermitize_def, fromBlocks_multiply, fromBlocks_neg]

/-- Conjugating `Matrix.hermitize A` by the chiral grading involution negates it:
`J * hermitize A * J = -hermitize A`. -/
theorem chiralGrading_mul_hermitize_mul_chiralGrading [Ring R] [Star R] (A : Matrix m n R) :
    chiralGrading m n R * hermitize A * chiralGrading m n R = -hermitize A := by
  rw [chiralGrading_mul_hermitize, Matrix.neg_mul, Matrix.mul_assoc, chiralGrading_mul_self,
    mul_one]

/-- Because `Matrix.hermitize A` is conjugate to `-Matrix.hermitize A` via `Matrix.chiralGrading`,
their characteristic polynomials over any commutative ring coincide. -/
theorem charpoly_neg_hermitize [CommRing R] [Star R] (A : Matrix m n R) :
    (-hermitize A).charpoly = (hermitize A).charpoly := by
  rw [← chiralGrading_mul_hermitize_mul_chiralGrading A, charpoly_mul_comm, ← Matrix.mul_assoc,
    chiralGrading_mul_self, Matrix.one_mul]

end PowersAndChiral

/-! ### Spectral polynomial helper and chiral spectral symmetry -/

section SpectralPolynomial

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

private theorem map_poly_spectralMeasure [Nonempty ι] (H : Matrix ι ι 𝕜) (hH : H.IsHermitian)
    (p : 𝕜[X]) (f : ℝ → ℝ) (hf : Measurable f) (heval : ∀ x : ℝ, p.eval (x : 𝕜) = (f x : 𝕜))
    (hpH : (aeval H p).IsHermitian) :
    (H.spectralMeasure hH).map f = (aeval H p).spectralMeasure hpH := by
  rw [spectralMeasure_def, map_empiricalMeasureOfFintype hf, spectralMeasure_def]
  apply empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
  have hr : Multiset.map RCLike.ofReal (Multiset.map hpH.eigenvalues Finset.univ.val) =
      (aeval H p).charpoly.roots := by
    rw [Multiset.map_map, hpH.roots_charpoly_eq_eigenvalues]
  have hcomp : Multiset.map (fun μ ↦ X - C (eval μ p)) H.charpoly.roots =
      Multiset.map (fun a : 𝕜 ↦ X - C a) (Multiset.map p.eval H.charpoly.roots) := by
    rw [Multiset.map_map]
    rfl
  rw [hr, charpoly_aeval_eq_prod_roots_charpoly_of_splits hH.splits_charpoly p,
    hcomp, roots_multiset_prod_X_sub_C, hH.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, heval]

/-- Pushing forward the empirical spectral measure of a Hermitian matrix `H` along `x ↦ x ^ 2`
yields the empirical spectral measure of `H ^ 2`. -/
theorem map_sq_spectralMeasure [Nonempty ι] (H : Matrix ι ι 𝕜) (hH : H.IsHermitian) :
    (H.spectralMeasure hH).map (· ^ 2) = (H ^ 2).spectralMeasure (hH.pow 2) := by
  have haeval : aeval H (X ^ 2 : 𝕜[X]) = H ^ 2 := by simp
  have h := map_poly_spectralMeasure H hH (X ^ 2) (· ^ 2) (by fun_prop) (by simp)
    (haeval ▸ hH.pow 2)
  exact h.trans (spectralMeasure_eq_of_charpoly_eq _ _ (by rw [haeval]))

/-- For nonempty `m ⊕ n`, the empirical spectral measure of `Matrix.hermitize A` is symmetric
under negation. -/
theorem map_neg_spectralMeasure_hermitize {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty (m ⊕ n)] (A : Matrix m n 𝕜) :
    ((hermitize A).spectralMeasure (isHermitian_hermitize A)).map Neg.neg =
      (hermitize A).spectralMeasure (isHermitian_hermitize A) := by
  have haeval : aeval (hermitize A) (-X : 𝕜[X]) = -hermitize A := by simp
  have hneg := map_poly_spectralMeasure (hermitize A) (isHermitian_hermitize A) (-X) Neg.neg
    measurable_neg (by simp) (haeval ▸ (isHermitian_hermitize A).neg)
  refine hneg.trans (spectralMeasure_eq_of_charpoly_eq _ _ ?_)
  rw [haeval, charpoly_neg_hermitize]

end SpectralPolynomial

/-! ### Isometric Euclidean operator norm and Frobenius norm -/

section FrobeniusNorm

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

open scoped _root_.Matrix.Norms.Frobenius

private theorem frobenius_norm_sq_eq_sum (B : Matrix m n 𝕜) :
    ‖B‖ ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-- The squared Frobenius norm of `PaperLib.Matrix.hermitize A` equals `2 * ‖A‖ ^ 2`. -/
theorem frobenius_norm_hermitize_sq (A : Matrix m n 𝕜) :
    ‖hermitize A‖ ^ 2 = 2 * ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum (hermitize A), frobenius_norm_sq_eq_sum A]
  simp only [Fintype.sum_sum_type, hermitize_inl_inl, hermitize_inl_inr, hermitize_inr_inl,
    hermitize_inr_inr, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add, add_zero, norm_star]
  rw [Finset.sum_comm (γ := m), two_mul]

/-- The Frobenius norm of `PaperLib.Matrix.hermitize A` equals `√2 * ‖A‖`. -/
theorem frobenius_norm_hermitize (A : Matrix m n 𝕜) :
    ‖hermitize A‖ = Real.sqrt 2 * ‖A‖ := by
  have h := congrArg Real.sqrt (frobenius_norm_hermitize_sq A)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)] at h

end FrobeniusNorm

section L2OpNorm

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

open scoped _root_.Matrix.Norms.L2Operator

/-- Under the Euclidean (`ℓ²`) operator norm, Girko hermitization is an exact isometry
`‖hermitize A‖ = ‖A‖` for all finite index types `m` and `n`, including empty ones. -/
@[simp]
theorem l2_opNorm_hermitize (A : Matrix m n 𝕜) :
    ‖hermitize A‖ = ‖A‖ := by
  let TH := (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (hermitize A)
  let TA := (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have hnorm_sum (w : EuclideanSpace 𝕜 (m ⊕ n)) :
      ‖w‖ ^ 2 = ‖toLp 2 (w.ofLp ∘ Sum.inl)‖ ^ 2 + ‖toLp 2 (w.ofLp ∘ Sum.inr)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
  apply le_antisymm
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hw_apply : (TH w).ofLp =
        Sum.elim (A *ᵥ (w.ofLp ∘ Sum.inr)) (Aᴴ *ᵥ (w.ofLp ∘ Sum.inl)) := by
      simp [TH, hermitize, toLpLin_apply, fromBlocks_mulVec]
    have hTHw : ‖TH w‖ ^ 2 =
        ‖toLp 2 (A *ᵥ (w.ofLp ∘ Sum.inr))‖ ^ 2 + ‖toLp 2 (Aᴴ *ᵥ (w.ofLp ∘ Sum.inl))‖ ^ 2 := by
      rw [hnorm_sum (TH w), hw_apply]
      simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
    let u : EuclideanSpace 𝕜 m := toLp 2 (w.ofLp ∘ Sum.inl)
    let v : EuclideanSpace 𝕜 n := toLp 2 (w.ofLp ∘ Sum.inr)
    have hv : ‖toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec v) 2
    have hu : ‖toLp 2 (Aᴴ *ᵥ u.ofLp)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← l2_opNorm_conjTranspose A, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (Aᴴ.l2_opNorm_mulVec u) 2
    calc
      ‖TH w‖ ^ 2 = ‖toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 + ‖toLp 2 (Aᴴ *ᵥ u.ofLp)‖ ^ 2 := hTHw
      _ ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 + ‖A‖ ^ 2 * ‖u‖ ^ 2 := add_le_add hv hu
      _ = ‖A‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
      _ = (‖A‖ * ‖w‖) ^ 2 := by rw [← hnorm_sum w, mul_pow]
  · rw [l2_opNorm_def A]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (hermitize A)) fun v ↦ ?_
    let w : EuclideanSpace 𝕜 (m ⊕ n) := toLp 2 (Sum.elim 0 v.ofLp)
    have hw_norm : ‖w‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hnorm_sum w]
      simp [w, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
    have hTAv : ‖TA v‖ = ‖TH w‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hnorm_sum (TH w)]
      have hw_apply : (TH w).ofLp = Sum.elim (A *ᵥ v.ofLp) 0 := by
        simp [TH, w, hermitize, toLpLin_apply, fromBlocks_mulVec,
          Sum.elim_comp_inl, Sum.elim_comp_inr]
      rw [hw_apply]
      simp [TA, toLpLin_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
    rw [hTAv, ← hw_norm]
    exact TH.le_opNorm w

end L2OpNorm

/-! ### Block Schur resolvent and Girko Stieltjes transform identities -/

section GramSpectrum

/-- If `z : ℂ` has nonzero imaginary part, then `z ^ 2` does not lie on the nonnegative real ray
`Set.Ici (0 : ℂ)` (with respect to `ComplexOrder`). -/
theorem notMem_Ici_zero_sq_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    z ^ 2 ∉ Set.Ici (0 : ℂ) := by
  rw [Set.mem_Ici, Complex.nonneg_iff]
  rintro ⟨hre, him⟩
  rw [sq, Complex.mul_im] at him
  have hzre : z.re = 0 := by
    rcases mul_eq_zero.mp (by linarith : 2 * z.re * z.im = 0) with h1 | h2
    · linarith
    · exact absurd h2 hz
  rw [sq, Complex.mul_re, hzre, zero_mul, zero_sub] at hre
  nlinarith [mul_self_pos.mpr hz]

/-- For `z : ℂ` with `z.im ≠ 0`, `z ^ 2` lies outside the spectrum of the positive-semidefinite
Gram matrix `A * Aᴴ`. -/
theorem notMem_spectrum_mul_conjTranspose_self_sq_of_im_ne_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix m n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    z ^ 2 ∉ spectrum ℂ (A * Aᴴ) := by
  have hpsd := posSemidef_self_mul_conjTranspose A
  rw [hpsd.isHermitian.spectrum_eq_image_range]
  rintro ⟨r, ⟨i, rfl⟩, hzr⟩
  refine notMem_Ici_zero_sq_of_im_ne_zero hz ?_
  rw [← hzr, Set.mem_Ici, RCLike.ofReal_eq_complex_ofReal]
  exact_mod_cast hpsd.eigenvalues_nonneg i

/-- For `z : ℂ` with `z.im ≠ 0`, `z ^ 2` lies outside the spectrum of the positive-semidefinite
Gram matrix `Aᴴ * A`. -/
private theorem notMem_spectrum_conjTranspose_mul_self_sq_of_im_ne_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    z ^ 2 ∉ spectrum ℂ (Aᴴ * A) := by
  simpa using notMem_spectrum_mul_conjTranspose_self_sq_of_im_ne_zero Aᴴ hz

end GramSpectrum

section Resolvent

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Block Schur resolvent formula.** Off the real axis (`z.im ≠ 0`), the resolvent
`(hermitize A - z • 1)⁻¹` is given blockwise in terms of the two Gram resolvents
`(A * Aᴴ - z ^ 2 • 1)⁻¹` and `(Aᴴ * A - z ^ 2 • 1)⁻¹`. -/
theorem inv_hermitize_sub_smul_one (A : Matrix m n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    (hermitize A - z • 1)⁻¹ =
      fromBlocks
        (z • (A * Aᴴ - z ^ 2 • 1)⁻¹)
        (A * (Aᴴ * A - z ^ 2 • 1)⁻¹)
        (Aᴴ * (A * Aᴴ - z ^ 2 • 1)⁻¹)
        (z • (Aᴴ * A - z ^ 2 • 1)⁻¹) := by
  have hu₁ : IsUnit (A * Aᴴ - z ^ 2 • 1) := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      (spectrum.notMem_iff.1 (notMem_spectrum_mul_conjTranspose_self_sq_of_im_ne_zero A hz)).neg
  have hu₂ : IsUnit (Aᴴ * A - z ^ 2 • 1) := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      (spectrum.notMem_iff.1 (notMem_spectrum_conjTranspose_mul_self_sq_of_im_ne_zero A hz)).neg
  have h1 : (A * Aᴴ - z ^ 2 • 1) * (A * Aᴴ - z ^ 2 • 1)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu₁)
  have h2 : (Aᴴ * A - z ^ 2 • 1) * (Aᴴ * A - z ^ 2 • 1)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu₂)
  refine inv_eq_right_inv ?_
  have hsub : hermitize A - z • 1 = fromBlocks (-z • 1) A Aᴴ (-z • 1) := by
    rw [hermitize_def, ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add]
    simp
  rw [hsub, fromBlocks_multiply]
  have hb11 : (-z • (1 : Matrix m m ℂ)) * (z • (A * Aᴴ - z ^ 2 • 1)⁻¹) +
      A * (Aᴴ * (A * Aᴴ - z ^ 2 • 1)⁻¹) = 1 := by
    calc
      (-z • (1 : Matrix m m ℂ)) * (z • (A * Aᴴ - z ^ 2 • 1)⁻¹) +
          A * (Aᴴ * (A * Aᴴ - z ^ 2 • 1)⁻¹)
        = (A * Aᴴ) * (A * Aᴴ - z ^ 2 • 1)⁻¹ - z ^ 2 • (A * Aᴴ - z ^ 2 • 1)⁻¹ := by
          rw [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
            ← sq, ← Matrix.mul_assoc, add_comm, ← sub_eq_add_neg]
      _ = (A * Aᴴ - z ^ 2 • 1) * (A * Aᴴ - z ^ 2 • 1)⁻¹ := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = 1 := h1
  have hb22 : Aᴴ * (A * (Aᴴ * A - z ^ 2 • 1)⁻¹) +
      (-z • (1 : Matrix n n ℂ)) * (z • (Aᴴ * A - z ^ 2 • 1)⁻¹) = 1 := by
    calc
      Aᴴ * (A * (Aᴴ * A - z ^ 2 • 1)⁻¹) +
          (-z • (1 : Matrix n n ℂ)) * (z • (Aᴴ * A - z ^ 2 • 1)⁻¹)
        = (Aᴴ * A) * (Aᴴ * A - z ^ 2 • 1)⁻¹ - z ^ 2 • (Aᴴ * A - z ^ 2 • 1)⁻¹ := by
          rw [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
            ← sq, ← Matrix.mul_assoc, ← sub_eq_add_neg]
      _ = (Aᴴ * A - z ^ 2 • 1) * (Aᴴ * A - z ^ 2 • 1)⁻¹ := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = 1 := h2
  have hb12 : (-z • (1 : Matrix m m ℂ)) * (A * (Aᴴ * A - z ^ 2 • 1)⁻¹) +
      A * (z • (Aᴴ * A - z ^ 2 • 1)⁻¹) = 0 := by
    rw [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, neg_add_cancel]
  have hb21 : Aᴴ * (z • (A * Aᴴ - z ^ 2 • 1)⁻¹) +
      (-z • (1 : Matrix n n ℂ)) * (Aᴴ * (A * Aᴴ - z ^ 2 • 1)⁻¹) = 0 := by
    rw [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, add_neg_cancel]
  rw [hb11, hb12, hb21, hb22, fromBlocks_one]

/-- Trace of the resolvent of `Matrix.hermitize A` off the real axis in terms of the two Gram
resolvent traces at `z ^ 2`. -/
theorem trace_inv_hermitize_sub_smul_one (A : Matrix m n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    (hermitize A - z • 1)⁻¹.trace =
      z * ((A * Aᴴ - z ^ 2 • 1)⁻¹.trace + (Aᴴ * A - z ^ 2 • 1)⁻¹.trace) := by
  rw [inv_hermitize_sub_smul_one A hz]
  simp [trace, Fintype.sum_sum_type, mul_add, ← Finset.mul_sum]

/-- **Girko Stieltjes transform identity (rectangular form).** For nonempty `m` and `n` and
`z.im ≠ 0`, the resolvent (Stieltjes) transform of `Matrix.hermitize A` at `z` is `z` times the
dimension-weighted average of the Gram resolvent transforms at `z ^ 2`. -/
theorem resolventTransform_spectralMeasure_hermitize [Nonempty m] [Nonempty n]
    (A : Matrix m n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform ((hermitize A).spectralMeasure (isHermitian_hermitize A) : Measure ℝ) z =
      z * (((Fintype.card m : ℂ) / (Fintype.card m + Fintype.card n)) *
          resolventTransform
            ((A * Aᴴ).spectralMeasure (isHermitian_mul_conjTranspose_self A) :
              Measure ℝ) (z ^ 2) +
        ((Fintype.card n : ℂ) / (Fintype.card m + Fintype.card n)) *
          resolventTransform
            ((Aᴴ * A).spectralMeasure (isHermitian_conjTranspose_mul_self A) :
              Measure ℝ) (z ^ 2)) := by
  have hzH := (isHermitian_hermitize A).notMem_spectrum_of_im_ne_zero hz
  rw [resolventTransform_spectralMeasure _ _ hzH,
    resolventTransform_spectralMeasure _ _
      (notMem_spectrum_mul_conjTranspose_self_sq_of_im_ne_zero A hz),
    resolventTransform_spectralMeasure _ _
      (notMem_spectrum_conjTranspose_mul_self_sq_of_im_ne_zero A hz),
    normalizedResolventTrace_def, normalizedResolventTrace_def, normalizedResolventTrace_def,
    trace_inv_hermitize_sub_smul_one A hz, Fintype.card_sum]
  have hm : (Fintype.card m : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := m)).ne'
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := n)).ne'
  have hmn : (Fintype.card m : ℂ) + Fintype.card n ≠ 0 := by
    have : 0 < Fintype.card m + Fintype.card n := Nat.add_pos_left Fintype.card_pos _
    exact_mod_cast this.ne'
  push_cast
  field_simp [hm, hn, hmn]

/-- **Girko Stieltjes transform identity (square specialization).** For a nonempty square complex
matrix `A` and `z.im ≠ 0`, `m_{L_{hermitize A}}(z) = z * m_{L_{Aᴴ * A}}(z ^ 2)`. -/
theorem resolventTransform_spectralMeasure_hermitize_square [Nonempty n]
    (A : Matrix n n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform ((hermitize A).spectralMeasure (isHermitian_hermitize A) : Measure ℝ) z =
      z * resolventTransform
        ((Aᴴ * A).spectralMeasure (isHermitian_conjTranspose_mul_self A) :
          Measure ℝ) (z ^ 2) := by
  rw [resolventTransform_spectralMeasure_hermitize A hz,
    spectralMeasure_eq_of_charpoly_eq (isHermitian_mul_conjTranspose_self A)
      (isHermitian_conjTranspose_mul_self A) (charpoly_mul_comm A Aᴴ)]
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := n)).ne'
  have h2n : (Fintype.card n : ℂ) + Fintype.card n ≠ 0 := by
    have : 0 < Fintype.card n + Fintype.card n := Nat.add_pos_left Fintype.card_pos _
    exact_mod_cast this.ne'
  field_simp [hn, h2n]

end Resolvent

/-! ### Spectral-measure and singular-value pushforwards and limit transfer -/

section SpectralPushforwards

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

private theorem spectralMeasure_fromBlocks_zero [Nonempty m] [Nonempty n]
    (B₁ : Matrix m m 𝕜) (B₂ : Matrix n n 𝕜) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian) :
    ((fromBlocks B₁ 0 0 B₂).spectralMeasure
      (IsHermitian.fromBlocks hB₁ (by simp) hB₂) : Measure ℝ) =
      ((Fintype.card m : ℝ≥0∞) / (Fintype.card m + Fintype.card n)) •
          (B₁.spectralMeasure hB₁ : Measure ℝ) +
        ((Fintype.card n : ℝ≥0∞) / (Fintype.card m + Fintype.card n)) •
          (B₂.spectralMeasure hB₂ : Measure ℝ) := by
  let hB := IsHermitian.fromBlocks hB₁ (by simp : (0 : Matrix m n 𝕜)ᴴ = 0) hB₂
  have hval : (Finset.univ : Finset (m ⊕ n)).val.map hB.eigenvalues =
      (Finset.univ : Finset (m ⊕ n)).val.map (Sum.elim hB₁.eigenvalues hB₂.eigenvalues) := by
    apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
    have hBl : Multiset.map RCLike.ofReal (Multiset.map hB.eigenvalues Finset.univ.val) =
        (fromBlocks B₁ 0 0 B₂).charpoly.roots := by
      rw [Multiset.map_map, hB.roots_charpoly_eq_eigenvalues]
    rw [hBl, charpoly_fromBlocks_zero₁₂,
      Polynomial.roots_mul (mul_ne_zero B₁.charpoly_monic.ne_zero B₂.charpoly_monic.ne_zero),
      hB₁.roots_charpoly_eq_eigenvalues, hB₂.roots_charpoly_eq_eigenvalues,
      ← Finset.univ_disjSum_univ, Finset.val_disjSum]
    simp [Multiset.map_disjSum, Multiset.map_map]
  have hemp : (fromBlocks B₁ 0 0 B₂).spectralMeasure hB =
      empiricalMeasureOfFintype (Sum.elim hB₁.eigenvalues hB₂.eigenvalues) := by
    rw [spectralMeasure_def]
    exact empiricalMeasureOfFintype_eq_of_map_univ_val_eq hval
  rw [hemp, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype, empiricalFiniteMeasure_sumElim]
  have hN : ((Fintype.card m : ℝ≥0) + Fintype.card n) ≠ 0 := by
    have : 0 < Fintype.card m := Fintype.card_pos
    exact_mod_cast (by omega : Fintype.card m + Fintype.card n ≠ 0)
  simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, ENNReal.smul_def,
    ENNReal.coe_div hN, ENNReal.coe_add, ENNReal.coe_natCast, spectralMeasure_def,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype]

/-- Pushing forward the empirical spectral measure of `Matrix.hermitize A` along `x ↦ x ^ 2`
yields the dimension-weighted convex mixture of the two Gram spectral measures `L_{A * Aᴴ}` and
`L_{Aᴴ * A}`. -/
theorem map_sq_spectralMeasure_hermitize [Nonempty m] [Nonempty n] (A : Matrix m n 𝕜) :
    (((hermitize A).spectralMeasure (isHermitian_hermitize A)).map (· ^ 2) : Measure ℝ) =
      ((Fintype.card m : ℝ≥0∞) / (Fintype.card m + Fintype.card n)) •
          ((A * Aᴴ).spectralMeasure (isHermitian_mul_conjTranspose_self A) : Measure ℝ) +
        ((Fintype.card n : ℝ≥0∞) / (Fintype.card m + Fintype.card n)) •
          ((Aᴴ * A).spectralMeasure (isHermitian_conjTranspose_mul_self A) : Measure ℝ) := by
  have hB : (fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A)).IsHermitian :=
    IsHermitian.fromBlocks (isHermitian_mul_conjTranspose_self A) (by simp)
      (isHermitian_conjTranspose_mul_self A)
  rw [map_sq_spectralMeasure,
    spectralMeasure_eq_of_charpoly_eq _ hB (congrArg charpoly (hermitize_sq A)),
    spectralMeasure_fromBlocks_zero]

/-- For a nonempty square matrix `A : Matrix n n 𝕜`, pushing forward the empirical spectral measure
of `Matrix.hermitize A` along `x ↦ x ^ 2` gives the Gram spectral measure of `Aᴴ * A`. -/
theorem map_sq_spectralMeasure_hermitize_square [Nonempty n] (A : Matrix n n 𝕜) :
    ((hermitize A).spectralMeasure (isHermitian_hermitize A)).map (· ^ 2) =
      (Aᴴ * A).spectralMeasure (isHermitian_conjTranspose_mul_self A) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [map_sq_spectralMeasure_hermitize,
    spectralMeasure_eq_of_charpoly_eq (isHermitian_mul_conjTranspose_self A)
      (isHermitian_conjTranspose_mul_self A) (charpoly_mul_comm A Aᴴ),
    ← add_smul]
  have hcard : ((Fintype.card n : ℝ≥0∞) + Fintype.card n) ≠ 0 := by
    have : 0 < Fintype.card n := Fintype.card_pos
    exact_mod_cast (by omega : Fintype.card n + Fintype.card n ≠ 0)
  have htop : ((Fintype.card n : ℝ≥0∞) + Fintype.card n) ≠ ⊤ := by simp
  rw [← ENNReal.add_div, ENNReal.div_self hcard htop, one_smul]

/-- For a nonempty square matrix `A : Matrix n n 𝕜`, pushing forward the empirical spectral measure
of `Matrix.hermitize A` along `abs` gives the empirical singular-value probability measure
`A.singularValueMeasure`. -/
theorem map_abs_spectralMeasure_hermitize_square [Nonempty n] (A : Matrix n n 𝕜) :
    ((hermitize A).spectralMeasure (isHermitian_hermitize A)).map abs =
      A.singularValueMeasure := by
  rw [← map_spectralMeasure_conjTranspose_mul_self_sqrt,
    ← map_sq_spectralMeasure_hermitize_square]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map Real.continuous_sqrt.measurable (by fun_prop)]
  congr 1
  ext x
  exact (Real.sqrt_sq_eq_abs x).symm

end SpectralPushforwards

section LimitTransfer

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If the empirical spectral measures of `Matrix.hermitize (A i)` for a family of nonempty square
matrices `A i` converge weakly along `l` to the standard semicircle law `semicircleReal 0 1`, then
the empirical singular-value measures `(A i).singularValueMeasure` converge weakly along `l` to the
quarter-circle law `quarterCircle`. -/
theorem tendsto_singularValueMeasure_quarterCircle_of_hermitize
    {ι : Type*} {l : Filter ι} {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    (A : ∀ i, Matrix (d i) (d i) 𝕜)
    (h : Tendsto (fun i ↦ (hermitize (A i)).spectralMeasure (isHermitian_hermitize (A i)))
      l (𝓝 (⟨semicircleReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) :
    Tendsto (fun i ↦ (A i).singularValueMeasure)
      l (𝓝 (⟨quarterCircle, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let sc : ProbabilityMeasure ℝ := ⟨semicircleReal 0 1, inferInstance⟩
  let qc : ProbabilityMeasure ℝ := ⟨quarterCircle, inferInstance⟩
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ sc h continuous_abs
  have hqc : sc.map abs = qc := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact quarterCircle_def.symm
  simpa only [map_abs_spectralMeasure_hermitize_square, hqc] using hmap

/-- If the empirical spectral measures of `Matrix.hermitize (A i)` for a family of nonempty square
matrices `A i` converge weakly along `l` to the standard semicircle law `semicircleReal 0 1`, then
the Gram empirical spectral measures of `(A i)ᴴ * A i` converge weakly along `l` to the
Marchenko–Pastur law `marchenkoPastur 1` of aspect ratio `1`. -/
theorem tendsto_spectralMeasure_conjTranspose_mul_self_marchenkoPastur_one_of_hermitize
    {ι : Type*} {l : Filter ι} {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    (A : ∀ i, Matrix (d i) (d i) 𝕜)
    (h : Tendsto (fun i ↦ (hermitize (A i)).spectralMeasure (isHermitian_hermitize (A i)))
      l (𝓝 (⟨semicircleReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) :
    Tendsto (fun i ↦ ((A i)ᴴ * A i).spectralMeasure
      (isHermitian_conjTranspose_mul_self (A i)))
      l (𝓝 (⟨marchenkoPastur 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let qc : ProbabilityMeasure ℝ := ⟨quarterCircle, inferInstance⟩
  let mp : ProbabilityMeasure ℝ := ⟨marchenkoPastur 1, inferInstance⟩
  have hqc := tendsto_singularValueMeasure_quarterCircle_of_hermitize A h
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ qc hqc
    (by fun_prop : Continuous (· ^ 2))
  have hmp : qc.map (· ^ 2) = mp := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact map_sq_quarterCircle
  simpa only [map_singularValueMeasure_sq, hmp] using hmap

end LimitTransfer

end PaperLib.Matrix
