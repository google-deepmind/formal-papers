/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Frobenius Moore Matrices, Moore Determinants, and Hyperplane-Product Factorization

Let $F$ be a finite field of cardinality $q := \lvert F \rvert$ and let $R$ be a commutative
$F$-algebra. Given $x = (x_0, \dots, x_{n-1}) \in R^n$, the $q$-Frobenius Moore matrix is
$\mathrm{M}_{q, n}(x) = (x_j^{q^i})_{0 \le i, j < n}$, with determinant
$\Delta_{q, n}(x) = \det(\mathrm{M}_{q, n}(x))$. Evaluating at the coordinate variables of
$F[X_0, \dots, X_{n-1}]$ defines the universal Moore determinant polynomial $L_{F, n}$.

This module establishes:
1. The linear column-substitution actions of $\mathrm{GL}_n(R)$ and $\mathrm{SL}_n(R)$ on
   `MvPolynomial (Fin n) R`.
2. Column equivariance $\mathrm{M}_{q, n}(x \cdot A) = \mathrm{M}_{q, n}(x) \cdot A$ and
   determinant semi-invariance $\Delta_{q, n}(x \cdot A) = \det(A)\,\Delta_{q, n}(x)$, yielding
   $\sigma \cdot L_{F, n} = \det(\sigma)\,L_{F, n}$, $\mathrm{SL}_n(F)$-invariance of $L_{F, n}$,
   and $\mathrm{GL}_n(F)$-invariance of $L_{F, n}^{q - 1}$.
3. E. H. Moore's 1896 hyperplane-product identity
   $L_{F, n} = \prod_{k=0}^{n-1} \prod_{v \in F^k} (X_k + \sum_{j < k} v_j X_j)$, nonvanishing
   $L_{F, n} \neq 0$, homogeneity of total degree $\sum_{i=0}^{n-1} q^i$, and the concrete
   characteristic-$2$ evaluation $L_{\mathbb{F}_2, 2} = X_0 X_1^2 + X_0^2 X_1$.

## Main declarations

* `MvPolynomial.generalLinearAlgHom`, `MvPolynomial.instMulSemiringActionGeneralLinearGroup`,
  `MvPolynomial.instSMulCommClassGeneralLinearGroup`,
  `MvPolynomial.instMulSemiringActionSpecialLinearGroup`,
  `MvPolynomial.instSMulCommClassSpecialLinearGroup`,
  `MvPolynomial.faithfulSMul_generalLinearGroup`,
  `MvPolynomial.faithfulSMul_specialLinearGroup`: linear substitution actions of
  $\mathrm{GL}_n(R)$ and $\mathrm{SL}_n(R)$ on `MvPolynomial (Fin n) R`.
* `Matrix.frobeniusMooreMatrix`, `Matrix.frobeniusMooreDet`, `Matrix.frobeniusMooreMatrix_mul`,
  `Matrix.frobeniusMooreDet_mul`: Frobenius Moore matrices, Moore determinants, and matrix
  semi-invariance.
* `MvPolynomial.mooreDetPoly`, `MvPolynomial.generalLinearGroup_smul_mooreDetPoly`,
  `MvPolynomial.specialLinearGroup_smul_mooreDetPoly`,
  `MvPolynomial.mooreDetPoly_mem_specialLinear_fixedPoints`,
  `MvPolynomial.generalLinearGroup_smul_mooreDetPoly_pow`,
  `MvPolynomial.mooreDetPoly_pow_mem_generalLinear_fixedPoints`: universal Moore determinant
  polynomial and its $\mathrm{GL}_n(F)$ / $\mathrm{SL}_n(F)$ semi-invariance.
* `MvPolynomial.linearIndependent_fin_X`, `MvPolynomial.mooreDetPoly_eq_prod`,
  `MvPolynomial.mooreDetPoly_ne_zero`, `MvPolynomial.isHomogeneous_mooreDetPoly`,
  `MvPolynomial.mooreDetPoly_zmod_two_two`: Moore's root-product factorization, nonvanishing,
  homogeneity, and $\mathbb{F}_2[X_0, X_1]$ evaluation.

## References

* Nguyen Thai Hoa, Pham Thi Kim Minh, Nguyen Sum, *On the action of the Steenrod-Milnor
  operations on the invariants of the general linear groups*, arXiv:1710.05326 (2017) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Linear Substitution Actions and Frobenius Moore Matrices -/

namespace MvPolynomial

section Action
variable {n : ℕ} {R : Type*} [CommRing R]

/-- The $R$-algebra endomorphism of `MvPolynomial (Fin n) R` induced by linear column substitution
along $\sigma \in \mathrm{GL}_n(R)$, sending $X_j \mapsto \sum_{k=0}^{n-1} \sigma_{k, j} X_k$. -/
noncomputable def generalLinearAlgHom (σ : Matrix.GeneralLinearGroup (Fin n) R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun j : Fin n ↦ ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) R) k j • X k

/-- Explicit unfolding of `MvPolynomial.generalLinearAlgHom` via `MvPolynomial.aeval`. -/
theorem generalLinearAlgHom_def (σ : Matrix.GeneralLinearGroup (Fin n) R) :
    generalLinearAlgHom σ =
      aeval fun j : Fin n ↦ ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) R) k j • X k := rfl

/-- Evaluation of `MvPolynomial.generalLinearAlgHom` on a coordinate variable `X j`. -/
@[simp, grind =] theorem generalLinearAlgHom_X (σ : Matrix.GeneralLinearGroup (Fin n) R)
    (j : Fin n) :
    generalLinearAlgHom σ (X j) = ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) R) k j • X k := by
  simp [generalLinearAlgHom]

/-- `MvPolynomial.generalLinearAlgHom` fixes scalar constants `C r`. -/
@[grind =] theorem generalLinearAlgHom_C (σ : Matrix.GeneralLinearGroup (Fin n) R) (r : R) :
    generalLinearAlgHom σ (C r) = C r := by simp [generalLinearAlgHom]

/-- The identity matrix in $\mathrm{GL}_n(R)$ induces the identity $R$-algebra endomorphism on
`MvPolynomial (Fin n) R`. -/
@[simp] theorem generalLinearAlgHom_one :
    generalLinearAlgHom (1 : Matrix.GeneralLinearGroup (Fin n) R) = AlgHom.id R _ := by
  apply algHom_ext; intro j; simp [Matrix.one_apply]

/-- Composition law $\Phi(\sigma \tau) = \Phi(\sigma) \circ \Phi(\tau)$ for linear column
substitution on `MvPolynomial (Fin n) R`. -/
theorem generalLinearAlgHom_mul (σ τ : Matrix.GeneralLinearGroup (Fin n) R) :
    generalLinearAlgHom (σ * τ) = (generalLinearAlgHom σ).comp (generalLinearAlgHom τ) := by
  apply algHom_ext; intro j
  simp only [generalLinearAlgHom_X, AlgHom.comp_apply, map_sum, map_smul,
    Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- Linear substitution action of $\mathrm{GL}_n(R)$ on `MvPolynomial (Fin n) R` by $R$-algebra
automorphisms sending $X_j \mapsto \sum_k \sigma_{k, j} X_k$. -/
noncomputable instance instMulSemiringActionGeneralLinearGroup :
    MulSemiringAction (Matrix.GeneralLinearGroup (Fin n) R) (MvPolynomial (Fin n) R) where
  smul σ P := generalLinearAlgHom σ P
  one_smul P := DFunLike.congr_fun generalLinearAlgHom_one P
  mul_smul σ τ P := DFunLike.congr_fun (generalLinearAlgHom_mul σ τ) P
  smul_zero σ := map_zero (generalLinearAlgHom σ)
  smul_add σ := map_add (generalLinearAlgHom σ)
  smul_one σ := map_one (generalLinearAlgHom σ)
  smul_mul σ := map_mul (generalLinearAlgHom σ)

/-- Explicit unfolding of the $\mathrm{GL}_n(R)$-action on `MvPolynomial (Fin n) R`. -/
theorem generalLinearGroup_smul_def (σ : Matrix.GeneralLinearGroup (Fin n) R)
    (P : MvPolynomial (Fin n) R) : σ • P = generalLinearAlgHom σ P := rfl

/-- Action of $\sigma \in \mathrm{GL}_n(R)$ on a coordinate variable `X j`. -/
@[simp, grind =] theorem generalLinearGroup_smul_X (σ : Matrix.GeneralLinearGroup (Fin n) R)
    (j : Fin n) : σ • (X j : MvPolynomial (Fin n) R) =
      ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) R) k j • X k := generalLinearAlgHom_X σ j

/-- Action of $\sigma \in \mathrm{GL}_n(R)$ fixes scalar constants `C r`. -/
@[simp, grind =] theorem generalLinearGroup_smul_C (σ : Matrix.GeneralLinearGroup (Fin n) R)
    (r : R) : σ • (C r : MvPolynomial (Fin n) R) = C r := generalLinearAlgHom_C σ r

/-- The linear substitution action of $\mathrm{GL}_n(R)$ on `MvPolynomial (Fin n) R` commutes with
$R$-scalar multiplication. -/
instance instSMulCommClassGeneralLinearGroup :
    SMulCommClass (Matrix.GeneralLinearGroup (Fin n) R) R (MvPolynomial (Fin n) R) where
  smul_comm σ r P := map_smul (generalLinearAlgHom σ) r P

/-- Restricted linear substitution action of $\mathrm{SL}_n(R)$ on `MvPolynomial (Fin n) R` via
`Matrix.SpecialLinearGroup.toGL`. -/
noncomputable instance instMulSemiringActionSpecialLinearGroup :
    MulSemiringAction (Matrix.SpecialLinearGroup (Fin n) R) (MvPolynomial (Fin n) R) :=
  MulSemiringAction.compHom (MvPolynomial (Fin n) R) Matrix.SpecialLinearGroup.toGL

/-- Explicit unfolding of the $\mathrm{SL}_n(R)$-action on `MvPolynomial (Fin n) R`. -/
theorem specialLinearGroup_smul_def (σ : Matrix.SpecialLinearGroup (Fin n) R)
    (P : MvPolynomial (Fin n) R) : σ • P = (σ : Matrix.GeneralLinearGroup (Fin n) R) • P := rfl

/-- Action of $\sigma \in \mathrm{SL}_n(R)$ on a coordinate variable `X j`. -/
@[simp, grind =] theorem specialLinearGroup_smul_X (σ : Matrix.SpecialLinearGroup (Fin n) R)
    (j : Fin n) : σ • (X j : MvPolynomial (Fin n) R) =
      ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) R) k j • X k :=
  generalLinearGroup_smul_X (σ : Matrix.GeneralLinearGroup (Fin n) R) j

/-- Action of $\sigma \in \mathrm{SL}_n(R)$ fixes scalar constants `C r`. -/
@[simp, grind =] theorem specialLinearGroup_smul_C (σ : Matrix.SpecialLinearGroup (Fin n) R)
    (r : R) : σ • (C r : MvPolynomial (Fin n) R) = C r :=
  generalLinearGroup_smul_C (σ : Matrix.GeneralLinearGroup (Fin n) R) r

/-- The linear substitution action of $\mathrm{SL}_n(R)$ on `MvPolynomial (Fin n) R` commutes with
$R$-scalar multiplication. -/
instance instSMulCommClassSpecialLinearGroup :
    SMulCommClass (Matrix.SpecialLinearGroup (Fin n) R) R (MvPolynomial (Fin n) R) where
  smul_comm σ r P := smul_comm (σ : Matrix.GeneralLinearGroup (Fin n) R) r P

/-- The linear substitution action of $\mathrm{GL}_n(F)$ on $F[X_0, \dots, X_{n-1}]$ is faithful. -/
theorem faithfulSMul_generalLinearGroup (F : Type*) [Field F] (n : ℕ) :
    FaithfulSMul (Matrix.GeneralLinearGroup (Fin n) F) (MvPolynomial (Fin n) F) where
  eq_of_smul_eq_smul h := by
    classical
    ext k j; have hj := congrArg (eval (Pi.single k (1 : F))) (h (X j))
    have hev_smul : ∀ σ : Matrix.GeneralLinearGroup (Fin n) F,
        eval (Pi.single k (1 : F)) (σ • (X j : MvPolynomial (Fin n) F)) =
          (σ : Matrix (Fin n) (Fin n) F) k j := fun σ ↦ by
      rw [generalLinearGroup_smul_X, map_sum, Finset.sum_eq_single k]
      · simp [Algebra.smul_def]
      · intro l _ hne; simp [Algebra.smul_def, Pi.single_eq_of_ne hne]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    rwa [hev_smul, hev_smul] at hj

/-- The linear substitution action of $\mathrm{SL}_n(F)$ on $F[X_0, \dots, X_{n-1}]$ is faithful. -/
theorem faithfulSMul_specialLinearGroup (F : Type*) [Field F] (n : ℕ) :
    FaithfulSMul (Matrix.SpecialLinearGroup (Fin n) F) (MvPolynomial (Fin n) F) where
  eq_of_smul_eq_smul h := by
    have := faithfulSMul_generalLinearGroup F n
    exact Matrix.SpecialLinearGroup.toGL_injective (eq_of_smul_eq_smul h)

end Action
end MvPolynomial

namespace Matrix

/-- The $q$-Frobenius Moore matrix $\mathrm{M}_{q, n}(x) = (x_j^{q^i})_{0 \le i, j < n}$. -/
def frobeniusMooreMatrix (q : ℕ) {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun (i j : Fin n) ↦ x j ^ (q ^ (i : ℕ))

/-- Explicit unfolding of `Matrix.frobeniusMooreMatrix`. -/
theorem frobeniusMooreMatrix_def (q : ℕ) {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) :
    frobeniusMooreMatrix q x = Matrix.of fun (i j : Fin n) ↦ x j ^ (q ^ (i : ℕ)) := rfl

/-- Entry formula `(frobeniusMooreMatrix q x) i j = x j ^ (q ^ (i : ℕ))`. -/
@[simp, grind =] theorem frobeniusMooreMatrix_apply (q : ℕ) {n : ℕ} {R : Type*} [Semiring R]
    (x : Fin n → R) (i j : Fin n) : frobeniusMooreMatrix q x i j = x j ^ (q ^ (i : ℕ)) := rfl

/-- The Moore determinant $\Delta_{q, n}(x) = \det(\mathrm{M}_{q, n}(x))$. -/
def frobeniusMooreDet (q : ℕ) {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) : R :=
  (frobeniusMooreMatrix q x).det

/-- Explicit unfolding of `Matrix.frobeniusMooreDet`. -/
theorem frobeniusMooreDet_def (q : ℕ) {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    frobeniusMooreDet q x = (frobeniusMooreMatrix q x).det := rfl

section Equivariance
variable {F R : Type*} [Field F] [Fintype F] [CommRing R] [Algebra F R] {n : ℕ}

/-- Column equivariance of the $|F|$-Frobenius Moore matrix over any commutative $F$-algebra $R$:
$\mathrm{M}_{|F|, n}(x \cdot A) = \mathrm{M}_{|F|, n}(x) \cdot A$. -/
theorem frobeniusMooreMatrix_mul (A : Matrix (Fin n) (Fin n) F) (x : Fin n → R) :
    frobeniusMooreMatrix (Fintype.card F) (fun j ↦ ∑ k : Fin n, algebraMap F R (A k j) * x k) =
      frobeniusMooreMatrix (Fintype.card F) x * A.map (algebraMap F R) := by
  ext i j; rw [frobeniusMooreMatrix_apply, Matrix.mul_apply]
  have hpow : (∑ k : Fin n, algebraMap F R (A k j) * x k) ^ (Fintype.card F ^ (i : ℕ)) =
      (FiniteField.frobeniusAlgHom F R ^ (i : ℕ)) (∑ k : Fin n, A k j • x k) := by
    rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]
    simp [Algebra.smul_def]
  rw [hpow, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card,
    Algebra.smul_def, Matrix.map_apply, frobeniusMooreMatrix_apply, mul_comm]

/-- Determinant semi-invariance of the Moore determinant over any commutative $F$-algebra $R$:
$\Delta_{|F|, n}(x \cdot A) = \det(A) \cdot \Delta_{|F|, n}(x)$. -/
theorem frobeniusMooreDet_mul (A : Matrix (Fin n) (Fin n) F) (x : Fin n → R) :
    frobeniusMooreDet (Fintype.card F) (fun j ↦ ∑ k : Fin n, algebraMap F R (A k j) * x k) =
      A.det • frobeniusMooreDet (Fintype.card F) x := by
  rw [frobeniusMooreDet_def, frobeniusMooreMatrix_mul, Matrix.det_mul,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, Algebra.smul_def, mul_comm, frobeniusMooreDet_def]

end Equivariance
end Matrix

namespace MvPolynomial

section Defs
variable (F : Type*) [Field F] [Fintype F] (n : ℕ)

/-- The universal Moore determinant polynomial
$L_{F, n} = \Delta_{|F|, n}(X_0, \dots, X_{n-1}) \in F[X_0, \dots, X_{n-1}]$. -/
noncomputable def mooreDetPoly : MvPolynomial (Fin n) F :=
  Matrix.frobeniusMooreDet (Fintype.card F) MvPolynomial.X

/-- Explicit unfolding of `MvPolynomial.mooreDetPoly`. -/
theorem mooreDetPoly_def :
    mooreDetPoly F n = Matrix.frobeniusMooreDet (Fintype.card F) MvPolynomial.X := rfl

end Defs

section MooreFactorizationAndEquivariance

section SemiInvariance

private lemma map_frobeniusMooreDet {R S : Type*} [CommRing R] [CommRing S] {Hom : Type*}
    [FunLike Hom R S] [RingHomClass Hom R S] {n : ℕ} (φ : Hom) (q : ℕ) (x : Fin n → R) :
    φ (Matrix.frobeniusMooreDet q x) = Matrix.frobeniusMooreDet q (fun j ↦ φ (x j)) := by
  rw [Matrix.frobeniusMooreDet_def, Matrix.frobeniusMooreDet_def]
  refine (RingHom.map_det (φ : R →+* S) (Matrix.frobeniusMooreMatrix q x)).trans ?_
  congr 1; ext i j; simp

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Under linear substitution by $\sigma \in \mathrm{GL}_n(F)$, the universal Moore determinant
polynomial scales by $\det(\sigma)$: $\sigma \cdot L_{F, n} = \det(\sigma) L_{F, n}$. -/
theorem generalLinearGroup_smul_mooreDetPoly (σ : Matrix.GeneralLinearGroup (Fin n) F) :
    σ • mooreDetPoly F n = (Matrix.GeneralLinearGroup.det σ : F) • mooreDetPoly F n := by
  rw [generalLinearGroup_smul_def, mooreDetPoly_def, map_frobeniusMooreDet (generalLinearAlgHom σ)]
  have hX : (fun j : Fin n ↦ generalLinearAlgHom σ (X j)) = fun j : Fin n ↦
      ∑ k : Fin n, algebraMap F (MvPolynomial (Fin n) F) ((σ : Matrix _ _ F) k j) * X k := by
    ext j; simp [Algebra.smul_def]
  rw [hX, Matrix.frobeniusMooreDet_mul, Matrix.GeneralLinearGroup.val_det_apply]

/-- The universal Moore determinant polynomial $L_{F, n}$ is invariant under $\mathrm{SL}_n(F)$. -/
theorem specialLinearGroup_smul_mooreDetPoly (σ : Matrix.SpecialLinearGroup (Fin n) F) :
    σ • mooreDetPoly F n = mooreDetPoly F n := by
  rw [specialLinearGroup_smul_def, generalLinearGroup_smul_mooreDetPoly,
    Matrix.SpecialLinearGroup.coeToGL_det, Units.val_one, one_smul]

/-- Membership of `MvPolynomial.mooreDetPoly` in the $\mathrm{SL}_n(F)$-invariant subalgebra. -/
theorem mooreDetPoly_mem_specialLinear_fixedPoints :
    mooreDetPoly F n ∈
      FixedPoints.subalgebra F (MvPolynomial (Fin n) F) (Matrix.SpecialLinearGroup (Fin n) F) :=
  fun σ ↦ specialLinearGroup_smul_mooreDetPoly σ

/-- Raising $L_{F, n}$ to the $(|F| - 1)$-st power yields a $\mathrm{GL}_n(F)$-invariant
polynomial. -/
theorem generalLinearGroup_smul_mooreDetPoly_pow (σ : Matrix.GeneralLinearGroup (Fin n) F) :
    σ • (mooreDetPoly F n ^ (Fintype.card F - 1)) = mooreDetPoly F n ^ (Fintype.card F - 1) := by
  rw [smul_pow', generalLinearGroup_smul_mooreDetPoly, smul_pow,
    FiniteField.pow_card_sub_one_eq_one _ (Units.ne_zero _), one_smul]

/-- Membership of $L_{F, n}^{|F| - 1}$ in the $\mathrm{GL}_n(F)$-invariant subalgebra. -/
theorem mooreDetPoly_pow_mem_generalLinear_fixedPoints :
    mooreDetPoly F n ^ (Fintype.card F - 1) ∈
      FixedPoints.subalgebra F (MvPolynomial (Fin n) F) (Matrix.GeneralLinearGroup (Fin n) F) :=
  fun σ ↦ generalLinearGroup_smul_mooreDetPoly_pow σ

end SemiInvariance

section MooreFactorization

private noncomputable def finLastPolyEquiv (F : Type*) [Field F] (k : ℕ) :
    MvPolynomial (Fin (k + 1)) F ≃ₐ[F] Polynomial (MvPolynomial (Fin k) F) :=
  (renameEquiv F finSuccEquivLast).trans (optionEquivLeft F (Fin k))

private lemma finLastPolyEquiv_X_castSucc {F : Type*} [Field F] (k : ℕ) (j : Fin k) :
    finLastPolyEquiv F k (X j.castSucc) = Polynomial.C (X j) := by simp [finLastPolyEquiv]

private lemma finLastPolyEquiv_X_last {F : Type*} [Field F] (k : ℕ) :
    finLastPolyEquiv F k (X (Fin.last k)) = Polynomial.X := by simp [finLastPolyEquiv]

/-- The coordinate variables `X : Fin n → MvPolynomial (Fin n) F` are `F`-linearly independent. -/
theorem linearIndependent_fin_X {F : Type*} [Field F] (n : ℕ) :
    LinearIndependent F (X : Fin n → MvPolynomial (Fin n) F) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro v hv j
  have hev := congrArg (eval (Pi.single j (1 : F))) hv
  rw [map_sum, map_zero, Finset.sum_eq_single j] at hev
  · simpa [Algebra.smul_def] using hev
  · intro l _ hne; simp [Algebra.smul_def, Pi.single_eq_of_ne hne]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))

private lemma linearForm_add_ne_zero {F : Type*} [Field F] {n : ℕ} (k : Fin n) (v : Fin k → F) :
    (X k + ∑ j : Fin k, v j • X (Fin.castLT j (j.is_lt.trans k.is_lt)) :
      MvPolynomial (Fin n) F) ≠ 0 := by
  classical
  intro h; have hev := congrArg (eval (Pi.single k (1 : F))) h
  rw [map_add, eval_X, Pi.single_eq_same, map_sum, map_zero, Finset.sum_eq_zero, add_zero] at hev
  · exact one_ne_zero hev
  · intro j _
    have hne : Fin.castLT j (j.is_lt.trans k.is_lt) ≠ k := fun hk ↦
      j.is_lt.ne (congrArg Fin.val hk)
    simp [Algebra.smul_def, Pi.single_eq_of_ne hne]

private lemma finLastPolyEquiv_mooreDetPoly_laplace {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    finLastPolyEquiv F k (mooreDetPoly F (k + 1)) =
      ∑ i : Fin (k + 1),
        Polynomial.C ((-1) ^ ((i : ℕ) + k) *
          ((Matrix.frobeniusMooreMatrix (Fintype.card F) (fun j : Fin (k + 1) ↦
            if h : (j : ℕ) < k then X ⟨j, h⟩ else 0)).submatrix
              i.succAbove (Fin.last k).succAbove).det) *
        Polynomial.X ^ (Fintype.card F ^ (i : ℕ)) := by
  set q := Fintype.card F
  have hdet := Matrix.det_succ_column
    (Matrix.frobeniusMooreMatrix q (X : Fin (k + 1) → MvPolynomial (Fin (k + 1)) F)) (Fin.last k)
  change finLastPolyEquiv F k (Matrix.frobeniusMooreMatrix q X).det = _
  rw [hdet, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, Matrix.frobeniusMooreMatrix_apply, map_pow, map_pow,
    finLastPolyEquiv_X_last]
  have hsign : (finLastPolyEquiv F k (-1)) ^ (i + Fin.last k : ℕ) =
      Polynomial.C ((-1 : MvPolynomial (Fin k) F) ^ ((i : ℕ) + k)) := by simp [Fin.val_last]
  have hsub : finLastPolyEquiv F k
      (((Matrix.frobeniusMooreMatrix q (X : Fin (k + 1) → MvPolynomial (Fin (k + 1)) F)).submatrix
        i.succAbove (Fin.last k).succAbove).det) =
      Polynomial.C (((Matrix.frobeniusMooreMatrix q (fun j : Fin (k + 1) ↦
        if h : (j : ℕ) < k then X ⟨j, h⟩ else (0 : MvPolynomial (Fin k) F))).submatrix
        i.succAbove (Fin.last k).succAbove).det) := by
    refine (RingHom.map_det (finLastPolyEquiv F k).toRingEquiv.toRingHom _).trans
      ((congrArg Matrix.det (Matrix.ext fun r c ↦ ?_)).trans
        (RingHom.map_det (Polynomial.C : MvPolynomial (Fin k) F →+* _) _).symm)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.frobeniusMooreMatrix_apply, Fin.succAbove_last]
    have hlt : (c.castSucc : ℕ) < k := c.is_lt
    rw [dite_eq_left hlt]
    change finLastPolyEquiv F k (X c.castSucc ^ (q ^ (i.succAbove r : ℕ))) =
      Polynomial.C (X c ^ (q ^ (i.succAbove r : ℕ)))
    rw [map_pow, finLastPolyEquiv_X_castSucc, Polynomial.C_pow]
  rw [hsign, hsub, Polynomial.C_mul]; ring

private lemma finLastPolyEquiv_mooreDetPoly_eval_neg_sum {F : Type*} [Field F] [Fintype F] (k : ℕ)
    (v : Fin k → F) :
    (finLastPolyEquiv F k (mooreDetPoly F (k + 1))).eval (-∑ j : Fin k, v j • X j) = 0 := by
  set q := Fintype.card F
  let ev : Polynomial (MvPolynomial (Fin k) F) →ₐ[F] MvPolynomial (Fin k) F :=
    (Polynomial.aeval (-∑ j : Fin k, v j • X j)).restrictScalars F
  let ev_snoc : MvPolynomial (Fin (k + 1)) F →ₐ[F] MvPolynomial (Fin k) F :=
    aeval (Fin.snoc (X : Fin k → MvPolynomial (Fin k) F) (-∑ j : Fin k, v j • X j))
  have hcomp : ev.comp (finLastPolyEquiv F k).toAlgHom = ev_snoc := by
    apply algHom_ext; intro i
    exact Fin.lastCases (by simp [ev, ev_snoc, finLastPolyEquiv_X_last])
      (fun j ↦ by simp [ev, ev_snoc, finLastPolyEquiv_X_castSucc]) i
  change (ev.comp (finLastPolyEquiv F k).toAlgHom) (mooreDetPoly F (k + 1)) = 0
  rw [hcomp, mooreDetPoly_def, map_frobeniusMooreDet ev_snoc, Matrix.frobeniusMooreDet_def]
  let M := Matrix.frobeniusMooreMatrix q fun j : Fin (k + 1) ↦ ev_snoc (X j)
  refine Matrix.det_eq_zero_of_not_linearIndependent_cols (Fintype.not_linearIndependent_iff.mpr ?_)
  let g : Fin (k + 1) → MvPolynomial (Fin k) F :=
    Fin.snoc (fun l : Fin k ↦ algebraMap F (MvPolynomial (Fin k) F) (v l)) 1
  refine ⟨g, funext fun i ↦ ?_, ⟨Fin.last k, by simp [g]⟩⟩
  rw [Pi.zero_apply, Finset.sum_apply, Fin.sum_univ_castSucc]
  have hlast : (g (Fin.last k) • M.col (Fin.last k)) i = M i (Fin.last k) := by simp [g]
  have hsum_tr : (∑ x : Fin k, (g x.castSucc • M.col x.castSucc) i) =
      ∑ l : Fin k, v l • M i l.castSucc :=
    Finset.sum_congr rfl fun l _ ↦ by simp [g, Algebra.smul_def]
  rw [hlast, hsum_tr, add_comm]
  simp only [M, ev_snoc, Matrix.frobeniusMooreMatrix_apply, aeval_X, Fin.snoc_last,
    Fin.snoc_castSucc]
  have hcol : (-∑ j : Fin k, v j • (X j : MvPolynomial (Fin k) F)) ^ (q ^ (i : ℕ)) =
      -∑ l : Fin k, v l • (X l : MvPolynomial (Fin k) F) ^ (q ^ (i : ℕ)) := by
    rw [show q = Nat.card F from Nat.card_eq_fintype_card.symm,
      ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F (MvPolynomial (Fin k) F) (i : ℕ),
      map_neg, map_sum]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [map_smul, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]
  rw [hcol, neg_add_cancel]

/-- Recursive column step for `MvPolynomial.mooreDetPoly` from `k` to `k + 1` variables. -/
theorem mooreDetPoly_succ_eq {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    mooreDetPoly F (k + 1) =
      rename Fin.castSucc (mooreDetPoly F k) *
        ∏ v : Fin k → F, (X (Fin.last k) + ∑ j : Fin k, v j • X j.castSucc) := by
  classical
  set q := Fintype.card F
  apply (finLastPolyEquiv F k).injective
  let P := finLastPolyEquiv F k (mooreDetPoly F (k + 1))
  let H : Polynomial (MvPolynomial (Fin k) F) :=
    ∏ v : Fin k → F, (Polynomial.X - Polynomial.C (-∑ j : Fin k, v j • X j))
  have hQ_rhs : finLastPolyEquiv F k
      (rename Fin.castSucc (mooreDetPoly F k) *
        ∏ v : Fin k → F, (X (Fin.last k) + ∑ j : Fin k, v j • X j.castSucc)) =
      Polynomial.C (mooreDetPoly F k) * H := by
    rw [map_mul, map_prod]; congr 1
    · have hren : (finLastPolyEquiv F k).toAlgHom.comp (rename Fin.castSucc) =
          IsScalarTower.toAlgHom F (MvPolynomial (Fin k) F) _ := by
        apply algHom_ext; intro j; simp [finLastPolyEquiv_X_castSucc, Polynomial.algebraMap_eq]
      exact DFunLike.congr_fun hren (mooreDetPoly F k)
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [map_add, finLastPolyEquiv_X_last, map_sum, Polynomial.C_neg, sub_neg_eq_add, map_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, finLastPolyEquiv_X_castSucc, Polynomial.smul_C]
  rw [hQ_rhs]
  have hP_lap : P = _ := finLastPolyEquiv_mooreDetPoly_laplace k
  have hcoeff_gt : ∀ m, q ^ k < m → P.coeff m = 0 := fun m hm ↦ by
    rw [hP_lap, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right ((Nat.pow_le_pow_right Fintype.card_pos (Fin.is_le i)).trans_lt hm).ne',
        mul_zero]
  have hcoeff_qk : P.coeff (q ^ k) = mooreDetPoly F k := by
    rw [hP_lap, Polynomial.finsetSum_coeff, Finset.sum_eq_single (Fin.last k)]
    · rw [Polynomial.coeff_C_mul, Fin.val_last, Polynomial.coeff_X_pow_self, mul_one,
        show (-1 : MvPolynomial (Fin k) F) ^ (k + k) = 1 by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow],
        one_mul, mooreDetPoly_def, Matrix.frobeniusMooreDet_def]
      congr 1; ext r c; simp [Fin.succAbove_last, c.is_lt]
    · intro i _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (Nat.pow_lt_pow_right Fintype.one_lt_card (Fin.val_lt_last hne)).ne',
        mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hH_mon : H.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hH_deg : H.natDegree = q ^ k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    have h1 : (∑ v : Fin k → F, (Polynomial.X -
        Polynomial.C (-∑ j : Fin k, v j • X j : MvPolynomial (Fin k) F)).natDegree) =
        ∑ _v : Fin k → F, 1 := Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _
    rw [h1]; simp [q]
  have hinj_node : Set.InjOn (fun v : Fin k → F ↦ (-∑ j : Fin k, v j • X j : MvPolynomial _ F))
      (Finset.univ : Finset (Fin k → F)) := fun v₁ _ v₂ _ hv ↦ funext fun j ↦ sub_eq_zero.mp <|
    Fintype.linearIndependent_iff.mp (linearIndependent_fin_X (F := F) k) (v₁ - v₂)
      (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr (neg_inj.mp hv)) j
  refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq Finset.univ hinj_node ?_ fun v _ ↦ ?_
  · rw [Finset.card_univ, show Fintype.card (Fin k → F) = q ^ k by simp [q],
      Polynomial.degree_lt_iff_coeff_zero]
    intro m hm; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [hcoeff_qk, ← hH_deg, Polynomial.coeff_natDegree, hH_mon.leadingCoeff, mul_one, sub_self]
    · rw [hcoeff_gt m hgt,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hH_deg ▸ hgt), mul_zero, sub_self]
  · rw [finLastPolyEquiv_mooreDetPoly_eval_neg_sum k v, Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

variable (F : Type*) [Field F] [Fintype F] (n : ℕ)

/-- **Moore's root-product identity**: over a finite field $F$, the universal Moore determinant
polynomial factors into the product of all monic linear forms over $F^k$ ($0 \le k < n$):
$L_{F, n} = \prod_{k=0}^{n-1} \prod_{v \in F^k} (X_k + \sum_{j=0}^{k-1} v_j X_j)$. -/
theorem mooreDetPoly_eq_prod :
    mooreDetPoly F n =
      ∏ k : Fin n, ∏ v : Fin k → F,
        (X k + ∑ j : Fin k, v j • X (Fin.castLT j (j.is_lt.trans k.is_lt))) := by
  induction n with
  | zero => simp [mooreDetPoly_def, Matrix.frobeniusMooreDet_def]
  | succ k ih =>
    rw [mooreDetPoly_succ_eq k, ih, Fin.prod_univ_castSucc]; congr 1
    rw [map_prod]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [map_prod]; refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [map_add, rename_X, map_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, rename_X]; rfl

/-- In $F[X_0, \dots, X_{n-1}]$, the universal Moore determinant polynomial $L_{F, n}$ is
nonzero. -/
theorem mooreDetPoly_ne_zero : mooreDetPoly F n ≠ 0 := by
  rw [mooreDetPoly_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ linearForm_add_ne_zero k v

/-- In $F[X_0, \dots, X_{n-1}]$, the universal Moore determinant polynomial $L_{F, n}$ is
homogeneous of total degree $\sum_{i=0}^{n-1} |F|^i$. -/
theorem isHomogeneous_mooreDetPoly :
    IsHomogeneous (mooreDetPoly F n) (∑ i : Fin n, Fintype.card F ^ (i : ℕ)) := by
  rw [mooreDetPoly_eq_prod, show ∑ i : Fin n, Fintype.card F ^ (i : ℕ) =
    ∑ k : Fin n, ∑ _v : Fin k → F, 1 from Finset.sum_congr rfl fun _ _ ↦ by simp]
  refine IsHomogeneous.prod _ _ _ fun k _ ↦ IsHomogeneous.prod _ _ _ fun v _ ↦ ?_
  refine (isHomogeneous_X F k).add (IsHomogeneous.sum _ _ _ fun j _ ↦ ?_)
  rw [Algebra.smul_def, algebraMap_eq]; exact isHomogeneous_C_mul_X (v j) _

end MooreFactorization

/-- Concrete `[Nontrivial]` evaluation of the universal Moore determinant polynomial over
$\mathbb{F}_2$ in $n = 2$ variables: $L_{\mathbb{F}_2, 2} = X_0 X_1^2 + X_0^2 X_1$. -/
theorem mooreDetPoly_zmod_two_two :
    mooreDetPoly (ZMod 2) 2 = X 0 * X 1 ^ 2 + X 0 ^ 2 * X 1 := by
  rw [mooreDetPoly_def, Matrix.frobeniusMooreDet_def, Matrix.det_fin_two]
  simp only [Matrix.frobeniusMooreMatrix_apply, ZMod.card, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one]
  rw [sub_eq_add_neg, CharTwo.neg_eq]; ring

end MooreFactorizationAndEquivariance
end MvPolynomial
end
