module

public import PaperLib.LinearAlgebra.Multilinear.HypermatrixMultilinear
public import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.Composition
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Hyperdeterminants of Order-`k` Hypermatrices via Macaulay Resultants

This module defines the hyperdeterminant `Hypermatrix.hyperdet` of an order-`k`, dimension-`n`
hypermatrix `A : Hypermatrix k (Fin n) R` (`1 ≤ n`, `2 ≤ k`) over an arbitrary commutative ring `R`
as the multivariate Macaulay resultant (`PaperLib.MvPolynomial.multivariateResultant`) of its
`(k - 1)`-contraction polynomial system `A.contractionPoly` (Gel'fand–Kapranov–Zelevinsky 1994,
Ch. 14; Qi 2005, *Eigenvalues of a real supersymmetric tensor*, J. Symbolic Comput. 40), and
develops its foundational algebraic properties under standard Lean axioms:

1. **Contraction polynomial system (`Hypermatrix.contractionPoly`)**:
   For `A : Hypermatrix k (Fin n) R`, `A.contractionPoly i : MvPolynomial (Fin n) R` is the
   homogeneous degree-`(k - 1)` polynomial
   `∑ m : Fin (k - 1) → Fin n, C (A (consIdx i m)) * ∏ j, X (m j)` for `1 ≤ k` (and `0` for
   `k = 0`). Evaluating `A.contractionPoly i` at `x : Fin n → R` equals `A.contract x i`
   (`Hypermatrix.eval_contractionPoly`), each form is homogeneous of degree `k - 1`
   (`Hypermatrix.isHomogeneous_contractionPoly`), and base change along `φ : R →+* S` commutes
   with `contractionPoly` (`Hypermatrix.map_contractionPoly`).
2. **Hyperdeterminant and ring-homomorphism naturality (`Hypermatrix.hyperdet`,
   `Hypermatrix.hyperdet_eq_multivariateResultant`, `Hypermatrix.map_hyperdet`)**:
   Defining `A.hyperdet` as
   `PaperLib.MvPolynomial.multivariateResultant h.1 (fun _ ↦ _) A.contractionPoly`
   for `1 ≤ n ∧ 2 ≤ k` (and `0` otherwise) yields a polynomial invariant in the entries of `A`
   commuting with every ring homomorphism `φ : R →+* S`.
3. **Mode-`k` congruence covariance of contraction systems**
   (`Hypermatrix.contract_congruenceTransform`, `Hypermatrix.contractionPoly_congruenceTransform`):
   For any `Z : Matrix W V R` and `1 ≤ k`, contracting `A.congruenceTransform Z` with `x` equals
   `Zᵀ *ᵥ A.contract (Z *ᵥ x)`. On `Fin n` for `1 ≤ k`, this lifts over every commutative semiring
   `R` to the polynomial identity `(A.congruenceTransform Z).contractionPoly i =`
   `∑ j, C (Z j i) * aeval (fun b ↦ ∑ c, C (Z b c) * X c) (A.contractionPoly j)`.
4. **Base-case formulas (under standard Lean axioms)**:
   - Order `k = 2` (`Hypermatrix.hyperdet_two`, for `1 ≤ n`): `A.hyperdet` equals the ordinary
     matrix determinant `(Matrix.of fun i j : Fin n ↦ A ![i, j]).det`.
   - Dimension `n = 1` (`Hypermatrix.hyperdet_one_dim`, for `2 ≤ k`): `A.hyperdet = A (fun _ ↦ 0)`.
   - Dimension `n = 2` (`Hypermatrix.hyperdet_fin_two`, for `2 ≤ k`): `A.hyperdet` equals the
     univariate Sylvester resultant `Polynomial.resultant` of the dehomogenized contraction
     polynomials at `X 0 ↦ 1, X 1 ↦ Polynomial.X` (with index `1` first, `0` second).

## Main declarations

* `Hypermatrix.contractionPoly`, `Hypermatrix.contractionPoly_def`,
  `Hypermatrix.contractionPoly_zero_order`, `Hypermatrix.contractionPoly_apply_succ`,
  `Hypermatrix.eval_contractionPoly`, `Hypermatrix.isHomogeneous_contractionPoly`,
  `Hypermatrix.map_contractionPoly`.
* `Hypermatrix.hyperdet`, `Hypermatrix.hyperdet_def`,
  `Hypermatrix.hyperdet_eq_multivariateResultant`, `Hypermatrix.map_hyperdet`.
* `Hypermatrix.contract_congruenceTransform`, `Hypermatrix.contractionPoly_congruenceTransform`.
* `Hypermatrix.hyperdet_two`, `Hypermatrix.hyperdet_one_dim`, `Hypermatrix.hyperdet_fin_two`.

## References

* Joshua Cooper, Zhibin Du, *Determinants of Steiner Distance Hypermatrices*, arXiv:2505.10501
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix PaperLib.MvPolynomial

namespace Hypermatrix

/-! ### Section 1: Contraction Polynomials and Hyperdeterminant Definition -/

section Definition

/-- Contraction polynomial `(A.contractionPoly i : MvPolynomial (Fin n) R)` of degree `k - 1`
encoding `(A.contract x) i = ∑ m, A (consIdx i m) * ∏ j, x (m j)` for `1 ≤ k` (and `0` for
`k = 0`). -/
noncomputable def contractionPoly {R : Type*} [CommSemiring R] :
    {k n : ℕ} → Hypermatrix k (Fin n) R → Fin n → MvPolynomial (Fin n) R
  | 0, _, _, _ => 0
  | r + 1, n, A, i =>
      ∑ m : Fin r → Fin n,
        MvPolynomial.C (A (consIdx i m)) * ∏ j : Fin r, MvPolynomial.X (m j)

/-- Definitional unfolding of `Hypermatrix.contractionPoly`. -/
theorem contractionPoly_def {R : Type*} [CommSemiring R] {k n : ℕ}
    (A : Hypermatrix k (Fin n) R) (i : Fin n) :
    A.contractionPoly i = match k, A with
      | 0, _ => 0
      | r + 1, A =>
          ∑ m : Fin r → Fin n,
            MvPolynomial.C (A (consIdx i m)) * ∏ j : Fin r, MvPolynomial.X (m j) := by
  cases k <;> rfl

/-- At order `0`, `A.contractionPoly i` is `0`. -/
@[simp]
theorem contractionPoly_zero_order {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Hypermatrix 0 (Fin n) R) (i : Fin n) :
    A.contractionPoly i = 0 := by rfl

/-- At successor order `r + 1`, `A.contractionPoly i` expands as a sum over `m : Fin r → Fin n`.
-/
theorem contractionPoly_apply_succ {R : Type*} [CommSemiring R] {r n : ℕ}
    (A : Hypermatrix (r + 1) (Fin n) R) (i : Fin n) :
    A.contractionPoly i =
      ∑ m : Fin r → Fin n,
        MvPolynomial.C (A (consIdx i m)) * ∏ j : Fin r, MvPolynomial.X (m j) := by
  rfl

/-- Evaluating `A.contractionPoly i` at `x : Fin n → R` equals `A.contract x i`. -/
@[simp]
theorem eval_contractionPoly {R : Type*} [CommSemiring R] {k n : ℕ}
    (A : Hypermatrix k (Fin n) R) (i : Fin n) (x : Fin n → R) :
    MvPolynomial.eval x (A.contractionPoly i) = A.contract x i := by
  cases k with
  | zero => simp [contractionPoly_zero_order]
  | succ r =>
    rw [contractionPoly_apply_succ, contract_apply_succ, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [consIdx_def]

/-- Each contraction polynomial `A.contractionPoly i` is homogeneous of degree `k - 1`. -/
theorem isHomogeneous_contractionPoly {R : Type*} [CommSemiring R] {k n : ℕ}
    (A : Hypermatrix k (Fin n) R) (i : Fin n) :
    (A.contractionPoly i).IsHomogeneous (k - 1) := by
  cases k with
  | zero =>
    rw [contractionPoly_zero_order]
    exact MvPolynomial.isHomogeneous_zero _ _ _
  | succ r =>
    rw [contractionPoly_apply_succ, Nat.add_sub_cancel]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ ↦ ?_
    have hprod :
        (∏ j : Fin r, (MvPolynomial.X (m j) : MvPolynomial (Fin n) R)).IsHomogeneous r := by
      have hp := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin r))
        (fun j ↦ (MvPolynomial.X (m j) : MvPolynomial (Fin n) R))
        (fun _ ↦ 1) (fun j _ ↦ MvPolynomial.isHomogeneous_X R (m j))
      simpa using hp
    exact hprod.C_mul (A (consIdx i m))

/-- Ring homomorphisms commute with `Hypermatrix.contractionPoly`. -/
theorem map_contractionPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {k n : ℕ} (A : Hypermatrix k (Fin n) R) (i : Fin n) :
    MvPolynomial.map φ (A.contractionPoly i) =
      contractionPoly (fun m : Fin k → Fin n ↦ φ (A m)) i := by
  cases k with
  | zero => simp [contractionPoly_zero_order]
  | succ r =>
    simp only [contractionPoly_apply_succ, map_sum, map_mul, MvPolynomial.map_C,
      map_prod, MvPolynomial.map_X]

/-- Hyperdeterminant `Det(A)` of an order-`k`, dimension-`n` hypermatrix
`A : Hypermatrix k (Fin n) R` (`1 ≤ n`, `2 ≤ k`), defined as the multivariate Macaulay resultant
`PaperLib.MvPolynomial.multivariateResultant` of `A.contractionPoly` (and `0` otherwise). -/
noncomputable def hyperdet {R : Type*} [CommRing R] {k n : ℕ}
    (A : Hypermatrix k (Fin n) R) : R :=
  if h : 1 ≤ n ∧ 2 ≤ k then
    PaperLib.MvPolynomial.multivariateResultant h.1 (d := fun _ ↦ k - 1) (fun _ ↦ by omega)
      A.contractionPoly
  else 0

/-- Definitional unfolding of `Hypermatrix.hyperdet`. -/
theorem hyperdet_def {R : Type*} [CommRing R] {k n : ℕ} (A : Hypermatrix k (Fin n) R) :
    A.hyperdet =
      if h : 1 ≤ n ∧ 2 ≤ k then
        PaperLib.MvPolynomial.multivariateResultant h.1 (d := fun _ ↦ k - 1) (fun _ ↦ by omega)
          A.contractionPoly
      else 0 := by
  rfl

/-- For `1 ≤ n` and `2 ≤ k`, `A.hyperdet` equals `PaperLib.MvPolynomial.multivariateResultant` of
`A.contractionPoly` with uniform degree `k - 1`. -/
theorem hyperdet_eq_multivariateResultant {R : Type*} [CommRing R] {k n : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (A : Hypermatrix k (Fin n) R) :
    A.hyperdet =
      PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ k - 1) (fun _ ↦ by omega)
        A.contractionPoly := by
  rw [hyperdet_def, dite_eq_left ⟨hn, hk⟩]

/-- Ring homomorphisms commute with `Hypermatrix.hyperdet`. -/
theorem map_hyperdet {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {k n : ℕ}
    (A : Hypermatrix k (Fin n) R) :
    φ A.hyperdet = hyperdet (fun m : Fin k → Fin n ↦ φ (A m)) := by
  by_cases h : 1 ≤ n ∧ 2 ≤ k
  · rw [hyperdet_eq_multivariateResultant h.1 h.2, hyperdet_eq_multivariateResultant h.1 h.2,
      PaperLib.MvPolynomial.map_multivariateResultant]
    congr 1
    funext i
    exact map_contractionPoly φ A i
  · simp [hyperdet_def, h]

end Definition

/-! ### Section 2: Mode-`k` Congruence Covariance of Contractions -/

section CongruenceCovariance

/-- For `1 ≤ k`, contracting `A.congruenceTransform Z` with `x` equals `Zᵀ *ᵥ A.contract (Z *ᵥ x)`.
-/
theorem contract_congruenceTransform {k : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] (hk : 1 ≤ k) (A : Hypermatrix k W R) (Z : Matrix W V R) (x : V → R) :
    contract (A.congruenceTransform Z) x = Zᵀ *ᵥ contract A (Z *ᵥ x) := by
  rcases k with _ | r
  · omega
  ext i
  simp only [contract_apply_succ, congruenceTransform_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, ← consIdx_def]
  have hsplit :
      ∀ m : Fin r → V,
        (∑ l : Fin (r + 1) → W, A l * ∏ j : Fin (r + 1), Z (l j) (consIdx i m j)) =
          ∑ w : W, Z w i * ∑ l' : Fin r → W, A (consIdx w l') * ∏ a : Fin r, Z (l' a) (m a) := by
    intro m
    rw [← Equiv.sum_comp equivCons, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp only [equivCons_apply, consIdx_zero, consIdx_succ]
    ring
  simp_rw [hsplit, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  refine (Finset.sum_congr rfl fun m _ ↦ Finset.prod_mul_distrib.symm).trans ?_
  exact (Fintype.prod_sum fun (a : Fin r) (v : V) ↦ Z (l' a) v * x v).symm

/-- Over any commutative semiring `R`, for `1 ≤ k`, the contraction polynomials of
`A.congruenceTransform Z` satisfy `(A.congruenceTransform Z).contractionPoly i =`
`∑ j, C (Z j i) * aeval (fun b ↦ ∑ c, C (Z b c) * X c) (A.contractionPoly j)`. -/
theorem contractionPoly_congruenceTransform {R : Type*} [CommSemiring R] {k n : ℕ}
    (hk : 1 ≤ k) (A : Hypermatrix k (Fin n) R) (Z : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (A.congruenceTransform Z).contractionPoly i =
      ∑ j : Fin n, MvPolynomial.C (Z j i) *
        MvPolynomial.aeval
          (fun b : Fin n ↦ ∑ c : Fin n, MvPolynomial.C (Z b c) * MvPolynomial.X c)
          (A.contractionPoly j) := by
  rcases k with _ | r
  · omega
  let G : Fin n → MvPolynomial (Fin n) R :=
    fun b ↦ ∑ c : Fin n, MvPolynomial.C (Z b c) * MvPolynomial.X c
  have hprod_sum : ∀ l' : Fin r → Fin n,
      (∏ a : Fin r, G (l' a)) =
        ∑ m : Fin r → Fin n,
          MvPolynomial.C (∏ a : Fin r, Z (l' a) (m a)) * ∏ a : Fin r, MvPolynomial.X (m a) := by
    intro l'
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_mul_distrib, map_prod]
  have hrhs :
      (∑ j : Fin n, MvPolynomial.C (Z j i) * MvPolynomial.aeval G (A.contractionPoly j)) =
        ∑ m : Fin r → Fin n,
          MvPolynomial.C
              (∑ j : Fin n, Z j i *
                ∑ l' : Fin r → Fin n, A (consIdx j l') * ∏ a : Fin r, Z (l' a) (m a)) *
            ∏ a : Fin r, MvPolynomial.X (m a) := by
    have hstep1 : ∀ j : Fin n,
        MvPolynomial.C (Z j i) * MvPolynomial.aeval G (A.contractionPoly j) =
          ∑ m : Fin r → Fin n,
            MvPolynomial.C
                (Z j i * ∑ l' : Fin r → Fin n, A (consIdx j l') * ∏ a : Fin r, Z (l' a) (m a)) *
              ∏ a : Fin r, MvPolynomial.X (m a) := by
      intro j
      rw [contractionPoly_apply_succ, map_sum, Finset.mul_sum]
      have hterm : ∀ l' : Fin r → Fin n,
          MvPolynomial.C (Z j i) *
              MvPolynomial.aeval G
                (MvPolynomial.C (A (consIdx j l')) * ∏ a : Fin r, MvPolynomial.X (l' a)) =
            ∑ m : Fin r → Fin n,
              MvPolynomial.C (Z j i * (A (consIdx j l') * ∏ a : Fin r, Z (l' a) (m a))) *
                ∏ a : Fin r, MvPolynomial.X (m a) := by
        intro l'
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
        simp_rw [MvPolynomial.aeval_X]
        rw [hprod_sum l', Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [map_mul, mul_assoc]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [← Finset.sum_mul, ← map_sum, Finset.mul_sum]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [← Finset.sum_mul, ← map_sum]
  rw [hrhs, contractionPoly_apply_succ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine congrArg (· * ∏ a : Fin r, MvPolynomial.X (m a)) (congrArg MvPolynomial.C ?_)
  symm
  rw [congruenceTransform_apply, ← Equiv.sum_comp equivCons, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp only [equivCons_apply, consIdx_zero, consIdx_succ]
  ring

end CongruenceCovariance

/-! ### Section 3: Base-Case Reductions (Standard Lean Axioms) -/

section BaseCases

/-- For order `k = 2` and `1 ≤ n`, `A.hyperdet` equals the ordinary determinant of the `n × n`
matrix `Matrix.of fun i j : Fin n ↦ A ![i, j]`. -/
theorem hyperdet_two {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (A : Hypermatrix 2 (Fin n) R) :
    A.hyperdet = (Matrix.of fun i j : Fin n ↦ A ![i, j]).det := by
  rw [hyperdet_eq_multivariateResultant hn (by decide : 2 ≤ 2)]
  have hhom : ∀ i : Fin n, (A.contractionPoly i).IsHomogeneous 1 :=
    fun i ↦ isHomogeneous_contractionPoly A i
  rw [PaperLib.MvPolynomial.multivariateResultant_one_eq_det hn hhom]
  congr 1
  ext i j
  rw [Matrix.of_apply, contractionPoly_apply_succ (r := 1), MvPolynomial.coeff_sum]
  refine (Fintype.sum_eq_single (fun _ : Fin 1 ↦ j) fun m hne ↦ ?_).trans ?_
  · have hm0 : m 0 ≠ j := fun h ↦ hne (funext fun a ↦ Subsingleton.elim a 0 ▸ h)
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj Nat.one_ne_zero, hm0.symm]
  · simp only [Fin.prod_univ_one, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ↓reduceIte,
      mul_one]
    congr 1
    ext a
    fin_cases a <;> rfl

/-- For dimension `n = 1` and `2 ≤ k`, `A.hyperdet` equals the single diagonal entry
`A (fun _ ↦ 0)`. -/
theorem hyperdet_one_dim {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (A : Hypermatrix k (Fin 1) R) :
    A.hyperdet = A (fun _ ↦ 0) := by
  rw [hyperdet_eq_multivariateResultant (by decide : 1 ≤ 1) hk]
  have hpoly : A.contractionPoly =
      fun i : Fin 1 ↦ MvPolynomial.C (A (fun _ ↦ 0)) * MvPolynomial.X i ^ (k - 1) := by
    funext i
    rcases k with _ | r
    · omega
    rw [contractionPoly_apply_succ, Nat.add_sub_cancel,
      Fintype.sum_eq_single (fun _ : Fin r ↦ (0 : Fin 1)) fun m hne ↦
        (hne (funext fun _ ↦ Subsingleton.elim _ _)).elim]
    have hi0 : i = 0 := Subsingleton.elim i 0
    have hcons : consIdx i (fun _ : Fin r ↦ (0 : Fin 1)) = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    have hprod : (∏ _ : Fin r, (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R)) =
        MvPolynomial.X i ^ r := by
      simp [hi0, Finset.prod_const]
    rw [hcons, hprod]
  rw [hpoly, PaperLib.MvPolynomial.multivariateResultant_diagonal_const (by decide) (by omega)]
  simp

private lemma evalResultantCoeffs_X_pow_det_macaulayMatrix {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) :
    PaperLib.MvPolynomial.evalResultantCoeffs (d := d)
        (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ d i)
        (PaperLib.MvPolynomial.macaulayMatrix hd
          (PaperLib.MvPolynomial.univHomogPoly n d ℤ)).det = 1 := by
  change (PaperLib.MvPolynomial.evalResultantCoeffs (d := d) _).toRingHom _ = 1
  rw [RingHom.map_det, RingHom.mapMatrix_apply, PaperLib.MvPolynomial.map_macaulayMatrix, show
    (fun i : Fin n ↦ MvPolynomial.map (PaperLib.MvPolynomial.evalResultantCoeffs (d := d)
      (fun j : Fin n ↦ (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ^ d j)).toRingHom
        (PaperLib.MvPolynomial.univHomogPoly n d ℤ i)) =
      fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ d i from
    funext fun i ↦ by
      rw [AlgHom.toRingHom_eq_coe]
      exact PaperLib.MvPolynomial.map_evalResultantCoeffs_univHomogPoly _
        (MvPolynomial.isHomogeneous_X_pow i (d i)),
    PaperLib.MvPolynomial.det_macaulayMatrix_X_pow]

private lemma card_homogMonomial_fin_two (D : ℕ) :
    Fintype.card (PaperLib.MvPolynomial.HomogMonomial 2 D) = D + 1 := by
  let e : Fin (D + 1) ≃ PaperLib.MvPolynomial.HomogMonomial 2 D :=
    { toFun := fun r ↦ ⟨Finsupp.single 0 (D - r.val) + Finsupp.single 1 r.val, by
        have hr : r.val ≤ D := Nat.lt_succ_iff.mp r.isLt
        simp only [map_add, Finsupp.degree_single]
        omega⟩
      invFun := fun α ↦ ⟨α.val 1, Nat.lt_succ_of_le (α.apply_le 1)⟩
      left_inv := fun r ↦ Fin.ext (by
        simp [add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)])
      right_inv := fun α ↦ by
        have hsum : α.val 0 + α.val 1 = D := by simpa [Fin.sum_univ_two] using α.sum_apply
        apply Subtype.ext
        ext ⟨k, hk⟩
        rcases k with _ | _ | k
        · simp [add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          omega
        · simp [add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        · omega }
  rw [← Fintype.card_congr e, Fintype.card_fin]

private lemma univResultant_fin_two_eq_det {d : Fin 2 → ℕ} (hd : ∀ i, 1 ≤ d i) :
    PaperLib.MvPolynomial.univResultant (n := 2) (by decide) hd =
      (PaperLib.MvPolynomial.macaulayMatrix hd
        (PaperLib.MvPolynomial.univHomogPoly 2 d ℤ)).det := by
  let R₂ := PaperLib.MvPolynomial.univResultant (n := 2) (by decide) hd
  let M₂ :=
    (PaperLib.MvPolynomial.macaulayMatrix hd (PaperLib.MvPolynomial.univHomogPoly 2 d ℤ)).det
  obtain ⟨Q, hQ⟩ : R₂ ∣ M₂ :=
    PaperLib.MvPolynomial.univResultant_dvd_det_macaulayMatrix (by decide) hd
  have hM_eval1 := evalResultantCoeffs_X_pow_det_macaulayMatrix hd
  have hM_ne : M₂ ≠ 0 := fun h0 ↦ one_ne_zero (by
    rw [show (PaperLib.MvPolynomial.macaulayMatrix hd
        (PaperLib.MvPolynomial.univHomogPoly 2 d ℤ)).det = M₂ from rfl,
      h0, map_zero] at hM_eval1
    exact hM_eval1.symm)
  have hR₂_ne : R₂ ≠ 0 := left_ne_zero_of_mul (hQ ▸ hM_ne)
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hM_ne)
  have hM_deg : M₂.totalDegree ≤ d 0 + d 1 := by
    have hD : PaperLib.MvPolynomial.macaulayCritDeg d + 1 = d 0 + d 1 := by
      have h0 := hd 0
      have h1 := hd 1
      simp only [PaperLib.MvPolynomial.macaulayCritDeg_def, Fin.sum_univ_two]
      omega
    have hcard :
        Fintype.card
            (PaperLib.MvPolynomial.HomogMonomial 2 (PaperLib.MvPolynomial.macaulayCritDeg d)) =
          d 0 + d 1 := by
      rw [card_homogMonomial_fin_two, hD]
    dsimp only [M₂]
    rw [Matrix.det_apply']
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
    have hsign : ∀ p : MvPolynomial (PaperLib.MvPolynomial.ResultantVar 2 d) ℤ,
        (((Equiv.Perm.sign σ : ℤ) :
          MvPolynomial (PaperLib.MvPolynomial.ResultantVar 2 d) ℤ) * p).totalDegree ≤
          p.totalDegree := by
      intro p
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · simp [hs]
      · simp [hs, MvPolynomial.totalDegree, MvPolynomial.support_neg]
    refine (hsign _).trans ((MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_)
    have hrow :
        ∀ α : PaperLib.MvPolynomial.HomogMonomial 2 (PaperLib.MvPolynomial.macaulayCritDeg d),
        (PaperLib.MvPolynomial.macaulayMatrix hd
          (PaperLib.MvPolynomial.univHomogPoly 2 d ℤ) (σ α) α).totalDegree ≤ 1 := by
      intro α
      rw [PaperLib.MvPolynomial.macaulayMatrix_apply]
      split_ifs
      · rw [PaperLib.MvPolynomial.coeff_univHomogPoly]
        split_ifs
        · simp [MvPolynomial.totalDegree_X]
        · simp [MvPolynomial.totalDegree_zero]
      · simp [MvPolynomial.totalDegree_zero]
    exact (Finset.sum_le_sum fun α _ ↦ hrow α).trans (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard])
  have hR₂_deg : d 0 + d 1 ≤ R₂.totalDegree := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hR₂_ne
    have hw0 :=
      PaperLib.MvPolynomial.isWeightedHomogeneous_row_univResultant (n := 2) (by decide) hd 0
        (MvPolynomial.mem_support_iff.mp hs)
    have hw1 :=
      PaperLib.MvPolynomial.isWeightedHomogeneous_row_univResultant (n := 2) (by decide) hd 1
        (MvPolynomial.mem_support_iff.mp hs)
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [he0, Finset.prod_singleton] at hw0
    rw [he1, Finset.prod_singleton] at hw1
    have hsum : (s.sum fun _ k ↦ k) =
        Finsupp.weight (PaperLib.MvPolynomial.resultantRowWeight (d := d) 0) s +
          Finsupp.weight (PaperLib.MvPolynomial.resultantRowWeight (d := d) 1) s := by
      simp only [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv : v.1 = 0 ∨ v.1 = 1 := by omega
      rcases hv with h | h <;> simp [PaperLib.MvPolynomial.resultantRowWeight_def, h]
    calc d 0 + d 1 = d 1 + d 0 := add_comm _ _
      _ = s.sum fun _ k ↦ k := by rw [hsum, hw0, hw1]
      _ ≤ R₂.totalDegree := MvPolynomial.le_totalDegree hs
  have hQ_C : Q = MvPolynomial.C (Q.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by
      have h := MvPolynomial.totalDegree_mul_of_isDomain hR₂_ne hQ_ne
      rw [← hQ] at h
      omega)
  have hev := congrArg (PaperLib.MvPolynomial.evalResultantCoeffs (d := d)
    (fun i : Fin 2 ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ^ d i)) hQ
  rw [hM_eval1, map_mul, PaperLib.MvPolynomial.evalResultantCoeffs_X_pow_univResultant, one_mul,
    hQ_C, PaperLib.MvPolynomial.evalResultantCoeffs_def, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply] at hev
  change R₂ = M₂
  rw [hQ, hQ_C, ← hev, map_one, mul_one]

private lemma multivariateResultant_fin_two_eq_det {d : Fin 2 → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommRing R] {F : Fin 2 → MvPolynomial (Fin 2) R}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) :
    PaperLib.MvPolynomial.multivariateResultant (n := 2) (by decide) hd F =
      (PaperLib.MvPolynomial.macaulayMatrix hd F).det := by
  rw [PaperLib.MvPolynomial.multivariateResultant_def, univResultant_fin_two_eq_det hd]
  let ev := (PaperLib.MvPolynomial.evalResultantCoeffs (d := d) F).toRingHom.comp
    (MvPolynomial.map (Int.castRingHom R))
  change
    ev (PaperLib.MvPolynomial.macaulayMatrix hd (PaperLib.MvPolynomial.univHomogPoly 2 d ℤ)).det = _
  have hmap : ∀ i : Fin 2,
      MvPolynomial.map ev (PaperLib.MvPolynomial.univHomogPoly 2 d ℤ i) = F i := fun i ↦ by
    have hcomp :
        MvPolynomial.map ev (PaperLib.MvPolynomial.univHomogPoly 2 d ℤ i) =
          MvPolynomial.map (PaperLib.MvPolynomial.evalResultantCoeffs (d := d) F)
            (PaperLib.MvPolynomial.univHomogPoly 2 d R i) := by
      ext α
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, PaperLib.MvPolynomial.coeff_univHomogPoly,
        PaperLib.MvPolynomial.coeff_univHomogPoly]
      split_ifs <;> simp [ev]
    rw [hcomp, PaperLib.MvPolynomial.map_evalResultantCoeffs_univHomogPoly F (hF i)]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, PaperLib.MvPolynomial.map_macaulayMatrix,
    funext hmap]

/-- For dimension `n = 2` and `2 ≤ k`, `A.hyperdet` equals the univariate Sylvester resultant
`Polynomial.resultant (dehom 1) (dehom 0) (k - 1) (k - 1)` where `dehom i` substitutes
`X 0 ↦ 1, X 1 ↦ Polynomial.X` into `A.contractionPoly i`. -/
theorem hyperdet_fin_two {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (A : Hypermatrix k (Fin 2) R) :
    A.hyperdet =
      Polynomial.resultant
        (MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then 1 else Polynomial.X)
          (A.contractionPoly 1))
        (MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then 1 else Polynomial.X)
          (A.contractionPoly 0))
        (k - 1) (k - 1) := by
  have hd : ∀ _ : Fin 2, 1 ≤ k - 1 := fun _ ↦ by omega
  have hF : ∀ i : Fin 2, (A.contractionPoly i).IsHomogeneous (k - 1) :=
    fun i ↦ isHomogeneous_contractionPoly A i
  rw [hyperdet_eq_multivariateResultant (by decide : 1 ≤ 2) hk,
    multivariateResultant_fin_two_eq_det hd hF,
    PaperLib.MvPolynomial.det_macaulayMatrix_fin_two_eq_resultant hd hF]

end BaseCases

end Hypermatrix
