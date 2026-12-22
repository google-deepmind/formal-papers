module

public import PaperLib.RingTheory.PowerSeries.StieltjesHankel
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Positive Binomial Transform, Pascal Congruence, and Hankel Rescaling Laws

This module develops the positive binomial transform on formal power series in `R⟦X⟧` over an
arbitrary commutative ring `R`, proves Euler's rational-substitution generating-function identity
`(1 - X) * posBinomTransform G = G.subst (X * invOfUnit (1 - X) 1)`, establishes ordinary Hankel
determinant invariance via lower-unitriangular Pascal matrix congruence, proves general affine
variable-shift Hankel invariance for moment functionals, and records scalar and exponential Hankel
rescaling laws under standard Lean axioms.

## Main declarations

* `PowerSeries.posBinomTransformSeq`, `PowerSeries.posBinomTransform`,
  `PowerSeries.one_sub_X_mul_posBinomTransform`: positive binomial transform on sequences and
  formal power series together with Euler's generating-function identity.
* `PowerSeries.pascalMatrix`, `PowerSeries.det_pascalMatrix`,
  `PowerSeries.pascalMatrix_mul_shiftedHankelMatrix_mul_transpose`,
  `PowerSeries.shiftedHankelDet_posBinomTransform_zero`: lower-unitriangular Pascal congruence and
  ordinary Hankel determinant invariance.
* `Polynomial.affinePascalMatrix`, `Polynomial.det_affinePascalMatrix`,
  `Polynomial.affinePascalMatrix_mul_hankelMatrix_mul_transpose`,
  `Polynomial.det_hankelMatrix_comp_aeval_X_add_C`: Hankel determinant invariance under affine
  polynomial translation `X ↦ X + C a`.
* `PowerSeries.shiftedHankelMatrix_C_mul_rescale`, `PowerSeries.shiftedHankelDet_C_mul_rescale`,
  `PowerSeries.shiftedHankelDet_C_mul_rescale_zero`,
  `PowerSeries.shiftedHankelDet_C_mul_rescale_one`: scalar and exponential rescaling laws.
* `PowerSeries.shiftedHankelDet_posBinomTransform_const_one_zero`,
  `PowerSeries.shiftedHankelDet_posBinomTransform_const_one_one_one`: concrete Catalan invariance
  and `1`-shifted non-invariance witnesses.

## References

* Thomas Scheuerle, *Direct Generation of a Somos-4 Sequence from an Algebraic Generating
  Function*, arXiv:2609.15754 (2026) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

open scoped Polynomial PowerSeries Matrix

namespace PowerSeries

section BinomialTransform

variable {R : Type*} [CommRing R]

/-- Positive binomial transform on sequences: `(B^+ g)_q = ∑ k ≤ q, choose q k * g k`. -/
def posBinomTransformSeq (g : ℕ → R) (q : ℕ) : R :=
  ∑ k ∈ Finset.range (q + 1), (Nat.choose q k : R) * g k

/-- Definitional expansion of `PowerSeries.posBinomTransformSeq`. -/
theorem posBinomTransformSeq_def (g : ℕ → R) (q : ℕ) :
    posBinomTransformSeq g q = ∑ k ∈ Finset.range (q + 1), (Nat.choose q k : R) * g k := by rfl

/-- Positive binomial transform on formal power series `R⟦X⟧`. -/
noncomputable def posBinomTransform (G : R⟦X⟧) : R⟦X⟧ :=
  mk (posBinomTransformSeq fun k ↦ coeff k G)

/-- Definitional expansion of `PowerSeries.posBinomTransform`. -/
theorem posBinomTransform_def (G : R⟦X⟧) :
    posBinomTransform G = mk (posBinomTransformSeq fun k ↦ coeff k G) := by rfl

/-- Coefficient extraction for `PowerSeries.posBinomTransform`. -/
@[simp, grind =]
theorem coeff_posBinomTransform (G : R⟦X⟧) (q : ℕ) :
    coeff q (posBinomTransform G) =
      ∑ k ∈ Finset.range (q + 1), (Nat.choose q k : R) * coeff k G := by
  rw [posBinomTransform_def, coeff_mk, posBinomTransformSeq_def]

/-- Additivity of `PowerSeries.posBinomTransform`. -/
@[simp]
theorem posBinomTransform_add (G₁ G₂ : R⟦X⟧) :
    posBinomTransform (G₁ + G₂) = posBinomTransform G₁ + posBinomTransform G₂ := by
  ext q
  simp only [coeff_posBinomTransform, map_add, mul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication compatibility of `PowerSeries.posBinomTransform`. -/
@[simp]
theorem posBinomTransform_smul (a : R) (G : R⟦X⟧) :
    posBinomTransform (a • G) = a • posBinomTransform G := by
  ext q
  simp only [coeff_posBinomTransform, coeff_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Naturality of `PowerSeries.posBinomTransform` under coefficient ring homomorphisms. -/
theorem map_posBinomTransform {S : Type*} [CommRing S] (f : R →+* S) (G : R⟦X⟧) :
    map f (posBinomTransform G) = posBinomTransform (map f G) := by
  ext q
  simp [coeff_map]

private lemma sum_range_add_choose (k m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), Nat.choose (i + k) k = Nat.choose (m + k + 1) (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + k = m + k + 1 by omega,
      show m + k + 1 + 1 = m + k + 2 by omega, add_comm (Nat.choose (m + k + 1) (k + 1)),
      Nat.choose_succ_succ (m + k + 1) k]

private lemma coeff_invOfUnit_one_sub_X (m : ℕ) :
    coeff m (invOfUnit (1 - X : R⟦X⟧) 1) = 1 := by
  have h1X : (1 - X : R⟦X⟧) * invOfUnit (1 - X : R⟦X⟧) 1 = 1 :=
    mul_invOfUnit (1 - X) 1 (by simp)
  induction m with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ m ih =>
    have hc := congrArg (coeff (m + 1)) h1X
    rw [sub_mul, one_mul, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      coeff_succ_X_mul, ih, sub_eq_zero] at hc
    exact hc

private lemma coeff_invOfUnit_one_sub_X_pow (k m : ℕ) :
    coeff m ((invOfUnit (1 - X : R⟦X⟧) 1) ^ (k + 1)) = (Nat.choose (m + k) k : R) := by
  induction k generalizing m with
  | zero => simpa using coeff_invOfUnit_one_sub_X m
  | succ k ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∑ i ∈ Finset.range (m + 1),
          coeff i (invOfUnit (1 - X : R⟦X⟧) 1 ^ (k + 1)) *
            coeff (m - i) (invOfUnit (1 - X : R⟦X⟧) 1) =
        ∑ i ∈ Finset.range (m + 1), (Nat.choose (i + k) k : R) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [ih i, coeff_invOfUnit_one_sub_X, mul_one]
    rw [hsum, ← Nat.cast_sum, sum_range_add_choose]
    rfl

/-- Euler generating-function identity for the positive binomial transform:
`(1 - X) * posBinomTransform G = G.subst (X * invOfUnit (1 - X : R⟦X⟧) 1)`. -/
theorem one_sub_X_mul_posBinomTransform (G : R⟦X⟧) :
    (1 - X) * posBinomTransform G = G.subst (X * invOfUnit (1 - X : R⟦X⟧) 1) := by
  let U : R⟦X⟧ := X * invOfUnit (1 - X : R⟦X⟧) 1
  let I : R⟦X⟧ := invOfUnit (1 - X : R⟦X⟧) 1
  have h1X : (1 - X : R⟦X⟧) * I = 1 := mul_invOfUnit (1 - X) 1 (by simp)
  suffices h : posBinomTransform G = I * G.subst U by
    calc
      (1 - X) * posBinomTransform G = (1 - X) * (I * G.subst U) := by rw [h]
      _ = ((1 - X) * I) * G.subst U := by ring
      _ = G.subst U := by rw [h1X, one_mul]
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hsub : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  ext q
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hcoeff_U : ∀ j ≤ q, coeff j (G.subst U) =
      ∑ d ∈ Finset.range (q + 1), coeff d G * coeff j (U ^ d) := by
    intro j hj
    rw [coeff_subst' hsub, finsum_eq_sum_of_support_subset (s := Finset.range (q + 1))]
    · refine Finset.sum_congr rfl fun d _ ↦ by rw [smul_eq_mul]
    · intro d hd
      rw [Function.mem_support, ne_eq, smul_eq_mul] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hle
      have hord : ((d : ℕ) : ℕ∞) ≤ (U ^ d).order :=
        le_order_pow_of_constantCoeff_eq_zero d hU0
      have hcz : coeff j (U ^ d) = 0 :=
        coeff_of_lt_order j (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hord)
      exact hd (by rw [hcz, mul_zero])
  have hlhs : ∑ x ∈ Finset.range (q + 1), coeff x I * coeff (q - x) (G.subst U) =
      ∑ d ∈ Finset.range (q + 1),
        coeff d G * ∑ x ∈ Finset.range (q + 1), coeff x I * coeff (q - x) (U ^ d) := by
    calc
      ∑ x ∈ Finset.range (q + 1), coeff x I * coeff (q - x) (G.subst U)
        = ∑ x ∈ Finset.range (q + 1),
            coeff x I * ∑ d ∈ Finset.range (q + 1), coeff d G * coeff (q - x) (U ^ d) :=
          Finset.sum_congr rfl fun x hx ↦ by
            rw [hcoeff_U (q - x) (by have := Finset.mem_range.mp hx; omega)]
      _ = ∑ d ∈ Finset.range (q + 1),
            coeff d G * ∑ x ∈ Finset.range (q + 1), coeff x I * coeff (q - x) (U ^ d) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hlhs, coeff_posBinomTransform]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdq : d ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hprod : ∑ x ∈ Finset.range (q + 1), coeff x I * coeff (q - x) (U ^ d) =
      coeff q (I * U ^ d) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hprod, show I * U ^ d = X ^ d * I ^ (d + 1) by dsimp only [U]; rw [mul_pow, pow_succ]; ring,
    coeff_X_pow_mul', ite_eq_left hdq, coeff_invOfUnit_one_sub_X_pow d (q - d),
    show q - d + d = q by omega, mul_comm]

end BinomialTransform

section PascalAndRescaling

/-- Lower-triangular `n × n` Pascal matrix `((i.choose k : R))_{0 ≤ i, k < n}`. -/
def pascalMatrix (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k : Fin n ↦ (Nat.choose (i : ℕ) (k : ℕ) : R)

/-- Definitional expansion of `PowerSeries.pascalMatrix`. -/
theorem pascalMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    pascalMatrix R n = Matrix.of fun i k : Fin n ↦ (Nat.choose (i : ℕ) (k : ℕ) : R) := by rfl

variable {R : Type*} [CommRing R]

/-- Entrywise evaluation of `PowerSeries.pascalMatrix`. -/
@[simp, grind =]
theorem pascalMatrix_apply (n : ℕ) (i k : Fin n) :
    pascalMatrix R n i k = (Nat.choose (i : ℕ) (k : ℕ) : R) := by rfl

/-- `PowerSeries.pascalMatrix R n` is lower triangular. -/
theorem isLowerTriangular_pascalMatrix (n : ℕ) : (pascalMatrix R n).IsLowerTriangular := by
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := hij
  rw [pascalMatrix_apply, Nat.choose_eq_zero_of_lt hij', Nat.cast_zero]

/-- Determinant of `PowerSeries.pascalMatrix R n` equals `1`. -/
@[simp, grind =]
theorem det_pascalMatrix (n : ℕ) : (pascalMatrix R n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_pascalMatrix (R := R) n)]
  simp

private lemma posBinom_chuVandermonde (G : R⟦X⟧) (p' q' : ℕ) :
    ∑ k ∈ Finset.range (p' + q' + 1), (Nat.choose (p' + q') k : R) * coeff k G =
      ∑ i ∈ Finset.range (p' + 1), ∑ j ∈ Finset.range (q' + 1),
        (Nat.choose p' i : R) * (Nat.choose q' j : R) * coeff (i + j) G := by
  have hcv : ∀ k ∈ Finset.range (p' + q' + 1),
      (Nat.choose (p' + q') k : R) * coeff k G =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
          (Nat.choose p' x.1 : R) * (Nat.choose q' x.2 : R) * coeff (x.1 + x.2) G := by
    intro k _
    have h1 : Nat.choose (p' + q') k =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, Nat.choose p' x.1 * Nat.choose q' x.2 :=
      Nat.add_choose_eq p' q' k
    rw [h1, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Nat.cast_mul, (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)]
  rw [Finset.sum_congr rfl hcv]
  let f : ℕ × ℕ → R := fun x ↦
    (Nat.choose p' x.1 : R) * (Nat.choose q' x.2 : R) * coeff (x.1 + x.2) G
  have hfib : ∑ k ∈ Finset.range (p' + q' + 1),
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, f x =
      ∑ k ∈ Finset.range (p' + q' + 1),
        ∑ x ∈ (Finset.range (p' + 1) ×ˢ Finset.range (q' + 1)) with x.1 + x.2 = k, f x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    symm
    refine Finset.sum_subset
      (fun x hx ↦ Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2)
      (fun x hx hnx ↦ ?_)
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hnx
    by_cases hxp : x.1 < p' + 1
    · have hxq : ¬ x.2 < q' + 1 := fun hq ↦ hnx ⟨hxp, hq⟩ hsum
      simp [f, Nat.choose_eq_zero_of_lt (by omega : q' < x.2)]
    · simp [f, Nat.choose_eq_zero_of_lt (by omega : p' < x.1)]
  rw [hfib]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.range (p' + 1) ×ˢ Finset.range (q' + 1))
    (t := Finset.range (p' + q' + 1)) (g := fun x : ℕ × ℕ ↦ x.1 + x.2) (fun x hx ↦ by
      rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
      rw [Finset.mem_range] at hx1 hx2 ⊢
      omega)]
  exact Finset.sum_product (Finset.range (p' + 1)) (Finset.range (q' + 1)) f

/-- **Pascal congruence**: `P_n * H_{n, 0}(G) * P_nᵀ = H_{n, 0}(B^+ G)`. -/
theorem pascalMatrix_mul_shiftedHankelMatrix_mul_transpose (G : R⟦X⟧) (n : ℕ) :
    pascalMatrix R n * shiftedHankelMatrix G 0 n * (pascalMatrix R n)ᵀ =
      shiftedHankelMatrix (posBinomTransform G) 0 n := by
  ext p q
  rw [shiftedHankelMatrix_apply, zero_add, coeff_posBinomTransform, posBinom_chuVandermonde G p q,
    Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, pascalMatrix_apply, shiftedHankelMatrix_apply,
    zero_add]
  have hsplit : ∀ k : Fin n,
      ∑ j : Fin n, coeff ((k : ℕ) + (j : ℕ)) G * (Nat.choose (q : ℕ) (j : ℕ) : R) =
        ∑ j ∈ Finset.range ((q : ℕ) + 1),
          (Nat.choose (q : ℕ) j : R) * coeff ((k : ℕ) + j) G := by
    intro k
    calc
      ∑ j : Fin n, coeff ((k : ℕ) + (j : ℕ)) G * (Nat.choose (q : ℕ) (j : ℕ) : R)
        = ∑ j ∈ Finset.range n,
            (Nat.choose (q : ℕ) j : R) * coeff ((k : ℕ) + j) G := by
            rw [Fin.sum_univ_eq_sum_range
              (fun j : ℕ ↦ coeff ((k : ℕ) + j) G * (Nat.choose (q : ℕ) j : R)) n]
            refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = ∑ j ∈ Finset.range ((q : ℕ) + 1),
            (Nat.choose (q : ℕ) j : R) * coeff ((k : ℕ) + j) G := by
            symm
            refine Finset.sum_subset (Finset.range_mono (by omega : (q : ℕ) + 1 ≤ n))
              fun j hjn hjq ↦ ?_
            rw [Finset.mem_range] at hjn hjq
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  calc
    ∑ x : Fin n, (∑ i : Fin n, (Nat.choose (p : ℕ) (i : ℕ) : R) *
          coeff ((i : ℕ) + (x : ℕ)) G) * (Nat.choose (q : ℕ) (x : ℕ) : R)
      = ∑ i : Fin n, (Nat.choose (p : ℕ) (i : ℕ) : R) *
          ∑ j : Fin n, coeff ((i : ℕ) + (j : ℕ)) G * (Nat.choose (q : ℕ) (j : ℕ) : R) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ i ∈ Finset.range n, (Nat.choose (p : ℕ) i : R) *
          ∑ j ∈ Finset.range ((q : ℕ) + 1), (Nat.choose (q : ℕ) j : R) * coeff (i + j) G := by
          simp_rw [hsplit]
          exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (Nat.choose (p : ℕ) i : R) *
            ∑ j ∈ Finset.range ((q : ℕ) + 1), (Nat.choose (q : ℕ) j : R) * coeff (i + j) G) n
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range ((q : ℕ) + 1),
          (Nat.choose (p : ℕ) i : R) * (Nat.choose (q : ℕ) j : R) * coeff (i + j) G := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i ∈ Finset.range ((p : ℕ) + 1), ∑ j ∈ Finset.range ((q : ℕ) + 1),
          (Nat.choose (p : ℕ) i : R) * (Nat.choose (q : ℕ) j : R) * coeff (i + j) G := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega : (p : ℕ) + 1 ≤ n))
            fun i hin hip ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Finset.mem_range] at hin hip
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- **Binomial-transform ordinary Hankel invariance**: `h_{n, 0}(B^+ G) = h_{n, 0}(G)`. -/
@[simp]
theorem shiftedHankelDet_posBinomTransform_zero (G : R⟦X⟧) (n : ℕ) :
    shiftedHankelDet (posBinomTransform G) 0 n = shiftedHankelDet G 0 n := by
  have hdet := congrArg Matrix.det (pascalMatrix_mul_shiftedHankelMatrix_mul_transpose G n)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_pascalMatrix, one_mul, mul_one]
    at hdet
  rw [shiftedHankelDet_def, ← hdet, shiftedHankelDet_def]

/-- Matrix identity for scalar and exponential rescaling `C α * rescale γ G`. -/
theorem shiftedHankelMatrix_C_mul_rescale (α γ : R) (G : R⟦X⟧) (s n : ℕ) :
    shiftedHankelMatrix (C α * rescale γ G) s n =
      (α * γ ^ s) •
        (Matrix.diagonal (fun i : Fin n ↦ γ ^ (i : ℕ)) * shiftedHankelMatrix G s n *
          Matrix.diagonal (fun i : Fin n ↦ γ ^ (i : ℕ))) := by
  ext i j
  simp only [shiftedHankelMatrix_apply, coeff_C_mul, coeff_rescale, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pow_add]
  ring

/-- **Scalar and exponential Hankel rescaling law**:
`h_{n, s}(C α * rescale γ G) = α ^ n * γ ^ (n * (n + s - 1)) * h_{n, s}(G)`. -/
theorem shiftedHankelDet_C_mul_rescale (α γ : R) (G : R⟦X⟧) (s n : ℕ) :
    shiftedHankelDet (C α * rescale γ G) s n =
      α ^ n * γ ^ (n * (n + s - 1)) * shiftedHankelDet G s n := by
  rw [shiftedHankelDet_def, shiftedHankelMatrix_C_mul_rescale, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    ← shiftedHankelDet_def]
  have hsum : ∑ i : Fin n, (i : ℕ) = n * (n - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n]
    exact Finset.sum_range_id n
  rw [Finset.prod_pow_eq_pow_sum, hsum]
  have hexp : n * s + (n * (n - 1) / 2 + n * (n - 1) / 2) = n * (n + s - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [show m + 1 - 1 = m by omega, show m + 1 + s - 1 = m + s by omega]
      have hev : Even ((m + 1) * m) := by simpa using Nat.even_mul_pred_self (m + 1)
      have hdiv : (m + 1) * m / 2 + (m + 1) * m / 2 = (m + 1) * m := by
        rcases hev with ⟨t, ht⟩
        omega
      rw [hdiv]
      ring
  calc
    (α * γ ^ s) ^ n * (γ ^ (n * (n - 1) / 2) * shiftedHankelDet G s n * γ ^ (n * (n - 1) / 2))
      = α ^ n * (γ ^ (s * n) * γ ^ (n * (n - 1) / 2) * γ ^ (n * (n - 1) / 2)) *
          shiftedHankelDet G s n := by
          rw [mul_pow, ← pow_mul]
          ring
    _ = α ^ n * γ ^ (n * s + (n * (n - 1) / 2 + n * (n - 1) / 2)) * shiftedHankelDet G s n := by
          rw [← pow_add, ← pow_add, mul_comm s n, add_assoc]
    _ = α ^ n * γ ^ (n * (n + s - 1)) * shiftedHankelDet G s n := by rw [hexp]

/-- Ordinary (`s = 0`) Hankel rescaling law:
`h_{n, 0}(C α * rescale γ G) = α ^ n * γ ^ (n * (n - 1)) * h_{n, 0}(G)`. -/
theorem shiftedHankelDet_C_mul_rescale_zero (α γ : R) (G : R⟦X⟧) (n : ℕ) :
    shiftedHankelDet (C α * rescale γ G) 0 n =
      α ^ n * γ ^ (n * (n - 1)) * shiftedHankelDet G 0 n := by
  simpa using shiftedHankelDet_C_mul_rescale α γ G 0 n

/-- 1-shifted Hankel rescaling law:
`h_{n, 1}(C α * rescale γ G) = α ^ n * γ ^ (n * n) * h_{n, 1}(G)`. -/
theorem shiftedHankelDet_C_mul_rescale_one (α γ : R) (G : R⟦X⟧) (n : ℕ) :
    shiftedHankelDet (C α * rescale γ G) 1 n =
      α ^ n * γ ^ (n * n) * shiftedHankelDet G 1 n := by
  cases n with
  | zero => simp
  | succ m => simpa using shiftedHankelDet_C_mul_rescale α γ G 1 (m + 1)

end PascalAndRescaling

section Witnesses

/-- Positive binomial-Catalan witness over `ℤ`:
`h_{n, 0}(posBinomTransform (stieltjesFraction (fun _ ↦ 1))) = 1` for all `n`. -/
theorem shiftedHankelDet_posBinomTransform_const_one_zero (n : ℕ) :
    shiftedHankelDet (posBinomTransform (stieltjesFraction (fun _ : ℕ ↦ (1 : ℤ)))) 0 n = 1 := by
  rw [shiftedHankelDet_posBinomTransform_zero,
    shiftedHankelDet_stieltjesFraction_const_one_zero]

/-- Negative shifted invariance witness over `ℤ`:
`h_{1, 1}(posBinomTransform (stieltjesFraction (fun _ ↦ 1))) = 2 ≠ 1`, showing ordinary
binomial-transform Hankel invariance does not extend to shift `s = 1`. -/
theorem shiftedHankelDet_posBinomTransform_const_one_one_one :
    shiftedHankelDet (posBinomTransform (stieltjesFraction (fun _ : ℕ ↦ (1 : ℤ)))) 1 1 = 2 := by
  rw [shiftedHankelDet_one, coeff_posBinomTransform, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  simp [coeff_zero_stieltjesFraction, coeff_one_stieltjesFraction]

end Witnesses

end PowerSeries

namespace Polynomial

section AffineMomentShift

variable {R : Type*} [CommRing R]

/-- Lower-unitriangular `n × n` weighted Pascal matrix `((i.choose k : R) * a ^ (i - k))`
implementing polynomial translation `X ↦ X + C a` on monomials. -/
def affinePascalMatrix (a : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k : Fin n ↦ (Nat.choose (i : ℕ) (k : ℕ) : R) * a ^ ((i : ℕ) - (k : ℕ))

/-- Definitional expansion of `Polynomial.affinePascalMatrix`. -/
theorem affinePascalMatrix_def (a : R) (n : ℕ) :
    affinePascalMatrix a n =
      Matrix.of fun i k : Fin n ↦ (Nat.choose (i : ℕ) (k : ℕ) : R) * a ^ ((i : ℕ) - (k : ℕ)) := by
  rfl

/-- Entrywise evaluation of `Polynomial.affinePascalMatrix`. -/
@[simp, grind =]
theorem affinePascalMatrix_apply (a : R) (n : ℕ) (i k : Fin n) :
    affinePascalMatrix a n i k = (Nat.choose (i : ℕ) (k : ℕ) : R) * a ^ ((i : ℕ) - (k : ℕ)) := by
  rfl

/-- `Polynomial.affinePascalMatrix a n` is lower triangular. -/
theorem isLowerTriangular_affinePascalMatrix (a : R) (n : ℕ) :
    (affinePascalMatrix a n).IsLowerTriangular := by
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := hij
  rw [affinePascalMatrix_apply, Nat.choose_eq_zero_of_lt hij', Nat.cast_zero, zero_mul]

/-- Determinant of `Polynomial.affinePascalMatrix a n` equals `1`. -/
@[simp, grind =]
theorem det_affinePascalMatrix (a : R) (n : ℕ) : (affinePascalMatrix a n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_affinePascalMatrix a n)]
  simp

/-- Weighted Pascal congruence under affine translation `X ↦ X + C a` on any moment functional
`L : R[X] →ₗ[R] R`. -/
theorem affinePascalMatrix_mul_hankelMatrix_mul_transpose (L : R[X] →ₗ[R] R) (a : R) (n : ℕ) :
    affinePascalMatrix a n * hankelMatrix L n * (affinePascalMatrix a n)ᵀ =
      hankelMatrix (L.comp (aeval (X + C a : R[X])).toLinearMap) n := by
  ext p q
  rw [hankelMatrix_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow, aeval_X,
    pow_add, add_pow, add_pow, Finset.sum_mul, map_sum]
  simp_rw [Finset.mul_sum, map_sum, Matrix.mul_apply, Matrix.transpose_apply,
    affinePascalMatrix_apply, hankelMatrix_apply]
  have hterm : ∀ (i j : ℕ),
      L (X ^ i * C a ^ ((p : ℕ) - i) * ((p : ℕ).choose i : R[X]) *
          (X ^ j * C a ^ ((q : ℕ) - j) * ((q : ℕ).choose j : R[X]))) =
        ((Nat.choose (p : ℕ) i : R) * a ^ ((p : ℕ) - i)) * L (X ^ (i + j)) *
          ((Nat.choose (q : ℕ) j : R) * a ^ ((q : ℕ) - j)) := fun i j ↦ by
    have hpoly : X ^ i * C a ^ ((p : ℕ) - i) * ((p : ℕ).choose i : R[X]) *
        (X ^ j * C a ^ ((q : ℕ) - j) * ((q : ℕ).choose j : R[X])) =
        (((Nat.choose (p : ℕ) i : R) * a ^ ((p : ℕ) - i) *
          ((Nat.choose (q : ℕ) j : R) * a ^ ((q : ℕ) - j))) • X ^ (i + j)) := by
      rw [Algebra.smul_def, algebraMap_eq, pow_add]
      simp only [map_mul, map_pow, map_natCast]
      ring
    rw [hpoly, map_smul, smul_eq_mul]
    ring
  simp_rw [hterm]
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, L (X ^ ((i : ℕ) + (j : ℕ))) *
          ((Nat.choose (q : ℕ) (j : ℕ) : R) * a ^ ((q : ℕ) - (j : ℕ))) =
        ∑ j ∈ Finset.range ((q : ℕ) + 1),
          L (X ^ ((i : ℕ) + j)) * ((Nat.choose (q : ℕ) j : R) * a ^ ((q : ℕ) - j)) := fun i ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      L (X ^ ((i : ℕ) + j)) * ((Nat.choose (q : ℕ) j : R) * a ^ ((q : ℕ) - j))) n]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : (q : ℕ) + 1 ≤ n)) fun j hjn hjq ↦ ?_
    rw [Finset.mem_range] at hjn hjq
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero]
  calc
    ∑ x : Fin n, (∑ i : Fin n, ((Nat.choose (p : ℕ) (i : ℕ) : R) * a ^ ((p : ℕ) - (i : ℕ))) *
          L (X ^ ((i : ℕ) + (x : ℕ)))) *
        ((Nat.choose (q : ℕ) (x : ℕ) : R) * a ^ ((q : ℕ) - (x : ℕ)))
      = ∑ i : Fin n, ((Nat.choose (p : ℕ) (i : ℕ) : R) * a ^ ((p : ℕ) - (i : ℕ))) *
          ∑ j : Fin n, L (X ^ ((i : ℕ) + (j : ℕ))) *
            ((Nat.choose (q : ℕ) (j : ℕ) : R) * a ^ ((q : ℕ) - (j : ℕ))) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i ∈ Finset.range n, ((Nat.choose (p : ℕ) i : R) * a ^ ((p : ℕ) - i)) *
          ∑ j ∈ Finset.range ((q : ℕ) + 1), L (X ^ (i + j)) *
            ((Nat.choose (q : ℕ) j : R) * a ^ ((q : ℕ) - j)) := by
          simp_rw [hinner]
          exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
            ((Nat.choose (p : ℕ) i : R) * a ^ ((p : ℕ) - i)) *
              ∑ j ∈ Finset.range ((q : ℕ) + 1), L (X ^ (i + j)) *
                ((Nat.choose (q : ℕ) j : R) * a ^ ((q : ℕ) - j))) n
    _ = ∑ i ∈ Finset.range ((p : ℕ) + 1), ∑ j ∈ Finset.range ((q : ℕ) + 1),
          ((Nat.choose (p : ℕ) i : R) * a ^ ((p : ℕ) - i)) * L (X ^ (i + j)) *
            ((Nat.choose (q : ℕ) j : R) * a ^ ((q : ℕ) - j)) := by
          symm
          calc
            ∑ i ∈ Finset.range ((p : ℕ) + 1), ∑ j ∈ Finset.range ((q : ℕ) + 1), _
              = ∑ i ∈ Finset.range ((p : ℕ) + 1),
                  ((Nat.choose (p : ℕ) i : R) * a ^ ((p : ℕ) - i)) *
                    ∑ j ∈ Finset.range ((q : ℕ) + 1), L (X ^ (i + j)) *
                      ((Nat.choose (q : ℕ) j : R) * a ^ ((q : ℕ) - j)) :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = _ := Finset.sum_subset (Finset.range_mono (by omega : (p : ℕ) + 1 ≤ n))
                fun i hin hip ↦ by
                  rw [Finset.mem_range] at hin hip
                  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- **Affine variable-shift Hankel invariance**: translating `X ↦ X + C a` inside any linear
moment functional `L : R[X] →ₗ[R] R` preserves all ordinary Hankel determinants. -/
theorem det_hankelMatrix_comp_aeval_X_add_C (L : R[X] →ₗ[R] R) (a : R) (n : ℕ) :
    (hankelMatrix (L.comp (aeval (X + C a : R[X])).toLinearMap) n).det =
      (hankelMatrix L n).det := by
  have h := congrArg Matrix.det (affinePascalMatrix_mul_hankelMatrix_mul_transpose L a n)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_affinePascalMatrix, one_mul,
    mul_one] at h
  exact h.symm

end AffineMomentShift

end Polynomial
