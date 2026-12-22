module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.Field.Rat
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Lagrange

/-!
# Dyson's Constant Term Theorem and Good's Polynomial Recursion

This module formalizes Dyson's constant term identity in polynomial form over an arbitrary
commutative ring `R`, following Freeman J. Dyson (1962), Kenneth G. Wilson (1962), Jack Gunson
(1962), Irving J. Good (1970), and Doron Zeilberger (1982).

In the classical Laurent formulation, Dyson's identity asserts that the constant term of
`∏_{i ≠ j} (1 - x_i / x_j)^{a_i}` equals the multinomial coefficient `(∑_i a_i)! / ∏_i a_i!`.
Clearing the monomial denominator `∏_j x_j^{∑_{i ≠ j} a_i}` yields the homogeneous polynomial
`MvPolynomial.dysonPoly a = ∏_i ∏_{j ≠ i} (X_j - X_i)^{a_i}` in `MvPolynomial (Fin m) R`, whose
coefficient at the complementary-sum multi-index `MvPolynomial.dysonExp a` (`j ↦ ∑_{i ≠ j} a_i`)
equals the multinomial coefficient `Nat.multinomial Finset.univ a`. All results are proved under
standard Lean axioms.

## Main declarations

* `MvPolynomial.dysonPoly`, `MvPolynomial.dysonPoly_def`, `MvPolynomial.eval_dysonPoly`,
  `MvPolynomial.map_dysonPoly`, `MvPolynomial.totalDegree_dysonPoly_le`: the homogeneous Dyson
  product polynomial `∏_i ∏_{j ≠ i} (X_j - X_i)^{a_i}` and its evaluation, ring-homomorphism
  transport, and total-degree bound.
* `MvPolynomial.dysonExp`, `MvPolynomial.dysonExp_def`, `MvPolynomial.dysonExp_apply`,
  `MvPolynomial.degree_dysonExp`: the complementary-sum exponent `j ↦ ∑_{i ≠ j} a_i` and its total
  weight `(m - 1) * ∑_i a_i`.
* `MvPolynomial.dysonPoly_eq_sum_update_pred`: Good's (1970) polynomial Lagrange interpolation
  recursion `dysonPoly a = ∑_k (∏_{j ≠ k} X_j) * dysonPoly (Function.update a k (a k - 1))` when
  `1 ≤ m` and `∀ k, 1 ≤ a k`.
* `MvPolynomial.coeff_dysonExp_dysonPoly`, `MvPolynomial.totalDegree_dysonPoly_of_ne_zero`:
  Dyson's constant term theorem `(dysonPoly a).coeff (dysonExp a) = Nat.multinomial Finset.univ a`
  over any commutative ring `R`, and exact total degree when the multinomial coefficient is nonzero
  in `R`.
* `MvPolynomial.vandermondeProd`, `MvPolynomial.dysonPoly_const_one_eq`,
  `MvPolynomial.dysonPoly_const_two_eq`, `MvPolynomial.coeff_vandermondeProd_sq`,
  `MvPolynomial.coeff_vandermondeProd_pow_four`, `MvPolynomial.two_pow_dvd_two_mul_factorial`,
  `MvPolynomial.two_mul_factorial_div_two_pow`,
  `MvPolynomial.totalDegree_vandermondeProd_sq_of_ne_zero`,
  `MvPolynomial.totalDegree_vandermondeProd_pow_four_of_ne_zero`: Vandermonde product
  specializations at uniform exponents `a ≡ 1` and `a ≡ 2`.

## References

* Henk D. L. Hollmann, Karan Khathuria, Ago-Erik Riet, Vitaly Skachek, *On some batch code
  properties of the simplex code*, arXiv:2110.07421 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Nat

namespace MvPolynomial

section DysonPolyAndExp

/-- The homogeneous Dyson polynomial `∏ i, ∏ j ∈ Finset.univ.erase i, (X j - X i) ^ a i` in `m`
variables over a commutative ring `R`, obtained by clearing denominators in the Laurent product
`∏_{i ≠ j} (1 - x_i / x_j) ^ {a_i}`. -/
noncomputable def dysonPoly {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → ℕ) :
    MvPolynomial (Fin m) R :=
  ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (X j - X i) ^ a i

/-- Unfolding identity for `MvPolynomial.dysonPoly`. -/
theorem dysonPoly_def {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → ℕ) :
    dysonPoly (R := R) a = ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (X j - X i) ^ a i := by
  rfl

/-- Evaluation of `MvPolynomial.dysonPoly` at a point `x : Fin m → R`. -/
@[simp]
theorem eval_dysonPoly {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R) (a : Fin m → ℕ) :
    eval x (dysonPoly a) = ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (x j - x i) ^ a i := by
  simp [dysonPoly]

/-- Mapping coefficients of `MvPolynomial.dysonPoly` along a ring homomorphism preserves
`MvPolynomial.dysonPoly`. -/
theorem map_dysonPoly {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (a : Fin m → ℕ) : map f (dysonPoly a) = dysonPoly a := by
  simp [dysonPoly]

private lemma totalDegree_X_le {R σ : Type*} [CommRing R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.elim (X i : MvPolynomial σ R) 0]
  · simp

private lemma totalDegree_X_sub_X_pow_le {R σ : Type*} [CommRing R] (i j : σ) (e : ℕ) :
    ((X j - X i : MvPolynomial σ R) ^ e).totalDegree ≤ e := by
  have hsub : (X j - X i : MvPolynomial σ R).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_X_le j) (totalDegree_X_le i))
  exact (totalDegree_pow _ e).trans ((Nat.mul_le_mul_left e hsub).trans (Nat.mul_one e).le)

/-- The total degree of `MvPolynomial.dysonPoly a` is at most `(m - 1) * ∑ i, a i`. -/
theorem totalDegree_dysonPoly_le {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → ℕ) :
    (dysonPoly (R := R) a).totalDegree ≤ (m - 1) * ∑ i : Fin m, a i := by
  rw [dysonPoly_def, Finset.mul_sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ j ∈ Finset.univ.erase i, ((X j - X i : MvPolynomial (Fin m) R) ^ a i).totalDegree
      ≤ ∑ _j ∈ Finset.univ.erase i, a i :=
        Finset.sum_le_sum fun j _ ↦ totalDegree_X_sub_X_pow_le i j (a i)
    _ = (m - 1) * a i := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

/-- The central multi-index `j ↦ ∑ i ∈ Finset.univ.erase j, a i` corresponding to the constant term
of the Dyson Laurent product after clearing denominators. -/
noncomputable def dysonExp {m : ℕ} (a : Fin m → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i ∈ Finset.univ.erase j, a i

/-- Unfolding identity for `MvPolynomial.dysonExp`. -/
theorem dysonExp_def {m : ℕ} (a : Fin m → ℕ) :
    dysonExp a = Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i ∈ Finset.univ.erase j, a i := by
  rfl

/-- Coordinate evaluation of `MvPolynomial.dysonExp a` at `j : Fin m`. -/
@[simp]
theorem dysonExp_apply {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    dysonExp a j = ∑ i ∈ Finset.univ.erase j, a i := by
  simp [dysonExp]

/-- The total degree (weight) of `MvPolynomial.dysonExp a` equals `(m - 1) * ∑ i, a i`. -/
theorem degree_dysonExp {m : ℕ} (a : Fin m → ℕ) :
    (dysonExp a).degree = (m - 1) * ∑ i : Fin m, a i := by
  rw [Finsupp.degree_eq_sum]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hsum : (∑ j : Fin m, a j) + ∑ j : Fin m, dysonExp a j = m * ∑ i : Fin m, a i := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin m, a j + dysonExp a j = ∑ i : Fin m, a i := fun j ↦ by
        rw [dysonExp_apply, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp_rw [hterm]
      simp
    have hmul : (∑ i : Fin m, a i) + (m - 1) * ∑ i : Fin m, a i = m * ∑ i : Fin m, a i := by
      have hm1 : 1 + (m - 1) = m := by omega
      calc
        (∑ i : Fin m, a i) + (m - 1) * ∑ i : Fin m, a i
          = (1 + (m - 1)) * ∑ i : Fin m, a i := by ring
        _ = m * ∑ i : Fin m, a i := by rw [hm1]
    omega

end DysonPolyAndExp

section GoodLagrangeRecursion

private lemma sum_prod_div_sub_eq_one {m : ℕ} (hm : 1 ≤ m) {x : Fin m → ℚ}
    (hx : Function.Injective x) :
    ∑ k : Fin m, ∏ j ∈ Finset.univ.erase k, x j * (x j - x k)⁻¹ = 1 := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hbasis := congr_arg (Polynomial.eval (0 : ℚ)) (Lagrange.sum_basis hx.injOn hne)
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at hbasis
  refine Eq.trans ?_ hbasis
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  have hsub : x j - x k ≠ 0 := sub_ne_zero.mpr (hx.ne hjk)
  have hsub' : x k - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hjk.symm)
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, zero_sub]
  field_simp [hsub, hsub']
  ring

private lemma eval_dysonPoly_eq_sum_update_pred_of_injective {m : ℕ} (hm : 1 ≤ m)
    (a : Fin m → ℕ) (ha : ∀ k : Fin m, 1 ≤ a k) {x : Fin m → ℚ} (hx : Function.Injective x) :
    eval x (dysonPoly (R := ℚ) a) =
      ∑ k : Fin m,
        (∏ j ∈ Finset.univ.erase k, x j) *
          eval x (dysonPoly (R := ℚ) (Function.update a k (a k - 1))) := by
  have hterm : ∀ k : Fin m,
      (∏ j ∈ Finset.univ.erase k, x j * (x j - x k)⁻¹) * eval x (dysonPoly (R := ℚ) a) =
        (∏ j ∈ Finset.univ.erase k, x j) *
          eval x (dysonPoly (R := ℚ) (Function.update a k (a k - 1))) := fun k ↦ by
    rw [eval_dysonPoly, eval_dysonPoly,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ ∏ j ∈ Finset.univ.erase i, (x j - x i) ^ Function.update a k (a k - 1) i)
        (Finset.mem_univ k)]
    have hrest :
        (∏ i ∈ Finset.univ.erase k,
          ∏ j ∈ Finset.univ.erase i, (x j - x i) ^ Function.update a k (a k - 1) i) =
        ∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i, (x j - x i) ^ a i :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hrest, Function.update_self, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hsub : x j - x k ≠ 0 := sub_ne_zero.mpr (hx.ne hjk)
    have hak : a k = a k - 1 + 1 := (Nat.sub_add_cancel (ha k)).symm
    conv_lhs => rw [hak, pow_succ]
    field_simp [hsub]
  calc
    eval x (dysonPoly (R := ℚ) a)
      = (∑ k : Fin m, ∏ j ∈ Finset.univ.erase k, x j * (x j - x k)⁻¹) *
          eval x (dysonPoly (R := ℚ) a) := by
          rw [sum_prod_div_sub_eq_one hm hx, one_mul]
    _ = ∑ k : Fin m,
          (∏ j ∈ Finset.univ.erase k, x j * (x j - x k)⁻¹) * eval x (dysonPoly (R := ℚ) a) :=
          Finset.sum_mul _ _ _
    _ = ∑ k : Fin m,
          (∏ j ∈ Finset.univ.erase k, x j) *
            eval x (dysonPoly (R := ℚ) (Function.update a k (a k - 1))) :=
          Finset.sum_congr rfl fun k _ ↦ hterm k

private lemma dysonPoly_eq_sum_update_pred_rat {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (ha : ∀ k : Fin m, 1 ≤ a k) :
    dysonPoly (R := ℚ) a =
      ∑ k : Fin m, (∏ j ∈ Finset.univ.erase k, X j) *
        dysonPoly (R := ℚ) (Function.update a k (a k - 1)) := by
  set P : MvPolynomial (Fin m) ℚ :=
    dysonPoly (R := ℚ) a -
      ∑ k : Fin m, (∏ j ∈ Finset.univ.erase k, X j) *
        dysonPoly (R := ℚ) (Function.update a k (a k - 1))
  suffices hP : P = 0 from sub_eq_zero.mp hP
  let B : ℕ := P.totalDegree + 1
  let S : Fin m → Finset ℚ := fun k ↦
    (Finset.range B).image fun r : ℕ ↦ ((k.val * B + r : ℕ) : ℚ)
  refine eq_zero_of_eval_zero_at_prod_finset P S (fun k ↦ ?_) (fun x hx ↦ ?_)
  · have hinj : Function.Injective (fun r : ℕ ↦ ((k.val * B + r : ℕ) : ℚ)) := fun r₁ r₂ hr ↦ by
      have hr' : k.val * B + r₁ = k.val * B + r₂ := Nat.cast_inj.mp hr
      omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree P k)
  · have hinj_x : Function.Injective x := fun k₁ k₂ hxk ↦ by
      rcases Finset.mem_image.mp (hx k₁) with ⟨r₁, hr₁, hxr₁⟩
      rcases Finset.mem_image.mp (hx k₂) with ⟨r₂, hr₂, hxr₂⟩
      rw [Finset.mem_range] at hr₁ hr₂
      have heq : k₁.val * B + r₁ = k₂.val * B + r₂ :=
        Nat.cast_inj.mp (hxr₁.trans (hxk.trans hxr₂.symm))
      have h12 : ¬ k₁.val < k₂.val := fun hlt ↦ by
        have hle : (k₁.val + 1) * B ≤ k₂.val * B := Nat.mul_le_mul_right B hlt
        rw [add_one_mul] at hle
        omega
      have h21 : ¬ k₂.val < k₁.val := fun hlt ↦ by
        have hle : (k₂.val + 1) * B ≤ k₁.val * B := Nat.mul_le_mul_right B hlt
        rw [add_one_mul] at hle
        omega
      exact Fin.ext (by omega)
    simp only [P, map_sub, map_sum, map_mul, map_prod, eval_X, sub_eq_zero]
    exact eval_dysonPoly_eq_sum_update_pred_of_injective hm a ha hinj_x

/-- Good's (1970) polynomial Lagrange interpolation recursion: when `1 ≤ m` and every exponent `a k`
is positive, `MvPolynomial.dysonPoly a` decomposes as the sum over `k : Fin m` of
`(∏_{j ≠ k} X_j)` times `MvPolynomial.dysonPoly` with `a k` decremented by `1`. -/
theorem dysonPoly_eq_sum_update_pred {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (a : Fin m → ℕ) (ha : ∀ k : Fin m, 1 ≤ a k) :
    dysonPoly (R := R) a =
      ∑ k : Fin m, (∏ j ∈ Finset.univ.erase k, X j) *
        dysonPoly (Function.update a k (a k - 1)) := by
  have hint : dysonPoly (R := ℤ) a =
      ∑ k : Fin m, (∏ j ∈ Finset.univ.erase k, X j) *
        dysonPoly (R := ℤ) (Function.update a k (a k - 1)) := by
    refine map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
    simpa [map_dysonPoly] using dysonPoly_eq_sum_update_pred_rat hm a ha
  simpa [map_dysonPoly] using congr_arg (map (Int.castRingHom R)) hint

end GoodLagrangeRecursion

section DysonConstantTerm

private lemma coeff_single_mul_of_totalDegree_le {R σ : Type*} [CommRing R]
    {p q : MvPolynomial σ R} (k : σ) {b c : ℕ} (hp : p.totalDegree ≤ b)
    (hq : q.totalDegree ≤ c) :
    (p * q).coeff (Finsupp.single k (b + c)) =
      p.coeff (Finsupp.single k b) * q.coeff (Finsupp.single k c) := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.single k b, Finsupp.single k c)]
  · intro uv huv hne
    rcases uv with ⟨u, v⟩
    rw [Finset.mem_antidiagonal] at huv
    by_contra hnz
    have hpu : u ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hnz)
    have hqv : v ∈ q.support := mem_support_iff.mpr (right_ne_zero_of_mul hnz)
    have huv_zero : ∀ j : σ, j ≠ k → u j = 0 ∧ v j = 0 := fun j hjk ↦ by
      have hj := DFunLike.congr_fun huv j
      simp only [add_apply, Finsupp.single_apply, hjk, ↓reduceIte] at hj
      exact ⟨by omega, by omega⟩
    have hu_eq : u = Finsupp.single k (u k) := by
      ext j
      rcases eq_or_ne j k with rfl | hjk
      · simp
      · simp [(huv_zero j hjk).1, hjk.symm]
    have hv_eq : v = Finsupp.single k (v k) := by
      ext j
      rcases eq_or_ne j k with rfl | hjk
      · simp
      · simp [(huv_zero j hjk).2, hjk.symm]
    have huk : u k ≤ b := by
      have hle := (le_totalDegree hpu).trans hp
      rw [hu_eq, Finsupp.sum_single_index rfl] at hle
      exact hle
    have hvk : v k ≤ c := by
      have hle := (le_totalDegree hqv).trans hq
      rw [hv_eq, Finsupp.sum_single_index rfl] at hle
      exact hle
    have hsumk : u k + v k = b + c := by
      simpa using DFunLike.congr_fun huv k
    have hub : u k = b := by omega
    have hvc : v k = c := by omega
    exact hne (Prod.ext (hu_eq.trans (hub ▸ rfl)) (hv_eq.trans (hvc ▸ rfl)))
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (Finsupp.single_add k b c).symm) hnot

private lemma coeff_single_X_sub_X_pow {R σ : Type*} [CommRing R] {k i : σ}
    (hki : i ≠ k) (e : ℕ) :
    ((X k - X i : MvPolynomial σ R) ^ e).coeff (Finsupp.single k e) = 1 := by
  classical
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,
      coeff_single_mul_of_totalDegree_le k (totalDegree_X_sub_X_pow_le i k e)
        (by simpa using totalDegree_X_sub_X_pow_le i k 1), ih, one_mul,
      AddMonoidAlgebra.coeff_sub_apply]
    simp [hki.symm]

private lemma totalDegree_and_coeff_prod_X_sub_X_pow {R σ : Type*} [CommRing R]
    (k : σ) (s : Finset σ) (hks : k ∉ s) (a : σ → ℕ) :
    (∏ i ∈ s, (X k - X i : MvPolynomial σ R) ^ a i).totalDegree ≤ ∑ i ∈ s, a i ∧
      (∏ i ∈ s, (X k - X i : MvPolynomial σ R) ^ a i).coeff
        (Finsupp.single k (∑ i ∈ s, a i)) = 1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t hit ih =>
    rw [Finset.mem_cons, not_or] at hks
    rcases ih hks.2 with ⟨htdeg, hcoeff⟩
    have hfac := totalDegree_X_sub_X_pow_le (R := R) i k (a i)
    rw [Finset.prod_cons, Finset.sum_cons]
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hfac htdeg), ?_⟩
    rw [coeff_single_mul_of_totalDegree_le k hfac htdeg,
      coeff_single_X_sub_X_pow (Ne.symm hks.1) (a i), hcoeff, mul_one]

private lemma coeff_mul_rename_succAbove {R : Type*} [CommRing R] {n : ℕ} (k : Fin (n + 1))
    {A : MvPolynomial (Fin (n + 1)) R} {b : ℕ} (hA : A.totalDegree ≤ b)
    (P : MvPolynomial (Fin n) R) (d' : Fin n →₀ ℕ) :
    (A * rename k.succAbove P).coeff (Finsupp.single k b + d'.mapDomain k.succAbove) =
      A.coeff (Finsupp.single k b) * P.coeff d' := by
  have hk_notMem : k ∉ Set.range k.succAbove := by
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne k j hj
  set d₂ : Fin (n + 1) →₀ ℕ := d'.mapDomain k.succAbove
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.single k b, d₂)]
  · rw [coeff_rename_mapDomain k.succAbove Fin.succAbove_right_injective P d']
  · intro uv huv hne
    rcases uv with ⟨u, v⟩
    rw [Finset.mem_antidiagonal] at huv
    by_cases hAu : A.coeff u = 0
    · simp [hAu]
    by_cases hPv : (rename k.succAbove P).coeff v = 0
    · simp [hPv]
    exfalso
    obtain ⟨w, rfl, -⟩ := coeff_rename_ne_zero k.succAbove P v hPv
    have hwk : (w.mapDomain k.succAbove) k = 0 :=
      Finsupp.mapDomain_of_notMem_range w k hk_notMem
    have hd₂k : d₂ k = 0 :=
      Finsupp.mapDomain_of_notMem_range d' k hk_notMem
    have huk : u k = b := by
      have hk := DFunLike.congr_fun huv k
      simp only [add_apply, Finsupp.single_eq_same, hwk, hd₂k, add_zero] at hk
      exact hk
    have hu_mem : u ∈ A.support := mem_support_iff.mpr hAu
    have husum : ∑ j : Fin (n + 1), u j ≤ b := by
      have hle := (le_totalDegree hu_mem).trans hA
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
    have hu_erase : ∑ j ∈ Finset.univ.erase k, u j = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ u j) (Finset.mem_univ k)
      omega
    have hu_eq : u = Finsupp.single k b := by
      ext j
      rcases eq_or_ne j k with rfl | hjk
      · simpa using huk
      · have hj0 : u j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hu_erase j
            (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
        simp [hj0, hjk.symm]
    rw [hu_eq] at huv
    exact hne (Prod.ext hu_eq (add_left_cancel huv))
  · intro hnot
    rw [Finset.mem_antidiagonal] at hnot
    exact (hnot rfl).elim

private lemma dysonPoly_eq_mul_rename_of_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {a : Fin (n + 1) → ℕ} {k : Fin (n + 1)} (hk : a k = 0) :
    dysonPoly (R := R) a =
      (∏ i ∈ Finset.univ.erase k, (X k - X i) ^ a i) *
        rename k.succAbove (dysonPoly (a ∘ k.succAbove)) := by
  have huniv_erase : (Finset.univ : Finset (Fin (n + 1))).erase k =
      Finset.univ.map k.succAboveEmb := by
    ext x
    simp [Fin.exists_succAbove_eq_iff]
  rw [dysonPoly_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hk_one : (∏ j ∈ Finset.univ.erase k, (X j - X k : MvPolynomial (Fin (n + 1)) R) ^ a k) = 1 :=
    by simp [hk]
  rw [hk_one, one_mul, huniv_erase, Finset.prod_map, Finset.prod_map]
  simp only [Fin.succAboveEmb_apply]
  have hinner : ∀ i' : Fin n,
      (∏ j ∈ Finset.univ.erase (k.succAbove i'),
        (X j - X (k.succAbove i') : MvPolynomial (Fin (n + 1)) R) ^ a (k.succAbove i')) =
      (X k - X (k.succAbove i')) ^ a (k.succAbove i') *
        ∏ j' ∈ Finset.univ.erase i',
          (X (k.succAbove j') - X (k.succAbove i')) ^ a (k.succAbove i') := fun i' ↦ by
    have hk_mem : k ∈ Finset.univ.erase (k.succAbove i') :=
      Finset.mem_erase.mpr ⟨(Fin.succAbove_ne k i').symm, Finset.mem_univ k⟩
    rw [← Finset.mul_prod_erase _ _ hk_mem]
    congr 1
    have herase2 : (Finset.univ.erase (k.succAbove i')).erase k =
        (Finset.univ.erase i').map k.succAboveEmb := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨hxk, hxi⟩
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hxk
        exact ⟨j', fun h ↦ hxi (congr_arg k.succAbove h), rfl⟩
      · rintro ⟨j', hj', rfl⟩
        exact ⟨Fin.succAbove_ne k j', Fin.succAbove_right_injective.ne hj'⟩
    rw [herase2, Finset.prod_map]
    rfl
  simp_rw [hinner, Finset.prod_mul_distrib, dysonPoly_def, map_prod, map_pow, map_sub, rename_X,
    Function.comp_apply]

private lemma dysonExp_eq_single_add_mapDomain_of_eq_zero {n : ℕ} {a : Fin (n + 1) → ℕ}
    {k : Fin (n + 1)} (hk : a k = 0) :
    dysonExp a =
      Finsupp.single k (∑ i ∈ Finset.univ.erase k, a i) +
        (dysonExp (a ∘ k.succAbove)).mapDomain k.succAbove := by
  have hk_notMem : k ∉ Set.range k.succAbove := by
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne k j hj
  ext x
  rcases eq_or_ne k x with rfl | hkx
  · have hmap : ((dysonExp (a ∘ k.succAbove)).mapDomain k.succAbove) k = 0 :=
      Finsupp.mapDomain_of_notMem_range _ k hk_notMem
    simp [hmap]
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hkx.symm
    rw [add_apply, Finsupp.single_eq_of_ne hkx.symm, zero_add,
      Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
      dysonExp_apply, dysonExp_apply]
    have hk_mem : k ∈ Finset.univ.erase (k.succAbove j') :=
      Finset.mem_erase.mpr ⟨hkx, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk_mem, hk, zero_add]
    have herase2 : (Finset.univ.erase (k.succAbove j')).erase k =
        (Finset.univ.erase j').map k.succAboveEmb := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨hyk, hyj⟩
        obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hyk
        exact ⟨i', fun h ↦ hyj (congr_arg k.succAbove h), rfl⟩
      · rintro ⟨i', hi', rfl⟩
        exact ⟨Fin.succAbove_ne k i', Fin.succAbove_right_injective.ne hi'⟩
    rw [herase2, Finset.sum_map]
    rfl

private lemma multinomial_succAbove_of_eq_zero {n : ℕ} {a : Fin (n + 1) → ℕ} {k : Fin (n + 1)}
    (hk : a k = 0) :
    Nat.multinomial Finset.univ a = Nat.multinomial Finset.univ (a ∘ k.succAbove) := by
  have hpos : 0 < ∏ j : Fin n, (a (k.succAbove j))! :=
    Finset.prod_pos fun j _ ↦ Nat.factorial_pos _
  refine Nat.mul_left_cancel hpos ?_
  have hspec1 := Nat.multinomial_spec Finset.univ a
  have hspec2 := Nat.multinomial_spec Finset.univ (a ∘ k.succAbove)
  rw [Fin.prod_univ_succAbove _ k, hk, Nat.factorial_zero, one_mul,
    Fin.sum_univ_succAbove _ k, hk, zero_add] at hspec1
  exact hspec1.trans hspec2.symm

private lemma prod_erase_X_eq_monomial {R : Type*} [CommRing R] {m : ℕ} (k : Fin m) :
    (∏ j ∈ Finset.univ.erase k, (X j : MvPolynomial (Fin m) R)) =
      monomial (Finsupp.equivFunOnFinite.symm fun j ↦ if j = k then 0 else 1) 1 := by
  have hgen : ∀ s : Finset (Fin m),
      (∏ j ∈ s, (X j : MvPolynomial (Fin m) R)) =
        monomial (∑ j ∈ s, Finsupp.single j 1) 1 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j t hjt ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, X, monomial_mul_monomial, mul_one]
  have happly : ∀ (s : Finset (Fin m)) (j : Fin m),
      (∑ i ∈ s, Finsupp.single i (1 : ℕ)) j = if j ∈ s then 1 else 0 := fun s j ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i t hit ih =>
      rw [Finset.sum_cons, add_apply, ih]
      rcases eq_or_ne j i with rfl | hji
      · simp [hit]
      · simp [hji]
  rw [hgen]
  refine congr_arg (fun d ↦ monomial d (1 : R)) ?_
  ext j
  rw [happly, Finsupp.equivFunOnFinite_symm_apply_apply]
  rcases eq_or_ne j k with rfl | hjk <;> simp [*]

private lemma dysonExp_eq_add_update_pred {m : ℕ} {a : Fin m → ℕ} (k : Fin m) (hk : 1 ≤ a k) :
    dysonExp a =
      (Finsupp.equivFunOnFinite.symm fun j ↦ if j = k then 0 else 1) +
        dysonExp (Function.update a k (a k - 1)) := by
  ext j
  simp only [add_apply, dysonExp_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
  rcases eq_or_ne j k with rfl | hjk
  · simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦
      (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _).symm
  · simp only [hjk, ↓reduceIte]
    have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk_mem,
      ← Finset.add_sum_erase (Finset.univ.erase j) _ hk_mem, Function.update_self]
    have hrest :
        (∑ i ∈ (Finset.univ.erase j).erase k, Function.update a k (a k - 1) i) =
          ∑ i ∈ (Finset.univ.erase j).erase k, a i :=
      Finset.sum_congr rfl fun i hi ↦
        Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    rw [hrest]
    omega

private lemma sum_update_pred {m : ℕ} {a : Fin m → ℕ} (k : Fin m) (hk : 1 ≤ a k) :
    ∑ i : Fin m, Function.update a k (a k - 1) i = (∑ i : Fin m, a i) - 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  have hrest : (∑ i ∈ Finset.univ.erase k, Function.update a k (a k - 1) i) =
      ∑ i ∈ Finset.univ.erase k, a i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  rw [hrest]
  have htot := Finset.add_sum_erase Finset.univ a (Finset.mem_univ k)
  omega

private lemma multinomial_eq_sum_update_pred {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (ha : ∀ k : Fin m, 1 ≤ a k) :
    Nat.multinomial Finset.univ a =
      ∑ k : Fin m, Nat.multinomial Finset.univ (Function.update a k (a k - 1)) := by
  have hpos : 0 < ∏ i : Fin m, (a i)! := Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  refine Nat.mul_left_cancel hpos ?_
  rw [Nat.multinomial_spec, Finset.mul_sum]
  have hterm : ∀ k : Fin m,
      (∏ i : Fin m, (a i)!) * Nat.multinomial Finset.univ (Function.update a k (a k - 1)) =
        a k * ((∑ i : Fin m, a i) - 1)! := fun k ↦ by
    have hprod : (∏ i : Fin m, (a i)!) =
        a k * ∏ i : Fin m, (Function.update a k (a k - 1) i)! := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (Function.update a k (a k - 1) i)!) (Finset.mem_univ k),
        Function.update_self]
      have hrest : (∏ i ∈ Finset.univ.erase k, (Function.update a k (a k - 1) i)!) =
          ∏ i ∈ Finset.univ.erase k, (a i)! :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      have hak : a k ≠ 0 := Nat.pos_iff_ne_zero.mp (ha k)
      rw [hrest, ← mul_assoc, Nat.mul_factorial_pred hak]
    rw [hprod, mul_assoc, Nat.multinomial_spec, sum_update_pred k (ha k)]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum_pos : ∑ i : Fin m, a i ≠ 0 := by
    have hk0 : Fin m := ⟨0, hm⟩
    have hle :=
      (ha hk0).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ hk0))
    omega
  exact (Nat.mul_factorial_pred hsum_pos).symm

private lemma coeff_dysonExp_dysonPoly_int :
    ∀ N : ℕ, ∀ {m : ℕ} (a : Fin m → ℕ), m + ∑ i : Fin m, a i = N →
      (dysonPoly (R := ℤ) a).coeff (dysonExp a) = (Nat.multinomial Finset.univ a : ℤ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m a hN
    rcases m with _ | n
    · have hexp : dysonExp a = 0 := by ext j; exact Fin.elim0 j
      simp [dysonPoly_def, hexp]
    · by_cases hzero : ∃ k : Fin (n + 1), a k = 0
      · obtain ⟨k, hk⟩ := hzero
        rw [dysonPoly_eq_mul_rename_of_eq_zero hk, dysonExp_eq_single_add_mapDomain_of_eq_zero hk]
        rcases totalDegree_and_coeff_prod_X_sub_X_pow (R := ℤ) k (Finset.univ.erase k)
          (Finset.notMem_erase k _) a with ⟨htdeg, hcoeff⟩
        rw [coeff_mul_rename_succAbove k htdeg, hcoeff, one_mul]
        have hsum_eq : ∑ j : Fin n, (a ∘ k.succAbove) j = ∑ i : Fin (n + 1), a i := by
          rw [Fin.sum_univ_succAbove _ k, hk, zero_add]
          rfl
        have hlt : n + ∑ j : Fin n, (a ∘ k.succAbove) j < N := by omega
        rw [ih _ hlt (a ∘ k.succAbove) rfl, multinomial_succAbove_of_eq_zero hk]
      · push Not at hzero
        have ha : ∀ k : Fin (n + 1), 1 ≤ a k := fun k ↦ Nat.pos_of_ne_zero (hzero k)
        have hm : 1 ≤ n + 1 := Nat.succ_pos n
        rw [dysonPoly_eq_sum_update_pred hm a ha, coeff_sum]
        have hterm : ∀ k : Fin (n + 1),
            ((∏ j ∈ Finset.univ.erase k, (X j : MvPolynomial (Fin (n + 1)) ℤ)) *
              dysonPoly (Function.update a k (a k - 1))).coeff (dysonExp a) =
            (Nat.multinomial Finset.univ (Function.update a k (a k - 1)) : ℤ) := fun k ↦ by
          rw [prod_erase_X_eq_monomial k, dysonExp_eq_add_update_pred k (ha k),
            coeff_monomial_mul, one_mul]
          have hsum_upd := sum_update_pred k (ha k)
          have hpos_sum : 1 ≤ ∑ i : Fin (n + 1), a i :=
            (ha 0).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))
          have hlt : (n + 1) + ∑ i : Fin (n + 1), Function.update a k (a k - 1) i < N := by omega
          exact ih _ hlt (Function.update a k (a k - 1)) rfl
        simp_rw [hterm]
        rw [multinomial_eq_sum_update_pred hm a ha, Nat.cast_sum]

/-- **Dyson's Constant Term Theorem** (polynomial form): over any commutative ring `R`, the
coefficient of `MvPolynomial.dysonExp a` in `MvPolynomial.dysonPoly a` equals the multinomial
coefficient `Nat.multinomial Finset.univ a`. -/
theorem coeff_dysonExp_dysonPoly {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → ℕ) :
    (dysonPoly (R := R) a).coeff (dysonExp a) = (Nat.multinomial Finset.univ a : R) := by
  have hmap := congr_arg (fun p ↦ p.coeff (dysonExp a))
    (map_dysonPoly (Int.castRingHom R) a).symm
  rw [hmap, coeff_map, coeff_dysonExp_dysonPoly_int _ a rfl]
  simp

/-- When `(Nat.multinomial Finset.univ a : R) ≠ 0`, `MvPolynomial.dysonPoly a` has exact total
degree `(m - 1) * ∑ i, a i`. -/
theorem totalDegree_dysonPoly_of_ne_zero {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → ℕ)
    (h : (Nat.multinomial Finset.univ a : R) ≠ 0) :
    (dysonPoly (R := R) a).totalDegree = (m - 1) * ∑ i : Fin m, a i := by
  refine le_antisymm (totalDegree_dysonPoly_le a) ?_
  have hmem : dysonExp a ∈ (dysonPoly (R := R) a).support := by
    rw [mem_support_iff, coeff_dysonExp_dysonPoly]
    exact h
  have hle : (dysonExp a).degree ≤ (dysonPoly (R := R) a).totalDegree :=
    le_totalDegree hmem
  rwa [degree_dysonExp] at hle

end DysonConstantTerm

section VandermondeSpecializations

/-- The multivariate Vandermonde product `∏_{i < j} (X_i - X_j)` in `MvPolynomial (Fin m) R`. -/
noncomputable def vandermondeProd {R : Type*} [CommRing R] (m : ℕ) : MvPolynomial (Fin m) R :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j)

/-- Unfolding identity for `MvPolynomial.vandermondeProd`. -/
theorem vandermondeProd_def {R : Type*} [CommRing R] (m : ℕ) :
    vandermondeProd (R := R) m = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j) := by
  rfl

/-- Evaluation of `MvPolynomial.vandermondeProd` at a point `x : Fin m → R`. -/
@[simp]
theorem eval_vandermondeProd {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R) :
    eval x (vandermondeProd m) = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
  simp [vandermondeProd]

/-- Mapping coefficients of `MvPolynomial.vandermondeProd` along a ring homomorphism preserves
`MvPolynomial.vandermondeProd`. -/
theorem map_vandermondeProd {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    map f (vandermondeProd m) = vandermondeProd m := by
  simp [vandermondeProd]

private lemma univ_erase_eq_Iio_union_Ioi {m : ℕ} (i : Fin m) :
    Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
    Finset.mem_Ioi, ne_iff_lt_or_gt]

private lemma disjoint_Iio_Ioi {m : ℕ} (i : Fin m) :
    Disjoint (Finset.Iio i) (Finset.Ioi i) :=
  Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
    lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)

private lemma sum_card_Ioi_fin (m : ℕ) :
    ∑ i : Fin m, #(Finset.Ioi i) = m * (m - 1) / 2 := by
  have hcard : ∀ i : Fin m, #(Finset.Iio i) + #(Finset.Ioi i) = m - 1 := fun i ↦ by
    have hc := congr_arg Finset.card (univ_erase_eq_Iio_union_Ioi i)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint (disjoint_Iio_Ioi i)] at hc
    exact hc.symm
  have hsymm : ∑ i : Fin m, #(Finset.Iio i) = ∑ i : Fin m, #(Finset.Ioi i) := by
    simp_rw [Finset.card_eq_sum_ones]
    exact Finset.sum_comm' fun i j ↦ by simp
  have hdouble : 2 * ∑ i : Fin m, #(Finset.Ioi i) = m * (m - 1) := by
    have hsum : ∑ i : Fin m, (#(Finset.Iio i) + #(Finset.Ioi i)) = ∑ _ : Fin m, (m - 1) :=
      Finset.sum_congr rfl fun i _ ↦ hcard i
    rw [Finset.sum_add_distrib, hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    omega
  omega

/-- At uniform exponent `a ≡ 1`, `MvPolynomial.dysonPoly` equals
`(-1) ^ (m * (m - 1) / 2) * vandermondeProd m ^ 2`. -/
theorem dysonPoly_const_one_eq {R : Type*} [CommRing R] (m : ℕ) :
    dysonPoly (R := R) (fun _ : Fin m ↦ 1) =
      (-1 : MvPolynomial (Fin m) R) ^ (m * (m - 1) / 2) * vandermondeProd m ^ 2 := by
  rw [dysonPoly_def]
  simp only [pow_one]
  have hsplit :
      (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (X j - X i : MvPolynomial (Fin m) R)) =
        (∏ i : Fin m, ∏ j ∈ Finset.Iio i, (X j - X i)) *
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X j - X i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [univ_erase_eq_Iio_union_Ioi i, Finset.prod_union (disjoint_Iio_Ioi i)]
  have hleft :
      (∏ i : Fin m, ∏ j ∈ Finset.Iio i, (X j - X i : MvPolynomial (Fin m) R)) =
        vandermondeProd m := by
    rw [vandermondeProd_def]
    exact Finset.prod_comm' fun i j ↦ by simp
  have hright :
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X j - X i : MvPolynomial (Fin m) R)) =
        (-1 : MvPolynomial (Fin m) R) ^ (m * (m - 1) / 2) * vandermondeProd m := by
    have hinner : ∀ i : Fin m,
        (∏ j ∈ Finset.Ioi i, (X j - X i : MvPolynomial (Fin m) R)) =
          (-1) ^ #(Finset.Ioi i) * ∏ j ∈ Finset.Ioi i, (X i - X j) := fun i ↦ by
      have hneg : ∀ j : Fin m, (X j - X i : MvPolynomial (Fin m) R) = (-1) * (X i - X j) :=
        fun j ↦ by ring
      simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
    simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin,
      vandermondeProd_def]
  rw [hsplit, hleft, hright]
  ring

/-- At uniform exponent `a ≡ 2`, `MvPolynomial.dysonPoly` equals `vandermondeProd m ^ 4`. -/
theorem dysonPoly_const_two_eq {R : Type*} [CommRing R] (m : ℕ) :
    dysonPoly (R := R) (fun _ : Fin m ↦ 2) = vandermondeProd (R := R) m ^ 4 := by
  have hsq : dysonPoly (R := R) (fun _ : Fin m ↦ 2) =
      dysonPoly (R := R) (fun _ : Fin m ↦ 1) ^ 2 := by
    simp only [dysonPoly_def, pow_one, Finset.prod_pow]
  rw [hsq, dysonPoly_const_one_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, pow_mul]
  simp

/-- The coefficient of `∏_j X_j^{m - 1}` in `vandermondeProd m ^ 2` equals
`(-1) ^ (m * (m - 1) / 2) * m!`. -/
theorem coeff_vandermondeProd_sq {R : Type*} [CommRing R] (m : ℕ) :
    (vandermondeProd (R := R) m ^ 2).coeff
        (Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ m - 1) =
      (-1 : R) ^ (m * (m - 1) / 2) * (m ! : R) := by
  let k := m * (m - 1) / 2
  have hvan : vandermondeProd (R := R) m ^ 2 =
      C ((-1 : R) ^ k) * dysonPoly (R := R) (fun _ : Fin m ↦ 1) := by
    rw [dysonPoly_const_one_eq, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, ← two_mul,
      pow_mul]
    simp
  have hexp : (Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ m - 1) =
      dysonExp (fun _ : Fin m ↦ 1) := by
    ext j
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hmult : Nat.multinomial (Finset.univ : Finset (Fin m)) (fun _ ↦ 1) = m ! := by
    simp [Nat.multinomial]
  rw [hvan, hexp, coeff_C_mul, coeff_dysonExp_dysonPoly, hmult]

/-- The coefficient of `∏_j X_j^{2(m - 1)}` in `vandermondeProd m ^ 4` equals `(2m)! / 2^m`. -/
theorem coeff_vandermondeProd_pow_four {R : Type*} [CommRing R] (m : ℕ) :
    (vandermondeProd (R := R) m ^ 4).coeff
        (Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ 2 * (m - 1)) =
      (((2 * m)! / 2 ^ m : ℕ) : R) := by
  have hexp : (Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ 2 * (m - 1)) =
      dysonExp (fun _ : Fin m ↦ 2) := by
    ext j
    simp [Finset.card_erase_of_mem (Finset.mem_univ j), Nat.mul_comm]
  have hmult : Nat.multinomial (Finset.univ : Finset (Fin m)) (fun _ ↦ 2) =
      (2 * m)! / 2 ^ m := by
    simp [Nat.multinomial, Nat.mul_comm m 2]
  rw [← dysonPoly_const_two_eq, hexp, coeff_dysonExp_dysonPoly, hmult]

private lemma two_mul_factorial_eq_two_pow_mul (m : ℕ) :
    (2 * m)! = 2 ^ m * (m ! * ∏ i : Fin m, (2 * i.val + 1)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hstep : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc, ih,
      Fin.prod_univ_castSucc, Nat.factorial_succ]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    ring

/-- `2 ^ m` divides `(2 * m)!` for every `m : ℕ`. -/
theorem two_pow_dvd_two_mul_factorial (m : ℕ) : 2 ^ m ∣ (2 * m)! :=
  ⟨m ! * ∏ i : Fin m, (2 * i.val + 1), two_mul_factorial_eq_two_pow_mul m⟩

/-- Explicit odd-double-factorial factorization `(2 * m)! / 2 ^ m = m! * ∏_{i < m} (2i + 1)`. -/
theorem two_mul_factorial_div_two_pow (m : ℕ) :
    (2 * m)! / 2 ^ m = m ! * ∏ i : Fin m, (2 * i.val + 1) := by
  rw [two_mul_factorial_eq_two_pow_mul, Nat.mul_div_cancel_left _ (by positivity)]

/-- When `(m! : R) ≠ 0`, `vandermondeProd m ^ 2` has exact total degree `m * (m - 1)`. -/
theorem totalDegree_vandermondeProd_sq_of_ne_zero {R : Type*} [CommRing R] {m : ℕ}
    (h : (m ! : R) ≠ 0) :
    (vandermondeProd (R := R) m ^ 2).totalDegree = m * (m - 1) := by
  let k := m * (m - 1) / 2
  refine le_antisymm ?_ ?_
  · have hvan : vandermondeProd (R := R) m ^ 2 =
        ((-1 : R) ^ k) • dysonPoly (R := R) (fun _ : Fin m ↦ 1) := by
      rw [Algebra.smul_def, algebraMap_eq, dysonPoly_const_one_eq, map_pow, map_neg, map_one,
        ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
    rw [hvan]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_dysonPoly_le _).trans ?_)
    simp [Nat.mul_comm]
  · let d : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ m - 1
    have hmem : d ∈ (vandermondeProd (R := R) m ^ 2).support := by
      rw [mem_support_iff, coeff_vandermondeProd_sq]
      intro hzero
      apply h
      have hmul := congr_arg ((-1 : R) ^ k * ·) hzero
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul] at hmul
      simpa using hmul
    have hle := le_totalDegree hmem
    have hdeg : (d.sum fun _ e ↦ e) = m * (m - 1) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp [d]
    rwa [hdeg] at hle

/-- When `(((2 * m)! / 2 ^ m : ℕ) : R) ≠ 0`, `vandermondeProd m ^ 4` has exact total degree
`2 * m * (m - 1)`. -/
theorem totalDegree_vandermondeProd_pow_four_of_ne_zero {R : Type*} [CommRing R] {m : ℕ}
    (h : (((2 * m)! / 2 ^ m : ℕ) : R) ≠ 0) :
    (vandermondeProd (R := R) m ^ 4).totalDegree = 2 * m * (m - 1) := by
  have hmult : Nat.multinomial (Finset.univ : Finset (Fin m)) (fun _ ↦ 2) =
      (2 * m)! / 2 ^ m := by
    simp [Nat.multinomial, Nat.mul_comm m 2]
  rw [← dysonPoly_const_two_eq, totalDegree_dysonPoly_of_ne_zero _ (hmult ▸ h)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end VandermondeSpecializations

end MvPolynomial
