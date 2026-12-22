module

public import PaperLib.NumberTheory.QSeries.TwoDissection

import PaperLib.NumberTheory.QSeries.AlacaParameterization
import PaperLib.NumberTheory.QSeries.ThetaDissection
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Hirschhorn Eta-Quotient $2$-Dissections and Modulo-$16$ Frobenius Helpers

Characteristic-free formal power-series $2$-dissections of Euler-product quotients over arbitrary
commutative rings $R$, together with modulo-$16$ prime-power Frobenius and scalar-lifting helpers
over $\mathbb{Z} / 16\mathbb{Z}$.

Writing $E_k := \mathrm{expand}\,k\,(\mathrm{pentagonalSeries}\,R) = E(X^k)$ for $k \ge 1$ and
$E_1 := E(X)$, this module establishes the $2$-dissections (and explicit even/odd components via
`PowerSeries.dissect 2`) of $E_1^{-2}$, $E_1^{-8}$, $E_3 / E_1$, $E_3^3 / E_1$, and $E_1 / E_3^3$,
as well as the $16$-th power Frobenius identity and coefficientwise lifts modulo $16$.

## Main declarations

* `PowerSeries.inv_pentagonalSeries_sq_two_dissection`,
  `PowerSeries.dissect_two_zero_inv_pentagonalSeries_sq`,
  `PowerSeries.dissect_two_one_inv_pentagonalSeries_sq`: $2$-dissection of $E(X)^{-2}$ in
  `Ring.inverse` form and its even/odd components.
* `PowerSeries.inv_pentagonalSeries_pow_eight_two_dissection`,
  `PowerSeries.dissect_two_zero_inv_pentagonalSeries_pow_eight`,
  `PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_eight`: $2$-dissection of $E(X)^{-8}$
  and its even/odd components.
* `PowerSeries.expand_three_mul_inv_pentagonalSeries_two_dissection`,
  `PowerSeries.dissect_two_zero_expand_three_mul_inv_pentagonalSeries`,
  `PowerSeries.dissect_two_one_expand_three_mul_inv_pentagonalSeries`: Hirschhorn's $2$-dissection
  of $E(X^3) / E(X)$ and its even/odd components.
* `PowerSeries.expand_three_cube_mul_inv_pentagonalSeries_two_dissection`,
  `PowerSeries.dissect_two_zero_expand_three_cube_mul_inv_pentagonalSeries`,
  `PowerSeries.dissect_two_one_expand_three_cube_mul_inv_pentagonalSeries`: $2$-dissection of
  $E(X^3)^3 / E(X)$ and its even/odd components.
* `PowerSeries.pentagonalSeries_mul_inv_expand_three_cube_two_dissection`,
  `PowerSeries.dissect_two_zero_pentagonalSeries_mul_inv_expand_three_cube`,
  `PowerSeries.dissect_two_one_pentagonalSeries_mul_inv_expand_three_cube`: $2$-dissection of
  $E(X) / E(X^3)^3$ and its even/odd components.
* `PowerSeries.expand_pentagonalSeries_pow_sixteen_zmod16`,
  `PowerSeries.ringInverse_expand_pentagonalSeries_pow_sixteen_zmod16`,
  `PowerSeries.two_nsmul_eq_of_map_zmod8_zmod16`,
  `PowerSeries.four_nsmul_eq_of_map_zmod4_zmod16`,
  `PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16`: modulo-$16$ Frobenius and scalar-lifting
  congruence helpers.

Following B. C. Berndt, *Ramanujan's Notebooks, Part III*,
Springer, 1991; M. D. Hirschhorn, *The Power of $q$*, Springer, 2017 (Eqs. (22.7.5) and
(30.10.3)); and E. H. M. Brietzke, R. da Silva, and J. A. Sellers, *Congruences related to an
eighth order mock theta function of Gordon and McIntosh*, J. Math. Anal. Appl. 479 (2019),
62–89.

## References

* Shane Chern, Robson da Silva, James A. Sellers, *Elementary Proofs of Arithmetic Properties
  for Schur-Type Overpartitions Modulo Small Powers of 2*, arXiv:2308.06425 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

/-! ### Private Algebraic Helpers -/

section PrivateHelpers

private lemma isUnit_expand_pow {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    IsUnit (expand m hm (pentagonalSeries R) ^ k) :=
  (isUnit_expand_pentagonalSeries R hm).pow k

private lemma expand_expand_eq {R : Type*} [CommRing R] {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hk : k ≠ 0) (h : m * n = k) (f : R⟦X⟧) :
    expand m hm (expand n hn f) = expand k hk f := by
  subst h; exact (expand_mul m hm n hn f).symm

private lemma constantCoeff_ringInverse_of_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) : constantCoeff (Ring.inverse f) = 1 := by
  have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  have h := congrArg constantCoeff (Ring.mul_inverse_cancel f hu)
  rw [map_mul, map_one, hf, one_mul] at h
  exact h

private lemma ringInverse_mul_ringInverse {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse a * Ring.inverse b = Ring.inverse (a * b) := by
  refine (ha.mul hb).mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ (ha.mul hb),
    show a * b * (Ring.inverse a * Ring.inverse b) =
      (a * Ring.inverse a) * (b * Ring.inverse b) by ring,
    Ring.mul_inverse_cancel _ ha, Ring.mul_inverse_cancel _ hb, mul_one]

private lemma mul_ringInverse_eq_add_of_mul {R : Type*} [CommRing R] {a u d₁ d₂ n₁ n₂ : R⟦X⟧}
    (hu : IsUnit u) (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂)
    (h : a * d₁ * d₂ = u * (n₁ * d₂ + n₂ * d₁)) :
    a * Ring.inverse u = n₁ * Ring.inverse d₁ + n₂ * Ring.inverse d₂ := by
  refine ((hu.mul hd₁).mul hd₂).mul_left_cancel ?_
  rw [show u * d₁ * d₂ * (a * Ring.inverse u) = a * d₁ * d₂ * (u * Ring.inverse u) by ring,
    Ring.mul_inverse_cancel _ hu, mul_one, h, mul_add, mul_add,
    show u * d₁ * d₂ * (n₁ * Ring.inverse d₁) = u * (n₁ * d₂) * (d₁ * Ring.inverse d₁) by ring,
    show u * d₁ * d₂ * (n₂ * Ring.inverse d₂) = u * (n₂ * d₁) * (d₂ * Ring.inverse d₂) by ring,
    Ring.mul_inverse_cancel _ hd₁, Ring.mul_inverse_cancel _ hd₂, mul_one, mul_one]

private lemma mul_ringInverse_eq_sub_of_mul {R : Type*} [CommRing R] {a u d₁ d₂ n₁ n₂ : R⟦X⟧}
    (hu : IsUnit u) (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂)
    (h : a * d₁ * d₂ = u * (n₁ * d₂ - n₂ * d₁)) :
    a * Ring.inverse u = n₁ * Ring.inverse d₁ - n₂ * Ring.inverse d₂ := by
  refine ((hu.mul hd₁).mul hd₂).mul_left_cancel ?_
  rw [show u * d₁ * d₂ * (a * Ring.inverse u) = a * d₁ * d₂ * (u * Ring.inverse u) by ring,
    Ring.mul_inverse_cancel _ hu, mul_one, h, mul_sub, mul_sub,
    show u * d₁ * d₂ * (n₁ * Ring.inverse d₁) = u * (n₁ * d₂) * (d₁ * Ring.inverse d₁) by ring,
    show u * d₁ * d₂ * (n₂ * Ring.inverse d₂) = u * (n₂ * d₁) * (d₂ * Ring.inverse d₂) by ring,
    Ring.mul_inverse_cancel _ hd₁, Ring.mul_inverse_cancel _ hd₂, mul_one, mul_one]

private lemma rescale_neg_one_pentagonalSeries_expand_three {R : Type*} [CommRing R] :
    expand 3 (NeZero.ne 3) (rescale (-1) (pentagonalSeries R)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 := by
  have h := congrArg (expand 3 (NeZero.ne 3)) (rescale_neg_one_pentagonalSeries_mul (R := R))
  rw [map_mul, map_mul, map_pow,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl] at h
  exact h

private lemma invOfUnit_eq_ringInverse {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) : invOfUnit f 1 = Ring.inverse f := by
  have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  refine hu.mul_left_cancel ?_
  rw [mul_invOfUnit f 1 hf, Ring.mul_inverse_cancel f hu]

end PrivateHelpers

/-! ### Part 1: Reciprocal-Square and Reciprocal-Eighth-Power $2$-Dissections -/

section ReciprocalPowers
variable {R : Type*} [CommRing R]

/-- $2$-dissection of $E(X)^{-2}$ in `Ring.inverse` form over any commutative ring `R`:
$E_1^{-2} = E_8^5 (E_2^5 E_{16}^2)^{-1} + 2 X E_4^2 E_{16}^2 (E_2^5 E_8)^{-1}$. -/
theorem inv_pentagonalSeries_sq_two_dissection :
    Ring.inverse (pentagonalSeries R ^ 2) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) +
        (2 : ℕ) • (X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R)))) := by
  have h := invOfUnit_pentagonalSeries_sq_two_dissect R
  have hc1 := constantCoeff_pentagonalSeries R
  have hc2 := constantCoeff_expand_pentagonalSeries (R := R) 2 (NeZero.ne 2)
  have hc8 := constantCoeff_expand_pentagonalSeries (R := R) 8 (NeZero.ne 8)
  have hc16 := constantCoeff_expand_pentagonalSeries (R := R) 16 (NeZero.ne 16)
  rw [invOfUnit_eq_ringInverse hc1, invOfUnit_eq_ringInverse hc2,
    invOfUnit_eq_ringInverse hc8, invOfUnit_eq_ringInverse hc16,
    Ring.inverse_pow, Ring.inverse_pow, Ring.inverse_pow] at h
  rw [h]
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5) :=
    isUnit_expand_pow (NeZero.ne 2) 5
  have hu8 : IsUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 8)
  have hu16 : IsUnit (expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) :=
    isUnit_expand_pow (NeZero.ne 16) 2
  rw [← ringInverse_mul_ringInverse hu2 hu16, ← ringInverse_mul_ringInverse hu2 hu8]
  simp only [mul_assoc]

private lemma inv_pentagonalSeries_sq_eq_expand_two :
    Ring.inverse (pentagonalSeries R ^ 2) =
      expand 2 (NeZero.ne 2) (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
        Ring.inverse (pentagonalSeries R ^ 5 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2)) +
      X * expand 2 (NeZero.ne 2) ((2 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 5 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R)))) := by
  have hd1 : IsUnit (pentagonalSeries R ^ 5 * expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2) :=
    ((isUnit_pentagonalSeries R).pow 5).mul (isUnit_expand_pow (NeZero.ne 8) 2)
  have hd2 : IsUnit (pentagonalSeries R ^ 5 * expand 4 (NeZero.ne 4) (pentagonalSeries R)) :=
    ((isUnit_pentagonalSeries R).pow 5).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 4))
  rw [inv_pentagonalSeries_sq_two_dissection]
  simp only [map_mul, map_pow, map_nsmul, expand_ringInverse_of_isUnit (NeZero.ne 2) hd1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) hd2,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl, mul_smul_comm]

/-- Even $2$-dissection component of $E(X)^{-2}$ in `Ring.inverse` form. -/
theorem dissect_two_zero_inv_pentagonalSeries_sq :
    dissect 2 0 (Ring.inverse (pentagonalSeries R ^ 2)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
        Ring.inverse (pentagonalSeries R ^ 5 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2) :=
  dissect_two_zero_of_eq inv_pentagonalSeries_sq_eq_expand_two

/-- Odd $2$-dissection component of $E(X)^{-2}$ in `Ring.inverse` form. -/
theorem dissect_two_one_inv_pentagonalSeries_sq :
    dissect 2 1 (Ring.inverse (pentagonalSeries R ^ 2)) =
      (2 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 5 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R))) :=
  dissect_two_one_of_eq inv_pentagonalSeries_sq_eq_expand_two

/-- $2$-dissection of $E(X)^{-8}$ over any commutative ring `R`:
$E_1^{-8} = E_4^{28} (E_2^{28} E_8^8)^{-1} + 8 X E_4^{16} (E_2^{24})^{-1} +
  16 X^2 E_4^4 E_8^8 (E_2^{20})^{-1}$. -/
theorem inv_pentagonalSeries_pow_eight_two_dissection :
    Ring.inverse (pentagonalSeries R ^ 8) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 28 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 28 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 8) +
        (8 : ℕ) • (X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 16 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 24))) +
        (16 : ℕ) • (X ^ 2 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 8 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 20))) := by
  set f1 := pentagonalSeries R
  set f2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set f4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  set f8 := expand 8 (NeZero.ne 8) (pentagonalSeries R)
  have hu2_14 : IsUnit (f2 ^ 14) := isUnit_expand_pow (NeZero.ne 2) 14
  have hu2_10 : IsUnit (f2 ^ 10) := isUnit_expand_pow (NeZero.ne 2) 10
  have hu8_4 : IsUnit (f8 ^ 4) := isUnit_expand_pow (NeZero.ne 8) 4
  have h4 := congrArg (· ^ 2) (inv_pentagonalSeries_pow_four_two_dissection (R := R))
  have hlhs : Ring.inverse (f1 ^ 4) ^ 2 = Ring.inverse (f1 ^ 8) := by
    rw [Ring.inverse_pow, ← pow_mul]
  have h11 : Ring.inverse (f2 ^ 14 * f8 ^ 4) ^ 2 = Ring.inverse (f2 ^ 28 * f8 ^ 8) := by
    rw [Ring.inverse_pow]; congr 1; ring
  have h22 : Ring.inverse (f2 ^ 10) ^ 2 = Ring.inverse (f2 ^ 20) := by
    rw [Ring.inverse_pow, ← pow_mul]
  have h12 : f8 ^ 4 * (Ring.inverse (f2 ^ 14 * f8 ^ 4) * Ring.inverse (f2 ^ 10)) =
      Ring.inverse (f2 ^ 24) := by
    rw [← ringInverse_mul_ringInverse hu2_14 hu8_4,
      show f8 ^ 4 * (Ring.inverse (f2 ^ 14) * Ring.inverse (f8 ^ 4) * Ring.inverse (f2 ^ 10)) =
        (f8 ^ 4 * Ring.inverse (f8 ^ 4)) * (Ring.inverse (f2 ^ 14) * Ring.inverse (f2 ^ 10)) by
        ring,
      Ring.mul_inverse_cancel _ hu8_4, one_mul, ringInverse_mul_ringInverse hu2_14 hu2_10,
      ← pow_add]
  rw [hlhs] at h4
  calc Ring.inverse (f1 ^ 8)
      = f4 ^ 28 * Ring.inverse (f2 ^ 14 * f8 ^ 4) ^ 2 +
          (8 : ℕ) • (X * (f4 ^ 16 * (f8 ^ 4 * (Ring.inverse (f2 ^ 14 * f8 ^ 4) *
            Ring.inverse (f2 ^ 10))))) +
          (16 : ℕ) • (X ^ 2 * (f4 ^ 4 * f8 ^ 8 * Ring.inverse (f2 ^ 10) ^ 2)) := by
            rw [h4]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    _ = f4 ^ 28 * Ring.inverse (f2 ^ 28 * f8 ^ 8) +
          (8 : ℕ) • (X * (f4 ^ 16 * Ring.inverse (f2 ^ 24))) +
          (16 : ℕ) • (X ^ 2 * (f4 ^ 4 * f8 ^ 8 * Ring.inverse (f2 ^ 20))) := by
            rw [h11, h12, h22]

private lemma inv_pentagonalSeries_pow_eight_eq_expand_two :
    Ring.inverse (pentagonalSeries R ^ 8) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 28 *
          Ring.inverse (pentagonalSeries R ^ 28 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 8) +
        (16 : ℕ) • (X * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 8 *
          Ring.inverse (pentagonalSeries R ^ 20)))) +
      X * expand 2 (NeZero.ne 2) ((8 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 16 *
        Ring.inverse (pentagonalSeries R ^ 24))) := by
  have hd1 : IsUnit (pentagonalSeries R ^ 28 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 8) :=
    ((isUnit_pentagonalSeries R).pow 28).mul (isUnit_expand_pow (NeZero.ne 4) 8)
  have hd2 : IsUnit (pentagonalSeries R ^ 20) := (isUnit_pentagonalSeries R).pow 20
  have hd3 : IsUnit (pentagonalSeries R ^ 24) := (isUnit_pentagonalSeries R).pow 24
  rw [inv_pentagonalSeries_pow_eight_two_dissection]
  simp only [map_add, map_mul, map_pow, map_nsmul, expand_X,
    expand_ringInverse_of_isUnit (NeZero.ne 2) hd1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) hd2,
    expand_ringInverse_of_isUnit (NeZero.ne 2) hd3,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl, mul_smul_comm]
  ring

/-- Even $2$-dissection component of $E(X)^{-8}$. -/
theorem dissect_two_zero_inv_pentagonalSeries_pow_eight :
    dissect 2 0 (Ring.inverse (pentagonalSeries R ^ 8)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 28 *
          Ring.inverse (pentagonalSeries R ^ 28 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 8) +
        (16 : ℕ) • (X * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 8 *
          Ring.inverse (pentagonalSeries R ^ 20))) :=
  dissect_two_zero_of_eq inv_pentagonalSeries_pow_eight_eq_expand_two

/-- Odd $2$-dissection component of $E(X)^{-8}$. -/
theorem dissect_two_one_inv_pentagonalSeries_pow_eight :
    dissect 2 1 (Ring.inverse (pentagonalSeries R ^ 8)) =
      (8 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 16 *
        Ring.inverse (pentagonalSeries R ^ 24)) :=
  dissect_two_one_of_eq inv_pentagonalSeries_pow_eight_eq_expand_two

end ReciprocalPowers

/-! ### Part 2: Hirschhorn's $2$-Dissection of $E(X^3)/E(X)$ -/

section QuotientE3OverE1

private lemma e3_over_e1_phi_diff_int :
    ramanujanPhi ℤ * expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) -
        rescale (-1) (ramanujanPhi ℤ) * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) =
      4 * X * (expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPsi ℤ)) *
        expand 6 (NeZero.ne 6) (rescale (-1) (ramanujanPsi ℤ))) := by
  have hp1 := ramanujanPhi_eq_expand_four_add (R := ℤ)
  have hm1 := rescale_neg_one_ramanujanPhi_eq_expand_four_sub (R := ℤ)
  have hp3 : expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) =
      expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) +
        (2 : ℕ) • (X ^ 3 * expand 24 (NeZero.ne 24) (ramanujanPsi ℤ)) := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hp1
    rw [map_add, map_nsmul, map_mul, expand_X,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl] at h
    exact h
  have hm3 : expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) =
      expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) -
        (2 : ℕ) • (X ^ 3 * expand 24 (NeZero.ne 24) (ramanujanPsi ℤ)) := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hm1
    rw [map_sub, map_nsmul, map_mul, expand_X,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl] at h
    exact h
  have hpsi := congrArg (expand 2 (NeZero.ne 2))
    (rescale_neg_one_ramanujanPsi_mul_expand_three_eq (R := ℤ))
  rw [map_mul, map_sub, map_mul, map_mul, map_mul, expand_X,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl] at hpsi
  have hprod1 := congrArg₂ (· * ·) hp1 hm3
  have hprod2 := congrArg₂ (· * ·) hm1 hp3
  rw [hpsi, hprod1, hprod2]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma e2_mul_e6_cleared_int :
    let f1 := pentagonalSeries ℤ
    let f2 := expand 2 (NeZero.ne 2) f1; let f4 := expand 4 (NeZero.ne 4) f1
    let f6 := expand 6 (NeZero.ne 6) f1; let f8 := expand 8 (NeZero.ne 8) f1
    let f12 := expand 12 (NeZero.ne 12) f1; let f16 := expand 16 (NeZero.ne 16) f1
    let f24 := expand 24 (NeZero.ne 24) f1; let f48 := expand 48 (NeZero.ne 48) f1
    f2 * f6 * (f8 ^ 2 * f12 * f48 ^ 2) * (f4 * f16 ^ 2 * f24 ^ 2) =
      f4 * f16 ^ 2 * f24 ^ 4 * (f4 * f16 ^ 2 * f24 ^ 2) -
        X ^ 2 * f8 ^ 4 * f12 * f48 ^ 2 * (f8 ^ 2 * f12 * f48 ^ 2) := by
  have ha1 : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
      expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 2) :=
    ((isUnit_expand_pow (NeZero.ne 4) 2).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 6))).mul (isUnit_expand_pow (NeZero.ne 24) 2)
  have ha2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
      expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 2 *
      expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 2) :=
    ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).mul
      (isUnit_expand_pow (NeZero.ne 8) 2)).mul (isUnit_expand_pow (NeZero.ne 12) 2)
  have h13 := congrArg (expand 2 (NeZero.ne 2))
    (pentagonalSeries_mul_expand_three_two_dissection (R := ℤ))
  simp only [map_sub, map_mul, map_pow, expand_X,
    expand_ringInverse_of_isUnit (NeZero.ne 2) ha1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) ha2,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 24) (NeZero.ne 48) rfl] at h13
  intro f1 f2 f4 f6 f8 f12 f16 f24 f48
  set g1 := f8 ^ 2 * f12 * f48 ^ 2
  set g2 := f4 * f16 ^ 2 * f24 ^ 2
  have hug1 : IsUnit g1 :=
    ((isUnit_expand_pow (NeZero.ne 8) 2).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 12))).mul (isUnit_expand_pow (NeZero.ne 48) 2)
  have hug2 : IsUnit g2 :=
    ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 4)).mul
      (isUnit_expand_pow (NeZero.ne 16) 2)).mul (isUnit_expand_pow (NeZero.ne 24) 2)
  have hm := congrArg (· * (g1 * g2)) h13
  rw [sub_mul] at hm
  calc f2 * f6 * g1 * g2 = f2 * f6 * (g1 * g2) := by ring
    _ = f4 * f16 ^ 2 * f24 ^ 4 * Ring.inverse g1 * (g1 * g2) -
          X ^ 2 * (f8 ^ 4 * f12 * f48 ^ 2 * Ring.inverse g2) * (g1 * g2) := hm
    _ = f4 * f16 ^ 2 * f24 ^ 4 * (g1 * Ring.inverse g1) * g2 -
          X ^ 2 * f8 ^ 4 * f12 * f48 ^ 2 * (g2 * Ring.inverse g2) * g1 := by ring
    _ = f4 * f16 ^ 2 * f24 ^ 4 * g2 - X ^ 2 * f8 ^ 4 * f12 * f48 ^ 2 * g1 := by
          rw [Ring.mul_inverse_cancel _ hug1, Ring.mul_inverse_cancel _ hug2]; ring

private lemma expand_three_mul_inv_pentagonalSeries_two_dissection_int :
    expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) * Ring.inverse (pentagonalSeries ℤ) =
      expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) * expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
          expand 16 (NeZero.ne 16) (pentagonalSeries ℤ) *
          expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) *
            expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) *
            expand 48 (NeZero.ne 48) (pentagonalSeries ℤ)) +
        X * (expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
          expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 2 *
          expand 48 (NeZero.ne 48) (pentagonalSeries ℤ) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries ℤ) *
            expand 24 (NeZero.ne 24) (pentagonalSeries ℤ))) := by
  set f1 := pentagonalSeries ℤ
  set f2 := expand 2 (NeZero.ne 2) f1
  set f3 := expand 3 (NeZero.ne 3) f1
  set f4 := expand 4 (NeZero.ne 4) f1
  set f6 := expand 6 (NeZero.ne 6) f1
  set f8 := expand 8 (NeZero.ne 8) f1
  set f12 := expand 12 (NeZero.ne 12) f1
  set f16 := expand 16 (NeZero.ne 16) f1
  set f24 := expand 24 (NeZero.ne 24) f1
  set f48 := expand 48 (NeZero.ne 48) f1
  set H := f3 * Ring.inverse f1
  set H0 := expand 2 (NeZero.ne 2) (dissect 2 0 H)
  set H1 := expand 2 (NeZero.ne 2) (dissect 2 1 H)
  set dE := f2 ^ 2 * f8 * f12 * f48
  set dO := f2 ^ 2 * f16 * f24
  set E := f4 * f6 * f16 * f24 ^ 2 * Ring.inverse dE
  set O := f6 * f8 ^ 2 * f48 * Ring.inverse dO
  have hu1 : IsUnit f1 := isUnit_pentagonalSeries ℤ
  have hu2 : IsUnit f2 := isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)
  have hu3 : IsUnit f3 := isUnit_expand_pentagonalSeries ℤ (NeZero.ne 3)
  have hu4 : IsUnit f4 := isUnit_expand_pentagonalSeries ℤ (NeZero.ne 4)
  have hu8 : IsUnit f8 := isUnit_expand_pentagonalSeries ℤ (NeZero.ne 8)
  have hu12 : IsUnit f12 := isUnit_expand_pentagonalSeries ℤ (NeZero.ne 12)
  have hu16 : IsUnit f16 := isUnit_expand_pentagonalSeries ℤ (NeZero.ne 16)
  have hu24 : IsUnit f24 := isUnit_expand_pentagonalSeries ℤ (NeZero.ne 24)
  have hu48 : IsUnit f48 := isUnit_expand_pentagonalSeries ℤ (NeZero.ne 48)
  have hudE : IsUnit dE := (((hu2.pow 2).mul hu8).mul hu12).mul hu48
  have hudO : IsUnit dO := ((hu2.pow 2).mul hu16).mul hu24
  have hHsplit : H = H0 + X * H1 := by
    have h := eq_sum_expand_dissect (NeZero.ne 2) H
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one] at h
    exact h
  have hHneg : rescale (-1) H = H0 - X * H1 := by
    have h := congrArg (rescale (-1)) hHsplit
    rw [map_add, map_mul (rescale (-1)) X H1, rescale_neg_one_X,
      rescale_neg_one_expand_even (NeZero.ne 2) (by decide),
      rescale_neg_one_expand_even (NeZero.ne 2) (by decide), neg_mul, ← sub_eq_add_neg] at h
    exact h
  have hHmul : H * rescale (-1) H * (f2 ^ 3 * f12) = f4 * f6 ^ 3 := by
    have hresH : rescale (-1) H =
        expand 3 (NeZero.ne 3) (rescale (-1) f1) * Ring.inverse (rescale (-1) f1) := by
      rw [show H = f3 * Ring.inverse f1 from rfl, map_mul,
        rescale_ringInverse_of_isUnit (-1) hu1,
        rescale_neg_one_expand_odd (NeZero.ne 3) (by decide)]
    have hres_u : IsUnit (rescale (-1) f1) := isUnit_rescale_pentagonalSeries ℤ (-1)
    refine ((hu1.mul hu3).mul hres_u).mul_right_cancel ?_
    calc H * rescale (-1) H * (f2 ^ 3 * f12) * (f1 * f3 * rescale (-1) f1)
        = (f1 * Ring.inverse f1) * (rescale (-1) f1 * Ring.inverse (rescale (-1) f1)) *
            (expand 3 (NeZero.ne 3) (rescale (-1) f1) * f3 * f12) * f2 ^ 3 * f3 := by
              rw [hresH]; ring
      _ = f6 ^ 3 * f2 ^ 3 * f3 := by
            rw [Ring.mul_inverse_cancel _ hu1, Ring.mul_inverse_cancel _ hres_u,
              rescale_neg_one_pentagonalSeries_expand_three]; ring
      _ = f4 * f6 ^ 3 * (f1 * f3 * rescale (-1) f1) := by
            rw [← rescale_neg_one_pentagonalSeries_mul (R := ℤ)]; ring
  have hEOdiff : (E ^ 2 - X ^ 2 * O ^ 2) * (f2 ^ 3 * f12) = f4 * f6 ^ 3 := by
    have h13c : f2 * f6 * (f8 ^ 2 * f12 * f48 ^ 2) * (f4 * f16 ^ 2 * f24 ^ 2) =
        f4 * f16 ^ 2 * f24 ^ 4 * (f4 * f16 ^ 2 * f24 ^ 2) -
          X ^ 2 * f8 ^ 4 * f12 * f48 ^ 2 * (f8 ^ 2 * f12 * f48 ^ 2) := e2_mul_e6_cleared_int
    refine ((hudE.pow 2).mul (hudO.pow 2)).mul_right_cancel ?_
    have hE' : E * dE = f4 * f6 * f16 * f24 ^ 2 := by
      rw [show E = f4 * f6 * f16 * f24 ^ 2 * Ring.inverse dE from rfl, mul_assoc,
        Ring.inverse_mul_cancel _ hudE, mul_one]
    have hO' : O * dO = f6 * f8 ^ 2 * f48 := by
      rw [show O = f6 * f8 ^ 2 * f48 * Ring.inverse dO from rfl, mul_assoc,
        Ring.inverse_mul_cancel _ hudO, mul_one]
    calc (E ^ 2 - X ^ 2 * O ^ 2) * (f2 ^ 3 * f12) * (dE ^ 2 * dO ^ 2)
        = ((E * dE) ^ 2 * dO ^ 2 - X ^ 2 * (O * dO) ^ 2 * dE ^ 2) * (f2 ^ 3 * f12) := by ring
      _ = (f4 * f16 ^ 2 * f24 ^ 4 * (f4 * f16 ^ 2 * f24 ^ 2) -
            X ^ 2 * f8 ^ 4 * f12 * f48 ^ 2 * (f8 ^ 2 * f12 * f48 ^ 2)) *
            (f2 ^ 7 * f6 ^ 2 * f12) := by
            rw [hE', hO']; simp only [dE, dO]; ring
      _ = f4 * f6 ^ 3 * (dE ^ 2 * dO ^ 2) := by
            rw [← h13c]; simp only [dE, dO]; ring
  have hDiffSq : H0 ^ 2 - X ^ 2 * H1 ^ 2 = E ^ 2 - X ^ 2 * O ^ 2 := by
    refine ((hu2.pow 3).mul hu12).mul_right_cancel ?_
    have h1 : H0 ^ 2 - X ^ 2 * H1 ^ 2 = H * rescale (-1) H := by rw [hHneg, hHsplit]; ring
    rw [h1, hHmul, hEOdiff]
  have hProd : H0 * H1 = E * O := by
    have hφm3 : expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) * f6 = f3 ^ 2 := by
      have h := congrArg (expand 3 (NeZero.ne 3)) (rescale_neg_one_ramanujanPhi_mul (R := ℤ))
      rw [map_mul, map_pow, expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl] at h
      exact h
    have hH2 : H ^ 2 * f2 ^ 5 = f4 ^ 2 * f6 * ramanujanPhi ℤ *
        expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) := by
      have hphi : ramanujanPhi ℤ * f1 ^ 2 * f4 ^ 2 = f2 ^ 5 :=
        ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := ℤ)
      calc H ^ 2 * f2 ^ 5
          = f3 ^ 2 * Ring.inverse f1 ^ 2 * (ramanujanPhi ℤ * f1 ^ 2 * f4 ^ 2) := by
              rw [hphi, show H = f3 * Ring.inverse f1 from rfl]; ring
        _ = (f1 * Ring.inverse f1) ^ 2 * f4 ^ 2 * ramanujanPhi ℤ * f3 ^ 2 := by ring
        _ = f4 ^ 2 * f6 * ramanujanPhi ℤ *
              expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) := by
              rw [Ring.mul_inverse_cancel _ hu1, ← hφm3]; ring
    have hH2neg : rescale (-1) H ^ 2 * f2 ^ 5 = f4 ^ 2 * f6 * rescale (-1) (ramanujanPhi ℤ) *
        expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) := by
      have h := congrArg (rescale (-1)) hH2
      have hφ3 : rescale (-1) (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ))) =
          expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) := by
        rw [rescale_neg_one_expand_odd (NeZero.ne 3) (by decide)]
        congr 1; ext n; rw [coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow]; norm_num
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        rescale_neg_one_expand_even (NeZero.ne 2) (by decide),
        rescale_neg_one_expand_even (NeZero.ne 4) (by decide),
        rescale_neg_one_expand_even (NeZero.ne 6) (by decide), hφ3] at h
      exact h
    have hψ2 : expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPsi ℤ)) * f4 = f2 * f8 := by
      have h := congrArg (expand 2 (NeZero.ne 2)) (rescale_neg_one_ramanujanPsi_mul (R := ℤ))
      rw [map_mul, map_mul,
        expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
        expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl] at h
      exact h
    have hψ6 : expand 6 (NeZero.ne 6) (rescale (-1) (ramanujanPsi ℤ)) * f12 = f6 * f24 := by
      have h := congrArg (expand 6 (NeZero.ne 6)) (rescale_neg_one_ramanujanPsi_mul (R := ℤ))
      rw [map_mul, map_mul,
        expand_expand_eq (NeZero.ne 6) (NeZero.ne 2) (NeZero.ne 12) rfl,
        expand_expand_eq (NeZero.ne 6) (NeZero.ne 4) (NeZero.ne 24) rfl] at h
      exact h
    have hEO : E * O * (f2 ^ 5 * f4 * f12) = f2 * f4 ^ 2 * f6 ^ 2 * f8 * f24 := by
      refine (hudE.mul hudO).mul_right_cancel ?_
      calc E * O * (f2 ^ 5 * f4 * f12) * (dE * dO)
          = (f4 * f6 * f16 * f24 ^ 2) * (f6 * f8 ^ 2 * f48) * (dE * Ring.inverse dE) *
              (dO * Ring.inverse dO) * (f2 ^ 5 * f4 * f12) := by ring
        _ = f2 * f4 ^ 2 * f6 ^ 2 * f8 * f24 * (dE * dO) := by
              rw [Ring.mul_inverse_cancel _ hudE, Ring.mul_inverse_cancel _ hudO]
              simp only [dE, dO]; ring
    have hL : 4 * X * (H0 * H1 * (f2 ^ 5 * f4 * f12)) =
        4 * X * (f2 * f4 ^ 2 * f6 ^ 2 * f8 * f24) := by
      calc 4 * X * (H0 * H1 * (f2 ^ 5 * f4 * f12))
          = (H ^ 2 * f2 ^ 5 - rescale (-1) H ^ 2 * f2 ^ 5) * (f4 * f12) := by
              rw [hHneg, hHsplit]; ring
        _ = f4 ^ 2 * f6 * (ramanujanPhi ℤ *
              expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) -
              rescale (-1) (ramanujanPhi ℤ) * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ)) *
              (f4 * f12) := by rw [hH2, hH2neg]; ring
        _ = 4 * X * f4 ^ 2 * f6 *
              (expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPsi ℤ)) * f4) *
              (expand 6 (NeZero.ne 6) (rescale (-1) (ramanujanPsi ℤ)) * f12) := by
              rw [e3_over_e1_phi_diff_int]; ring
        _ = 4 * X * (f2 * f4 ^ 2 * f6 ^ 2 * f8 * f24) := by rw [hψ2, hψ6]; ring
    have h4X : (4 * X) * (H0 * H1 * (f2 ^ 5 * f4 * f12) - E * O * (f2 ^ 5 * f4 * f12)) = 0 := by
      linear_combination hL - 4 * X * hEO
    have h4Xne : (4 * X : ℤ⟦X⟧) ≠ 0 := fun h ↦ by
      have hc := congrArg (coeff 1) h
      rw [show (4 : ℤ⟦X⟧) = C 4 from rfl, coeff_C_mul, coeff_X, map_zero] at hc
      norm_num at hc
    have hcancel := sub_eq_zero.mp ((mul_eq_zero.mp h4X).resolve_left h4Xne)
    exact (((hu2.pow 5).mul hu4).mul hu12).mul_right_cancel hcancel
  have hFactor : (H0 ^ 2 - E ^ 2) * (H0 ^ 2 + X ^ 2 * O ^ 2) = 0 := by
    calc (H0 ^ 2 - E ^ 2) * (H0 ^ 2 + X ^ 2 * O ^ 2)
        = H0 ^ 2 * ((H0 ^ 2 - X ^ 2 * H1 ^ 2) - (E ^ 2 - X ^ 2 * O ^ 2)) +
            X ^ 2 * ((H0 * H1) ^ 2 - (E * O) ^ 2) := by ring
      _ = 0 := by rw [hDiffSq, hProd]; ring
  have hccH0 : constantCoeff H0 = 1 := by
    rw [show H0 = expand 2 (NeZero.ne 2) (dissect 2 0 H) from rfl, constantCoeff_expand,
      ← coeff_zero_eq_constantCoeff, coeff_dissect, mul_zero, add_zero, coeff_zero_eq_constantCoeff,
      show H = f3 * Ring.inverse f1 from rfl, map_mul,
      constantCoeff_expand_pentagonalSeries 3 (NeZero.ne 3),
      constantCoeff_ringInverse_of_one (constantCoeff_pentagonalSeries ℤ), mul_one]
  have hccE : constantCoeff E = 1 := by
    have hccdE : constantCoeff dE = 1 := by
      simp [dE, f1, f2, f8, f12, f48]
    simp [E, f1, f4, f6, f16, f24, constantCoeff_ringInverse_of_one hccdE]
  have hsum_ne : H0 ^ 2 + X ^ 2 * O ^ 2 ≠ 0 := fun h ↦ by
    have hc := congrArg constantCoeff h
    simp [hccH0] at hc
  have hH0sq : H0 ^ 2 = E ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_right hsum_ne)
  have hH0 : H0 = E := eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (2 : ℕ) ≠ 0)
    hccH0 hccE hH0sq
  have huE : IsUnit E := isUnit_iff_constantCoeff.mpr (by rw [hccE]; exact isUnit_one)
  have hH1 : H1 = O := huE.mul_left_cancel (hH0 ▸ hProd)
  rw [hHsplit, hH0, hH1]


section QuotientE3OverE1Gen
variable {R : Type*} [CommRing R]

/-- Hirschhorn's $2$-dissection of $E(X^3)/E(X)$ over any commutative ring `R`:
$E_3 E_1^{-1} = E_4 E_6 E_{16} E_{24}^2 (E_2^2 E_8 E_{12} E_{48})^{-1} +
  X E_6 E_8^2 E_{48} (E_2^2 E_{16} E_{24})^{-1}$. -/
theorem expand_three_mul_inv_pentagonalSeries_two_dissection :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) * expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) *
            expand 48 (NeZero.ne 48) (pentagonalSeries R)) +
        X * (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 48 (NeZero.ne 48) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) *
            expand 24 (NeZero.ne 24) (pentagonalSeries R))) := by
  have hd1 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
      expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) *
      expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) *
      expand 48 (NeZero.ne 48) (pentagonalSeries ℤ)) :=
    (((isUnit_expand_pow (NeZero.ne 2) 2).mul (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 8))).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 12))).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 48))
  have hd2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
      expand 16 (NeZero.ne 16) (pentagonalSeries ℤ) *
      expand 24 (NeZero.ne 24) (pentagonalSeries ℤ)) :=
    ((isUnit_expand_pow (NeZero.ne 2) 2).mul (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 16))).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 24))
  have h := congrArg (map (Int.castRingHom R))
    expand_three_mul_inv_pentagonalSeries_two_dissection_int
  simpa only [map_add, map_mul, map_pow, map_X, map_expand, map_pentagonalSeries,
    map_ringInverse_of_isUnit _ (isUnit_pentagonalSeries ℤ),
    map_ringInverse_of_isUnit _ hd1, map_ringInverse_of_isUnit _ hd2] using h

private lemma expand_three_mul_inv_pentagonalSeries_eq_expand_two :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R))) +
      X * expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 24 (NeZero.ne 24) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R))) := by
  have hd1 : IsUnit (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
      expand 24 (NeZero.ne 24) (pentagonalSeries R)) :=
    ((((isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 4))).mul
      (isUnit_expand_pentagonalSeries R (NeZero.ne 6))).mul
      (isUnit_expand_pentagonalSeries R (NeZero.ne 24))
  have hd2 : IsUnit (pentagonalSeries R ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries R) *
      expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
    (((isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 8))).mul
      (isUnit_expand_pentagonalSeries R (NeZero.ne 12))
  rw [expand_three_mul_inv_pentagonalSeries_two_dissection]
  simp only [map_mul, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 2) hd1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) hd2,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 24) (NeZero.ne 48) rfl]

/-- Even $2$-dissection component of $E(X^3)/E(X)$. -/
theorem dissect_two_zero_expand_three_mul_inv_pentagonalSeries :
    dissect 2 0 (expand 3 (NeZero.ne 3) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R)) :=
  dissect_two_zero_of_eq expand_three_mul_inv_pentagonalSeries_eq_expand_two

/-- Odd $2$-dissection component of $E(X^3)/E(X)$. -/
theorem dissect_two_one_expand_three_mul_inv_pentagonalSeries :
    dissect 2 1 (expand 3 (NeZero.ne 3) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R)) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 24 (NeZero.ne 24) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
  dissect_two_one_of_eq expand_three_mul_inv_pentagonalSeries_eq_expand_two

end QuotientE3OverE1Gen

end QuotientE3OverE1

/-! ### Part 3: Hirschhorn's $2$-Dissections of $E(X^3)^3/E(X)$ and $E(X)/E(X^3)^3$ -/

section CubicQuotients

private lemma expand_three_cube_two_dissect_cleared_int :
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) *
        expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3 =
      (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2 +
        X * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 4) *
        pentagonalSeries ℤ := by
  set f1 := pentagonalSeries ℤ
  set f2 := expand 2 (NeZero.ne 2) f1
  set f3 := expand 3 (NeZero.ne 3) f1
  set f4 := expand 4 (NeZero.ne 4) f1
  set f6 := expand 6 (NeZero.ne 6) f1
  set f12 := expand 12 (NeZero.ne 12) f1
  set t := aawT ℤ
  set B := 1 + X * t
  set C := 1 + (2 : ℕ) • (X * t)
  have h1 := pentagonalSeries_pow_24_aaw (R := ℤ)
  have h2 := expand_two_pentagonalSeries_pow_24_aaw (R := ℤ)
  have h3 := expand_three_pentagonalSeries_pow_24_aaw (R := ℤ)
  have h4 := expand_four_pentagonalSeries_pow_24_aaw (R := ℤ)
  have h6 := expand_six_pentagonalSeries_pow_24_aaw (R := ℤ)
  have h12 := expand_twelve_pentagonalSeries_pow_24_aaw (R := ℤ)
  have hpart1 : f4 ^ 3 * f6 ^ 2 * f1 * C = f2 ^ 2 * f12 * f3 ^ 3 * B := by
    refine eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (24 : ℕ) ≠ 0) ?_ ?_ ?_
    · simp [f1, f4, f6, C]
    · simp [f1, f2, f3, f12, B]
    · calc (f4 ^ 3 * f6 ^ 2 * f1 * C) ^ 24
          = (f4 ^ 24) ^ 3 * (f6 ^ 24) ^ 2 * f1 ^ 24 * C ^ 24 := by ring
        _ = (f2 ^ 24) ^ 2 * f12 ^ 24 * (f3 ^ 24) ^ 3 * B ^ 24 := by
              rw [h1, h2, h3, h4, h6, h12]; ring
        _ = (f2 ^ 2 * f12 * f3 ^ 3 * B) ^ 24 := by ring
  have hpart2 : f12 ^ 3 * f1 * C = f4 * f3 ^ 3 * t := by
    refine eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (24 : ℕ) ≠ 0) ?_ ?_ ?_
    · simp [f1, f12, C]
    · simp [f1, f3, f4, t]
    · calc (f12 ^ 3 * f1 * C) ^ 24
          = (f12 ^ 24) ^ 3 * f1 ^ 24 * C ^ 24 := by ring
        _ = f4 ^ 24 * (f3 ^ 24) ^ 3 * t ^ 24 := by rw [h1, h3, h4, h12]; ring
        _ = (f4 * f3 ^ 3 * t) ^ 24 := by ring
  have huC : IsUnit C := isUnit_iff_constantCoeff.mpr (by simp [C])
  refine huC.mul_right_cancel ?_
  calc f2 ^ 2 * f4 * f12 * f3 ^ 3 * C
      = f4 * (f2 ^ 2 * f12 * f3 ^ 3 * B) + X * f2 ^ 2 * f12 * (f4 * f3 ^ 3 * t) := by
          simp only [B, C, nsmul_eq_mul, Nat.cast_ofNat]; ring
    _ = f4 * (f4 ^ 3 * f6 ^ 2 * f1 * C) + X * f2 ^ 2 * f12 * (f12 ^ 3 * f1 * C) := by
          rw [← hpart1, ← hpart2]
    _ = (f4 ^ 4 * f6 ^ 2 + X * f2 ^ 2 * f12 ^ 4) * f1 * C := by ring

private lemma expand_three_cube_two_dissect_cleared {R : Type*} [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 =
      (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 +
        X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4) *
        pentagonalSeries R := by
  have h := congrArg (map (Int.castRingHom R)) expand_three_cube_two_dissect_cleared_int
  simpa only [map_add, map_mul, map_pow, map_X, map_expand, map_pentagonalSeries] using h

section CubicQuotientsGen
variable {R : Type*} [CommRing R]

/-- Hirschhorn's $2$-dissection of $E(X^3)^3 / E(X)$ over any commutative ring `R`:
$E_3^3 E_1^{-1} = E_4^3 E_6^2 (E_2^2 E_{12})^{-1} + X E_{12}^3 E_4^{-1}$. -/
theorem expand_three_cube_mul_inv_pentagonalSeries_two_dissection :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 * Ring.inverse (pentagonalSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) +
        X * (expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R))) := by
  rw [← mul_assoc (X : R⟦X⟧)]
  refine mul_ringInverse_eq_add_of_mul (isUnit_pentagonalSeries R)
    ((isUnit_expand_pow (NeZero.ne 2) 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 12)))
    (isUnit_expand_pentagonalSeries R (NeZero.ne 4)) ?_
  have hc := expand_three_cube_two_dissect_cleared (R := R)
  linear_combination hc

private lemma expand_three_cube_mul_inv_pentagonalSeries_eq_expand_two :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 * Ring.inverse (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R))) +
      X * expand 2 (NeZero.ne 2) (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R))) := by
  have hd1 : IsUnit (pentagonalSeries R ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
    ((isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 6))
  have hd2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  rw [expand_three_cube_mul_inv_pentagonalSeries_two_dissection]
  simp only [map_mul, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 2) hd1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) hd2,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl]

/-- Even $2$-dissection component of $E(X^3)^3 / E(X)$. -/
theorem dissect_two_zero_expand_three_cube_mul_inv_pentagonalSeries :
    dissect 2 0 (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
  dissect_two_zero_of_eq expand_three_cube_mul_inv_pentagonalSeries_eq_expand_two

/-- Odd $2$-dissection component of $E(X^3)^3 / E(X)$. -/
theorem dissect_two_one_expand_three_cube_mul_inv_pentagonalSeries :
    dissect 2 1 (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R)) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
  dissect_two_one_of_eq expand_three_cube_mul_inv_pentagonalSeries_eq_expand_two

/-- Hirschhorn's $2$-dissection of $E(X) / E(X^3)^3$ over any commutative ring `R`:
$E_1 (E_3^3)^{-1} = E_2 E_4^2 E_{12}^2 (E_6^7)^{-1} - X E_2^3 E_{12}^6 (E_4^2 E_6^9)^{-1}$. -/
theorem pentagonalSeries_mul_inv_expand_three_cube_two_dissection :
    pentagonalSeries R * Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 7) -
        X * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 6 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9)) := by
  set f1 := pentagonalSeries R
  set f2 := expand 2 (NeZero.ne 2) f1
  set f3 := expand 3 (NeZero.ne 3) f1
  set f4 := expand 4 (NeZero.ne 4) f1
  set f6 := expand 6 (NeZero.ne 6) f1
  set f12 := expand 12 (NeZero.ne 12) f1
  have hres := congrArg (rescale (-1)) (expand_three_cube_two_dissect_cleared (R := R))
  simp only [map_add, map_mul, map_pow, rescale_neg_one_X,
    rescale_neg_one_expand_even (NeZero.ne 2) (by decide),
    rescale_neg_one_expand_even (NeZero.ne 4) (by decide),
    rescale_neg_one_expand_even (NeZero.ne 6) (by decide),
    rescale_neg_one_expand_even (NeZero.ne 12) (by decide),
    rescale_neg_one_expand_odd (NeZero.ne 3) (by decide),
    neg_mul, ← sub_eq_add_neg] at hres
  have hcleared : f1 * f4 ^ 2 * f6 ^ 9 =
      f3 ^ 3 * (f2 * f4 ^ 4 * f6 ^ 2 * f12 ^ 2 - X * f2 ^ 3 * f12 ^ 6) := by
    refine ((isUnit_expand_pow (NeZero.ne 2) 2).mul
      (isUnit_expand_pentagonalSeries R (NeZero.ne 12))).mul_left_cancel ?_
    calc f2 ^ 2 * f12 * (f1 * f4 ^ 2 * f6 ^ 9)
        = (f2 ^ 2 * f4 * f12 * expand 3 (NeZero.ne 3) (rescale (-1) f1) ^ 3) *
            (f1 * f4 * f3 ^ 3 * f12 ^ 3) := by
            rw [show f6 ^ 9 = (f6 ^ 3) ^ 3 by ring,
              ← rescale_neg_one_pentagonalSeries_expand_three (R := R)]; ring
      _ = ((f4 ^ 4 * f6 ^ 2 - X * f2 ^ 2 * f12 ^ 4) * rescale (-1) f1) *
            (f1 * f4 * f3 ^ 3 * f12 ^ 3) := by rw [hres]
      _ = (f4 ^ 4 * f6 ^ 2 - X * f2 ^ 2 * f12 ^ 4) * (rescale (-1) f1 * f1 * f4) *
            (f3 ^ 3 * f12 ^ 3) := by ring
      _ = f2 ^ 2 * f12 * (f3 ^ 3 * (f2 * f4 ^ 4 * f6 ^ 2 * f12 ^ 2 - X * f2 ^ 3 * f12 ^ 6)) := by
            rw [rescale_neg_one_pentagonalSeries_mul (R := R)]; ring
  rw [← mul_assoc (X : R⟦X⟧)]
  refine mul_ringInverse_eq_sub_of_mul (isUnit_expand_pow (NeZero.ne 3) 3)
    (isUnit_expand_pow (NeZero.ne 6) 7)
    ((isUnit_expand_pow (NeZero.ne 4) 2).mul (isUnit_expand_pow (NeZero.ne 6) 9)) ?_
  linear_combination f6 ^ 7 * hcleared

private lemma pentagonalSeries_mul_inv_expand_three_cube_eq_expand_two :
    pentagonalSeries R * Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7)) +
      X * expand 2 (NeZero.ne 2) (-(pentagonalSeries R ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9))) := by
  have hd1 : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7) :=
    isUnit_expand_pow (NeZero.ne 3) 7
  have hd2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9) :=
    (isUnit_expand_pow (NeZero.ne 2) 2).mul (isUnit_expand_pow (NeZero.ne 3) 9)
  rw [pentagonalSeries_mul_inv_expand_three_cube_two_dissection, sub_eq_add_neg]
  simp only [map_mul, map_pow, map_neg, expand_ringInverse_of_isUnit (NeZero.ne 2) hd1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) hd2,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl, mul_neg]

/-- Even $2$-dissection component of $E(X) / E(X^3)^3$. -/
theorem dissect_two_zero_pentagonalSeries_mul_inv_expand_three_cube :
    dissect 2 0 (pentagonalSeries R *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3)) =
      pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7) :=
  dissect_two_zero_of_eq pentagonalSeries_mul_inv_expand_three_cube_eq_expand_two

/-- Odd $2$-dissection component of $E(X) / E(X^3)^3$. -/
theorem dissect_two_one_pentagonalSeries_mul_inv_expand_three_cube :
    dissect 2 1 (pentagonalSeries R *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3)) =
      -(pentagonalSeries R ^ 3 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9)) :=
  dissect_two_one_of_eq pentagonalSeries_mul_inv_expand_three_cube_eq_expand_two

end CubicQuotientsGen

end CubicQuotients

/-! ### Part 4: Modulo-$16$ Frobenius and Scalar-Lifting Helpers -/

section ModSixteenFrobenius

private lemma nsmul_eq_of_map_zmod {d m : ℕ} [NeZero m] (hd : d ∣ m) {f g : (ZMod m)⟦X⟧}
    (h : map (ZMod.castHom hd (ZMod d)) f = map (ZMod.castHom hd (ZMod d)) g) :
    (m / d) • f = (m / d) • g := by
  ext n; rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  have hn := congrArg (coeff n) h
  rw [coeff_map, coeff_map, ← ZMod.natCast_zmod_val (coeff n f),
    ← ZMod.natCast_zmod_val (coeff n g), map_natCast, map_natCast,
    ZMod.natCast_eq_natCast_iff] at hn
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hn.symm
  have hdiff : ((m / d : ℕ) : ZMod m) * ((coeff n f).val - (coeff n g).val) = 0 := by
    have hmul : ((m / d : ℕ) : ℤ) * ((coeff n f).val - (coeff n g).val) = (m : ℤ) * t := by
      rw [ht, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd]
    have hcast := congrArg (Int.cast : ℤ → ZMod m) hmul
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, ZMod.natCast_self, zero_mul] at hcast
    exact hcast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_sub, sub_eq_zero] at hdiff
  exact hdiff

/-- Frobenius $16$-th power identity in `(ZMod 16)⟦X⟧`. -/
theorem expand_pentagonalSeries_pow_sixteen_zmod16 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    expand m hm (pentagonalSeries (ZMod 16)) ^ (16 * k) =
      expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm) (pentagonalSeries (ZMod 16)) ^ (8 * k) := by
  simpa using expand_pentagonalSeries_pow_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 4) hm k

/-- Unit-inverse Frobenius $16$-th power identity in `(ZMod 16)⟦X⟧`. -/
theorem ringInverse_expand_pentagonalSeries_pow_sixteen_zmod16 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    Ring.inverse (expand m hm (pentagonalSeries (ZMod 16))) ^ (16 * k) =
      Ring.inverse (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 16))) ^ (8 * k) := by
  simpa using
    ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 4) hm k

/-- Scalar-lift from `ZMod 8` to `ZMod 16`: equal reductions modulo `8` yield equal `2 • ·` in
`(ZMod 16)⟦X⟧`. -/
theorem two_nsmul_eq_of_map_zmod8_zmod16 {f g : (ZMod 16)⟦X⟧}
    (h : map (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)) f =
      map (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)) g) :
    (2 : ℕ) • f = (2 : ℕ) • g :=
  nsmul_eq_of_map_zmod (by decide : 8 ∣ 16) h

/-- Scalar-lift from `ZMod 4` to `ZMod 16`: equal reductions modulo `4` yield equal `4 • ·` in
`(ZMod 16)⟦X⟧`. -/
theorem four_nsmul_eq_of_map_zmod4_zmod16 {f g : (ZMod 16)⟦X⟧}
    (h : map (ZMod.castHom (by decide : 4 ∣ 16) (ZMod 4)) f =
      map (ZMod.castHom (by decide : 4 ∣ 16) (ZMod 4)) g) :
    (4 : ℕ) • f = (4 : ℕ) • g :=
  nsmul_eq_of_map_zmod (by decide : 4 ∣ 16) h

/-- Scalar-lift from `ZMod 2` to `ZMod 16`: equal reductions modulo `2` yield equal `8 • ·` in
`(ZMod 16)⟦X⟧`. -/
theorem eight_nsmul_eq_of_map_zmod2_zmod16 {f g : (ZMod 16)⟦X⟧}
    (h : map (ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2)) f =
      map (ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2)) g) :
    (8 : ℕ) • f = (8 : ℕ) • g :=
  nsmul_eq_of_map_zmod (by decide : 2 ∣ 16) h

end ModSixteenFrobenius

end PowerSeries
