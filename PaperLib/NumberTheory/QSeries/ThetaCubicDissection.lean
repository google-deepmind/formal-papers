module

public import PaperLib.NumberTheory.QSeries.ThetaDissection

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Cubic Theta Identities and Three-Dissections via the Eisenstein Norm

This module develops the Eisenstein-integer norm identity for Euler's pentagonal series
`PowerSeries.pentagonalSeries`, the resulting cubic theta identities over arbitrary commutative
rings, and the classical $3$-dissections of $E(X^2)/E(X)^2$, $\psi(X)^{-1}$,
$E(X^2)/(E(X) E(X^4))$, and $E(X^2)^3/E(X)^3$.

## Main declarations

* `PowerSeries.expand_three_pow_nine_mul_expand_two_pow_four_sub`,
  `PowerSeries.pentagonalSeries_mul_expand_two_cube_mul_expand_three_pow_nine`: characteristic-free
  cubic theta-pentagonal identities over any commutative ring $R$.
* `PowerSeries.expand_two_mul_inv_pentagonalSeries_sq_cleared`,
  `PowerSeries.expand_two_mul_inv_pentagonalSeries_sq_three_dissect`, and their `dissect 3`
  corollaries for $E(X^2) E(X)^{-2}$.
* `PowerSeries.invOfUnit_ramanujanPsi_three_dissect_cleared`,
  `PowerSeries.pentagonalSeries_mul_inv_expand_two_sq_cleared`,
  `PowerSeries.invOfUnit_ramanujanPsi_three_dissect`,
  `PowerSeries.pentagonalSeries_mul_inv_expand_two_sq_three_dissect`, and their `dissect 3`
  corollaries for $\psi(X)^{-1} = E(X) E(X^2)^{-2}$.
* `PowerSeries.expand_two_mul_inv_pentagonalSeries_expand_four_cleared`,
  `PowerSeries.expand_two_mul_inv_pentagonalSeries_expand_four_three_dissect`, and their
  `dissect 3` corollaries for $E(X^2) E(X)^{-1} E(X^4)^{-1}$.
* `PowerSeries.expand_two_cube_mul_inv_pentagonalSeries_cube_cleared`,
  `PowerSeries.expand_two_cube_mul_inv_pentagonalSeries_cube_three_dissect`, and their
  `dissect 3` corollaries for $E(X^2)^3 E(X)^{-3}$.

## References

* Robson da Silva, James A. Sellers, *Arithmetic Properties Satisfied by a Recent Integer
  Partition Function of Dombos*, arXiv:2606.17440 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Private Eisenstein Ring and Cubic Pentagonal Norm -/

section EisensteinNorm

private structure EisensteinInt where
  re : ℤ
  im : ℤ

private lemma EisensteinInt.ext {x y : EisensteinInt} (hre : x.re = y.re)
    (him : x.im = y.im) : x = y := by
  cases x; cases y; simp only at hre him; subst hre; subst him; rfl

private instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩

private instance : One EisensteinInt := ⟨⟨1, 0⟩⟩

private instance : Add EisensteinInt := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩

private instance : Neg EisensteinInt := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩

private instance : Sub EisensteinInt := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩

private instance : Mul EisensteinInt :=
  ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

private instance : NatCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩

private instance : IntCast EisensteinInt := ⟨fun k ↦ ⟨k, 0⟩⟩

@[simp] private lemma eisenstein_zero_re : (0 : EisensteinInt).re = 0 := rfl

@[simp] private lemma eisenstein_zero_im : (0 : EisensteinInt).im = 0 := rfl

@[simp] private lemma eisenstein_one_re : (1 : EisensteinInt).re = 1 := rfl

@[simp] private lemma eisenstein_one_im : (1 : EisensteinInt).im = 0 := rfl

@[simp] private lemma eisenstein_add_re (x y : EisensteinInt) : (x + y).re = x.re + y.re := rfl

@[simp] private lemma eisenstein_add_im (x y : EisensteinInt) : (x + y).im = x.im + y.im := rfl

@[simp] private lemma eisenstein_neg_re (x : EisensteinInt) : (-x).re = -x.re := rfl

@[simp] private lemma eisenstein_neg_im (x : EisensteinInt) : (-x).im = -x.im := rfl

@[simp] private lemma eisenstein_sub_re (x y : EisensteinInt) : (x - y).re = x.re - y.re := rfl

@[simp] private lemma eisenstein_sub_im (x y : EisensteinInt) : (x - y).im = x.im - y.im := rfl

@[simp] private lemma eisenstein_mul_re (x y : EisensteinInt) :
    (x * y).re = x.re * y.re - x.im * y.im := rfl

@[simp] private lemma eisenstein_mul_im (x y : EisensteinInt) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

private instance : CommRing EisensteinInt where
  add_assoc a b c := by apply EisensteinInt.ext <;> simp <;> ring
  zero_add a := by apply EisensteinInt.ext <;> simp
  add_zero a := by apply EisensteinInt.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply EisensteinInt.ext <;> simp
  add_comm a b := by apply EisensteinInt.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply EisensteinInt.ext <;> simp <;> ring
  left_distrib a b c := by apply EisensteinInt.ext <;> simp <;> ring
  right_distrib a b c := by apply EisensteinInt.ext <;> simp <;> ring
  zero_mul a := by apply EisensteinInt.ext <;> simp
  mul_zero a := by apply EisensteinInt.ext <;> simp
  mul_assoc a b c := by apply EisensteinInt.ext <;> simp <;> ring
  one_mul a := by apply EisensteinInt.ext <;> simp
  mul_one a := by apply EisensteinInt.ext <;> simp
  mul_comm a b := by apply EisensteinInt.ext <;> simp <;> ring
  natCast_zero := rfl
  natCast_succ n := by apply EisensteinInt.ext <;> [exact Nat.cast_succ n; exact (add_zero 0).symm]
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    apply EisensteinInt.ext <;> [exact (by change Int.negSucc n = -((n : ℤ) + 1); omega); rfl]

private lemma intCast_eisenstein_injective : Function.Injective (Int.cast : ℤ → EisensteinInt) :=
  fun _ _ h ↦ congrArg EisensteinInt.re h

private def omegaE : EisensteinInt := ⟨0, 1⟩

private lemma omegaE_sq_add_omegaE_add_one : omegaE ^ 2 + omegaE + 1 = 0 := by
  apply EisensteinInt.ext <;> decide

private lemma omegaE_cube : omegaE ^ 3 = 1 := by apply EisensteinInt.ext <;> decide

private lemma omegaE_pow_three_mul (k : ℕ) : omegaE ^ (3 * k) = 1 := by
  rw [pow_mul, omegaE_cube, one_pow]

private lemma omegaE_pow_four : omegaE ^ 4 = omegaE := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, omegaE_cube, one_mul, pow_one]

private lemma eisenstein_cubic_sub (A B : EisensteinInt⟦X⟧) :
    (A - B) * (A - C omegaE * B) * (A - C (omegaE ^ 2) * B) = A ^ 3 - B ^ 3 := by
  have h1 : 1 + C omegaE + C (omegaE ^ 2) = (0 : EisensteinInt⟦X⟧) := by
    rw [← map_one C, ← map_add, ← map_add, show 1 + omegaE + omegaE ^ 2 = omegaE ^ 2 + omegaE + 1
      by ring, omegaE_sq_add_omegaE_add_one, map_zero]
  have h2 : C omegaE + C (omegaE ^ 2) + C omegaE * C (omegaE ^ 2) = (0 : EisensteinInt⟦X⟧) := by
    rw [← map_mul, ← pow_succ', omegaE_cube, ← map_add, ← map_add,
      show omegaE + omegaE ^ 2 + 1 = omegaE ^ 2 + omegaE + 1 by ring,
      omegaE_sq_add_omegaE_add_one, map_zero]
  have h3 : C omegaE * C (omegaE ^ 2) = (1 : EisensteinInt⟦X⟧) := by
    rw [← map_mul, ← pow_succ', omegaE_cube, map_one]
  calc (A - B) * (A - C omegaE * B) * (A - C (omegaE ^ 2) * B)
      = A ^ 3 - (1 + C omegaE + C (omegaE ^ 2)) * A ^ 2 * B +
          (C omegaE + C (omegaE ^ 2) + C omegaE * C (omegaE ^ 2)) * A * B ^ 2 -
          (C omegaE * C (omegaE ^ 2)) * B ^ 3 := by ring
    _ = A ^ 3 - B ^ 3 := by rw [h1, h2, h3]; ring

private lemma eisenstein_cubic_add (A B : EisensteinInt⟦X⟧) :
    (A + B) * (A + C omegaE * B) * (A + C (omegaE ^ 2) * B) = A ^ 3 + B ^ 3 := by
  have h := eisenstein_cubic_sub A (-B)
  calc (A + B) * (A + C omegaE * B) * (A + C (omegaE ^ 2) * B)
      = (A - (-B)) * (A - C omegaE * (-B)) * (A - C (omegaE ^ 2) * (-B)) := by ring
    _ = A ^ 3 - (-B) ^ 3 := h
    _ = A ^ 3 + B ^ 3 := by ring

private lemma dvd_sub_one_mul {R : Type*} [CommRing R] {u v : R⟦X⟧} {d : ℕ}
    (hu : X ^ (d + 1) ∣ u - 1) (hv : X ^ (d + 1) ∣ v - 1) :
    X ^ (d + 1) ∣ u * v - 1 := by
  rw [show u * v - 1 = (u - 1) * v + (v - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hu _) hv

private lemma dvd_one_sub_C_X_pow_exact (a : EisensteinInt) (d i : ℕ) (hi : d + 1 ≤ i) :
    (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ 1 - C (a ^ (i + 1)) * X ^ (i + 1) - 1 := by
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : EisensteinInt⟦X⟧) (by omega)) _)

private lemma rescale_pentagonal_tprod (a : EisensteinInt) :
    let : TopologicalSpace EisensteinInt := ⊥
    have : DiscreteTopology EisensteinInt := ⟨rfl⟩
    rescale a (pentagonalSeries EisensteinInt) =
      ∏' n : ℕ, (1 - C (a ^ (n + 1)) * (X : EisensteinInt⟦X⟧) ^ (n + 1)) := by
  let : TopologicalSpace EisensteinInt := ⊥
  have : DiscreteTopology EisensteinInt := ⟨rfl⟩
  rw [← WithPiTopology.tprod_one_sub_X_pow EisensteinInt,
    rescale_tprod (WithPiTopology.hasProd_one_sub_X_pow EisensteinInt).multipliable]
  refine congrArg tprod (funext fun n ↦ ?_)
  rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← map_pow C]

private lemma eisenstein_factor_three_mul (k : ℕ) :
    (1 - (X : EisensteinInt⟦X⟧) ^ (3 * k + 1)) *
        (1 - C (omegaE ^ (3 * k + 1)) * X ^ (3 * k + 1)) *
        (1 - C ((omegaE ^ 2) ^ (3 * k + 1)) * X ^ (3 * k + 1)) =
      1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 1)) := by
  have h1 : omegaE ^ (3 * k + 1) = omegaE := by
    rw [pow_add, omegaE_pow_three_mul, one_mul, pow_one]
  have h2 : (omegaE ^ 2) ^ (3 * k + 1) = omegaE ^ 2 := by
    rw [← pow_mul, mul_comm 2, pow_mul, h1]
  rw [h1, h2]
  have hc := eisenstein_cubic_sub (1 : EisensteinInt⟦X⟧) (X ^ (3 * k + 1))
  simp only [one_pow, ← pow_mul] at hc
  rw [mul_comm (3 * k + 1) 3] at hc
  exact hc

private lemma eisenstein_factor_three_mul_add_one (k : ℕ) :
    (1 - (X : EisensteinInt⟦X⟧) ^ (3 * k + 2)) *
        (1 - C (omegaE ^ (3 * k + 2)) * X ^ (3 * k + 2)) *
        (1 - C ((omegaE ^ 2) ^ (3 * k + 2)) * X ^ (3 * k + 2)) =
      1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 2)) := by
  have h1 : omegaE ^ (3 * k + 2) = omegaE ^ 2 := by
    rw [pow_add, omegaE_pow_three_mul, one_mul]
  have h2 : (omegaE ^ 2) ^ (3 * k + 2) = omegaE := by
    rw [← pow_mul, mul_comm 2, pow_mul, h1, ← pow_mul, omegaE_pow_four]
  rw [h1, h2]
  have hc := eisenstein_cubic_sub (1 : EisensteinInt⟦X⟧) (X ^ (3 * k + 2))
  simp only [one_pow, ← pow_mul] at hc
  rw [mul_comm (3 * k + 2) 3] at hc
  calc (1 - X ^ (3 * k + 2)) * (1 - C (omegaE ^ 2) * X ^ (3 * k + 2)) *
          (1 - C omegaE * X ^ (3 * k + 2))
      = (1 - X ^ (3 * k + 2)) * (1 - C omegaE * X ^ (3 * k + 2)) *
          (1 - C (omegaE ^ 2) * X ^ (3 * k + 2)) := by ring
    _ = 1 - X ^ (3 * (3 * k + 2)) := hc

private lemma eisenstein_factor_three_mul_add_two (k : ℕ) :
    (1 - (X : EisensteinInt⟦X⟧) ^ (3 * k + 3)) *
        (1 - C (omegaE ^ (3 * k + 3)) * X ^ (3 * k + 3)) *
        (1 - C ((omegaE ^ 2) ^ (3 * k + 3)) * X ^ (3 * k + 3)) =
      (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (k + 1))) ^ 3 := by
  have h1 : omegaE ^ (3 * k + 3) = 1 := by
    rw [show 3 * k + 3 = 3 * (k + 1) by omega, omegaE_pow_three_mul]
  have h2 : (omegaE ^ 2) ^ (3 * k + 3) = 1 := by
    rw [← pow_mul, mul_comm 2, pow_mul, h1, one_pow]
  rw [h1, h2, map_one, one_mul, show 3 * k + 3 = 3 * (k + 1) by omega]; ring

private lemma eisenstein_pentagonal_norm_mul :
    pentagonalSeries EisensteinInt * rescale omegaE (pentagonalSeries EisensteinInt) *
        rescale (omegaE ^ 2) (pentagonalSeries EisensteinInt) *
        expand 9 (NeZero.ne 9) (pentagonalSeries EisensteinInt) =
      expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 4 := by
  let : TopologicalSpace EisensteinInt := ⊥
  have : DiscreteTopology EisensteinInt := ⟨rfl⟩
  let g1 : ℕ → EisensteinInt⟦X⟧ := fun n ↦ 1 - C ((1 : EisensteinInt) ^ (n + 1)) * X ^ (n + 1)
  let g2 : ℕ → EisensteinInt⟦X⟧ := fun n ↦ 1 - C (omegaE ^ (n + 1)) * X ^ (n + 1)
  let g3 : ℕ → EisensteinInt⟦X⟧ := fun n ↦ 1 - C ((omegaE ^ 2) ^ (n + 1)) * X ^ (n + 1)
  have h1 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ g1 i - 1 :=
    fun d ↦ ⟨d + 1, dvd_one_sub_C_X_pow_exact 1 d⟩
  have h2 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ g2 i - 1 :=
    fun d ↦ ⟨d + 1, dvd_one_sub_C_X_pow_exact omegaE d⟩
  have h3 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ g3 i - 1 :=
    fun d ↦ ⟨d + 1, dvd_one_sub_C_X_pow_exact (omegaE ^ 2) d⟩
  have h12 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ g1 i * g2 i - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦
      dvd_sub_one_mul (dvd_one_sub_C_X_pow_exact 1 d i hi)
        (dvd_one_sub_C_X_pow_exact omegaE d i hi)⟩
  have h123 : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ g1 i * g2 i * g3 i - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦
      dvd_sub_one_mul (dvd_sub_one_mul (dvd_one_sub_C_X_pow_exact 1 d i hi)
        (dvd_one_sub_C_X_pow_exact omegaE d i hi)) (dvd_one_sub_C_X_pow_exact (omegaE ^ 2) d i hi)⟩
  have hp1 : pentagonalSeries EisensteinInt = ∏' n : ℕ, g1 n := by
    rw [← WithPiTopology.tprod_one_sub_X_pow EisensteinInt]
    exact congrArg tprod (funext fun n ↦ by simp [g1])
  have hprod : pentagonalSeries EisensteinInt * rescale omegaE (pentagonalSeries EisensteinInt) *
        rescale (omegaE ^ 2) (pentagonalSeries EisensteinInt) =
      ∏' n : ℕ, (g1 n * g2 n * g3 n) := by
    nth_rw 1 [hp1]
    rw [rescale_pentagonal_tprod omegaE, rescale_pentagonal_tprod (omegaE ^ 2),
      tprod_mul_tprod h1 h2, tprod_mul_tprod h12 h3]
  have hsplit := tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) h123
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have hc0 : (∏' k : ℕ, g1 (3 * k + 0) * g2 (3 * k + 0) * g3 (3 * k + 0)) =
      ∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 1))) :=
    congrArg tprod (funext fun k ↦ by simpa [g1, g2, g3] using eisenstein_factor_three_mul k)
  have hc1 : (∏' k : ℕ, g1 (3 * k + 1) * g2 (3 * k + 1) * g3 (3 * k + 1)) =
      ∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 2))) :=
    congrArg tprod (funext fun k ↦ by
      simpa [g1, g2, g3] using eisenstein_factor_three_mul_add_one k)
  have hc2 : (∏' k : ℕ, g1 (3 * k + 2) * g2 (3 * k + 2) * g3 (3 * k + 2)) =
      ∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (k + 1))) ^ 3 :=
    congrArg tprod (funext fun k ↦ by
      simpa [g1, g2, g3] using eisenstein_factor_three_mul_add_two k)
  rw [hc0, hc1, hc2] at hsplit
  have h3pow : ∀ d, ∃ B, ∀ k, B ≤ k →
      (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ (1 - X ^ (3 * (k + 1))) - 1 := fun d ↦
    ⟨d + 1, fun k hk ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩
  have h3sq : ∀ d, ∃ B, ∀ k, B ≤ k →
      (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ (1 - X ^ (3 * (k + 1))) ^ 2 - 1 := fun d ↦
    ⟨d + 1, fun k hk ↦ by
      have hdvd : (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ (1 - X ^ (3 * (k + 1))) - 1 := by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
      rw [sq]; exact dvd_sub_one_mul hdvd hdvd⟩
  have hcube : (∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (k + 1))) ^ 3) =
      expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 3 := by
    have hpow3 : (fun k : ℕ ↦ (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (k + 1))) ^ 3) =
        fun k : ℕ ↦ (1 - X ^ (3 * (k + 1))) ^ 2 * (1 - X ^ (3 * (k + 1))) :=
      funext fun k ↦ by ring
    have hpow2 : (fun k : ℕ ↦ (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (k + 1))) ^ 2) =
        fun k : ℕ ↦ (1 - X ^ (3 * (k + 1))) * (1 - X ^ (3 * (k + 1))) :=
      funext fun k ↦ sq _
    rw [hpow3, ← tprod_mul_tprod h3sq h3pow, hpow2, ← tprod_mul_tprod h3pow h3pow,
      ← expand_pentagonalSeries_eq_tprod (R := EisensteinInt) (NeZero.ne 3)]
    ring
  have hm1 : Multipliable fun n : ℕ ↦ (1 - (X : EisensteinInt⟦X⟧) ^ (3 * n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : EisensteinInt⟦X⟧) ?_)
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
  have hm2 : Multipliable fun n : ℕ ↦ (1 - (X : EisensteinInt⟦X⟧) ^ (3 * n + 2)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : EisensteinInt⟦X⟧) ?_)
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
  have hexp3 := congrArg (expand 3 (NeZero.ne 3))
    (tprod_one_sub_mod_three_mul_expand_three (R := EisensteinInt))
  rw [map_mul, map_mul, ← expand_mul, expand_tprod hm1, expand_tprod hm2] at hexp3
  have ha : (∏' k : ℕ, expand 3 (NeZero.ne 3) (1 - (X : EisensteinInt⟦X⟧) ^ (3 * k + 1))) =
      ∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 1))) :=
    congrArg tprod (funext fun k ↦ by rw [map_sub, map_one, map_pow, expand_X, ← pow_mul])
  have hb : (∏' k : ℕ, expand 3 (NeZero.ne 3) (1 - (X : EisensteinInt⟦X⟧) ^ (3 * k + 2))) =
      ∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 2))) :=
    congrArg tprod (funext fun k ↦ by rw [map_sub, map_one, map_pow, expand_X, ← pow_mul])
  rw [ha, hb] at hexp3
  rw [hprod, hsplit, hcube]
  calc (∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 1)))) *
          (∏' k : ℕ, (1 - X ^ (3 * (3 * k + 2)))) *
          expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 3 *
          expand 9 (NeZero.ne 9) (pentagonalSeries EisensteinInt)
      = ((∏' k : ℕ, (1 - X ^ (3 * (3 * k + 1)))) *
            (∏' k : ℕ, (1 - X ^ (3 * (3 * k + 2)))) *
            expand (3 * 3) (NeZero.ne 9) (pentagonalSeries EisensteinInt)) *
          expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 3 := by ring
    _ = expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 4 := by
        rw [hexp3]; ring

private lemma eisenstein_pentagonal_expand_two_norm_mul :
    expand 2 (NeZero.ne 2) (pentagonalSeries EisensteinInt) *
        rescale omegaE (expand 2 (NeZero.ne 2) (pentagonalSeries EisensteinInt)) *
        rescale (omegaE ^ 2) (expand 2 (NeZero.ne 2) (pentagonalSeries EisensteinInt)) *
        expand 18 (NeZero.ne 18) (pentagonalSeries EisensteinInt) =
      expand 6 (NeZero.ne 6) (pentagonalSeries EisensteinInt) ^ 4 := by
  have h := congrArg (expand 2 (NeZero.ne 2)) eisenstein_pentagonal_norm_mul
  simp only [map_mul, map_pow, ← expand_mul] at h
  have hw1 : rescale omegaE (expand 2 (NeZero.ne 2) (pentagonalSeries EisensteinInt)) =
      expand 2 (NeZero.ne 2) (rescale (omegaE ^ 2) (pentagonalSeries EisensteinInt)) := by
    rw [rescale_expand]
  have hw2 : rescale (omegaE ^ 2) (expand 2 (NeZero.ne 2) (pentagonalSeries EisensteinInt)) =
      expand 2 (NeZero.ne 2) (rescale omegaE (pentagonalSeries EisensteinInt)) := by
    rw [rescale_expand, show (omegaE ^ 2) ^ 2 = omegaE ^ 4 by ring, omegaE_pow_four]
  rw [hw1, hw2]
  calc expand 2 (NeZero.ne 2) (pentagonalSeries EisensteinInt) *
          expand 2 (NeZero.ne 2) (rescale (omegaE ^ 2) (pentagonalSeries EisensteinInt)) *
          expand 2 (NeZero.ne 2) (rescale omegaE (pentagonalSeries EisensteinInt)) *
          expand (2 * 9) (NeZero.ne 18) (pentagonalSeries EisensteinInt)
      = expand 2 (NeZero.ne 2) (pentagonalSeries EisensteinInt) *
          expand 2 (NeZero.ne 2) (rescale omegaE (pentagonalSeries EisensteinInt)) *
          expand 2 (NeZero.ne 2) (rescale (omegaE ^ 2) (pentagonalSeries EisensteinInt)) *
          expand (2 * 9) (NeZero.ne 18) (pentagonalSeries EisensteinInt) := by ring
    _ = expand (2 * 3) (NeZero.ne 6) (pentagonalSeries EisensteinInt) ^ 4 := h

private lemma rescale_omegaE_expand_of_dvd {k : ℕ} (hk : k ≠ 0) (hd : 3 ∣ k) :
    rescale omegaE (expand k hk (pentagonalSeries EisensteinInt)) =
      expand k hk (pentagonalSeries EisensteinInt) := by
  obtain ⟨m, rfl⟩ := hd; have hm : m ≠ 0 := right_ne_zero_of_mul hk
  rw [expand_mul 3 (NeZero.ne 3) m hm, rescale_expand, omegaE_cube, rescale_one, RingHom.id_apply]

private lemma rescale_omegaE_sq_expand_of_dvd {k : ℕ} (hk : k ≠ 0) (hd : 3 ∣ k) :
    rescale (omegaE ^ 2) (expand k hk (pentagonalSeries EisensteinInt)) =
      expand k hk (pentagonalSeries EisensteinInt) := by
  obtain ⟨m, rfl⟩ := hd; have hm : m ≠ 0 := right_ne_zero_of_mul hk
  rw [expand_mul 3 (NeZero.ne 3) m hm, rescale_expand,
    show (omegaE ^ 2) ^ 3 = (omegaE ^ 3) ^ 2 by ring, omegaE_cube, one_pow, rescale_one,
    RingHom.id_apply]

end EisensteinNorm

/-! ### Cubic Theta-Pentagonal Identities -/

section CubicIdentities

private lemma expand_three_pentagonal (R : Type*) [CommRing R] {m k : ℕ} (hm : m ≠ 0)
    (hk : k ≠ 0) (hmk : k = 3 * m) :
    expand 3 (NeZero.ne 3) (expand m hm (pentagonalSeries R)) =
      expand k hk (pentagonalSeries R) := by
  subst hmk; exact (expand_mul 3 (NeZero.ne 3) m hm _).symm

private lemma cubic_identity_phi_int :
    expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 9 *
        expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 -
        8 • (X * pentagonalSeries ℤ ^ 3 * expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 9 *
          expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) =
      pentagonalSeries ℤ ^ 8 * expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) := by
  have hphi := rescale_neg_one_ramanujanPhi_three_dissect EisensteinInt
  have h1 := congrArg (rescale omegaE) hphi; have h2 := congrArg (rescale (omegaE ^ 2)) hphi
  simp only [map_sub, map_mul, map_pow, map_nsmul, rescale_X,
    rescale_omegaE_expand_of_dvd (NeZero.ne 3) (by decide),
    rescale_omegaE_expand_of_dvd (NeZero.ne 6) (by decide),
    rescale_omegaE_expand_of_dvd (NeZero.ne 9) (by decide),
    rescale_omegaE_expand_of_dvd (NeZero.ne 18) (by decide),
    rescale_omegaE_sq_expand_of_dvd (NeZero.ne 3) (by decide),
    rescale_omegaE_sq_expand_of_dvd (NeZero.ne 6) (by decide),
    rescale_omegaE_sq_expand_of_dvd (NeZero.ne 9) (by decide),
    rescale_omegaE_sq_expand_of_dvd (NeZero.ne 18) (by decide)] at h1 h2
  set φ₀ := rescale (-1) (ramanujanPhi EisensteinInt)
  set f₁ := pentagonalSeries EisensteinInt; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁; set f₆ := expand 6 (NeZero.ne 6) f₁
  set f₉ := expand 9 (NeZero.ne 9) f₁; set f₁₈ := expand 18 (NeZero.ne 18) f₁
  set U := f₆ * f₉ ^ 3; set V := 2 • (X * f₃ * f₁₈ ^ 3)
  have h1' : rescale omegaE φ₀ * f₆ * f₉ * f₁₈ = U - C omegaE * V := by
    rw [h1]; dsimp only [U, V]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  have h2' : rescale (omegaE ^ 2) φ₀ * f₆ * f₉ * f₁₈ = U - C (omegaE ^ 2) * V := by
    rw [h2]; dsimp only [U, V]; simp only [nsmul_eq_mul, Nat.cast_ofNat, map_pow]; ring
  have hprod : (φ₀ * f₆ * f₉ * f₁₈) * (rescale omegaE φ₀ * f₆ * f₉ * f₁₈) *
        (rescale (omegaE ^ 2) φ₀ * f₆ * f₉ * f₁₈) = U ^ 3 - V ^ 3 := by
    rw [hphi, h1', h2']; exact eisenstein_cubic_sub U V
  have hr0 : rescale (-1) (ramanujanPhi EisensteinInt) *
      expand 2 (NeZero.ne 2) (pentagonalSeries EisensteinInt) =
      pentagonalSeries EisensteinInt ^ 2 := rescale_neg_one_ramanujanPhi_mul
  have hr1 := congrArg (rescale omegaE) hr0; have hr2 := congrArg (rescale (omegaE ^ 2)) hr0
  rw [map_mul, map_pow] at hr1 hr2
  have hnorm_phi : (φ₀ * rescale omegaE φ₀ * rescale (omegaE ^ 2) φ₀) *
      (f₂ * rescale omegaE f₂ * rescale (omegaE ^ 2) f₂) =
      (f₁ * rescale omegaE f₁ * rescale (omegaE ^ 2) f₁) ^ 2 := by
    calc _ = (φ₀ * f₂) * (rescale omegaE φ₀ * rescale omegaE f₂) *
            (rescale (omegaE ^ 2) φ₀ * rescale (omegaE ^ 2) f₂) := by ring
      _ = _ := by rw [hr0, hr1, hr2]; ring
  have hmul := congrArg (· * (f₂ * rescale omegaE f₂ * rescale (omegaE ^ 2) f₂ * f₉ ^ 2 * f₁₈))
    hprod
  have hlhs : (φ₀ * f₆ * f₉ * f₁₈) * (rescale omegaE φ₀ * f₆ * f₉ * f₁₈) *
        (rescale (omegaE ^ 2) φ₀ * f₆ * f₉ * f₁₈) *
        (f₂ * rescale omegaE f₂ * rescale (omegaE ^ 2) f₂ * f₉ ^ 2 * f₁₈) =
      f₃ ^ 8 * f₆ ^ 3 * f₉ ^ 3 * f₁₈ ^ 4 := by
    calc _ = (φ₀ * rescale omegaE φ₀ * rescale (omegaE ^ 2) φ₀ *
            (f₂ * rescale omegaE f₂ * rescale (omegaE ^ 2) f₂)) *
            f₆ ^ 3 * f₉ ^ 5 * f₁₈ ^ 4 := by ring
      _ = (f₁ * rescale omegaE f₁ * rescale (omegaE ^ 2) f₁ * f₉) ^ 2 *
            f₆ ^ 3 * f₉ ^ 3 * f₁₈ ^ 4 := by rw [hnorm_phi]; ring
      _ = _ := by rw [eisenstein_pentagonal_norm_mul]; ring
  have hrhs : (U ^ 3 - V ^ 3) *
        (f₂ * rescale omegaE f₂ * rescale (omegaE ^ 2) f₂ * f₉ ^ 2 * f₁₈) =
      f₆ ^ 4 * f₉ ^ 2 * (f₆ ^ 3 * f₉ ^ 9 - 8 • (X ^ 3 * f₃ ^ 3 * f₁₈ ^ 9)) := by
    calc _ = (f₂ * rescale omegaE f₂ * rescale (omegaE ^ 2) f₂ * f₁₈) * f₉ ^ 2 *
            (U ^ 3 - V ^ 3) := by ring
      _ = _ := by
          rw [eisenstein_pentagonal_expand_two_norm_mul]
          dsimp only [U, V]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hlhs, hrhs] at hmul
  have hcancel : f₆ ^ 4 * f₉ ^ 9 - 8 • (X ^ 3 * f₃ ^ 3 * f₆ * f₁₈ ^ 9) =
      f₃ ^ 8 * f₉ * f₁₈ ^ 4 := by
    refine ((isUnit_expand_pentagonalSeries EisensteinInt (NeZero.ne 6)).pow 3).mul_left_cancel ?_
    refine ((isUnit_expand_pentagonalSeries EisensteinInt (NeZero.ne 9)).pow 2).mul_left_cancel ?_
    calc _ = f₆ ^ 4 * f₉ ^ 2 * (f₆ ^ 3 * f₉ ^ 9 - 8 • (X ^ 3 * f₃ ^ 3 * f₁₈ ^ 9)) := by
          simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
      _ = f₃ ^ 8 * f₆ ^ 3 * f₉ ^ 3 * f₁₈ ^ 4 := hmul.symm
      _ = _ := by ring
  refine map_injective (Int.castRingHom EisensteinInt) intCast_eisenstein_injective
    (expand_injective 3 (NeZero.ne 3) ?_)
  simp only [map_sub, map_mul, map_pow, map_nsmul, map_expand, map_X, expand_X,
    map_pentagonalSeries, expand_three_pentagonal EisensteinInt (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_three_pentagonal EisensteinInt (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_three_pentagonal EisensteinInt (NeZero.ne 6) (NeZero.ne 18) rfl]
  calc _ = f₆ ^ 4 * f₉ ^ 9 - 8 • (X ^ 3 * f₃ ^ 3 * f₆ * f₁₈ ^ 9) := by
        simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    _ = f₃ ^ 8 * f₉ * f₁₈ ^ 4 := hcancel
    _ = _ := by ring

private lemma cubic_identity_psi_int :
    pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 9 +
        X * pentagonalSeries ℤ ^ 4 * expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 9 =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 8 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) := by
  have hpsi := ramanujanPsi_three_dissect EisensteinInt
  have h1 := congrArg (rescale omegaE) hpsi; have h2 := congrArg (rescale (omegaE ^ 2)) hpsi
  simp only [map_add, map_mul, map_pow, rescale_X,
    rescale_omegaE_expand_of_dvd (NeZero.ne 3) (by decide),
    rescale_omegaE_expand_of_dvd (NeZero.ne 6) (by decide),
    rescale_omegaE_expand_of_dvd (NeZero.ne 9) (by decide),
    rescale_omegaE_expand_of_dvd (NeZero.ne 18) (by decide),
    rescale_omegaE_sq_expand_of_dvd (NeZero.ne 3) (by decide),
    rescale_omegaE_sq_expand_of_dvd (NeZero.ne 6) (by decide),
    rescale_omegaE_sq_expand_of_dvd (NeZero.ne 9) (by decide),
    rescale_omegaE_sq_expand_of_dvd (NeZero.ne 18) (by decide)] at h1 h2
  set ψ₀ := ramanujanPsi EisensteinInt
  set f₁ := pentagonalSeries EisensteinInt; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁; set f₆ := expand 6 (NeZero.ne 6) f₁
  set f₉ := expand 9 (NeZero.ne 9) f₁; set f₁₈ := expand 18 (NeZero.ne 18) f₁
  set U := f₆ * f₉ ^ 3; set V := X * f₃ * f₁₈ ^ 3
  have h1' : rescale omegaE ψ₀ * f₃ * f₉ * f₁₈ = U + C omegaE * V := by
    rw [h1]; dsimp only [U, V]; ring
  have h2' : rescale (omegaE ^ 2) ψ₀ * f₃ * f₉ * f₁₈ = U + C (omegaE ^ 2) * V := by
    rw [h2]; dsimp only [U, V]; rw [← map_pow C]; ring
  have hprod : (ψ₀ * f₃ * f₉ * f₁₈) * (rescale omegaE ψ₀ * f₃ * f₉ * f₁₈) *
        (rescale (omegaE ^ 2) ψ₀ * f₃ * f₉ * f₁₈) = U ^ 3 + V ^ 3 := by
    rw [hpsi, h1', h2']; exact eisenstein_cubic_add U V
  have hg0 : f₁ * ψ₀ = f₂ ^ 2 := pentagonalSeries_mul_ramanujanPsi
  have hg1 := congrArg (rescale omegaE) hg0; have hg2 := congrArg (rescale (omegaE ^ 2)) hg0
  rw [map_mul, map_pow] at hg1 hg2
  have hnorm_psi : (f₁ * rescale omegaE f₁ * rescale (omegaE ^ 2) f₁) *
      (ψ₀ * rescale omegaE ψ₀ * rescale (omegaE ^ 2) ψ₀) =
      (f₂ * rescale omegaE f₂ * rescale (omegaE ^ 2) f₂) ^ 2 := by
    calc _ = (f₁ * ψ₀) * (rescale omegaE f₁ * rescale omegaE ψ₀) *
            (rescale (omegaE ^ 2) f₁ * rescale (omegaE ^ 2) ψ₀) := by ring
      _ = _ := by rw [hg0, hg1, hg2]; ring
  have hmul := congrArg (· * (f₁ * rescale omegaE f₁ * rescale (omegaE ^ 2) f₁ * f₉ * f₁₈ ^ 2))
    hprod
  have hlhs : (ψ₀ * f₃ * f₉ * f₁₈) * (rescale omegaE ψ₀ * f₃ * f₉ * f₁₈) *
        (rescale (omegaE ^ 2) ψ₀ * f₃ * f₉ * f₁₈) *
        (f₁ * rescale omegaE f₁ * rescale (omegaE ^ 2) f₁ * f₉ * f₁₈ ^ 2) =
      f₃ ^ 3 * f₉ ^ 4 * f₁₈ ^ 3 * f₆ ^ 8 := by
    calc _ = ((f₁ * rescale omegaE f₁ * rescale (omegaE ^ 2) f₁) *
            (ψ₀ * rescale omegaE ψ₀ * rescale (omegaE ^ 2) ψ₀)) *
            f₃ ^ 3 * f₉ ^ 4 * f₁₈ ^ 5 := by ring
      _ = f₃ ^ 3 * f₉ ^ 4 * f₁₈ ^ 3 *
            (f₂ * rescale omegaE f₂ * rescale (omegaE ^ 2) f₂ * f₁₈) ^ 2 := by
          rw [hnorm_psi]; ring
      _ = _ := by rw [eisenstein_pentagonal_expand_two_norm_mul]; ring
  have hrhs : (U ^ 3 + V ^ 3) *
        (f₁ * rescale omegaE f₁ * rescale (omegaE ^ 2) f₁ * f₉ * f₁₈ ^ 2) =
      f₃ ^ 4 * f₁₈ ^ 2 * (f₆ ^ 3 * f₉ ^ 9 + X ^ 3 * f₃ ^ 3 * f₁₈ ^ 9) := by
    calc _ = (f₁ * rescale omegaE f₁ * rescale (omegaE ^ 2) f₁ * f₉) * f₁₈ ^ 2 *
            (U ^ 3 + V ^ 3) := by ring
      _ = _ := by rw [eisenstein_pentagonal_norm_mul]; dsimp only [U, V]; ring
  rw [hlhs, hrhs] at hmul
  have hcancel : f₃ * f₆ ^ 3 * f₉ ^ 9 + X ^ 3 * f₃ ^ 4 * f₁₈ ^ 9 = f₆ ^ 8 * f₉ ^ 4 * f₁₈ := by
    refine ((isUnit_expand_pentagonalSeries EisensteinInt (NeZero.ne 3)).pow 3).mul_left_cancel ?_
    refine ((isUnit_expand_pentagonalSeries EisensteinInt (NeZero.ne 18)).pow 2).mul_left_cancel ?_
    calc _ = f₃ ^ 4 * f₁₈ ^ 2 * (f₆ ^ 3 * f₉ ^ 9 + X ^ 3 * f₃ ^ 3 * f₁₈ ^ 9) := by ring
      _ = f₃ ^ 3 * f₉ ^ 4 * f₁₈ ^ 3 * f₆ ^ 8 := hmul.symm
      _ = _ := by ring
  refine map_injective (Int.castRingHom EisensteinInt) intCast_eisenstein_injective
    (expand_injective 3 (NeZero.ne 3) ?_)
  simp only [map_add, map_mul, map_pow, map_expand, map_X, expand_X, map_pentagonalSeries,
    expand_three_pentagonal EisensteinInt (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_three_pentagonal EisensteinInt (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_three_pentagonal EisensteinInt (NeZero.ne 6) (NeZero.ne 18) rfl]
  exact hcancel

variable (R : Type*) [CommRing R]

/-- Characteristic-free cubic pentagonal relation arising from the Eisenstein norm on
$\varphi(-X)$:
$E(X^3)^9 E(X^2)^4 - 8 X E(X)^3 E(X^6)^9 E(X^2) = E(X)^8 E(X^6)^4 E(X^3)$. -/
theorem expand_three_pow_nine_mul_expand_two_pow_four_sub :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 -
        8 • (X * pentagonalSeries R ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9 *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      pentagonalSeries R ^ 8 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
  have h := congrArg (map (Int.castRingHom R)) cubic_identity_phi_int
  simpa only [map_sub, map_mul, map_pow, map_nsmul, map_expand, map_X, map_pentagonalSeries] using h

/-- Characteristic-free cubic pentagonal relation arising from the Eisenstein norm on $\psi(X)$:
$E(X) E(X^2)^3 E(X^3)^9 + X E(X)^4 E(X^6)^9 = E(X^2)^8 E(X^3)^4 E(X^6)$. -/
theorem pentagonalSeries_mul_expand_two_cube_mul_expand_three_pow_nine :
    pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9 +
        X * pentagonalSeries R ^ 4 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
  have h := congrArg (map (Int.castRingHom R)) cubic_identity_psi_int
  simpa only [map_add, map_mul, map_pow, map_expand, map_X, map_pentagonalSeries] using h

end CubicIdentities

/-! ### Three-Dissections of $E(X^2)/E(X)^2$, $\psi(X)^{-1}$, $E(X^2)/(E(X) E(X^4))$, and
$E(X^2)^3/E(X)^3$ -/

private lemma cancel_inv_pent {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : constantCoeff a = 1)
    (n : ℕ) : a ^ n * invOfUnit a 1 ^ n = 1 := by
  rw [← mul_pow, mul_invOfUnit _ 1 ha, one_pow]

private lemma cancel_pent_inv {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : constantCoeff a = 1)
    (n : ℕ) : invOfUnit a 1 ^ n * a ^ n = 1 := by
  rw [← mul_pow, invOfUnit_mul _ 1 ha, one_pow]

section FourThreeDissections
variable (R : Type*) [CommRing R]

private lemma cc_expand_pentagonal (k : ℕ) (hk : k ≠ 0) :
    constantCoeff (expand k hk (pentagonalSeries R)) = 1 :=
  constantCoeff_expand_pentagonalSeries (R := R) k hk

/-- Denominator-free $3$-dissection of $E(X^2) / E(X)^2$:
$E(X)^2 (E(X^6)^4 E(X^9)^6 + 2 X E(X^3) E(X^6)^3 E(X^9)^3 E(X^{18})^3 +
  4 X^2 E(X^3)^2 E(X^6)^2 E(X^{18})^6) = E(X^2) E(X^3)^8 E(X^{18})^3$. -/
theorem expand_two_mul_inv_pentagonalSeries_sq_cleared :
    pentagonalSeries R ^ 2 *
        (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 +
          2 • (X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3) +
          4 • (X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 := by
  have hphi := pentagonalSeries_sq_mul_expand_three_dissect R
  have hcub := congrArg (expand 3 (NeZero.ne 3))
    (expand_three_pow_nine_mul_expand_two_pow_four_sub R)
  simp only [map_sub, map_mul, map_pow, map_nsmul, expand_X,
    expand_three_pentagonal R (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_three_pentagonal R (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_three_pentagonal R (NeZero.ne 6) (NeZero.ne 18) rfl] at hcub
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁; set f₆ := expand 6 (NeZero.ne 6) f₁
  set f₉ := expand 9 (NeZero.ne 9) f₁; set f₁₈ := expand 18 (NeZero.ne 18) f₁
  set P := f₆ * f₉ ^ 3; set Q := 2 • (X * f₃ * f₁₈ ^ 3)
  have hphi' : f₁ ^ 2 * f₆ * f₉ * f₁₈ = f₂ * (P - Q) := by
    rw [hphi]; dsimp only [P, Q]; rw [mul_sub, mul_smul_comm]; ring_nf
  have hpq : f₆ * (P ^ 3 - Q ^ 3) = f₃ ^ 8 * f₉ * f₁₈ ^ 4 := by
    dsimp only [P, Q]; simp only [nsmul_eq_mul, Nat.cast_ofNat] at hcub ⊢
    calc _ = f₉ ^ 9 * f₆ ^ 4 - 8 * (X ^ 3 * f₃ ^ 3 * f₁₈ ^ 9 * f₆) := by ring
      _ = f₃ ^ 8 * f₁₈ ^ 4 * f₉ := hcub
      _ = _ := by ring
  have hmul := congrArg (· * (f₆ * (P ^ 2 + P * Q + Q ^ 2))) hphi'
  have hlhs : f₁ ^ 2 * f₆ * f₉ * f₁₈ * (f₆ * (P ^ 2 + P * Q + Q ^ 2)) =
      f₉ * f₁₈ * (f₁ ^ 2 * (f₆ ^ 2 * (P ^ 2 + P * Q + Q ^ 2))) := by ring
  have hrhs : f₂ * (P - Q) * (f₆ * (P ^ 2 + P * Q + Q ^ 2)) = f₉ * f₁₈ * (f₂ * f₃ ^ 8 * f₁₈ ^ 3) :=
    by calc _ = f₂ * (f₆ * (P ^ 3 - Q ^ 3)) := by ring
      _ = _ := by rw [hpq]; ring
  rw [hlhs, hrhs] at hmul
  have hcanc : f₁ ^ 2 * (f₆ ^ 2 * (P ^ 2 + P * Q + Q ^ 2)) = f₂ * f₃ ^ 8 * f₁₈ ^ 3 := by
    refine (isUnit_expand_pentagonalSeries R (NeZero.ne 9)).mul_left_cancel ?_
    refine (isUnit_expand_pentagonalSeries R (NeZero.ne 18)).mul_left_cancel ?_
    calc _ = f₉ * f₁₈ * (f₁ ^ 2 * (f₆ ^ 2 * (P ^ 2 + P * Q + Q ^ 2))) := by ring
      _ = f₉ * f₁₈ * (f₂ * f₃ ^ 8 * f₁₈ ^ 3) := hmul
      _ = _ := by ring
  have hexp : f₆ ^ 2 * (P ^ 2 + P * Q + Q ^ 2) =
      f₆ ^ 4 * f₉ ^ 6 + 2 • (X * f₃ * f₆ ^ 3 * f₉ ^ 3 * f₁₈ ^ 3) +
        4 • (X ^ 2 * f₃ ^ 2 * f₆ ^ 2 * f₁₈ ^ 6) := by
    dsimp only [P, Q]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rwa [hexp] at hcanc

/-- Unit-inverse $3$-dissection of $E(X^2) / E(X)^2$:
$E(X^2) E(X)^{-2} = E(X^6)^4 E(X^9)^6 E(X^3)^{-8} E(X^{18})^{-3} +
  2 X E(X^6)^3 E(X^9)^3 E(X^3)^{-7} + 4 X^2 E(X^6)^2 E(X^{18})^3 E(X^3)^{-6}$. -/
theorem expand_two_mul_inv_pentagonalSeries_sq_three_dissect :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) * invOfUnit (pentagonalSeries R) 1 ^ 2 =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 8 *
          invOfUnit (expand 18 (NeZero.ne 18) (pentagonalSeries R)) 1 ^ 3 +
        2 • (X * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 7) +
        4 • (X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 6) := by
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁; set f₆ := expand 6 (NeZero.ne 6) f₁
  set f₉ := expand 9 (NeZero.ne 9) f₁; set f₁₈ := expand 18 (NeZero.ne 18) f₁
  set i₁ := invOfUnit f₁ 1; set i₃ := invOfUnit f₃ 1; set i₁₈ := invOfUnit f₁₈ 1
  have u1 : f₁ ^ 2 * i₁ ^ 2 = 1 := cancel_inv_pent (constantCoeff_pentagonalSeries R) 2
  have u3 : f₃ * i₃ = 1 := mul_invOfUnit _ 1 (cc_expand_pentagonal R 3 (NeZero.ne 3))
  have u18 : f₁₈ ^ 3 * i₁₈ ^ 3 = 1 := cancel_inv_pent (cc_expand_pentagonal R 18 (NeZero.ne 18)) 3
  have h := congrArg (· * (i₁ ^ 2 * i₃ ^ 8 * i₁₈ ^ 3))
    (expand_two_mul_inv_pentagonalSeries_sq_cleared R)
  have hl : f₁ ^ 2 * (f₆ ^ 4 * f₉ ^ 6 + 2 • (X * f₃ * f₆ ^ 3 * f₉ ^ 3 * f₁₈ ^ 3) +
        4 • (X ^ 2 * f₃ ^ 2 * f₆ ^ 2 * f₁₈ ^ 6)) * (i₁ ^ 2 * i₃ ^ 8 * i₁₈ ^ 3) =
      f₆ ^ 4 * f₉ ^ 6 * i₃ ^ 8 * i₁₈ ^ 3 + 2 • (X * f₆ ^ 3 * f₉ ^ 3 * i₃ ^ 7) +
        4 • (X ^ 2 * f₆ ^ 2 * f₁₈ ^ 3 * i₃ ^ 6) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    calc _ = (f₁ ^ 2 * i₁ ^ 2) * (f₆ ^ 4 * f₉ ^ 6 * i₃ ^ 8 * i₁₈ ^ 3 +
            2 * (X * f₆ ^ 3 * f₉ ^ 3 * (f₃ * i₃) * (f₁₈ ^ 3 * i₁₈ ^ 3) * i₃ ^ 7) +
            4 * (X ^ 2 * f₆ ^ 2 * f₁₈ ^ 3 * (f₃ * i₃) ^ 2 * (f₁₈ ^ 3 * i₁₈ ^ 3) * i₃ ^ 6)) := by
          ring
      _ = _ := by rw [u1, u3, u18]; ring
  have hr : f₂ * f₃ ^ 8 * f₁₈ ^ 3 * (i₁ ^ 2 * i₃ ^ 8 * i₁₈ ^ 3) = f₂ * i₁ ^ 2 := by
    calc _ = f₂ * i₁ ^ 2 * (f₃ * i₃) ^ 8 * (f₁₈ ^ 3 * i₁₈ ^ 3) := by ring
      _ = _ := by rw [u3, u18]; ring
  rw [hl, hr] at h; exact h.symm

private lemma expand_two_mul_inv_pentagonalSeries_sq_form :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) * invOfUnit (pentagonalSeries R) 1 ^ 2 =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
          invOfUnit (pentagonalSeries R) 1 ^ 8 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 3) +
        X * expand 3 (NeZero.ne 3) (2 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          invOfUnit (pentagonalSeries R) 1 ^ 7)) +
        X ^ 2 * expand 3 (NeZero.ne 3) (4 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          invOfUnit (pentagonalSeries R) 1 ^ 6)) := by
  rw [expand_two_mul_inv_pentagonalSeries_sq_three_dissect]
  simp only [map_nsmul, map_mul, map_pow,
    expand_invOfUnit _ (constantCoeff_pentagonalSeries R),
    expand_invOfUnit _ (cc_expand_pentagonal R 6 (NeZero.ne 6)),
    expand_three_pentagonal R (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_three_pentagonal R (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_three_pentagonal R (NeZero.ne 6) (NeZero.ne 18) rfl, mul_assoc]
  rw [← mul_smul_comm 2 X, ← mul_smul_comm 4 (X ^ 2)]

/-- Residue-$0$ $3$-dissection component of $E(X^2) E(X)^{-2}$ (unit-inverse form). -/
theorem dissect_three_zero_expand_two_mul_inv_pentagonalSeries_sq :
    dissect 3 0 (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        invOfUnit (pentagonalSeries R) 1 ^ 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
        invOfUnit (pentagonalSeries R) 1 ^ 8 *
        invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 3 :=
  dissect_three_zero_of_eq (expand_two_mul_inv_pentagonalSeries_sq_form R)

/-- Residue-$1$ $3$-dissection component of $E(X^2) E(X)^{-2}$ (unit-inverse form). -/
theorem dissect_three_one_expand_two_mul_inv_pentagonalSeries_sq :
    dissect 3 1 (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        invOfUnit (pentagonalSeries R) 1 ^ 2) =
      2 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 7) :=
  dissect_three_one_of_eq (expand_two_mul_inv_pentagonalSeries_sq_form R)

/-- Residue-$2$ $3$-dissection component of $E(X^2) E(X)^{-2}$ (unit-inverse form). -/
theorem dissect_three_two_expand_two_mul_inv_pentagonalSeries_sq :
    dissect 3 2 (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        invOfUnit (pentagonalSeries R) 1 ^ 2) =
      4 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 6) :=
  dissect_three_two_of_eq (expand_two_mul_inv_pentagonalSeries_sq_form R)

/-- Cleared-product residue-$0$ $3$-dissection component of $E(X^2) E(X)^{-2}$. -/
theorem dissect_three_zero_expand_two_mul_inv_pentagonalSeries_sq_mul :
    dissect 3 0 (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          invOfUnit (pentagonalSeries R) 1 ^ 2) *
        pentagonalSeries R ^ 8 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 := by
  rw [dissect_three_zero_expand_two_mul_inv_pentagonalSeries_sq]
  calc _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
          (invOfUnit (pentagonalSeries R) 1 ^ 8 * pentagonalSeries R ^ 8) *
          (invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 3 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3) := by ring
    _ = _ := by
        rw [cancel_pent_inv (constantCoeff_pentagonalSeries R),
          cancel_pent_inv (cc_expand_pentagonal R 6 (NeZero.ne 6))]; ring

/-- Cleared-product residue-$1$ $3$-dissection component of $E(X^2) E(X)^{-2}$. -/
theorem dissect_three_one_expand_two_mul_inv_pentagonalSeries_sq_mul :
    dissect 3 1 (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          invOfUnit (pentagonalSeries R) 1 ^ 2) *
        pentagonalSeries R ^ 7 =
      2 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3) := by
  rw [dissect_three_one_expand_two_mul_inv_pentagonalSeries_sq, smul_mul_assoc]; congr 1
  rw [mul_assoc, cancel_pent_inv (constantCoeff_pentagonalSeries R), mul_one]

/-- Cleared-product residue-$2$ $3$-dissection component of $E(X^2) E(X)^{-2}$. -/
theorem dissect_three_two_expand_two_mul_inv_pentagonalSeries_sq_mul :
    dissect 3 2 (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          invOfUnit (pentagonalSeries R) 1 ^ 2) *
        pentagonalSeries R ^ 6 =
      4 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3) := by
  rw [dissect_three_two_expand_two_mul_inv_pentagonalSeries_sq, smul_mul_assoc]; congr 1
  rw [mul_assoc, cancel_pent_inv (constantCoeff_pentagonalSeries R), mul_one]

/-- Denominator-free $3$-dissection of $\psi(X)^{-1}$:
$\psi(X) (E(X^3)^2 E(X^6)^2 E(X^9)^6 - X E(X^3)^3 E(X^6) E(X^9)^3 E(X^{18})^3 +
  X^2 E(X^3)^4 E(X^{18})^6) = E(X^6)^8 E(X^9)^3$. -/
theorem invOfUnit_ramanujanPsi_three_dissect_cleared :
    ramanujanPsi R *
        (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 -
          X * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 +
          X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 8 *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 := by
  have hpsi := ramanujanPsi_three_dissect R
  have hcub := congrArg (expand 3 (NeZero.ne 3))
    (pentagonalSeries_mul_expand_two_cube_mul_expand_three_pow_nine R)
  simp only [map_add, map_mul, map_pow, expand_X,
    expand_three_pentagonal R (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_three_pentagonal R (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_three_pentagonal R (NeZero.ne 6) (NeZero.ne 18) rfl] at hcub
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁; set f₆ := expand 6 (NeZero.ne 6) f₁
  set f₉ := expand 9 (NeZero.ne 9) f₁; set f₁₈ := expand 18 (NeZero.ne 18) f₁
  set P := f₆ * f₉ ^ 3; set Q := X * f₃ * f₁₈ ^ 3
  have hpq : f₃ * (P ^ 3 + Q ^ 3) = f₆ ^ 8 * f₉ ^ 4 * f₁₈ := by
    dsimp only [P, Q]; calc _ = f₃ * f₆ ^ 3 * f₉ ^ 9 + X ^ 3 * f₃ ^ 4 * f₁₈ ^ 9 := by ring
      _ = _ := hcub
  have hmul := congrArg (· * (f₃ * (P ^ 2 - P * Q + Q ^ 2))) hpsi
  have hlhs : ramanujanPsi R * f₃ * f₉ * f₁₈ * (f₃ * (P ^ 2 - P * Q + Q ^ 2)) =
      f₉ * f₁₈ * (ramanujanPsi R * (f₃ ^ 2 * (P ^ 2 - P * Q + Q ^ 2))) := by ring
  have hrhs : (P + Q) * (f₃ * (P ^ 2 - P * Q + Q ^ 2)) = f₉ * f₁₈ * (f₆ ^ 8 * f₉ ^ 3) := by
    calc _ = f₃ * (P ^ 3 + Q ^ 3) := by ring
      _ = _ := by rw [hpq]; ring
  rw [hlhs, hrhs] at hmul
  have hcanc : ramanujanPsi R * (f₃ ^ 2 * (P ^ 2 - P * Q + Q ^ 2)) = f₆ ^ 8 * f₉ ^ 3 := by
    refine (isUnit_expand_pentagonalSeries R (NeZero.ne 9)).mul_left_cancel ?_
    refine (isUnit_expand_pentagonalSeries R (NeZero.ne 18)).mul_left_cancel ?_
    calc _ = f₉ * f₁₈ * (ramanujanPsi R * (f₃ ^ 2 * (P ^ 2 - P * Q + Q ^ 2))) := by ring
      _ = f₉ * f₁₈ * (f₆ ^ 8 * f₉ ^ 3) := hmul
      _ = _ := by ring
  have hexp : f₃ ^ 2 * (P ^ 2 - P * Q + Q ^ 2) =
      f₃ ^ 2 * f₆ ^ 2 * f₉ ^ 6 - X * f₃ ^ 3 * f₆ * f₉ ^ 3 * f₁₈ ^ 3 + X ^ 2 * f₃ ^ 4 * f₁₈ ^ 6 :=
    by dsimp only [P, Q]; ring
  rwa [hexp] at hcanc

/-- Denominator-free $3$-dissection of $E(X) / E(X^2)^2$:
$E(X^2)^2 (E(X^3)^2 E(X^6)^2 E(X^9)^6 - X E(X^3)^3 E(X^6) E(X^9)^3 E(X^{18})^3 +
  X^2 E(X^3)^4 E(X^{18})^6) = E(X) E(X^6)^8 E(X^9)^3$. -/
theorem pentagonalSeries_mul_inv_expand_two_sq_cleared :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 -
          X * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 +
          X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6) =
      pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 8 *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 := by
  set B := expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 -
    X * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
      expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 +
    X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
      expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6
  have h := congrArg (pentagonalSeries R * ·) (invOfUnit_ramanujanPsi_three_dissect_cleared R)
  calc expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 * B
      = (pentagonalSeries R * ramanujanPsi R) * B := by rw [pentagonalSeries_mul_ramanujanPsi]
    _ = pentagonalSeries R * (ramanujanPsi R * B) := by ring
    _ = _ := by rw [h]; ring

/-- Unit-inverse $3$-dissection of $\psi(X)^{-1}$:
$\psi(X)^{-1} = E(X^3)^2 E(X^9)^3 E(X^6)^{-6} - X E(X^3)^3 E(X^{18})^3 E(X^6)^{-7} +
  X^2 E(X^3)^4 E(X^{18})^6 E(X^6)^{-8} E(X^9)^{-3}$. -/
theorem invOfUnit_ramanujanPsi_three_dissect :
    invOfUnit (ramanujanPsi R) 1 =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 6 -
        X * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 7 +
        X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 8 *
          invOfUnit (expand 9 (NeZero.ne 9) (pentagonalSeries R)) 1 ^ 3 := by
  set f₃ := expand 3 (NeZero.ne 3) (pentagonalSeries R)
  set f₆ := expand 6 (NeZero.ne 6) (pentagonalSeries R)
  set f₉ := expand 9 (NeZero.ne 9) (pentagonalSeries R)
  set f₁₈ := expand 18 (NeZero.ne 18) (pentagonalSeries R)
  set iψ := invOfUnit (ramanujanPsi R) 1; set i₆ := invOfUnit f₆ 1; set i₉ := invOfUnit f₉ 1
  have uψ : ramanujanPsi R * iψ = 1 := mul_invOfUnit _ 1 (constantCoeff_ramanujanPsi R)
  have u6 : f₆ * i₆ = 1 := mul_invOfUnit _ 1 (cc_expand_pentagonal R 6 (NeZero.ne 6))
  have u9 : f₉ * i₉ = 1 := mul_invOfUnit _ 1 (cc_expand_pentagonal R 9 (NeZero.ne 9))
  have h := congrArg (· * (iψ * i₆ ^ 8 * i₉ ^ 3)) (invOfUnit_ramanujanPsi_three_dissect_cleared R)
  have hl : ramanujanPsi R *
        (f₃ ^ 2 * f₆ ^ 2 * f₉ ^ 6 - X * f₃ ^ 3 * f₆ * f₉ ^ 3 * f₁₈ ^ 3 +
          X ^ 2 * f₃ ^ 4 * f₁₈ ^ 6) * (iψ * i₆ ^ 8 * i₉ ^ 3) =
      f₃ ^ 2 * f₉ ^ 3 * i₆ ^ 6 - X * f₃ ^ 3 * f₁₈ ^ 3 * i₆ ^ 7 +
        X ^ 2 * f₃ ^ 4 * f₁₈ ^ 6 * i₆ ^ 8 * i₉ ^ 3 := by
    calc _ = (ramanujanPsi R * iψ) * (f₃ ^ 2 * f₉ ^ 3 * (f₆ * i₆) ^ 2 * (f₉ * i₉) ^ 3 * i₆ ^ 6 -
            X * f₃ ^ 3 * f₁₈ ^ 3 * (f₆ * i₆) * (f₉ * i₉) ^ 3 * i₆ ^ 7 +
            X ^ 2 * f₃ ^ 4 * f₁₈ ^ 6 * i₆ ^ 8 * i₉ ^ 3) := by ring
      _ = _ := by rw [uψ, u6, u9]; ring
  have hr : f₆ ^ 8 * f₉ ^ 3 * (iψ * i₆ ^ 8 * i₉ ^ 3) = iψ := by
    calc _ = iψ * (f₆ * i₆) ^ 8 * (f₉ * i₉) ^ 3 := by ring
      _ = _ := by rw [u6, u9]; ring
  rw [hl, hr] at h; exact h.symm

/-- Unit-inverse bridge $E(X) E(X^2)^{-2} = \psi(X)^{-1}$ and its $3$-dissection. -/
theorem pentagonalSeries_mul_inv_expand_two_sq_three_dissect :
    pentagonalSeries R * invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 2 =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 6 -
        X * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 7 +
        X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 8 *
          invOfUnit (expand 9 (NeZero.ne 9) (pentagonalSeries R)) 1 ^ 3 := by
  have hbridge : pentagonalSeries R *
      invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 2 =
      invOfUnit (ramanujanPsi R) 1 := by
    refine (isUnit_ramanujanPsi R).mul_left_cancel ?_
    rw [mul_invOfUnit _ 1 (constantCoeff_ramanujanPsi R), ← mul_assoc,
      mul_comm (ramanujanPsi R), pentagonalSeries_mul_ramanujanPsi,
      cancel_inv_pent (cc_expand_pentagonal R 2 (NeZero.ne 2))]
  rw [hbridge, invOfUnit_ramanujanPsi_three_dissect]

private lemma invOfUnit_ramanujanPsi_three_form :
    invOfUnit (ramanujanPsi R) 1 =
      expand 3 (NeZero.ne 3) (pentagonalSeries R ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 6) +
        X * expand 3 (NeZero.ne 3) (-(pentagonalSeries R ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 7)) +
        X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6 *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 8 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 3) := by
  rw [invOfUnit_ramanujanPsi_three_dissect, sub_eq_add_neg]
  simp only [map_neg, map_mul, map_pow,
    expand_invOfUnit _ (cc_expand_pentagonal R 2 (NeZero.ne 2)),
    expand_invOfUnit _ (cc_expand_pentagonal R 3 (NeZero.ne 3)),
    expand_three_pentagonal R (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_three_pentagonal R (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_three_pentagonal R (NeZero.ne 6) (NeZero.ne 18) rfl, mul_assoc, mul_neg]

/-- Residue-$0$ $3$-dissection component of $\psi(X)^{-1}$ (unit-inverse form). -/
theorem dissect_three_zero_invOfUnit_ramanujanPsi :
    dissect 3 0 (invOfUnit (ramanujanPsi R) 1) =
      pentagonalSeries R ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 6 :=
  dissect_three_zero_of_eq (invOfUnit_ramanujanPsi_three_form R)

/-- Residue-$1$ $3$-dissection component of $\psi(X)^{-1}$ (unit-inverse form). -/
theorem dissect_three_one_invOfUnit_ramanujanPsi :
    dissect 3 1 (invOfUnit (ramanujanPsi R) 1) =
      -(pentagonalSeries R ^ 3 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 7) :=
  dissect_three_one_of_eq (invOfUnit_ramanujanPsi_three_form R)

/-- Residue-$2$ $3$-dissection component of $\psi(X)^{-1}$ (unit-inverse form). -/
theorem dissect_three_two_invOfUnit_ramanujanPsi :
    dissect 3 2 (invOfUnit (ramanujanPsi R) 1) =
      pentagonalSeries R ^ 4 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 8 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 3 :=
  dissect_three_two_of_eq (invOfUnit_ramanujanPsi_three_form R)

/-- Cleared-product residue-$0$ $3$-dissection component of $\psi(X)^{-1}$. -/
theorem dissect_three_zero_invOfUnit_ramanujanPsi_mul :
    dissect 3 0 (invOfUnit (ramanujanPsi R) 1) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 =
      pentagonalSeries R ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 := by
  rw [dissect_three_zero_invOfUnit_ramanujanPsi, mul_assoc,
    cancel_pent_inv (cc_expand_pentagonal R 2 (NeZero.ne 2)), mul_one]

/-- Cleared-product residue-$1$ $3$-dissection component of $\psi(X)^{-1}$. -/
theorem dissect_three_one_invOfUnit_ramanujanPsi_mul :
    dissect 3 1 (invOfUnit (ramanujanPsi R) 1) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 7 =
      -(pentagonalSeries R ^ 3 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3) := by
  rw [dissect_three_one_invOfUnit_ramanujanPsi, neg_mul, mul_assoc,
    cancel_pent_inv (cc_expand_pentagonal R 2 (NeZero.ne 2)), mul_one]

/-- Cleared-product residue-$2$ $3$-dissection component of $\psi(X)^{-1}$. -/
theorem dissect_three_two_invOfUnit_ramanujanPsi_mul :
    dissect 3 2 (invOfUnit (ramanujanPsi R) 1) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 =
      pentagonalSeries R ^ 4 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6 := by
  rw [dissect_three_two_invOfUnit_ramanujanPsi]
  calc _ = pentagonalSeries R ^ 4 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6 *
          (invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 8 *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8) *
          (invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 3 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3) := by ring
    _ = _ := by
        rw [cancel_pent_inv (cc_expand_pentagonal R 2 (NeZero.ne 2)),
          cancel_pent_inv (cc_expand_pentagonal R 3 (NeZero.ne 3))]; ring

/-- Denominator-free $3$-dissection of $E(X^2) / (E(X) E(X^4))$:
$E(X) E(X^4) (E(X^3)^2 E(X^{12})^2 E(X^{18})^{12} +
  X E(X^3) E(X^6)^2 E(X^9)^3 E(X^{12}) E(X^{18})^6 E(X^{36})^3 +
  X^2 E(X^6)^4 E(X^9)^6 E(X^{36})^6) = E(X^2) E(X^3)^4 E(X^9)^3 E(X^{12})^4 E(X^{18})^3
  E(X^{36})^3$. -/
theorem expand_two_mul_inv_pentagonalSeries_expand_four_cleared :
    pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 12 +
          X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6 *
            expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 3 +
          X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 *
            expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 6) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
        expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 3 := by
  have hres := congrArg (rescale (-1 : R)) (invOfUnit_ramanujanPsi_three_dissect_cleared R)
  simp only [map_mul, map_add, map_sub, map_pow, rescale_neg_one_X, neg_mul, sub_neg_eq_add,
    rescale_neg_one_expand_even (NeZero.ne 6) (by decide),
    rescale_neg_one_expand_even (NeZero.ne 18) (by decide)] at hres
  rw [show (-X : R⟦X⟧) ^ 2 = X ^ 2 by ring] at hres
  have h3' : rescale (-1) (expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (rescale_neg_one_pentagonalSeries_mul (R := R))
    simp only [map_mul, map_pow, ← expand_mul] at h
    rwa [← rescale_neg_one_expand_odd (NeZero.ne 3) (by decide)] at h
  have h9' : rescale (-1) (expand 9 (NeZero.ne 9) (pentagonalSeries R)) *
      expand 9 (NeZero.ne 9) (pentagonalSeries R) *
      expand 36 (NeZero.ne 36) (pentagonalSeries R) =
      expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 := by
    have h := congrArg (expand 9 (NeZero.ne 9)) (rescale_neg_one_pentagonalSeries_mul (R := R))
    simp only [map_mul, map_pow, ← expand_mul] at h
    rwa [← rescale_neg_one_expand_odd (NeZero.ne 9) (by decide)] at h
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁; set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₆ := expand 6 (NeZero.ne 6) f₁; set f₉ := expand 9 (NeZero.ne 9) f₁
  set f₁₂ := expand 12 (NeZero.ne 12) f₁; set f₁₈ := expand 18 (NeZero.ne 18) f₁
  set f₃₆ := expand 36 (NeZero.ne 36) f₁
  set g₃ := rescale (-1) f₃; set g₉ := rescale (-1) f₉
  have hmul := congrArg (· * (f₂ * f₃ ^ 4 * f₁₂ ^ 4 * f₉ ^ 6 * f₃₆ ^ 6)) hres
  have hlhs : rescale (-1) (ramanujanPsi R) *
        (g₃ ^ 2 * f₆ ^ 2 * g₉ ^ 6 + X * g₃ ^ 3 * f₆ * g₉ ^ 3 * f₁₈ ^ 3 +
          X ^ 2 * g₃ ^ 4 * f₁₈ ^ 6) *
        (f₂ * f₃ ^ 4 * f₁₂ ^ 4 * f₉ ^ 6 * f₃₆ ^ 6) =
      f₆ ^ 8 * f₁₈ ^ 6 * (f₁ * f₄ *
        (f₃ ^ 2 * f₁₂ ^ 2 * f₁₈ ^ 12 + X * f₃ * f₆ ^ 2 * f₉ ^ 3 * f₁₂ * f₁₈ ^ 6 * f₃₆ ^ 3 +
          X ^ 2 * f₆ ^ 4 * f₉ ^ 6 * f₃₆ ^ 6)) := by
    calc _ = (rescale (-1) (ramanujanPsi R) * f₂) *
            ((g₃ * f₃ * f₁₂) ^ 2 * f₃ ^ 2 * f₁₂ ^ 2 * f₆ ^ 2 * (g₉ * f₉ * f₃₆) ^ 6 +
              X * (g₃ * f₃ * f₁₂) ^ 3 * f₃ * f₁₂ * f₆ * (g₉ * f₉ * f₃₆) ^ 3 *
                f₉ ^ 3 * f₃₆ ^ 3 * f₁₈ ^ 3 +
              X ^ 2 * (g₃ * f₃ * f₁₂) ^ 4 * f₉ ^ 6 * f₃₆ ^ 6 * f₁₈ ^ 6) := by ring
      _ = _ := by rw [rescale_neg_one_ramanujanPsi_mul, h3', h9']; ring
  have hrhs : f₆ ^ 8 * g₉ ^ 3 * (f₂ * f₃ ^ 4 * f₁₂ ^ 4 * f₉ ^ 6 * f₃₆ ^ 6) =
      f₆ ^ 8 * f₁₈ ^ 6 * (f₂ * f₃ ^ 4 * f₉ ^ 3 * f₁₂ ^ 4 * f₁₈ ^ 3 * f₃₆ ^ 3) := by
    calc _ = f₆ ^ 8 * (g₉ * f₉ * f₃₆) ^ 3 * (f₂ * f₃ ^ 4 * f₉ ^ 3 * f₁₂ ^ 4 * f₃₆ ^ 3) := by ring
      _ = _ := by rw [h9']; ring
  rw [hlhs, hrhs] at hmul
  refine ((isUnit_expand_pentagonalSeries R (NeZero.ne 6)).pow 8).mul_left_cancel ?_
  refine ((isUnit_expand_pentagonalSeries R (NeZero.ne 18)).pow 6).mul_left_cancel ?_
  calc _ = f₆ ^ 8 * f₁₈ ^ 6 * (f₁ * f₄ *
          (f₃ ^ 2 * f₁₂ ^ 2 * f₁₈ ^ 12 + X * f₃ * f₆ ^ 2 * f₉ ^ 3 * f₁₂ * f₁₈ ^ 6 * f₃₆ ^ 3 +
            X ^ 2 * f₆ ^ 4 * f₉ ^ 6 * f₃₆ ^ 6)) := by ring
    _ = f₆ ^ 8 * f₁₈ ^ 6 * (f₂ * f₃ ^ 4 * f₉ ^ 3 * f₁₂ ^ 4 * f₁₈ ^ 3 * f₃₆ ^ 3) := hmul
    _ = _ := by ring

/-- Unit-inverse $3$-dissection of $E(X^2) / (E(X) E(X^4))$:
$E(X^2) E(X)^{-1} E(X^4)^{-1} =
  E(X^{18})^9 E(X^3)^{-2} E(X^9)^{-3} E(X^{12})^{-2} E(X^{36})^{-3} +
  X E(X^6)^2 E(X^{18})^3 E(X^3)^{-3} E(X^{12})^{-3} +
  X^2 E(X^6)^4 E(X^9)^3 E(X^{36})^3 E(X^3)^{-4} E(X^{12})^{-4} E(X^{18})^{-3}$. -/
theorem expand_two_mul_inv_pentagonalSeries_expand_four_three_dissect :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        invOfUnit (pentagonalSeries R) 1 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 =
      expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 9 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 2 *
          invOfUnit (expand 9 (NeZero.ne 9) (pentagonalSeries R)) 1 ^ 3 *
          invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) 1 ^ 2 *
          invOfUnit (expand 36 (NeZero.ne 36) (pentagonalSeries R)) 1 ^ 3 +
        X * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 3 *
          invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) 1 ^ 3 +
        X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 4 *
          invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) 1 ^ 4 *
          invOfUnit (expand 18 (NeZero.ne 18) (pentagonalSeries R)) 1 ^ 3 := by
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁; set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₆ := expand 6 (NeZero.ne 6) f₁; set f₉ := expand 9 (NeZero.ne 9) f₁
  set f₁₂ := expand 12 (NeZero.ne 12) f₁; set f₁₈ := expand 18 (NeZero.ne 18) f₁
  set f₃₆ := expand 36 (NeZero.ne 36) f₁
  set i₁ := invOfUnit f₁ 1; set i₃ := invOfUnit f₃ 1; set i₄ := invOfUnit f₄ 1
  set i₉ := invOfUnit f₉ 1; set i₁₂ := invOfUnit f₁₂ 1
  set i₁₈ := invOfUnit f₁₈ 1; set i₃₆ := invOfUnit f₃₆ 1
  have h := congrArg (· * (i₁ * i₄ * i₃ ^ 4 * i₉ ^ 3 * i₁₂ ^ 4 * i₁₈ ^ 3 * i₃₆ ^ 3))
    (expand_two_mul_inv_pentagonalSeries_expand_four_cleared R)
  have hl : f₁ * f₄ *
        (f₃ ^ 2 * f₁₂ ^ 2 * f₁₈ ^ 12 + X * f₃ * f₆ ^ 2 * f₉ ^ 3 * f₁₂ * f₁₈ ^ 6 * f₃₆ ^ 3 +
          X ^ 2 * f₆ ^ 4 * f₉ ^ 6 * f₃₆ ^ 6) *
        (i₁ * i₄ * i₃ ^ 4 * i₉ ^ 3 * i₁₂ ^ 4 * i₁₈ ^ 3 * i₃₆ ^ 3) =
      f₁₈ ^ 9 * i₃ ^ 2 * i₉ ^ 3 * i₁₂ ^ 2 * i₃₆ ^ 3 +
        X * f₆ ^ 2 * f₁₈ ^ 3 * i₃ ^ 3 * i₁₂ ^ 3 +
        X ^ 2 * f₆ ^ 4 * f₉ ^ 3 * f₃₆ ^ 3 * i₃ ^ 4 * i₁₂ ^ 4 * i₁₈ ^ 3 := by
    calc _ = (f₁ * i₁) * (f₄ * i₄) * (f₁₈ ^ 9 * (f₃ * i₃) ^ 2 * (f₁₂ * i₁₂) ^ 2 *
            (f₁₈ * i₁₈) ^ 3 * i₃ ^ 2 * i₉ ^ 3 * i₁₂ ^ 2 * i₃₆ ^ 3 +
          X * f₆ ^ 2 * f₁₈ ^ 3 * (f₃ * i₃) * (f₁₂ * i₁₂) * (f₉ * i₉) ^ 3 * (f₁₈ * i₁₈) ^ 3 *
            (f₃₆ * i₃₆) ^ 3 * i₃ ^ 3 * i₁₂ ^ 3 +
          X ^ 2 * f₆ ^ 4 * f₉ ^ 3 * f₃₆ ^ 3 * (f₉ * i₉) ^ 3 * (f₃₆ * i₃₆) ^ 3 *
            i₃ ^ 4 * i₁₂ ^ 4 * i₁₈ ^ 3) := by ring
      _ = _ := by
          rw [mul_invOfUnit _ 1 (constantCoeff_pentagonalSeries R),
            mul_invOfUnit _ 1 (cc_expand_pentagonal R 3 (NeZero.ne 3)),
            mul_invOfUnit _ 1 (cc_expand_pentagonal R 4 (NeZero.ne 4)),
            mul_invOfUnit _ 1 (cc_expand_pentagonal R 9 (NeZero.ne 9)),
            mul_invOfUnit _ 1 (cc_expand_pentagonal R 12 (NeZero.ne 12)),
            mul_invOfUnit _ 1 (cc_expand_pentagonal R 18 (NeZero.ne 18)),
            mul_invOfUnit _ 1 (cc_expand_pentagonal R 36 (NeZero.ne 36))]; ring
  have hr : f₂ * f₃ ^ 4 * f₉ ^ 3 * f₁₂ ^ 4 * f₁₈ ^ 3 * f₃₆ ^ 3 *
        (i₁ * i₄ * i₃ ^ 4 * i₉ ^ 3 * i₁₂ ^ 4 * i₁₈ ^ 3 * i₃₆ ^ 3) = f₂ * i₁ * i₄ := by
    calc _ = f₂ * i₁ * i₄ * (f₃ * i₃) ^ 4 * (f₉ * i₉) ^ 3 * (f₁₂ * i₁₂) ^ 4 *
          (f₁₈ * i₁₈) ^ 3 * (f₃₆ * i₃₆) ^ 3 := by ring
      _ = _ := by
          rw [mul_invOfUnit _ 1 (cc_expand_pentagonal R 3 (NeZero.ne 3)),
            mul_invOfUnit _ 1 (cc_expand_pentagonal R 9 (NeZero.ne 9)),
            mul_invOfUnit _ 1 (cc_expand_pentagonal R 12 (NeZero.ne 12)),
            mul_invOfUnit _ 1 (cc_expand_pentagonal R 18 (NeZero.ne 18)),
            mul_invOfUnit _ 1 (cc_expand_pentagonal R 36 (NeZero.ne 36))]; ring
  rw [hl, hr] at h; exact h.symm

private lemma expand_two_mul_inv_pentagonalSeries_expand_four_form :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        invOfUnit (pentagonalSeries R) 1 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 =
      expand 3 (NeZero.ne 3) (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9 *
          invOfUnit (pentagonalSeries R) 1 ^ 2 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 3 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 2 *
          invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) 1 ^ 3) +
        X * expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          invOfUnit (pentagonalSeries R) 1 ^ 3 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 3) +
        X ^ 2 * expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
          invOfUnit (pentagonalSeries R) 1 ^ 4 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 4 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 3) := by
  rw [expand_two_mul_inv_pentagonalSeries_expand_four_three_dissect]
  simp only [map_mul, map_pow,
    expand_invOfUnit _ (constantCoeff_pentagonalSeries R),
    expand_invOfUnit _ (cc_expand_pentagonal R 3 (NeZero.ne 3)),
    expand_invOfUnit _ (cc_expand_pentagonal R 4 (NeZero.ne 4)),
    expand_invOfUnit _ (cc_expand_pentagonal R 6 (NeZero.ne 6)),
    expand_invOfUnit _ (cc_expand_pentagonal R 12 (NeZero.ne 12)),
    expand_three_pentagonal R (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_three_pentagonal R (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_three_pentagonal R (NeZero.ne 4) (NeZero.ne 12) rfl,
    expand_three_pentagonal R (NeZero.ne 6) (NeZero.ne 18) rfl,
    expand_three_pentagonal R (NeZero.ne 12) (NeZero.ne 36) rfl, mul_assoc]

/-- Residue-$0$ $3$-dissection component of $E(X^2) E(X)^{-1} E(X^4)^{-1}$ (unit-inverse form). -/
theorem dissect_three_zero_expand_two_mul_inv_pentagonalSeries_expand_four :
    dissect 3 0 (expand 2 (NeZero.ne 2) (pentagonalSeries R) * invOfUnit (pentagonalSeries R) 1 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9 * invOfUnit (pentagonalSeries R) 1 ^ 2 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 3 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 2 *
        invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) 1 ^ 3 :=
  dissect_three_zero_of_eq (expand_two_mul_inv_pentagonalSeries_expand_four_form R)

/-- Residue-$1$ $3$-dissection component of $E(X^2) E(X)^{-1} E(X^4)^{-1}$ (unit-inverse form). -/
theorem dissect_three_one_expand_two_mul_inv_pentagonalSeries_expand_four :
    dissect 3 1 (expand 2 (NeZero.ne 2) (pentagonalSeries R) * invOfUnit (pentagonalSeries R) 1 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 3 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 3 :=
  dissect_three_one_of_eq (expand_two_mul_inv_pentagonalSeries_expand_four_form R)

/-- Residue-$2$ $3$-dissection component of $E(X^2) E(X)^{-1} E(X^4)^{-1}$ (unit-inverse form). -/
theorem dissect_three_two_expand_two_mul_inv_pentagonalSeries_expand_four :
    dissect 3 2 (expand 2 (NeZero.ne 2) (pentagonalSeries R) * invOfUnit (pentagonalSeries R) 1 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 * invOfUnit (pentagonalSeries R) 1 ^ 4 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 4 *
        invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 3 :=
  dissect_three_two_of_eq (expand_two_mul_inv_pentagonalSeries_expand_four_form R)

/-- Cleared-product residue-$0$ $3$-dissection component of $E(X^2) E(X)^{-1} E(X^4)^{-1}$. -/
theorem dissect_three_zero_expand_two_mul_inv_pentagonalSeries_expand_four_mul :
    dissect 3 0 (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          invOfUnit (pentagonalSeries R) 1 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) *
        pentagonalSeries R ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9 := by
  rw [dissect_three_zero_expand_two_mul_inv_pentagonalSeries_expand_four]
  calc _ = expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9 *
          (invOfUnit (pentagonalSeries R) 1 ^ 2 * pentagonalSeries R ^ 2) *
          (invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 3 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3) *
          (invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2) *
          (invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) 1 ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3) := by ring
    _ = _ := by
        rw [cancel_pent_inv (constantCoeff_pentagonalSeries R),
          cancel_pent_inv (cc_expand_pentagonal R 3 (NeZero.ne 3)),
          cancel_pent_inv (cc_expand_pentagonal R 4 (NeZero.ne 4)),
          cancel_pent_inv (cc_expand_pentagonal R 12 (NeZero.ne 12))]; ring

/-- Cleared-product residue-$1$ $3$-dissection component of $E(X^2) E(X)^{-1} E(X^4)^{-1}$. -/
theorem dissect_three_one_expand_two_mul_inv_pentagonalSeries_expand_four_mul :
    dissect 3 1 (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          invOfUnit (pentagonalSeries R) 1 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) *
        pentagonalSeries R ^ 3 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 := by
  rw [dissect_three_one_expand_two_mul_inv_pentagonalSeries_expand_four]
  calc _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          (invOfUnit (pentagonalSeries R) 1 ^ 3 * pentagonalSeries R ^ 3) *
          (invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 3 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3) := by ring
    _ = _ := by
        rw [cancel_pent_inv (constantCoeff_pentagonalSeries R),
          cancel_pent_inv (cc_expand_pentagonal R 4 (NeZero.ne 4))]; ring

/-- Cleared-product residue-$2$ $3$-dissection component of $E(X^2) E(X)^{-1} E(X^4)^{-1}$. -/
theorem dissect_three_two_expand_two_mul_inv_pentagonalSeries_expand_four_mul :
    dissect 3 2 (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          invOfUnit (pentagonalSeries R) 1 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) *
        pentagonalSeries R ^ 4 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 := by
  rw [dissect_three_two_expand_two_mul_inv_pentagonalSeries_expand_four]
  calc _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
          (invOfUnit (pentagonalSeries R) 1 ^ 4 * pentagonalSeries R ^ 4) *
          (invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4) *
          (invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 ^ 3 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3) := by ring
    _ = _ := by
        rw [cancel_pent_inv (constantCoeff_pentagonalSeries R),
          cancel_pent_inv (cc_expand_pentagonal R 4 (NeZero.ne 4)),
          cancel_pent_inv (cc_expand_pentagonal R 6 (NeZero.ne 6))]; ring

/-- Denominator-free $3$-dissection of $E(X^2)^3 / E(X)^3$:
$E(X)^3 (E(X^3)^7 E(X^6) E(X^9) E(X^{18}) + 3 X E(X^6)^4 E(X^9)^6 +
  6 X^2 E(X^3) E(X^6)^3 E(X^9)^3 E(X^{18})^3 +
  12 X^3 E(X^3)^2 E(X^6)^2 E(X^{18})^6) = E(X^2)^3 E(X^3)^8 E(X^9) E(X^{18})$. -/
theorem expand_two_cube_mul_inv_pentagonalSeries_cube_cleared :
    pentagonalSeries R ^ 3 *
        (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) +
          3 • (X * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6) +
          6 • (X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3) +
          12 • (X ^ 3 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) := by
  have h1 := expand_two_mul_inv_pentagonalSeries_sq_cleared R
  have h2 := expand_two_sq_mul_expand_three_dissect R
  have hcub := congrArg (expand 3 (NeZero.ne 3))
    (expand_three_pow_nine_mul_expand_two_pow_four_sub R)
  have e6 := expand_three_pentagonal R (NeZero.ne 2) (NeZero.ne 6) rfl
  have e9 := expand_three_pentagonal R (NeZero.ne 3) (NeZero.ne 9) rfl
  have e18 := expand_three_pentagonal R (NeZero.ne 6) (NeZero.ne 18) rfl
  simp only [map_sub, map_mul, map_pow, map_nsmul, expand_X, e6, e9, e18] at hcub
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁; set f₆ := expand 6 (NeZero.ne 6) f₁
  set f₉ := expand 9 (NeZero.ne 9) f₁; set f₁₈ := expand 18 (NeZero.ne 18) f₁
  have h2' : f₁ * (f₆ * f₉ ^ 3 + X * f₃ * f₁₈ ^ 3) = f₂ ^ 2 * f₃ * f₉ * f₁₈ := by rw [h2]; ring
  have hmul := congrArg₂ (· * ·) h1 h2'
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hcub hmul ⊢
  have hsub : f₆ ^ 5 * f₉ ^ 9 + 4 * (X ^ 3 * f₃ ^ 3 * f₆ ^ 2 * f₁₈ ^ 9) =
      f₃ ^ 8 * f₆ * f₉ * f₁₈ ^ 4 + 12 * (X ^ 3 * f₃ ^ 3 * f₆ ^ 2 * f₁₈ ^ 9) := by
    calc _ = f₆ * ((f₉ ^ 9 * f₆ ^ 4 - 8 * (X ^ 3 * f₃ ^ 3 * f₁₈ ^ 9 * f₆)) +
            12 * (X ^ 3 * f₃ ^ 3 * f₆ * f₁₈ ^ 9)) := by ring
      _ = _ := by rw [hcub]; ring
  have hfact : (f₃ * f₁₈ ^ 3) * (f₁ ^ 3 * (f₃ ^ 7 * f₆ * f₉ * f₁₈ + 3 * (X * f₆ ^ 4 * f₉ ^ 6) +
        6 * (X ^ 2 * f₃ * f₆ ^ 3 * f₉ ^ 3 * f₁₈ ^ 3) +
        12 * (X ^ 3 * f₃ ^ 2 * f₆ ^ 2 * f₁₈ ^ 6))) =
      (f₃ * f₁₈ ^ 3) * (f₂ ^ 3 * f₃ ^ 8 * f₉ * f₁₈) := by
    calc _ = f₁ ^ 3 * ((f₃ ^ 8 * f₆ * f₉ * f₁₈ ^ 4 + 12 * (X ^ 3 * f₃ ^ 3 * f₆ ^ 2 * f₁₈ ^ 9)) +
            3 * (X * f₃ * f₆ ^ 4 * f₉ ^ 6 * f₁₈ ^ 3) +
            6 * (X ^ 2 * f₃ ^ 2 * f₆ ^ 3 * f₉ ^ 3 * f₁₈ ^ 6)) := by ring
      _ = (f₁ ^ 2 * (f₆ ^ 4 * f₉ ^ 6 + 2 * (X * f₃ * f₆ ^ 3 * f₉ ^ 3 * f₁₈ ^ 3) +
            4 * (X ^ 2 * f₃ ^ 2 * f₆ ^ 2 * f₁₈ ^ 6))) *
            (f₁ * (f₆ * f₉ ^ 3 + X * f₃ * f₁₈ ^ 3)) := by rw [← hsub]; ring
      _ = (f₂ * f₃ ^ 8 * f₁₈ ^ 3) * (f₂ ^ 2 * f₃ * f₉ * f₁₈) := hmul
      _ = _ := by ring
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 3)).mul_left_cancel ?_
  refine ((isUnit_expand_pentagonalSeries R (NeZero.ne 18)).pow 3).mul_left_cancel ?_
  calc _ = (f₃ * f₁₈ ^ 3) * (f₁ ^ 3 * (f₃ ^ 7 * f₆ * f₉ * f₁₈ + 3 * (X * f₆ ^ 4 * f₉ ^ 6) +
          6 * (X ^ 2 * f₃ * f₆ ^ 3 * f₉ ^ 3 * f₁₈ ^ 3) +
          12 * (X ^ 3 * f₃ ^ 2 * f₆ ^ 2 * f₁₈ ^ 6))) := by ring
    _ = (f₃ * f₁₈ ^ 3) * (f₂ ^ 3 * f₃ ^ 8 * f₉ * f₁₈) := hfact
    _ = _ := by ring

/-- Unit-inverse $3$-dissection of $E(X^2)^3 / E(X)^3$:
$E(X^2)^3 E(X)^{-3} = E(X^6) E(X^3)^{-1} + 3 X E(X^6)^4 E(X^9)^5 E(X^3)^{-8} E(X^{18})^{-1} +
  6 X^2 E(X^6)^3 E(X^9)^2 E(X^{18})^2 E(X^3)^{-7} +
  12 X^3 E(X^6)^2 E(X^{18})^5 E(X^3)^{-6} E(X^9)^{-1}$. -/
theorem expand_two_cube_mul_inv_pentagonalSeries_cube_three_dissect :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 * invOfUnit (pentagonalSeries R) 1 ^ 3 =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 +
        3 • (X * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 5 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 8 *
          invOfUnit (expand 18 (NeZero.ne 18) (pentagonalSeries R)) 1) +
        6 • (X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 7) +
        12 • (X ^ 3 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 5 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 ^ 6 *
          invOfUnit (expand 9 (NeZero.ne 9) (pentagonalSeries R)) 1) := by
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁; set f₆ := expand 6 (NeZero.ne 6) f₁
  set f₉ := expand 9 (NeZero.ne 9) f₁; set f₁₈ := expand 18 (NeZero.ne 18) f₁
  set i₁ := invOfUnit f₁ 1; set i₃ := invOfUnit f₃ 1
  set i₉ := invOfUnit f₉ 1; set i₁₈ := invOfUnit f₁₈ 1
  have u1 : f₁ * i₁ = 1 := mul_invOfUnit _ 1 (constantCoeff_pentagonalSeries R)
  have u3 : f₃ * i₃ = 1 := mul_invOfUnit _ 1 (cc_expand_pentagonal R 3 (NeZero.ne 3))
  have u9 : f₉ * i₉ = 1 := mul_invOfUnit _ 1 (cc_expand_pentagonal R 9 (NeZero.ne 9))
  have u18 : f₁₈ * i₁₈ = 1 := mul_invOfUnit _ 1 (cc_expand_pentagonal R 18 (NeZero.ne 18))
  have h := congrArg (· * (i₁ ^ 3 * i₃ ^ 8 * i₉ * i₁₈))
    (expand_two_cube_mul_inv_pentagonalSeries_cube_cleared R)
  have hl : f₁ ^ 3 * (f₃ ^ 7 * f₆ * f₉ * f₁₈ + 3 • (X * f₆ ^ 4 * f₉ ^ 6) +
        6 • (X ^ 2 * f₃ * f₆ ^ 3 * f₉ ^ 3 * f₁₈ ^ 3) +
        12 • (X ^ 3 * f₃ ^ 2 * f₆ ^ 2 * f₁₈ ^ 6)) * (i₁ ^ 3 * i₃ ^ 8 * i₉ * i₁₈) =
      f₆ * i₃ + 3 • (X * f₆ ^ 4 * f₉ ^ 5 * i₃ ^ 8 * i₁₈) +
        6 • (X ^ 2 * f₆ ^ 3 * f₉ ^ 2 * f₁₈ ^ 2 * i₃ ^ 7) +
        12 • (X ^ 3 * f₆ ^ 2 * f₁₈ ^ 5 * i₃ ^ 6 * i₉) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    calc _ = (f₁ * i₁) ^ 3 * (f₆ * (f₃ * i₃) ^ 7 * (f₉ * i₉) * (f₁₈ * i₁₈) * i₃ +
            3 * (X * f₆ ^ 4 * f₉ ^ 5 * (f₉ * i₉) * i₃ ^ 8 * i₁₈) +
            6 * (X ^ 2 * f₆ ^ 3 * f₉ ^ 2 * f₁₈ ^ 2 * (f₃ * i₃) * (f₉ * i₉) *
              (f₁₈ * i₁₈) * i₃ ^ 7) +
            12 * (X ^ 3 * f₆ ^ 2 * f₁₈ ^ 5 * (f₃ * i₃) ^ 2 * (f₁₈ * i₁₈) * i₃ ^ 6 * i₉)) := by ring
      _ = _ := by rw [u1, u3, u9, u18]; ring
  have hr : f₂ ^ 3 * f₃ ^ 8 * f₉ * f₁₈ * (i₁ ^ 3 * i₃ ^ 8 * i₉ * i₁₈) = f₂ ^ 3 * i₁ ^ 3 := by
    calc _ = f₂ ^ 3 * i₁ ^ 3 * (f₃ * i₃) ^ 8 * (f₉ * i₉) * (f₁₈ * i₁₈) := by ring
      _ = _ := by rw [u3, u9, u18]; ring
  rw [hl, hr] at h; exact h.symm

private lemma expand_two_cube_mul_inv_pentagonalSeries_cube_form :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 * invOfUnit (pentagonalSeries R) 1 ^ 3 =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            invOfUnit (pentagonalSeries R) 1 +
          12 • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
            invOfUnit (pentagonalSeries R) 1 ^ 6 *
            invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1)) +
        X * expand 3 (NeZero.ne 3) (3 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 5 *
          invOfUnit (pentagonalSeries R) 1 ^ 8 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1)) +
        X ^ 2 * expand 3 (NeZero.ne 3) (6 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          invOfUnit (pentagonalSeries R) 1 ^ 7)) := by
  rw [expand_two_cube_mul_inv_pentagonalSeries_cube_three_dissect]
  simp only [map_add, map_nsmul, map_mul, map_pow, expand_X,
    expand_invOfUnit _ (constantCoeff_pentagonalSeries R),
    expand_invOfUnit _ (cc_expand_pentagonal R 3 (NeZero.ne 3)),
    expand_invOfUnit _ (cc_expand_pentagonal R 6 (NeZero.ne 6)),
    expand_three_pentagonal R (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_three_pentagonal R (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_three_pentagonal R (NeZero.ne 6) (NeZero.ne 18) rfl]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Residue-$0$ $3$-dissection component of $E(X^2)^3 E(X)^{-3}$ (unit-inverse form). -/
theorem dissect_three_zero_expand_two_cube_mul_inv_pentagonalSeries_cube :
    dissect 3 0 (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 3) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * invOfUnit (pentagonalSeries R) 1 +
        12 • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 * invOfUnit (pentagonalSeries R) 1 ^ 6 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1) :=
  dissect_three_zero_of_eq (expand_two_cube_mul_inv_pentagonalSeries_cube_form R)

/-- Residue-$1$ $3$-dissection component of $E(X^2)^3 E(X)^{-3}$ (unit-inverse form). -/
theorem dissect_three_one_expand_two_cube_mul_inv_pentagonalSeries_cube :
    dissect 3 1 (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 3) =
      3 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 5 * invOfUnit (pentagonalSeries R) 1 ^ 8 *
        invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1) :=
  dissect_three_one_of_eq (expand_two_cube_mul_inv_pentagonalSeries_cube_form R)

/-- Residue-$2$ $3$-dissection component of $E(X^2)^3 E(X)^{-3}$ (unit-inverse form). -/
theorem dissect_three_two_expand_two_cube_mul_inv_pentagonalSeries_cube :
    dissect 3 2 (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 3) =
      6 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 * invOfUnit (pentagonalSeries R) 1 ^ 7) :=
  dissect_three_two_of_eq (expand_two_cube_mul_inv_pentagonalSeries_cube_form R)

/-- Cleared-product residue-$0$ $3$-dissection component of $E(X^2)^3 E(X)^{-3}$. -/
theorem dissect_three_zero_expand_two_cube_mul_inv_pentagonalSeries_cube_mul :
    dissect 3 0 (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          invOfUnit (pentagonalSeries R) 1 ^ 3) *
        pentagonalSeries R ^ 6 * expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      pentagonalSeries R ^ 5 * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) +
        12 • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5) := by
  have hc1 := constantCoeff_pentagonalSeries R; have hc3 := cc_expand_pentagonal R 3 (NeZero.ne 3)
  rw [dissect_three_zero_expand_two_cube_mul_inv_pentagonalSeries_cube]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  calc _ = (invOfUnit (pentagonalSeries R) 1 * pentagonalSeries R) * pentagonalSeries R ^ 5 *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) +
          12 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
            (invOfUnit (pentagonalSeries R) 1 ^ 6 * pentagonalSeries R ^ 6) *
            (invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 *
              expand 3 (NeZero.ne 3) (pentagonalSeries R))) := by ring
    _ = _ := by rw [invOfUnit_mul _ 1 hc1, cancel_pent_inv hc1, invOfUnit_mul _ 1 hc3]; ring

/-- Cleared-product residue-$1$ $3$-dissection component of $E(X^2)^3 E(X)^{-3}$. -/
theorem dissect_three_one_expand_two_cube_mul_inv_pentagonalSeries_cube_mul :
    dissect 3 1 (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          invOfUnit (pentagonalSeries R) 1 ^ 3) *
        pentagonalSeries R ^ 8 * expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      3 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 5) := by
  rw [dissect_three_one_expand_two_cube_mul_inv_pentagonalSeries_cube, smul_mul_assoc,
    smul_mul_assoc]; congr 1
  rw [mul_assoc _ (invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1),
    mul_comm (invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1) (pentagonalSeries R ^ 8),
    ← mul_assoc _ (pentagonalSeries R ^ 8), mul_assoc _ (invOfUnit (pentagonalSeries R) 1 ^ 8),
    cancel_pent_inv (constantCoeff_pentagonalSeries R), mul_one, mul_assoc,
    invOfUnit_mul _ 1 (cc_expand_pentagonal R 6 (NeZero.ne 6)), mul_one]

/-- Cleared-product residue-$2$ $3$-dissection component of $E(X^2)^3 E(X)^{-3}$. -/
theorem dissect_three_two_expand_two_cube_mul_inv_pentagonalSeries_cube_mul :
    dissect 3 2 (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          invOfUnit (pentagonalSeries R) 1 ^ 3) * pentagonalSeries R ^ 7 =
      6 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) := by
  rw [dissect_three_two_expand_two_cube_mul_inv_pentagonalSeries_cube, smul_mul_assoc]; congr 1
  rw [mul_assoc, cancel_pent_inv (constantCoeff_pentagonalSeries R), mul_one]

end FourThreeDissections

end PowerSeries
