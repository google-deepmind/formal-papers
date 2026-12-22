module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicSchwarz
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Feldman Polynomials, Binomial Expansions, and Archimedean/$v$-Adic Bounds

This module defines and analyzes the generalized binomial and Feldman polynomials needed for
Kunrui Yu's $p$-adic linear forms in logarithms bound:

1. Generalized binomial polynomials `binomPoly`, integer binomial values `intChoose`, and
   Feldman polynomials `feldmanPoly kF ℓ`.
2. Explicit scaled integer shift polynomials `feldmanShiftScaledInt` and integer coefficients
   `feldmanShiftInt kF ℓ s m = d_{kF}^m * (taylor s (feldmanPoly kF ℓ)).coeff m`, where
   `d_{kF} = Nat.lcmUpto kF`.
3. Chebyshev's linear bound `Real.log (Nat.lcmUpto k : ℝ) ≤ 2.9 * k`.
4. Exact nonnegative integer expansion `binomMulPowCoeff` for `X^σ * binomPoly τ`, yielding the
   exact integer identity `z^σ * intChoose z τ = ∑ κ, c(τ, σ, κ) * intChoose z κ`.
5. $L^1$-norm archimedean bounds on shifted Feldman polynomials (`abs_feldmanShiftInt_le`) and
   product integer binomial bounds via weighted AM-GM (`prod_abs_intChoose_le`).
6. $v$-adic decay `hasDecay_feldmanPoly` and denominator-valuation bounds
   `orderGe_taylor_feldmanPoly_coeff`.
-/

public section

open IsDedekindDomain BigOperators
open scoped NumberField

namespace NumberField.YuPadic

/-! ### Generalized Binomials, Chebyshev Bound, and Feldman Polynomials -/

section FeldmanPolynomials

/-- Generalized binomial polynomial `C(X, k) = (1 / k!) * ∏_{j=0}^{k-1} (X - j)` in `ℚ[X]`. -/
noncomputable def binomPoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((k.factorial : ℚ)⁻¹) *
    ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))

/-- Integer binomial coefficient `C(z, k) ∈ ℤ` extending `Nat.choose` to all `z : ℤ`. -/
def intChoose (z : ℤ) (k : ℕ) : ℤ :=
  match z with
  | Int.ofNat m => (m.choose k : ℤ)
  | Int.negSucc m => (-1 : ℤ) ^ k * ((m + k).choose k : ℤ)

/-- Feldman polynomial `P_ℓ(X) = C(X, kF)^{ℓ / kF} * C(X, ℓ % kF)` in `ℚ[X]`. -/
noncomputable def feldmanPoly (kF ℓ : ℕ) : Polynomial ℚ :=
  binomPoly kF ^ (ℓ / kF) * binomPoly (ℓ % kF)

@[simp]
theorem binomPoly_zero : binomPoly 0 = 1 := by
  simp [binomPoly]

@[simp]
theorem intChoose_zero (z : ℤ) : intChoose z 0 = 1 := by
  cases z <;> simp [intChoose]

@[simp]
theorem intChoose_ofNat (m k : ℕ) : intChoose (m : ℤ) k = (m.choose k : ℤ) := by
  simp [intChoose]

private theorem binomPoly_succ (k : ℕ) :
    binomPoly (k + 1) =
      Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * binomPoly k *
        (Polynomial.X - Polynomial.C (k : ℚ)) := by
  simp only [binomPoly, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  rw [Polynomial.C_mul]
  ring

theorem natDegree_binomPoly (k : ℕ) : (binomPoly k).natDegree = k := by
  have hdeg : (∏ j ∈ Finset.range k,
      (Polynomial.X - Polynomial.C (j : ℚ))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hc : ((k.factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [binomPoly, Polynomial.natDegree_C_mul hc, hdeg]

theorem leadingCoeff_binomPoly (k : ℕ) : (binomPoly k).leadingCoeff = (k.factorial : ℚ)⁻¹ := by
  have hmon : (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  rw [binomPoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff,
    mul_one]

theorem binomPoly_ne_zero (k : ℕ) : binomPoly k ≠ 0 := by
  intro h0
  have hl := leadingCoeff_binomPoly k
  rw [h0, Polynomial.leadingCoeff_zero] at hl
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hl.symm

theorem natDegree_feldmanPoly (kF ℓ : ℕ) : (feldmanPoly kF ℓ).natDegree = ℓ := by
  have h1 : (binomPoly kF ^ (ℓ / kF)).natDegree = (ℓ / kF) * kF := by
    rw [Polynomial.natDegree_pow, natDegree_binomPoly]
  have h2 : (binomPoly (ℓ % kF)).natDegree = ℓ % kF := natDegree_binomPoly _
  have hne1 : binomPoly kF ^ (ℓ / kF) ≠ 0 := pow_ne_zero _ (binomPoly_ne_zero kF)
  have hne2 : binomPoly (ℓ % kF) ≠ 0 := binomPoly_ne_zero _
  rw [feldmanPoly, Polynomial.natDegree_mul hne1 hne2, h1, h2, mul_comm]
  exact Nat.div_add_mod ℓ kF

theorem feldmanPoly_ne_zero (kF ℓ : ℕ) : feldmanPoly kF ℓ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (binomPoly_ne_zero kF)) (binomPoly_ne_zero _)

theorem eval_binomPoly_int (z : ℤ) (k : ℕ) :
    (binomPoly k).eval (z : ℚ) = (intChoose z k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [binomPoly_succ, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ih]
    cases z with
    | ofNat m =>
      simp only [intChoose, Int.ofNat_eq_natCast, Int.cast_natCast]
      have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hch2 : (m.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          (m.choose k : ℚ) * ((m : ℚ) - (k : ℚ)) := by
        have hchoose : m.choose k * (m - k) = m.choose (k + 1) * (k + 1) := by
          have := Nat.choose_succ_right_eq m k
          linarith
        by_cases hk : k ≤ m
        · have hcast : ((m.choose k * (m - k) : ℕ) : ℚ) =
              ((m.choose (k + 1) * (k + 1) : ℕ) : ℚ) := by exact_mod_cast hchoose
          push_cast [Nat.cast_sub hk] at hcast ⊢
          linarith
        · have h0 : m.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h0' : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h0, h0']
      field_simp [h1]
      linarith
    | negSucc m =>
      simp only [intChoose, Int.cast_negSucc, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast]
      have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hchoose : (m + k + 1).choose (k + 1) * (k + 1) =
          (m + k).choose k * (m + k + 1) := by
        have h := Nat.add_one_mul_choose_eq (m + k) k
        linarith
      have hcast : (((m + k + 1).choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          (((m + k).choose k : ℕ) : ℚ) * ((m : ℚ) + (k : ℚ) + 1) := by
        have hq : (((m + k + 1).choose (k + 1) * (k + 1) : ℕ) : ℚ) =
            (((m + k).choose k * (m + k + 1) : ℕ) : ℚ) := by exact_mod_cast hchoose
        push_cast at hq ⊢
        exact hq
      rw [show m + (k + 1) = m + k + 1 by omega, pow_succ]
      have h2 : (((m + k).choose k : ℕ) : ℚ) * (-(↑(m + 1) : ℚ) - (k : ℚ)) =
          -(((m + k + 1).choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
        push_cast at hcast ⊢; linarith
      field_simp [h1]
      linarith

theorem eval_binomPoly_nat (m k : ℕ) :
    (binomPoly k).eval (m : ℚ) = (m.choose k : ℚ) := by
  simpa using eval_binomPoly_int (m : ℤ) k

private theorem eval_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Polynomial Chu–Vandermonde identity: `taylor s (binomPoly k) = ∑_{t=0}^k C(s, k-t) C(X, t)`. -/
theorem taylor_binomPoly (k : ℕ) (s : ℤ) :
    Polynomial.taylor (s : ℚ) (binomPoly k) =
      ∑ t ∈ Finset.range (k + 1),
        Polynomial.C (intChoose s (k - t) : ℚ) * binomPoly t := by
  have heval : ∀ m : ℕ,
      (Polynomial.taylor (s : ℚ) (binomPoly k)).eval (m : ℚ) =
        (∑ t ∈ Finset.range (k + 1),
          Polynomial.C (intChoose s (k - t) : ℚ) * binomPoly t).eval (m : ℚ) := by
    intro m
    rw [Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, eval_finset_sum']
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, eval_binomPoly_nat]
    have hpoly : ∀ n : ℕ,
        ((binomPoly k).eval ((n : ℚ) + (m : ℚ))) =
          ∑ t ∈ Finset.range (k + 1),
            (binomPoly (k - t)).eval (n : ℚ) * (m.choose t : ℚ) := fun n ↦ by
      rw [← Nat.cast_add, eval_binomPoly_nat, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ n.choose i * m.choose j),
        Nat.cast_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [eval_binomPoly_nat, Nat.cast_mul, show k + 1 - 1 - t = k - t by omega,
        Nat.sub_sub_self htk]
    let P₁ : Polynomial ℚ := (binomPoly k).comp (Polynomial.X + Polynomial.C (m : ℚ))
    let P₂ : Polynomial ℚ :=
      ∑ t ∈ Finset.range (k + 1), Polynomial.C (m.choose t : ℚ) * binomPoly (k - t)
    have hP : P₁ = P₂ := by
      refine Polynomial.eq_of_infinite_eval_eq P₁ P₂ (Set.infinite_range_of_injective
        Nat.cast_injective |>.mono ?_)
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_ofPred_eq, P₁, P₂, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, eval_finset_sum', Polynomial.eval_mul]
      rw [hpoly n]
      exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    have hs := congrArg (Polynomial.eval (s : ℚ)) hP
    simp only [P₁, P₂, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, eval_finset_sum', Polynomial.eval_mul] at hs
    rw [add_comm (m : ℚ) (s : ℚ), hs]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [eval_binomPoly_int, mul_comm]
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_range_of_injective
    Nat.cast_injective |>.mono ?_)
  rintro _ ⟨m, rfl⟩
  exact heval m

/-- Explicit integer polynomial `(binomPoly j)(d_{kF} * X)` for `j ≤ kF`. -/
noncomputable def binomScaledInt (kF : ℕ) : ℕ → Polynomial ℤ
  | 0 => 1
  | j + 1 =>
    Polynomial.C ((-1 : ℤ) ^ j * ((Nat.lcmUpto kF / (j + 1) : ℕ) : ℤ)) * Polynomial.X *
      ∏ i ∈ Finset.Icc 1 j,
        (1 - Polynomial.C ((Nat.lcmUpto kF / i : ℕ) : ℤ) * Polynomial.X)

/-- Explicit integer polynomial `(taylor s (binomPoly j))(d_{kF} * X)` for `j ≤ kF`. -/
noncomputable def binomShiftScaledInt (kF j : ℕ) (s : ℤ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range (j + 1), Polynomial.C (intChoose s (j - t)) * binomScaledInt kF t

/-- Explicit integer polynomial `(taylor s (feldmanPoly kF ℓ))(d_{kF} * X)`. -/
noncomputable def feldmanShiftScaledInt (kF ℓ : ℕ) (s : ℤ) : Polynomial ℤ :=
  binomShiftScaledInt kF kF s ^ (ℓ / kF) * binomShiftScaledInt kF (ℓ % kF) s

/-- Exact integer `d_{kF}^m * (taylor s (feldmanPoly kF ℓ)).coeff m`. -/
noncomputable def feldmanShiftInt (kF ℓ : ℕ) (s : ℤ) (m : ℕ) : ℤ :=
  (feldmanShiftScaledInt kF ℓ s).coeff m

private theorem dvd_lcmUpto_of_pos_le {i kF : ℕ} (hi : 1 ≤ i) (hle : i ≤ kF) :
    i ∣ Nat.lcmUpto kF :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hi, hle⟩)

private theorem cast_div_lcmUpto {i kF : ℕ} (hi : 1 ≤ i) (hle : i ≤ kF) :
    ((Nat.lcmUpto kF / i : ℕ) : ℚ) = (Nat.lcmUpto kF : ℚ) / (i : ℚ) := by
  have hdvd := dvd_lcmUpto_of_pos_le hi hle
  have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff hi0]
  exact_mod_cast Nat.div_mul_cancel hdvd

private theorem map_binomScaledInt {kF j : ℕ} (hj : j ≤ kF) :
    (binomScaledInt kF j).map (Int.castRingHom ℚ) =
      (binomPoly j).comp (Polynomial.C (Nat.lcmUpto kF : ℚ) * Polynomial.X) := by
  set dF : ℕ := Nat.lcmUpto kF
  cases j with
  | zero => simp [binomScaledInt]
  | succ j =>
    rw [binomScaledInt]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_one]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    rw [cast_div_lcmUpto (by omega) hj]
    have hprod :
        ∏ i ∈ Finset.Icc 1 j,
            (1 - Polynomial.C ((dF / i : ℕ) : ℚ) * Polynomial.X) =
          Polynomial.C ((-1 : ℚ) ^ j * ((j.factorial : ℚ)⁻¹)) *
            ∏ i ∈ Finset.Icc 1 j,
              (Polynomial.C (dF : ℚ) * Polynomial.X - Polynomial.C (i : ℚ)) := by
      have hfac : (j.factorial : ℚ) = ∏ i ∈ Finset.Icc 1 j, (i : ℚ) := by
        clear hj
        induction j with
        | zero => simp
        | succ k ih =>
          rw [Nat.factorial_succ, Nat.cast_mul, ih,
            show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp)]
      have hpow : ((-1 : ℚ) ^ j) = ∏ _i ∈ Finset.Icc 1 j, (-1 : ℚ) := by
        simp [Finset.prod_const, Nat.card_Icc]
      rw [hfac, hpow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, map_prod,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [cast_div_lcmUpto hi.1 (by omega), div_eq_mul_inv, Polynomial.C_mul, Polynomial.C_mul,
        Polynomial.C_neg, Polynomial.C_1]
      have hci : Polynomial.C (i : ℚ)⁻¹ * Polynomial.C (i : ℚ) = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ hi0, Polynomial.C_1]
      calc 1 - Polynomial.C (dF : ℚ) * Polynomial.C (i : ℚ)⁻¹ * Polynomial.X
          = Polynomial.C (i : ℚ)⁻¹ * Polynomial.C (i : ℚ) -
              Polynomial.C (i : ℚ)⁻¹ * (Polynomial.C (dF : ℚ) * Polynomial.X) := by
                rw [hci]; ring
        _ = (-1) * Polynomial.C (i : ℚ)⁻¹ *
              (Polynomial.C (dF : ℚ) * Polynomial.X - Polynomial.C (i : ℚ)) := by ring
    rw [hprod]
    have hrange :
        ∏ t ∈ Finset.range (j + 1),
            (Polynomial.C (dF : ℚ) * Polynomial.X - Polynomial.C (t : ℚ)) =
          (Polynomial.C (dF : ℚ) * Polynomial.X) *
            ∏ i ∈ Finset.Icc 1 j,
              (Polynomial.C (dF : ℚ) * Polynomial.X - Polynomial.C (i : ℚ)) := by
      have hsplit : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      simp
    rw [binomPoly, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    simp_rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [hrange]
    have hsign : ((-1 : ℚ) ^ j) * ((-1 : ℚ) ^ j) = 1 := by
      rw [← mul_pow]; norm_num
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, div_eq_mul_inv]
    simp only [Polynomial.C_mul]
    calc Polynomial.C ((-1 : ℚ) ^ j) *
            (Polynomial.C (dF : ℚ) * Polynomial.C ((j + 1 : ℕ) : ℚ)⁻¹) * Polynomial.X *
            (Polynomial.C ((-1 : ℚ) ^ j) * Polynomial.C (j.factorial : ℚ)⁻¹ *
              ∏ i ∈ Finset.Icc 1 j,
                (Polynomial.C (dF : ℚ) * Polynomial.X - Polynomial.C (i : ℚ)))
        = Polynomial.C (((-1 : ℚ) ^ j) * ((-1 : ℚ) ^ j)) *
            (Polynomial.C ((j + 1 : ℕ) : ℚ)⁻¹ * Polynomial.C (j.factorial : ℚ)⁻¹) *
            ((Polynomial.C (dF : ℚ) * Polynomial.X) *
              ∏ i ∈ Finset.Icc 1 j,
                (Polynomial.C (dF : ℚ) * Polynomial.X - Polynomial.C (i : ℚ))) := by
              rw [Polynomial.C_mul]; ring
      _ = _ := by rw [hsign, Polynomial.C_1, one_mul]

private theorem map_binomShiftScaledInt {kF j : ℕ} (hj : j ≤ kF) (s : ℤ) :
    (binomShiftScaledInt kF j s).map (Int.castRingHom ℚ) =
      (Polynomial.taylor (s : ℚ) (binomPoly j)).comp
        (Polynomial.C (Nat.lcmUpto kF : ℚ) * Polynomial.X) := by
  rw [binomShiftScaledInt, Polynomial.map_sum, taylor_binomPoly, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htj : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_binomScaledInt (htj.trans hj),
    Polynomial.mul_comp, Polynomial.C_comp]

private theorem coeff_comp_C_mul_X {R : Type*} [CommRing R] (P : Polynomial R) (d : R) (m : ℕ) :
    (P.comp (Polynomial.C d * Polynomial.X)).coeff m = d ^ m * P.coeff m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; ring
    · simp

/-- Exact rationality/integrality bridge:
`(feldmanShiftInt kF ℓ s m : ℚ) = d_{kF}^m * (taylor s (feldmanPoly kF ℓ)).coeff m`. -/
theorem cast_feldmanShiftInt {kF : ℕ} (hkF : 1 ≤ kF) (ℓ : ℕ) (s : ℤ) (m : ℕ) :
    (feldmanShiftInt kF ℓ s m : ℚ) =
      (Nat.lcmUpto kF : ℚ) ^ m *
        (Polynomial.taylor (s : ℚ) (feldmanPoly kF ℓ)).coeff m := by
  have hmod : ℓ % kF ≤ kF := (Nat.mod_lt ℓ hkF).le
  have hmap : (feldmanShiftScaledInt kF ℓ s).map (Int.castRingHom ℚ) =
      (Polynomial.taylor (s : ℚ) (feldmanPoly kF ℓ)).comp
        (Polynomial.C (Nat.lcmUpto kF : ℚ) * Polynomial.X) := by
    rw [feldmanShiftScaledInt, Polynomial.map_mul, Polynomial.map_pow,
      map_binomShiftScaledInt le_rfl, map_binomShiftScaledInt hmod, feldmanPoly,
      Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.mul_comp, Polynomial.pow_comp]
  rw [feldmanShiftInt, show ((feldmanShiftScaledInt kF ℓ s).coeff m : ℚ) =
      Int.castRingHom ℚ ((feldmanShiftScaledInt kF ℓ s).coeff m) from rfl,
    ← Polynomial.coeff_map, hmap, coeff_comp_C_mul_X]

/-- Chebyshev's bound in simple linear form: `log (Nat.lcmUpto k) ≤ 2.9 * k`. -/
theorem log_lcmUpto_le (k : ℕ) :
    Real.log (Nat.lcmUpto k : ℝ) ≤ (29 / 10 : ℝ) * (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.lcmUpto]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpsi : Real.log (Nat.lcmUpto k : ℝ) = Chebyshev.psi (k : ℝ) :=
      (Chebyshev.psi_eq_log_lcmUpto k).symm
    rw [hpsi]
    have h1 := Chebyshev.psi_le hk1
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlog_sq : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) / Real.exp 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hsqrt_pos hexp_pos)
      rw [Real.log_div hsqrt_pos.ne' hexp_pos.ne', Real.log_exp] at h
      linarith
    have hlog_k : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
      rw [Real.log_sqrt (by positivity)]; ring
    have hterm2 : 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) ≤ (4 / Real.exp 1) * (k : ℝ) := by
      rw [hlog_k]
      calc 2 * Real.sqrt (k : ℝ) * (2 * Real.log (Real.sqrt (k : ℝ)))
          ≤ 2 * Real.sqrt (k : ℝ) * (2 * (Real.sqrt (k : ℝ) / Real.exp 1)) := by gcongr
        _ = (4 / Real.exp 1) * (Real.sqrt (k : ℝ) ^ 2) := by ring
        _ = (4 / Real.exp 1) * (k : ℝ) := by rw [Real.sq_sqrt (by positivity)]
    have hlog4 : Real.log 4 ≤ (139 / 100 : ℝ) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      have := Real.log_two_lt_d9
      norm_num at this ⊢; linarith
    have h4e : 4 / Real.exp 1 ≤ (148 / 100 : ℝ) := by
      rw [div_le_iff₀ hexp_pos]
      linarith [Real.exp_one_gt_d9]
    calc Chebyshev.psi (k : ℝ)
        ≤ Real.log 4 * (k : ℝ) + 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := h1
      _ ≤ (139 / 100 : ℝ) * (k : ℝ) + (4 / Real.exp 1) * (k : ℝ) := by gcongr
      _ ≤ (139 / 100 : ℝ) * (k : ℝ) + (148 / 100 : ℝ) * (k : ℝ) := by gcongr
      _ ≤ (29 / 10 : ℝ) * (k : ℝ) := by nlinarith

/-- Nonnegative integer coefficients expanding `X^σ * binomPoly τ` in the `binomPoly` basis. -/
def binomMulPowCoeff (τ : ℕ) : ℕ → ℕ → ℕ
  | 0, κ => if κ = τ then 1 else 0
  | σ + 1, κ =>
      κ * binomMulPowCoeff τ σ κ + (if 1 ≤ κ then κ * binomMulPowCoeff τ σ (κ - 1) else 0)

@[simp]
theorem binomMulPowCoeff_zero (τ κ : ℕ) :
    binomMulPowCoeff τ 0 κ = if κ = τ then 1 else 0 := by
  simp [binomMulPowCoeff]

theorem binomMulPowCoeff_eq_zero_of_lt {τ σ κ : ℕ} (h : κ < τ) :
    binomMulPowCoeff τ σ κ = 0 := by
  induction σ generalizing κ with
  | zero => simp [binomMulPowCoeff, h.ne]
  | succ σ ih =>
    simp only [binomMulPowCoeff]
    rw [ih h, mul_zero, zero_add]
    split_ifs with h1
    · rw [ih (by omega), mul_zero]
    · rfl

theorem binomMulPowCoeff_eq_zero_of_gt {τ σ κ : ℕ} (h : τ + σ < κ) :
    binomMulPowCoeff τ σ κ = 0 := by
  induction σ generalizing κ with
  | zero =>
    have hne : κ ≠ τ := by omega
    simp [binomMulPowCoeff, hne]
  | succ σ ih =>
    simp only [binomMulPowCoeff]
    rw [ih (by omega), mul_zero, zero_add]
    split_ifs with h1
    · rw [ih (by omega), mul_zero]
    · rfl

private theorem X_mul_binomPoly (k : ℕ) :
    Polynomial.X * binomPoly k =
      Polynomial.C ((k + 1 : ℕ) : ℚ) * binomPoly (k + 1) +
        Polynomial.C (k : ℚ) * binomPoly k := by
  rw [binomPoly_succ]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hcancel : Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) = 1 := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hk1, Polynomial.C_1]
  calc Polynomial.X * binomPoly k
      = (Polynomial.X - Polynomial.C (k : ℚ)) * binomPoly k +
          Polynomial.C (k : ℚ) * binomPoly k := by ring
    _ = 1 * binomPoly k * (Polynomial.X - Polynomial.C (k : ℚ)) +
          Polynomial.C (k : ℚ) * binomPoly k := by ring
    _ = Polynomial.C ((k + 1 : ℕ) : ℚ) *
          (Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * binomPoly k *
            (Polynomial.X - Polynomial.C (k : ℚ))) +
          Polynomial.C (k : ℚ) * binomPoly k := by
            rw [← mul_assoc, ← mul_assoc, hcancel]

theorem X_pow_mul_binomPoly (τ σ : ℕ) :
    Polynomial.X ^ σ * binomPoly τ =
      ∑ κ ∈ Finset.Icc τ (τ + σ),
        Polynomial.C (binomMulPowCoeff τ σ κ : ℚ) * binomPoly κ := by
  induction σ with
  | zero => simp [binomMulPowCoeff]
  | succ σ ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hstep :
        ∑ κ ∈ Finset.Icc τ (τ + σ),
            Polynomial.X * (Polynomial.C (binomMulPowCoeff τ σ κ : ℚ) * binomPoly κ) =
          (∑ κ ∈ Finset.Icc τ (τ + σ),
            Polynomial.C ((κ * binomMulPowCoeff τ σ κ : ℕ) : ℚ) * binomPoly κ) +
          (∑ κ ∈ Finset.Icc τ (τ + σ),
            Polynomial.C (((κ + 1) * binomMulPowCoeff τ σ κ : ℕ) : ℚ) *
              binomPoly (κ + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [← mul_assoc, Polynomial.X_mul_C, mul_assoc, X_mul_binomPoly]
      simp only [Nat.cast_mul, Polynomial.C_mul]
      ring
    rw [hstep]
    have hsum1 :
        ∑ κ ∈ Finset.Icc τ (τ + σ),
            Polynomial.C ((κ * binomMulPowCoeff τ σ κ : ℕ) : ℚ) * binomPoly κ =
          ∑ κ ∈ Finset.Icc τ (τ + (σ + 1)),
            Polynomial.C ((κ * binomMulPowCoeff τ σ κ : ℕ) : ℚ) * binomPoly κ := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun κ hκ hnot ↦ ?_
      rw [Finset.mem_Icc] at hκ hnot
      rw [binomMulPowCoeff_eq_zero_of_gt (by omega), mul_zero, Nat.cast_zero, map_zero, zero_mul]
    have hsum2 :
        ∑ κ ∈ Finset.Icc τ (τ + σ),
            Polynomial.C (((κ + 1) * binomMulPowCoeff τ σ κ : ℕ) : ℚ) * binomPoly (κ + 1) =
          ∑ κ ∈ Finset.Icc τ (τ + (σ + 1)),
            Polynomial.C (((if 1 ≤ κ then κ * binomMulPowCoeff τ σ (κ - 1) else 0 : ℕ)) : ℚ) *
              binomPoly κ := by
      have hshift :
          ∑ κ ∈ Finset.Icc τ (τ + σ),
              Polynomial.C (((κ + 1) * binomMulPowCoeff τ σ κ : ℕ) : ℚ) * binomPoly (κ + 1) =
            ∑ κ ∈ Finset.Icc (τ + 1) (τ + (σ + 1)),
              Polynomial.C ((κ * binomMulPowCoeff τ σ (κ - 1) : ℕ) : ℚ) * binomPoly κ := by
        refine Finset.sum_nbij (· + 1) (fun κ hκ ↦ ?_)
          (fun _ _ _ _ h ↦ Nat.add_right_cancel h) (fun κ hκ ↦ ?_) (fun κ _ ↦ by simp)
        · rw [Finset.mem_Icc] at hκ ⊢; omega
        · rw [Finset.mem_coe, Finset.mem_Icc] at hκ
          exact ⟨κ - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            show (κ - 1) + 1 = κ by omega⟩
      rw [hshift]
      refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_left (by omega)) ?_ ?_
      · intro κ hκ
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hκ
        have hκeq : κ = τ := by omega
        subst hκeq
        split_ifs with h1
        · rw [binomMulPowCoeff_eq_zero_of_lt (by omega), mul_zero, Nat.cast_zero, map_zero,
            zero_mul]
        · simp
      · intro κ hκ
        rw [Finset.mem_Icc] at hκ
        have h1 : 1 ≤ κ := by omega
        simp [h1]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [binomMulPowCoeff, Nat.cast_add, map_add, add_mul]

/-- Exact integer identity expanding `z^σ * intChoose z τ` in `intChoose z κ`. -/
theorem pow_mul_intChoose (z : ℤ) (τ σ : ℕ) :
    z ^ σ * intChoose z τ =
      ∑ κ ∈ Finset.Icc τ (τ + σ), (binomMulPowCoeff τ σ κ : ℤ) * intChoose z κ := by
  have hq := congrArg (Polynomial.eval (z : ℚ)) (X_pow_mul_binomPoly τ σ)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, eval_binomPoly_int,
    eval_finset_sum', Polynomial.eval_C] at hq
  exact_mod_cast hq

end FeldmanPolynomials

/-! ### Archimedean and $v$-Adic Bounds on Feldman Polynomials and Binomials -/

section ArchimedeanAndPadicBounds

/-- The $L^1$ coefficient norm `∑_i |P.coeff i|` of a rational polynomial `P : ℚ[X]`. -/
noncomputable def polyL1 (P : Polynomial ℚ) : ℝ :=
  ∑ i ∈ P.support, |(P.coeff i : ℝ)|

theorem polyL1_nonneg (P : Polynomial ℚ) : 0 ≤ polyL1 P :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem abs_coeff_le_polyL1 (P : Polynomial ℚ) (m : ℕ) :
    |(P.coeff m : ℝ)| ≤ polyL1 P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun i ↦ |(P.coeff i : ℝ)|) (fun _ _ ↦ abs_nonneg _) hm
  · rw [Polynomial.notMem_support_iff.mp hm, Rat.cast_zero, abs_zero]
    exact polyL1_nonneg P

private theorem polyL1_eq_sum_range (P : Polynomial ℚ) {N : ℕ} (hN : P.natDegree < N) :
    polyL1 P = ∑ i ∈ Finset.range N, |(P.coeff i : ℝ)| := by
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
  · rw [Finset.mem_range]
    exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) hN
  · rw [Polynomial.notMem_support_iff.mp hi, Rat.cast_zero, abs_zero]

private theorem polyL1_add_le (P Q : Polynomial ℚ) :
    polyL1 (P + Q) ≤ polyL1 P + polyL1 Q := by
  let N := max P.natDegree Q.natDegree + 1
  have hP : P.natDegree < N := by omega
  have hQ : Q.natDegree < N := by omega
  have hPQ : (P + Q).natDegree < N := lt_of_le_of_lt (Polynomial.natDegree_add_le P Q) (by omega)
  rw [polyL1_eq_sum_range _ hPQ, polyL1_eq_sum_range _ hP, polyL1_eq_sum_range _ hQ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Polynomial.coeff_add, Rat.cast_add]
  exact abs_add_le _ _

private theorem polyL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    polyL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1_add_le _ _).trans (add_le_add le_rfl ih)

private theorem polyL1_C (c : ℚ) : polyL1 (Polynomial.C c) = |(c : ℝ)| := by
  by_cases hc : c = 0
  · subst hc; simp [polyL1]
  · rw [polyL1, Polynomial.support_C hc, Finset.sum_singleton, Polynomial.coeff_C_zero]

private theorem polyL1_one : polyL1 1 = 1 := by
  simpa using polyL1_C 1

private theorem polyL1_monomial_mul (n : ℕ) (a : ℚ) (Q : Polynomial ℚ) :
    polyL1 (Polynomial.monomial n a * Q) = |(a : ℝ)| * polyL1 Q := by
  let NQ := Q.natDegree + 1
  have hdeg : (Polynomial.monomial n a * Q).natDegree < n + NQ := by
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.monomial n a) (q := Q)
    have h2 := Polynomial.natDegree_monomial_le (m := n) a
    omega
  rw [polyL1_eq_sum_range _ hdeg, polyL1_eq_sum_range _ (Nat.lt_succ_self _), Finset.mul_sum]
  rw [Finset.sum_range_add]
  have hlo : ∑ x ∈ Finset.range n, |((Polynomial.monomial n a * Q).coeff x : ℝ)| = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxn : ¬ n ≤ x := not_le.mpr (Finset.mem_range.mp hx)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul']
    simp [hxn]
  rw [hlo, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul, add_comm n j,
    Polynomial.coeff_X_pow_mul, Rat.cast_mul, abs_mul]

private theorem polyL1_mul_le (P Q : Polynomial ℚ) :
    polyL1 (P * Q) ≤ polyL1 P * polyL1 Q := by
  conv_lhs => rw [P.as_sum_support, Finset.sum_mul]
  refine (polyL1_sum_le P.support _).trans ?_
  simp_rw [polyL1_monomial_mul, ← Finset.sum_mul]
  rfl

private theorem polyL1_pow_le (P : Polynomial ℚ) (n : ℕ) :
    polyL1 (P ^ n) ≤ polyL1 P ^ n := by
  induction n with
  | zero => simp [polyL1_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (polyL1_nonneg P))

private theorem polyL1_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    polyL1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polyL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (polyL1_nonneg _))

private theorem prod_Icc_succ_div (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (((i + 1 : ℕ) : ℝ) / (i : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), ih]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm0]

private theorem polyL1_binomPoly_le_one (k : ℕ) : polyL1 (binomPoly k) ≤ 1 := by
  cases k with
  | zero => simp [polyL1_one]
  | succ k =>
    have hfac : (((k + 1).factorial : ℚ)⁻¹) =
        (((k + 1 : ℕ) : ℚ)⁻¹) * ∏ i ∈ Finset.Icc 1 k, ((i : ℚ)⁻¹) := by
      have hf : (k.factorial : ℚ) = ∏ i ∈ Finset.Icc 1 k, (i : ℚ) := by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Nat.factorial_succ, Nat.cast_mul, ih,
            show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp)]
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, hf, Finset.prod_inv_distrib]
    have hsplit :
        binomPoly (k + 1) =
          (Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * Polynomial.X) *
            ∏ i ∈ Finset.Icc 1 k,
              (Polynomial.C ((i : ℚ)⁻¹) * Polynomial.X - 1) := by
      rw [binomPoly, hfac, Polynomial.C_mul,
        show Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.prod_insert (by simp), Nat.cast_zero, Polynomial.C_0, sub_zero, map_prod]
      have hprod :
          (∏ i ∈ Finset.Icc 1 k, Polynomial.C ((i : ℚ)⁻¹)) *
              (∏ i ∈ Finset.Icc 1 k, (Polynomial.X - Polynomial.C (i : ℚ))) =
            ∏ i ∈ Finset.Icc 1 k, (Polynomial.C ((i : ℚ)⁻¹) * Polynomial.X - 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hi0, Polynomial.C_1]
      rw [← hprod]; ring
    rw [hsplit]
    have hlead : polyL1 (Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * Polynomial.X) =
        ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have h1 : Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * Polynomial.X =
          Polynomial.monomial 1 (((k + 1 : ℕ) : ℚ)⁻¹) * 1 := by
        rw [mul_one, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
      rw [h1, polyL1_monomial_mul, polyL1_one, mul_one, Rat.cast_inv, Rat.cast_natCast,
        abs_of_pos (by positivity)]
    have hfac_le : ∀ i ∈ Finset.Icc 1 k,
        polyL1 (Polynomial.C ((i : ℚ)⁻¹) * Polynomial.X - 1) ≤ ((i + 1 : ℕ) : ℝ) / (i : ℝ) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [sub_eq_add_neg]
      refine (polyL1_add_le _ _).trans ?_
      have h1 : polyL1 (Polynomial.C ((i : ℚ)⁻¹) * Polynomial.X) = (i : ℝ)⁻¹ := by
        have h' : Polynomial.C ((i : ℚ)⁻¹) * Polynomial.X =
            Polynomial.monomial 1 ((i : ℚ)⁻¹) * 1 := by
          rw [mul_one, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
        rw [h', polyL1_monomial_mul, polyL1_one, mul_one, Rat.cast_inv, Rat.cast_natCast,
          abs_of_pos (inv_pos.mpr hi_pos)]
      have h2 : polyL1 (-1) = 1 := by
        have h' : (-1 : Polynomial ℚ) = Polynomial.C (-1) := by simp
        rw [h', polyL1_C]; norm_num
      rw [h1, h2]
      push_cast; field_simp [hi_pos.ne']; linarith
    refine (polyL1_mul_le _ _).trans ?_
    rw [hlead]
    have hprod_le :
        polyL1 (∏ i ∈ Finset.Icc 1 k, (Polynomial.C ((i : ℚ)⁻¹) * Polynomial.X - 1)) ≤
          ((k + 1 : ℕ) : ℝ) :=
      (polyL1_prod_le _ _).trans
        ((Finset.prod_le_prod₀ (fun _ _ ↦ polyL1_nonneg _) hfac_le).trans_eq (prod_Icc_succ_div k))
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    calc ((k + 1 : ℕ) : ℝ)⁻¹ *
            polyL1 (∏ i ∈ Finset.Icc 1 k, (Polynomial.C ((i : ℚ)⁻¹) * Polynomial.X - 1))
        ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hk0

private theorem pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have h1 : x ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ x ^ i / (i.factorial : ℝ)) (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact h1.trans (Real.sum_le_exp_of_nonneg hx (k + 1))

private theorem choose_le_pow_div_factorial (m k : ℕ) :
    (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) := by
  have hnat : m.choose k * k.factorial ≤ m ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m k
  have hR : (m.choose k : ℝ) * (k.factorial : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast hnat
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr hR

private theorem choose_add_le_exp_pow (s k : ℕ) (hk : 1 ≤ k) :
    ((s + k).choose k : ℝ) ≤
      (Real.exp 1 * ((s : ℝ) + (k : ℝ)) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact pow_div_factorial_le_exp (Nat.cast_nonneg k) k
  have h1 := choose_le_pow_div_factorial (s + k) k
  rw [Nat.cast_add] at h1
  calc ((s + k).choose k : ℝ)
      ≤ ((s : ℝ) + (k : ℝ)) ^ k / (k.factorial : ℝ) := h1
    _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * (((s : ℝ) + (k : ℝ)) / (k : ℝ)) ^ k := by
          rw [div_pow]; field_simp [hk_pos.ne']
    _ ≤ Real.exp 1 ^ k * (((s : ℝ) + (k : ℝ)) / (k : ℝ)) ^ k := by gcongr
    _ = (Real.exp 1 * ((s : ℝ) + (k : ℝ)) / (k : ℝ)) ^ k := by
          rw [← mul_pow, mul_div_assoc]

private theorem polyL1_taylor_binomPoly_le (s k : ℕ) :
    polyL1 (Polynomial.taylor (s : ℚ) (binomPoly k)) ≤ ((s + k).choose k : ℝ) := by
  rw [show (s : ℚ) = ((s : ℤ) : ℚ) by simp, taylor_binomPoly]
  refine (polyL1_sum_le _ _).trans ?_
  have hsum :
      ∑ t ∈ Finset.range (k + 1),
          polyL1 (Polynomial.C (intChoose (s : ℤ) (k - t) : ℚ) * binomPoly t) ≤
        ∑ t ∈ Finset.range (k + 1), (s.choose (k - t) : ℝ) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    refine (polyL1_mul_le _ _).trans ?_
    rw [polyL1_C, intChoose_ofNat, Int.cast_natCast, Rat.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (polyL1_binomPoly_le_one t)
  refine hsum.trans ?_
  have hcv : ∑ t ∈ Finset.range (k + 1), s.choose (k - t) ≤ (s + k).choose k := by
    rw [Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ s.choose i * k.choose j),
      ← Finset.sum_range_reflect]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [show k + 1 - 1 - t = k - t by omega, Nat.sub_sub_self htk]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
  exact_mod_cast hcv

private theorem choose_add_mono_right (s : ℕ) {r k : ℕ} (hrk : r ≤ k) :
    (s + r).choose r ≤ (s + k).choose k := by
  induction hrk with
  | refl => exact le_rfl
  | @step m hrm ih =>
    refine ih.trans ?_
    have h1 : (s + (m + 1)).choose (m + 1) = (s + m).choose m + (s + m).choose (m + 1) := by
      rw [show s + (m + 1) = (s + m) + 1 by omega, Nat.choose_succ_succ']
    dsimp only [Nat.succ_eq_add_one]
    omega

/-- Archimedean upper bound on the cleared-denominator Feldman shift coefficients
`feldmanShiftInt kF ℓ s m`. -/
theorem abs_feldmanShiftInt_le {kF L₀ : ℕ} (hkF : 1 ≤ kF) {ℓ : ℕ} (hℓ : ℓ < L₀)
    (s m : ℕ) :
    |(feldmanShiftInt kF ℓ (s : ℤ) m : ℝ)| ≤
      (Nat.lcmUpto kF : ℝ) ^ m *
        (Real.exp 1 * ((s : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF) := by
  have hcast : (feldmanShiftInt kF ℓ (s : ℤ) m : ℝ) =
      (Nat.lcmUpto kF : ℝ) ^ m *
        (((Polynomial.taylor (s : ℚ) (feldmanPoly kF ℓ)).coeff m : ℚ) : ℝ) := by
    have hq := cast_feldmanShiftInt hkF ℓ (s : ℤ) m
    have hR := congrArg (fun x : ℚ ↦ (x : ℝ)) hq
    simpa only [Int.cast_natCast, Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast] using hR
  rw [hcast, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) m)]
  gcongr
  refine (abs_coeff_le_polyL1 _ m).trans ?_
  rw [feldmanPoly, Polynomial.taylor_mul, Polynomial.taylor_pow]
  refine (polyL1_mul_le _ _).trans ?_
  set B : ℝ := Real.exp 1 * ((s : ℝ) + (kF : ℝ)) / (kF : ℝ)
  have hB1 : 1 ≤ B := by
    have hkF_pos : (0 : ℝ) < (kF : ℝ) := by exact_mod_cast hkF
    rw [show B = Real.exp 1 * ((s : ℝ) / (kF : ℝ) + 1) by dsimp only [B]; field_simp [hkF_pos.ne']]
    have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (1 : ℝ) ≤ (s : ℝ) / (kF : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    nlinarith
  have h1 : polyL1 (Polynomial.taylor (s : ℚ) (binomPoly kF) ^ (ℓ / kF)) ≤ B ^ ((ℓ / kF) * kF) := by
    refine (polyL1_pow_le _ _).trans ?_
    rw [pow_mul']
    exact pow_le_pow_left₀ (polyL1_nonneg _)
      ((polyL1_taylor_binomPoly_le s kF).trans (choose_add_le_exp_pow s kF hkF)) _
  have h2 : polyL1 (Polynomial.taylor (s : ℚ) (binomPoly (ℓ % kF))) ≤ B ^ kF := by
    have hmod : ℓ % kF ≤ kF := (Nat.mod_lt ℓ hkF).le
    refine (polyL1_taylor_binomPoly_le s (ℓ % kF)).trans ?_
    have hmono : ((s + ℓ % kF).choose (ℓ % kF) : ℝ) ≤ ((s + kF).choose kF : ℝ) := by
      exact_mod_cast choose_add_mono_right s hmod
    exact hmono.trans (choose_add_le_exp_pow s kF hkF)
  calc polyL1 (Polynomial.taylor (s : ℚ) (binomPoly kF) ^ (ℓ / kF)) *
          polyL1 (Polynomial.taylor (s : ℚ) (binomPoly (ℓ % kF)))
      ≤ B ^ ((ℓ / kF) * kF) * B ^ kF :=
          mul_le_mul h1 h2 (polyL1_nonneg _) (pow_nonneg (zero_le_one.trans hB1) _)
    _ = B ^ ((ℓ / kF) * kF + kF) := by rw [← pow_add]
    _ ≤ B ^ (L₀ + kF) := by
          refine pow_le_pow_right₀ hB1 ?_
          have hdiv : (ℓ / kF) * kF ≤ ℓ := by
            rw [mul_comm]; exact Nat.mul_div_le ℓ kF
          omega

theorem abs_intChoose_le (z : ℤ) (k : ℕ) :
    |(intChoose z k : ℝ)| ≤ (|(z : ℝ)| + (k : ℝ)) ^ k / (k.factorial : ℝ) := by
  cases z with
  | ofNat m =>
    simp only [intChoose, Int.ofNat_eq_natCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    refine (choose_le_pow_div_factorial m k).trans ?_
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  | negSucc m =>
    simp only [intChoose, Int.cast_negSucc, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    refine (choose_le_pow_div_factorial (m + k) k).trans ?_
    rw [Nat.cast_add]
    gcongr
    linarith

/-- Weighted AM-GM upper bound on a product of integer binomial coefficients `∏_a |C(w_a, τ_a)|`. -/
theorem prod_abs_intChoose_le {m T₀ : ℕ} (hT₀ : 1 ≤ T₀) {W : ℝ} (hW : 0 ≤ W)
    {w : Fin m → ℤ} (hw : ∀ a, |(w a : ℝ)| ≤ W) {τ : Fin m → ℕ}
    (hτ : (∑ a : Fin m, τ a) ≤ T₀) :
    ∏ a : Fin m, |(intChoose (w a) (τ a) : ℝ)| ≤
      (Real.exp 1 * (1 + (m : ℝ) * W / (T₀ : ℝ))) ^ T₀ := by
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast hT₀
  set S : ℕ := ∑ a : Fin m, τ a
  have hS_le : S ≤ T₀ := hτ
  have hterm : ∀ a : Fin m,
      |(intChoose (w a) (τ a) : ℝ)| ≤
        Real.exp 1 ^ (τ a) *
          (if τ a = 0 then (1 : ℝ) else ((W + (τ a : ℝ)) / (τ a : ℝ)) ^ (τ a)) := by
    intro a
    by_cases h0 : τ a = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hta_pos : (0 : ℝ) < (τ a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hexp : (τ a : ℝ) ^ (τ a) / ((τ a).factorial : ℝ) ≤ Real.exp 1 ^ (τ a) := by
        rw [← Real.exp_natCast_mul, mul_one]
        exact pow_div_factorial_le_exp (Nat.cast_nonneg _) (τ a)
      calc |(intChoose (w a) (τ a) : ℝ)|
          ≤ (|(w a : ℝ)| + (τ a : ℝ)) ^ (τ a) / ((τ a).factorial : ℝ) :=
            abs_intChoose_le (w a) (τ a)
        _ ≤ (W + (τ a : ℝ)) ^ (τ a) / ((τ a).factorial : ℝ) := by
            gcongr; exact hw a
        _ = ((τ a : ℝ) ^ (τ a) / ((τ a).factorial : ℝ)) *
              ((W + (τ a : ℝ)) / (τ a : ℝ)) ^ (τ a) := by
            rw [div_pow]; field_simp [hta_pos.ne']
        _ ≤ Real.exp 1 ^ (τ a) * ((W + (τ a : ℝ)) / (τ a : ℝ)) ^ (τ a) := by gcongr
  have hprod1 :
      ∏ a : Fin m, |(intChoose (w a) (τ a) : ℝ)| ≤
        Real.exp 1 ^ S *
          ∏ a : Fin m,
            (if τ a = 0 then (1 : ℝ) else ((W + (τ a : ℝ)) / (τ a : ℝ)) ^ (τ a)) := by
    calc ∏ a : Fin m, |(intChoose (w a) (τ a) : ℝ)|
        ≤ ∏ a : Fin m, (Real.exp 1 ^ (τ a) *
            (if τ a = 0 then (1 : ℝ) else ((W + (τ a : ℝ)) / (τ a : ℝ)) ^ (τ a))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun a _ ↦ hterm a)
      _ = (∏ a : Fin m, Real.exp 1 ^ (τ a)) * _ := Finset.prod_mul_distrib
      _ = Real.exp 1 ^ S * _ := by rw [Finset.prod_pow_eq_pow_sum]
  let wt : Option (Fin m) → ℝ := fun o ↦
    match o with
    | none => ((T₀ - S : ℕ) : ℝ) / (T₀ : ℝ)
    | some a => (τ a : ℝ) / (T₀ : ℝ)
  let zv : Option (Fin m) → ℝ := fun o ↦
    match o with
    | none => 1
    | some a => if τ a = 0 then 1 else (W + (τ a : ℝ)) / (τ a : ℝ)
  have hwt_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ wt o := by
    intro o _; cases o <;> dsimp only [wt] <;> positivity
  have hzv_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ zv o := by
    intro o _; cases o with
    | none => norm_num [zv]
    | some a => dsimp only [zv]; split_ifs <;> positivity
  have hwt_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin m))), wt o = 1 := by
    rw [Fintype.sum_option]
    dsimp only [wt]
    rw [← Finset.sum_div, ← Nat.cast_sum, show (∑ a : Fin m, τ a) = S from rfl,
      ← add_div, ← Nat.cast_add, Nat.sub_add_cancel hS_le, div_self hT₀_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ wt zv hwt_nn hwt_sum hzv_nn
  have harith : ∑ o ∈ (Finset.univ : Finset (Option (Fin m))), wt o * zv o ≤
      1 + (m : ℝ) * W / (T₀ : ℝ) := by
    rw [Fintype.sum_option]
    dsimp only [wt, zv]
    rw [mul_one]
    have hsum_some :
        ∑ a : Fin m, ((τ a : ℝ) / (T₀ : ℝ)) *
            (if τ a = 0 then 1 else (W + (τ a : ℝ)) / (τ a : ℝ)) ≤
          ∑ a : Fin m, (W + (τ a : ℝ)) / (T₀ : ℝ) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      by_cases h0 : τ a = 0
      · simp only [h0, ↓reduceIte, Nat.cast_zero, zero_div, zero_mul, add_zero]
        positivity
      · simp only [h0, ↓reduceIte]
        have hta : (τ a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        field_simp [hta, hT₀_pos.ne']; exact le_rfl
    have hsum_eq :
        ∑ a : Fin m, (W + (τ a : ℝ)) / (T₀ : ℝ) =
          (m : ℝ) * W / (T₀ : ℝ) + (S : ℝ) / (T₀ : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, add_div]
    have hts : ((T₀ - S : ℕ) : ℝ) / (T₀ : ℝ) + (S : ℝ) / (T₀ : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel hS_le, div_self hT₀_pos.ne']
    linarith [hsum_some]
  have hgeom_eq :
      (∏ o ∈ (Finset.univ : Finset (Option (Fin m))), zv o ^ wt o) ^ T₀ =
        ∏ a : Fin m,
          (if τ a = 0 then (1 : ℝ) else ((W + (τ a : ℝ)) / (τ a : ℝ)) ^ (τ a)) := by
    rw [Fintype.prod_option]
    dsimp only [wt, zv]
    rw [Real.one_rpow, one_mul, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    by_cases h0 : τ a = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        div_mul_cancel₀ _ hT₀_pos.ne', Real.rpow_natCast]
  have hprod2 :
      ∏ a : Fin m, (if τ a = 0 then (1 : ℝ) else ((W + (τ a : ℝ)) / (τ a : ℝ)) ^ (τ a)) ≤
        (1 + (m : ℝ) * W / (T₀ : ℝ)) ^ T₀ := by
    rw [← hgeom_eq]
    have hnn : 0 ≤ ∏ o ∈ (Finset.univ : Finset (Option (Fin m))), zv o ^ wt o :=
      Finset.prod_nonneg fun o ho ↦ Real.rpow_nonneg (hzv_nn o ho) _
    exact pow_le_pow_left₀ hnn (hamgm.trans harith) T₀
  have hexp_le : Real.exp 1 ^ S ≤ Real.exp 1 ^ T₀ :=
    pow_le_pow_right₀ (by linarith [Real.exp_one_gt_d9]) hS_le
  calc ∏ a : Fin m, |(intChoose (w a) (τ a) : ℝ)|
      ≤ Real.exp 1 ^ S *
          ∏ a : Fin m,
            (if τ a = 0 then (1 : ℝ) else ((W + (τ a : ℝ)) / (τ a : ℝ)) ^ (τ a)) := hprod1
    _ ≤ Real.exp 1 ^ T₀ * (1 + (m : ℝ) * W / (T₀ : ℝ)) ^ T₀ :=
        mul_le_mul hexp_le hprod2
          (Finset.prod_nonneg fun a _ ↦ by split_ifs <;> positivity) (by positivity)
    _ = (Real.exp 1 * (1 + (m : ℝ) * W / (T₀ : ℝ))) ^ T₀ := by rw [← mul_pow]

section PadicFeldman

variable {K : Type*} [Field K] [NumberField K]

private theorem orderGe_prod_X_sub_nat (v : HeightOneSpectrum (𝓞 K)) (k m : ℕ) :
    OrderGe v
      ((∏ j ∈ Finset.range k,
        (Polynomial.X - Polynomial.C ((j : ℤ) : v.adicCompletion K))).coeff m) 0 := by
  induction k generalizing m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact orderGe_one v
    · exact orderGe_zero v 0
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
    refine OrderGe.sub ?_ ?_
    · cases m with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero]
        exact orderGe_zero v 0
      | succ m =>
        rw [Polynomial.coeff_mul_X]
        exact ih m
    · simpa only [add_zero] using (ih m).mul (orderGe_intCast v (k : ℤ))

private theorem hasDecay_binomPoly (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) (k : ℕ) :
    let e := v.asIdeal.ramificationIdx ℤ
    HasDecay v (((binomPoly k).map (algebraMap ℚ (v.adicCompletion K)) :
        Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K))
      (yuRho p e) (2 * (k : ℝ) * yuRho p e) := by
  dsimp only
  set e := v.asIdeal.ramificationIdx ℤ
  have he : 1 ≤ e := v.asIdeal.ramificationIdx_pos ℤ
  have hrho_pos : 0 < yuRho p e := yuRho_pos hp he
  have hed : (e : ℝ) / ((p : ℝ) - 1) ≤ yuRho p e := e_div_pred_le_yuRho hp he
  set P : Polynomial (v.adicCompletion K) :=
    ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C ((j : ℤ) : v.adicCompletion K))
  have hmap : (binomPoly k).map (algebraMap ℚ (v.adicCompletion K)) =
      Polynomial.C ((k.factorial : v.adicCompletion K)⁻¹) * P := by
    rw [binomPoly, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, map_inv₀,
      map_natCast]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  have hP_deg : P.natDegree ≤ k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  refine hasDecay_polynomial v _ (yuRho p e) (2 * (k : ℝ) * yuRho p e) fun m hm ↦ ?_
  rw [hmap, Polynomial.coeff_C_mul]
  by_cases hmk : m ≤ k
  · have hdiv : ((k.factorial : v.adicCompletion K)⁻¹) * P.coeff m =
        P.coeff m / (k.factorial : v.adicCompletion K) := by rw [div_eq_inv_mul]
    rw [hdiv]
    have h1 := orderGe_div (orderGe_prod_X_sub_nat v k m)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (compOrder_factorial_le v hp hv k)
    refine h1.mono ?_
    have hmR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    have hke : (k : ℝ) * ((e : ℝ) / ((p : ℝ) - 1)) ≤ (k : ℝ) * yuRho p e :=
      mul_le_mul_of_nonneg_left hed (Nat.cast_nonneg k)
    have he_eq : (v.asIdeal.ramificationIdx ℤ : ℝ) = (e : ℝ) := rfl
    rw [he_eq, mul_div_right_comm]
    nlinarith
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_deg (not_le.mp hmk)), mul_zero]
    exact orderGe_zero v _

/-- Every Feldman polynomial `P_ℓ` with `ℓ < L₀` satisfies `HasDecay v P_ℓ ρ (2 * L₀ * ρ)`. -/
theorem hasDecay_feldmanPoly (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {kF L₀ ℓ : ℕ} (hℓ : ℓ < L₀) :
    let e := v.asIdeal.ramificationIdx ℤ
    HasDecay v (((feldmanPoly kF ℓ).map (algebraMap ℚ (v.adicCompletion K)) :
        Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K))
      (yuRho p e) (2 * (L₀ : ℝ) * yuRho p e) := by
  dsimp only
  set e := v.asIdeal.ramificationIdx ℤ
  have he : 1 ≤ e := v.asIdeal.ramificationIdx_pos ℤ
  have hrho_pos : 0 < yuRho p e := yuRho_pos hp he
  have hcoe : (((feldmanPoly kF ℓ).map (algebraMap ℚ (v.adicCompletion K)) :
      Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K)) =
      (((binomPoly kF).map (algebraMap ℚ (v.adicCompletion K)) :
        Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K)) ^ (ℓ / kF) *
      (((binomPoly (ℓ % kF)).map (algebraMap ℚ (v.adicCompletion K)) :
        Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K)) := by
    rw [feldmanPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.coe_mul, Polynomial.coe_pow]
  rw [hcoe]
  have hpow : ∀ q : ℕ, HasDecay v
      ((((binomPoly kF).map (algebraMap ℚ (v.adicCompletion K)) :
        Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K)) ^ q)
      (yuRho p e) (2 * ((q * kF : ℕ) : ℝ) * yuRho p e) := by
    intro q
    induction q with
    | zero =>
      simp only [pow_zero, zero_mul, Nat.cast_zero, mul_zero]
      have h1 : (1 : PowerSeries (v.adicCompletion K)) =
          ((1 : Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K)) := by simp
      rw [h1]
      have hd := hasDecay_intPolynomial v 1 (yuRho p e) hrho_pos fun m ↦ by
        rw [Polynomial.coeff_one]
        split_ifs
        · exact orderGe_one v
        · exact orderGe_zero v 0
      simpa using hd
    | succ q ih =>
      rw [pow_succ]
      refine (ih.mul (hasDecay_binomPoly v hp hv kF)).mono_const (le_of_eq ?_)
      push_cast; ring
  refine ((hpow (ℓ / kF)).mul (hasDecay_binomPoly v hp hv (ℓ % kF))).mono_const ?_
  have hdiv : (ℓ / kF) * kF + ℓ % kF = ℓ := by rw [mul_comm]; exact Nat.div_add_mod ℓ kF
  have hle : (((ℓ / kF) * kF : ℕ) : ℝ) + ((ℓ % kF : ℕ) : ℝ) ≤ (L₀ : ℝ) := by
    have : (ℓ / kF) * kF + ℓ % kF ≤ L₀ := by omega
    exact_mod_cast this
  nlinarith

/-- Lower bound on the `v`-adic order of any shifted Feldman Taylor coefficient via `d_{kF}`. -/
theorem orderGe_taylor_feldmanPoly_coeff (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {kF : ℕ} (hkF : 1 ≤ kF) (ℓ : ℕ) (s : ℤ) (m : ℕ) :
    OrderGe v
      ((Polynomial.taylor (s : v.adicCompletion K)
        ((feldmanPoly kF ℓ).map (algebraMap ℚ (v.adicCompletion K)))).coeff m)
      (-((m : ℝ) * (v.asIdeal.ramificationIdx ℤ : ℝ) * (Nat.log p kF : ℝ))) := by
  set dF : ℕ := Nat.lcmUpto kF
  have hdF_pos : 0 < dF := Nat.lcmUpto_pos kF
  have hdF_ne : (dF : v.adicCompletion K) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr hdF_pos.ne')
  have htay :
      (Polynomial.taylor (s : v.adicCompletion K)
        ((feldmanPoly kF ℓ).map (algebraMap ℚ (v.adicCompletion K)))).coeff m =
      (feldmanShiftInt kF ℓ s m : v.adicCompletion K) / ((dF : v.adicCompletion K) ^ m) := by
    have hq := cast_feldmanShiftInt hkF ℓ s m
    have hK := congrArg (algebraMap ℚ (v.adicCompletion K)) hq
    simp only [map_intCast, map_mul, map_pow, map_natCast] at hK
    have hmap_tay :
        algebraMap ℚ (v.adicCompletion K)
          ((Polynomial.taylor (s : ℚ) (feldmanPoly kF ℓ)).coeff m) =
        (Polynomial.taylor (s : v.adicCompletion K)
          ((feldmanPoly kF ℓ).map (algebraMap ℚ (v.adicCompletion K)))).coeff m := by
      rw [← Polynomial.coeff_map, Polynomial.map_taylor, map_intCast]
    rw [hmap_tay] at hK
    rw [eq_div_iff hdF_ne, mul_comm]
    exact hK.symm
  rw [htay]
  have hord_dF : compOrder v ((dF : v.adicCompletion K) ^ m) =
      (m : ℤ) * (v.asIdeal.ramificationIdx ℤ : ℤ) * (Nat.log p kF : ℤ) := by
    rw [compOrder_pow, compOrder_natCast_eq v hp hv hdF_pos.ne']
    have hmul : multiplicity p dF = Nat.log p kF := by
      rw [Nat.multiplicity_eq_factorization hp, Nat.factorization_lcmUpto kF hp]
    rw [hmul]; ring
  have hord_le : (compOrder v ((dF : v.adicCompletion K) ^ m) : ℝ) ≤
      (m : ℝ) * (v.asIdeal.ramificationIdx ℤ : ℝ) * (Nat.log p kF : ℝ) := by
    rw [hord_dF]; push_cast; exact le_rfl
  simpa only [zero_sub] using orderGe_div (orderGe_intCast v _) hdF_ne hord_le

end PadicFeldman

end ArchimedeanAndPadicBounds

end NumberField.YuPadic
