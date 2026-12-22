/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
public import TauCeti.QuantumGroups.QuantumInteger.QuantumOrder

import PaperLib.Algebra.TemperleyLieb.Basic
import TauCeti.QuantumGroups.QuantumInteger.Real

/-!
# Symmetric Quantum Integer Arithmetic, Plücker Relations, and Strong Chebyshev Divisibility

This module develops foundational arithmetic, determinant syzygies, Clebsch–Gordan product-to-sum
decompositions, universal ideal-span strong divisibility, and characteristic-free quantum-order
evaluations across the three compatible models of symmetric quantum integers in `TauCeti`:
the universal Laurent quantum integers `TauCeti.laurentQuantumInteger` in `ℤ[T;T⁻¹]`, the
field-valued symmetric quantum integers `TauCeti.quantumInteger`, and the ring-valued Chebyshev
quantum integers `TauCeti.qInt` at an arbitrary loop parameter `δ` with quantum order
`TauCeti.quantumOrder`.

## Main declarations

* `TauCeti.laurentQuantumInteger_two`, `TauCeti.laurentQuantumInteger_three`,
  `TauCeti.quantumInteger_two`, `TauCeti.quantumInteger_three`: low-index evaluations at `2` and
  `3` in `ℤ[T;T⁻¹]` and over fields.
* `TauCeti.rescale_neg_one_laurentQuantumInteger`,
  `TauCeti.rescale_neg_one_laurentQuantumInteger_natCast`,
  `TauCeti.laurentEval_neg_one_laurentQuantumInteger`,
  `TauCeti.laurentEval_neg_one_laurentQuantumInteger_natCast`,
  `TauCeti.quantumInteger_neg_left`, `TauCeti.quantumInteger_neg_left_natCast`: sign-parity laws
  under `T ↦ -T`, evaluation at `-1`, and unconditional field parameter negation `q ↦ -q`.
* `TauCeti.laurentQuantumInteger_mul`, `TauCeti.laurentQuantumInteger_dvd_of_dvd`,
  `TauCeti.quantumInteger_mul`: multiplicative composition `[a * b]_v = [a]_v ψ_a([b]_v)`,
  divisibility `[a]_v ∣ [b]_v` for `a ∣ b`, and unconditional `[a * b]_q = [a]_q [b]_{q^a}`.
* `TauCeti.laurentQuantumInteger_mul_add_sub`, `TauCeti.quantumInteger_mul_add_sub`,
  `TauCeti.laurentQuantumInteger_plucker`, `TauCeti.quantumInteger_plucker`,
  `TauCeti.laurentQuantumInteger_natCast_mul`, `TauCeti.quantumInteger_natCast_mul`,
  `TauCeti.qInt_mul_eq_sum`: three-parameter d'Ocagne identities, four-index Grassmann–Plücker
  syzygies, and Clebsch–Gordan product-to-sum decompositions.
* `TauCeti.qInt_mul_add_sub`, `TauCeti.qInt_sq_sub_mul_add_two`, `TauCeti.isCoprime_qInt_succ`,
  `TauCeti.ideal_span_qInt_pair`, `TauCeti.isCoprime_qInt_of_coprime`,
  `TauCeti.ideal_span_laurentQuantumInteger_pair`,
  `TauCeti.isCoprime_laurentQuantumInteger_of_gcd_eq_one`: Chebyshev d'Ocagne and Cassini
  identities and universal ideal-span strong divisibility over arbitrary commutative rings and in
  `ℤ[T;T⁻¹]`.
* `TauCeti.quantumOrder_neg`, `TauCeti.qInt_eq_zero_iff_dvd_of_quantumOrder_eq`,
  `TauCeti.quantumOrder_two_of_ringChar_ne_zero`,
  `TauCeti.quantumOrder_neg_two_of_ringChar_ne_zero`, `TauCeti.quantumOrder_two_eq_ite`,
  `TauCeti.quantumOrder_two_mul_cos_pi_div`, `TauCeti.quantumOrder_two_zmod_six`,
  `TauCeti.quantumOrder_two_mul_cos_pi_div_five`: loop-sign invariance, characteristic-free
  vanishing-by-divisibility without domain hypotheses, boundary evaluations at `±2` and
  `2 cos(π / m)`, and concrete `[Nontrivial]` witnesses (including `ZMod 6` with zero divisors).
-/

public section

open scoped BigOperators
open LaurentPolynomial

namespace TauCeti

/-! ### 1. Low-index evaluations, sign-parity, and multiplicative composition -/

section SignParityAndMul

/-- The second Laurent quantum integer in `ℤ[T;T⁻¹]` equals `T 1 + T (-1)`. -/
@[simp, grind =]
theorem laurentQuantumInteger_two :
    laurentQuantumInteger 2 = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by
  refine mul_left_cancel₀ (T_sub_T_ne_zero (R := ℤ) (by decide : (1 : ℤ) ≠ -1)) ?_
  rw [T_sub_T_neg_mul_laurentQuantumInteger]
  simp only [mul_add, sub_mul, ← T_add]
  norm_num

/-- The third Laurent quantum integer in `ℤ[T;T⁻¹]` equals `T 2 + 1 + T (-2)`. -/
@[simp, grind =]
theorem laurentQuantumInteger_three :
    laurentQuantumInteger 3 = LaurentPolynomial.T 2 + 1 + LaurentPolynomial.T (-2) := by
  refine mul_left_cancel₀ (T_sub_T_ne_zero (R := ℤ) (by decide : (1 : ℤ) ≠ -1)) ?_
  rw [T_sub_T_neg_mul_laurentQuantumInteger]
  simp only [mul_add, sub_mul, mul_one, ← T_add]
  norm_num [T_zero]

/-- Over a field `K`, if `q - q⁻¹ ≠ 0`, the second symmetric quantum integer equals `q + q⁻¹`. -/
@[simp, grind =]
theorem quantumInteger_two {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0) :
    quantumInteger q 2 = q + q⁻¹ := by
  simpa using (qInt_add_inv_eq_quantumInteger hq 2).symm

/-- Over a field `K`, if `q - q⁻¹ ≠ 0`, the third symmetric quantum integer equals
`q ^ 2 + 1 + q⁻¹ ^ 2`. -/
@[simp, grind =]
theorem quantumInteger_three {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0) :
    quantumInteger q 3 = q ^ 2 + 1 + q⁻¹ ^ 2 := by
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  have h3 := (qInt_add_inv_eq_quantumInteger hq 3).symm
  norm_num [qInt_three] at h3
  linear_combination h3 + 2 * mul_inv_cancel₀ hq0

/-- Rescaling `T ↦ -T` on `ℤ[T;T⁻¹]` multiplies the `r`-th Laurent quantum integer by `-(-1)^r`. -/
@[simp, grind =]
theorem rescale_neg_one_laurentQuantumInteger (r : ℤ) :
    LaurentPolynomial.rescale ℤ (-1 : ℤˣ) (laurentQuantumInteger r) =
      -((r.negOnePow : ℤ) • laurentQuantumInteger r) := by
  refine mul_left_cancel₀ (T_sub_T_ne_zero (R := ℤ) (by decide : (1 : ℤ) ≠ -1)) ?_
  have h1 := congrArg (LaurentPolynomial.rescale ℤ (-1 : ℤˣ))
    (T_sub_T_neg_mul_laurentQuantumInteger r)
  simp only [map_mul, map_sub, rescale_T, zpow_one, zpow_neg_one, Units.val_neg, Units.val_one,
    map_neg, map_one, inv_neg, inv_one, neg_one_mul, sub_neg_eq_add] at h1
  have h2 : (-T 1 + T (-1) : ℤ[T;T⁻¹]) = -(T 1 - T (-1)) := by ring
  have hr : ((-1 : ℤˣ) ^ (-r) : ℤˣ) = r.negOnePow := by
    rw [← Int.negOnePow_def (-r), Int.negOnePow_neg]
  rw [h2, neg_mul, hr, ← Int.negOnePow_def r, ← mul_sub, ← smul_eq_mul (a := C _),
    laurentPolynomialC_smul] at h1
  rw [mul_neg, mul_smul_comm, T_sub_T_neg_mul_laurentQuantumInteger]
  exact neg_eq_iff_eq_neg.mp h1

/-- Rescaling `T ↦ -T` on `ℤ[T;T⁻¹]` multiplies the `n`-th natural-index Laurent quantum integer by
`(-1) ^ (n + 1)`. -/
@[simp high, grind =]
theorem rescale_neg_one_laurentQuantumInteger_natCast (n : ℕ) :
    LaurentPolynomial.rescale ℤ (-1 : ℤˣ) (laurentQuantumInteger n) =
      (-1) ^ (n + 1) * laurentQuantumInteger n := by
  rw [rescale_neg_one_laurentQuantumInteger, Int.coe_negOnePow_natCast, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, pow_succ']
  ring

/-- Evaluating the `r`-th Laurent quantum integer at `-1 ∈ Aˣ` in any ring `A` yields
`-((-1)^r * r)`. -/
@[simp, grind =]
theorem laurentEval_neg_one_laurentQuantumInteger {A : Type*} [Ring A] (r : ℤ) :
    laurentEval (-1 : Aˣ) (laurentQuantumInteger r) = -(((r.negOnePow : ℤ) : A) * (r : A)) := by
  have hcomp : laurentEval (R := ℤ) (-1 : Aˣ) =
      (laurentEval (R := ℤ) (1 : Aˣ)).comp (LaurentPolynomial.rescale ℤ (-1 : ℤˣ)) := by
    refine (laurentEval_unique (-1 : Aˣ) _ ?_).symm
    rw [AlgHom.comp_apply, rescale_T, zpow_one, Units.val_neg, Units.val_one, map_neg, map_one,
      neg_one_mul, map_neg, laurentEval_T_one, Units.val_neg, Units.val_one]
  rw [DFunLike.congr_fun hcomp (laurentQuantumInteger r), AlgHom.comp_apply,
    rescale_neg_one_laurentQuantumInteger, map_neg, map_zsmul,
    laurentEval_one_laurentQuantumInteger, zsmul_eq_mul]

/-- Evaluating the `n`-th natural-index Laurent quantum integer at `-1 ∈ Aˣ` in any ring `A` yields
`(-1) ^ (n + 1) * n`. -/
@[simp high, grind =]
theorem laurentEval_neg_one_laurentQuantumInteger_natCast {A : Type*} [Ring A] (n : ℕ) :
    laurentEval (-1 : Aˣ) (laurentQuantumInteger n) = (-1 : A) ^ (n + 1) * (n : A) := by
  rw [laurentEval_neg_one_laurentQuantumInteger, Int.coe_negOnePow_natCast, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, pow_succ', neg_one_mul, neg_mul]

/-- Unconditional sign-parity law for symmetric quantum integers over any field `K`:
`[r]_{-q} = -(-1)^r [r]_q` for all `q : K` and `r : ℤ`. -/
@[simp, grind =]
theorem quantumInteger_neg_left {K : Type*} [Field K] (q : K) (r : ℤ) :
    quantumInteger (-q) r = -((-1 : K) ^ r) * quantumInteger q r := by
  by_cases hq : q - q⁻¹ = 0
  · have hnq : -q - (-q)⁻¹ = 0 := by rw [inv_neg]; linear_combination -hq
    rw [quantumInteger_def (-q), quantumInteger_def q, hnq, hq, div_zero, div_zero, mul_zero]
  · have hq0 := ne_zero_of_sub_inv_ne_zero hq
    have hnq : -q - (-q)⁻¹ ≠ 0 := by
      rw [inv_neg]
      intro h
      exact hq (by linear_combination -h)
    let u : Kˣ := Units.mk0 q hq0
    have hcomp : laurentEval (R := ℤ) (-u) =
        (laurentEval (R := ℤ) u).comp (LaurentPolynomial.rescale ℤ (-1 : ℤˣ)) := by
      refine (laurentEval_unique (-u) _ ?_).symm
      rw [AlgHom.comp_apply, rescale_T, zpow_one, Units.val_neg, Units.val_one, map_neg, map_one,
        neg_one_mul, map_neg, laurentEval_T_one, Units.val_neg]
    have hev := DFunLike.congr_fun hcomp (laurentQuantumInteger r)
    rw [AlgHom.comp_apply, rescale_neg_one_laurentQuantumInteger, map_neg, map_zsmul,
      zsmul_eq_mul, Int.cast_negOnePow K r] at hev
    have hu1 : ((-u : Kˣ) : K) - ((-u : Kˣ) : K)⁻¹ ≠ 0 := by simpa [u] using hnq
    have hu2 : (u : K) - (u : K)⁻¹ ≠ 0 := by simpa [u] using hq
    rw [laurentEval_laurentQuantumInteger hu1, laurentEval_laurentQuantumInteger hu2] at hev
    simpa [u, neg_mul] using hev

/-- Unconditional sign-parity law for natural-index symmetric quantum integers over any field `K`:
`[n]_{-q} = (-1) ^ (n + 1) [n]_q` for all `q : K` and `n : ℕ`. -/
@[simp high, grind =]
theorem quantumInteger_neg_left_natCast {K : Type*} [Field K] (q : K) (n : ℕ) :
    quantumInteger (-q) n = (-1 : K) ^ (n + 1) * quantumInteger q n := by
  rw [quantumInteger_neg_left, zpow_natCast, pow_succ']
  ring

/-- Multiplicative composition for Laurent quantum integers in `ℤ[T;T⁻¹]`:
`[a * b]_v = [a]_v ψ_a([b]_v)`, where `ψ_a` substitutes `T ↦ T ^ a` via
`AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight a)`. -/
theorem laurentQuantumInteger_mul (a b : ℤ) :
    laurentQuantumInteger (a * b) =
      laurentQuantumInteger a *
        AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight a)
          (laurentQuantumInteger b) := by
  refine mul_left_cancel₀ (T_sub_T_ne_zero (R := ℤ) (by decide : (1 : ℤ) ≠ -1)) ?_
  have hb := congrArg (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight a))
    (T_sub_T_neg_mul_laurentQuantumInteger b)
  simp only [map_mul, map_sub, mapDomainAlgHom_mulRight_T, one_mul, neg_one_mul] at hb
  rw [T_sub_T_neg_mul_laurentQuantumInteger, ← mul_assoc, T_sub_T_neg_mul_laurentQuantumInteger, hb]
  congr 1 <;> exact congrArg T (by ring)

/-- Divisibility of Laurent quantum integers: if `a ∣ b` in `ℤ`, then `[a]_v ∣ [b]_v` in
`ℤ[T;T⁻¹]`. -/
theorem laurentQuantumInteger_dvd_of_dvd {a b : ℤ} (h : a ∣ b) :
    laurentQuantumInteger a ∣ laurentQuantumInteger b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight a) (laurentQuantumInteger c),
    laurentQuantumInteger_mul a c⟩

/-- Unconditional multiplicative composition for symmetric quantum integers over any field `K`:
`[a * b]_q = [a]_q [b]_{q^a}` for all `q : K` and `a, b : ℤ`. -/
theorem quantumInteger_mul {K : Type*} [Field K] (q : K) (a b : ℤ) :
    quantumInteger q (a * b) = quantumInteger q a * quantumInteger (q ^ a) b := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · simp [quantumInteger_def, zero_zpow a ha0]
  by_cases hq : q - q⁻¹ = 0
  · rw [quantumInteger_def q (a * b), quantumInteger_def q a, hq, div_zero, div_zero, zero_mul]
  · by_cases hqa : q ^ a - (q ^ a)⁻¹ = 0
    · have hsq : q ^ (2 * a) = 1 := by
        have hnz := zpow_ne_zero a hq0
        rw [sub_eq_zero] at hqa
        calc
          q ^ (2 * a) = q ^ a * q ^ a := by rw [two_mul, zpow_add₀ hq0]
          _ = (q ^ a)⁻¹ * q ^ a := by rw [← hqa]
          _ = 1 := inv_mul_cancel₀ hnz
      have ha_zero : quantumInteger q a = 0 := (quantumInteger_eq_zero_iff hq0 a).mpr hsq
      have hab_zero : quantumInteger q (a * b) = 0 := by
        rw [quantumInteger_eq_zero_iff hq0 (a * b), ← mul_assoc, zpow_mul, hsq, one_zpow]
      rw [ha_zero, hab_zero, zero_mul]
    · rw [quantumInteger_def q (a * b), quantumInteger_def q a, quantumInteger_def (q ^ a) b,
        ← zpow_mul, ← zpow_mul, mul_neg, zpow_neg q a, div_mul_div_cancel₀' hqa]

end SignParityAndMul

/-! ### 2. d'Ocagne, Plücker, and Clebsch–Gordan identities -/

section PluckerAndClebschGordan

/-- Three-parameter d'Ocagne determinant identity for Laurent quantum integers in `ℤ[T;T⁻¹]`:
`[a]_v [b + c]_v - [b]_v [a + c]_v = [a - b]_v [c]_v`. -/
theorem laurentQuantumInteger_mul_add_sub (a b c : ℤ) :
    laurentQuantumInteger a * laurentQuantumInteger (b + c) -
        laurentQuantumInteger b * laurentQuantumInteger (a + c) =
      laurentQuantumInteger (a - b) * laurentQuantumInteger c := by
  refine mul_left_cancel₀ (T_sub_T_ne_zero (R := ℤ) (by decide : (1 : ℤ) ≠ -1)) ?_
  refine mul_left_cancel₀ (T_sub_T_ne_zero (R := ℤ) (by decide : (1 : ℤ) ≠ -1)) ?_
  have key (x y : ℤ) :
      (T 1 - T (-1)) * ((T 1 - T (-1)) * (laurentQuantumInteger x * laurentQuantumInteger y)) =
        (T x - T (-x)) * (T y - T (-y)) := by
    calc
      (T 1 - T (-1)) * ((T 1 - T (-1)) * (laurentQuantumInteger x * laurentQuantumInteger y))
        = ((T 1 - T (-1)) * laurentQuantumInteger x) *
            ((T 1 - T (-1)) * laurentQuantumInteger y) := by ring
      _ = (T x - T (-x)) * (T y - T (-y)) := by
            rw [T_sub_T_neg_mul_laurentQuantumInteger, T_sub_T_neg_mul_laurentQuantumInteger]
  rw [mul_sub, mul_sub, key, key, key]
  simp only [sub_mul, mul_sub, ← T_add]
  have e1 : a + (b + c) = b + (a + c) := by omega
  have e2 : -a + -(b + c) = -b + -(a + c) := by omega
  have e3 : a + -(b + c) = (a - b) + -c := by omega
  have e4 : -a + (b + c) = -(a - b) + c := by omega
  have e5 : b + -(a + c) = -(a - b) + -c := by omega
  have e6 : -b + (a + c) = (a - b) + c := by omega
  rw [e1, e2, e3, e4, e5, e6]
  ring

/-- Unconditional three-parameter d'Ocagne determinant identity for symmetric quantum integers over
any field `K`: `[a]_q [b + c]_q - [b]_q [a + c]_q = [a - b]_q [c]_q`. -/
theorem quantumInteger_mul_add_sub {K : Type*} [Field K] (q : K) (a b c : ℤ) :
    quantumInteger q a * quantumInteger q (b + c) -
        quantumInteger q b * quantumInteger q (a + c) =
      quantumInteger q (a - b) * quantumInteger q c := by
  by_cases hq : q - q⁻¹ = 0
  · simp [quantumInteger_def, hq]
  · let u : Kˣ := Units.mk0 q (ne_zero_of_sub_inv_ne_zero hq)
    have hu : (u : K) - (u : K)⁻¹ ≠ 0 := by simpa [u] using hq
    have h := congrArg (laurentEval (R := ℤ) u) (laurentQuantumInteger_mul_add_sub a b c)
    simpa only [map_sub, map_mul, laurentEval_laurentQuantumInteger hu, u, Units.val_mk0] using h

/-- Four-index Grassmann–Plücker syzygy for Laurent quantum integers in `ℤ[T;T⁻¹]`:
`[a - b]_v [c - d]_v + [b - c]_v [a - d]_v + [c - a]_v [b - d]_v = 0`. -/
theorem laurentQuantumInteger_plucker (a b c d : ℤ) :
    laurentQuantumInteger (a - b) * laurentQuantumInteger (c - d) +
        laurentQuantumInteger (b - c) * laurentQuantumInteger (a - d) +
        laurentQuantumInteger (c - a) * laurentQuantumInteger (b - d) = 0 := by
  have h := laurentQuantumInteger_mul_add_sub (a - d) (b - d) (d - c)
  have e1 : (b - d) + (d - c) = b - c := by omega
  have e2 : (a - d) + (d - c) = -(c - a) := by omega
  have e3 : (a - d) - (b - d) = a - b := by omega
  have e4 : d - c = -(c - d) := by omega
  rw [e1, e2, e3, e4, laurentQuantumInteger_neg, laurentQuantumInteger_neg] at h
  linear_combination h

/-- Unconditional four-index Grassmann–Plücker syzygy for symmetric quantum integers over any field
`K`: `[a - b]_q [c - d]_q + [b - c]_q [a - d]_q + [c - a]_q [b - d]_q = 0`. -/
theorem quantumInteger_plucker {K : Type*} [Field K] (q : K) (a b c d : ℤ) :
    quantumInteger q (a - b) * quantumInteger q (c - d) +
        quantumInteger q (b - c) * quantumInteger q (a - d) +
        quantumInteger q (c - a) * quantumInteger q (b - d) = 0 := by
  have h := quantumInteger_mul_add_sub q (a - d) (b - d) (d - c)
  have e1 : (b - d) + (d - c) = b - c := by omega
  have e2 : (a - d) + (d - c) = -(c - a) := by omega
  have e3 : (a - d) - (b - d) = a - b := by omega
  have e4 : d - c = -(c - d) := by omega
  rw [e1, e2, e3, e4, quantumInteger_neg, quantumInteger_neg] at h
  linear_combination h

/-- Clebsch–Gordan product-to-sum decomposition for Laurent quantum integers in `ℤ[T;T⁻¹]`:
for `m : ℕ` and `r : ℤ`, `[m]_v [r]_v = ∑ k ∈ range m, [r - m + 1 + 2k]_v`. -/
theorem laurentQuantumInteger_natCast_mul (m : ℕ) (r : ℤ) :
    laurentQuantumInteger m * laurentQuantumInteger r =
      ∑ k ∈ Finset.range m, laurentQuantumInteger (r - (m : ℤ) + 1 + 2 * (k : ℤ)) := by
  refine mul_left_cancel₀ (T_sub_T_ne_zero (R := ℤ) (by decide : (1 : ℤ) ≠ -1)) ?_
  rw [← mul_assoc, mul_comm (T 1 - T (-1)), mul_assoc, T_sub_T_neg_mul_laurentQuantumInteger,
    laurentQuantumInteger_natCast_eq_sum, mul_sub, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  simp_rw [T_sub_T_neg_mul_laurentQuantumInteger, Finset.sum_sub_distrib, ← T_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg T (by omega)
  · rw [← Finset.sum_range_reflect (fun k ↦ T (2 * (k : ℤ) + 1 - (m : ℤ) + -r)) m]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < m := Finset.mem_range.mp hk
    exact congrArg T (by omega)

/-- Unconditional Clebsch–Gordan product-to-sum decomposition for symmetric quantum integers over
any field `K`: for `q : K`, `m : ℕ`, and `r : ℤ`,
`[m]_q [r]_q = ∑ k ∈ range m, [r - m + 1 + 2k]_q`. -/
theorem quantumInteger_natCast_mul {K : Type*} [Field K] (q : K) (m : ℕ) (r : ℤ) :
    quantumInteger q m * quantumInteger q r =
      ∑ k ∈ Finset.range m, quantumInteger q (r - (m : ℤ) + 1 + 2 * (k : ℤ)) := by
  by_cases hq : q - q⁻¹ = 0
  · simp [quantumInteger_def, hq]
  · let u : Kˣ := Units.mk0 q (ne_zero_of_sub_inv_ne_zero hq)
    have hu : (u : K) - (u : K)⁻¹ ≠ 0 := by simpa [u] using hq
    have h := congrArg (laurentEval (R := ℤ) u) (laurentQuantumInteger_natCast_mul m r)
    simpa only [map_mul, map_sum, laurentEval_laurentQuantumInteger hu, u, Units.val_mk0] using h

private theorem mul_qInt_succ {R : Type*} [CommRing R] (δ : R) (j : ℕ) :
    δ * qInt R δ (j + 1) = qInt R δ (j + 2) + qInt R δ j := by
  linear_combination -(qInt_add_two δ j)

/-- Clebsch–Gordan product-to-sum decomposition for Chebyshev quantum integers over any commutative
ring `R`: for `δ : R` and `m ≤ n`, `[m]_δ [n]_δ = ∑ k ∈ range m, [n - m + 1 + 2k]_δ`. -/
theorem qInt_mul_eq_sum {R : Type*} [CommRing R] (δ : R) {m n : ℕ} (hmn : m ≤ n) :
    qInt R δ m * qInt R δ n = ∑ k ∈ Finset.range m, qInt R δ (n - m + 1 + 2 * k) := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp
    · simp [show n - 1 + 1 = n by omega]
    · have ih1 := ih (m + 1) (by omega) (n := n) (by omega)
      have ih0 := ih m (by omega) (n := n) (by omega)
      rw [qInt_add_two, sub_mul, mul_assoc, ih1, ih0, Finset.mul_sum]
      have hstep : ∀ k ∈ Finset.range (m + 1),
          δ * qInt R δ (n - (m + 1) + 1 + 2 * k) =
            qInt R δ (n - (m + 2) + 1 + 2 * (k + 1)) +
              qInt R δ (n - (m + 2) + 1 + 2 * k) := by
        intro k _
        have heq1 : n - (m + 1) + 1 + 2 * k = (n - (m + 2) + 1 + 2 * k) + 1 := by omega
        have heq2 : (n - (m + 2) + 1 + 2 * k) + 2 = n - (m + 2) + 1 + 2 * (k + 1) := by omega
        rw [heq1, mul_qInt_succ, heq2]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      let f : ℕ → R := fun k ↦ qInt R δ (n - (m + 2) + 1 + 2 * k)
      have hs1 : (∑ x ∈ Finset.range (m + 1), f (x + 1)) + f 0 =
          ∑ k ∈ Finset.range (m + 2), f k :=
        Finset.sum_range_succ' f (m + 1) ▸ rfl
      have hs2 : ∑ k ∈ Finset.range (m + 1), f k =
          f 0 + ∑ k ∈ Finset.range m, f (k + 1) := by
        rw [Finset.sum_range_succ' f m, add_comm]
      have hs3 : ∑ k ∈ Finset.range m, qInt R δ (n - m + 1 + 2 * k) =
          ∑ k ∈ Finset.range m, f (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ congrArg (qInt R δ) (by omega)
      change (∑ x ∈ Finset.range (m + 1), f (x + 1) + ∑ x ∈ Finset.range (m + 1), f x) -
          ∑ k ∈ Finset.range m, qInt R δ (n - m + 1 + 2 * k) =
        ∑ k ∈ Finset.range (m + 2), f k
      rw [hs2, hs3, ← hs1]
      ring

end PluckerAndClebschGordan

/-! ### 3. Cassini identity and universal ideal-span strong divisibility -/

section CassiniAndStrongDivisibility

private theorem qInt_mul_succ_sub_qInt_mul_add_one {R : Type*} [CommRing R] (δ : R) (b d : ℕ) :
    qInt R δ (b + d) * qInt R δ (b + 1) - qInt R δ b * qInt R δ (b + d + 1) = qInt R δ d := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := qInt_add_two δ (b + d)
    have h2 := qInt_add_two δ b
    have he1 : b + 1 + d = b + d + 1 := by omega
    have he2 : b + d + 1 + 1 = (b + d) + 2 := rfl
    have he3 : b + 1 + 1 = b + 2 := rfl
    rw [he1, he2, he3, h1, h2]
    linear_combination ih

/-- Chebyshev d'Ocagne identity over any commutative ring `R`: for `δ : R`, `b ≤ a`, and `c : ℕ`,
`[a]_δ [b + c]_δ - [b]_δ [a + c]_δ = [a - b]_δ [c]_δ`. -/
theorem qInt_mul_add_sub {R : Type*} [CommRing R] (δ : R) {a b : ℕ} (hba : b ≤ a) (c : ℕ) :
    qInt R δ a * qInt R δ (b + c) - qInt R δ b * qInt R δ (a + c) =
      qInt R δ (a - b) * qInt R δ c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases c with _ | _ | c
    · simp [mul_comm]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      simpa [Nat.add_sub_cancel_left] using qInt_mul_succ_sub_qInt_mul_add_one δ b d
    · have ih1 := ih (c + 1) (by omega)
      have ih0 := ih c (by omega)
      have hb2 : b + (c + 2) = (b + c) + 2 := by omega
      have ha2 : a + (c + 2) = (a + c) + 2 := by omega
      have hb1 : b + (c + 1) = (b + c) + 1 := by omega
      have ha1 : a + (c + 1) = (a + c) + 1 := by omega
      rw [hb2, ha2, qInt_add_two δ (b + c), qInt_add_two δ (a + c), qInt_add_two δ c]
      rw [hb1, ha1] at ih1
      linear_combination δ * ih1 - ih0

/-- Cassini determinant identity for Chebyshev quantum integers over any commutative ring `R`:
`[n + 1]_δ ^ 2 - [n]_δ [n + 2]_δ = 1` for every `n : ℕ`. -/
theorem qInt_sq_sub_mul_add_two {R : Type*} [CommRing R] (δ : R) (n : ℕ) :
    qInt R δ (n + 1) ^ 2 - qInt R δ n * qInt R δ (n + 2) = 1 := by
  have h := qInt_mul_add_sub δ (Nat.le_succ n) 1
  simpa [sq, show n + 1 - n = 1 by omega] using h

/-- Consecutive Chebyshev quantum integers `[n]_δ` and `[n + 1]_δ` are coprime in every commutative
ring `R`. -/
theorem isCoprime_qInt_succ {R : Type*} [CommRing R] (δ : R) (n : ℕ) :
    IsCoprime (qInt R δ n) (qInt R δ (n + 1)) :=
  ⟨-qInt R δ (n + 2), qInt R δ (n + 1), by linear_combination qInt_sq_sub_mul_add_two δ n⟩

private theorem ideal_span_qInt_add {R : Type*} [CommRing R] (δ : R) (m k : ℕ) :
    Ideal.span {qInt R δ m, qInt R δ (m + k)} = Ideal.span {qInt R δ m, qInt R δ k} := by
  rcases k with _ | r
  · simp
  · refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro x (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [show m + (r + 1) = m + r + 1 by omega, qInt_add_add_one]
        refine Ideal.sub_mem _ ?_ ?_
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · rintro x (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · have hrel : qInt R δ (r + 1) =
            qInt R δ (m + 1) * qInt R δ (m + (r + 1)) +
              (qInt R δ (m + 1) * qInt R δ r - qInt R δ (m + 2) * qInt R δ (r + 1)) *
                qInt R δ m := by
          have hadd := qInt_add_add_one δ m r
          have hcas := qInt_sq_sub_mul_add_two δ m
          rw [show m + (r + 1) = m + r + 1 by omega]
          linear_combination -qInt R δ (m + 1) * hadd - qInt R δ (r + 1) * hcas
        rw [hrel]
        refine Ideal.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))

private theorem ideal_span_qInt_mul_add {R : Type*} [CommRing R] (δ : R) (m q r : ℕ) :
    Ideal.span {qInt R δ m, qInt R δ (m * q + r)} = Ideal.span {qInt R δ m, qInt R δ r} := by
  induction q generalizing r with
  | zero => simp
  | succ q ih =>
    rw [show m * (q + 1) + r = m * q + (m + r) by ring, ih, ideal_span_qInt_add]

/-- Universal ideal-span greatest common divisor theorem for Chebyshev quantum integers over any
commutative ring `R`: `Ideal.span {[m]_δ, [n]_δ} = Ideal.span {[Nat.gcd m n]_δ}`. -/
theorem ideal_span_qInt_pair {R : Type*} [CommRing R] (δ : R) (m n : ℕ) :
    Ideal.span {qInt R δ m, qInt R δ n} = Ideal.span {qInt R δ (Nat.gcd m n)} := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hmod : m * (n / m) + n % m = n := Nat.div_add_mod n m
      have hlt : n % m < m := Nat.mod_lt n (Nat.pos_of_ne_zero hm0)
      calc
        Ideal.span {qInt R δ m, qInt R δ n}
          = Ideal.span {qInt R δ m, qInt R δ (m * (n / m) + n % m)} := by rw [hmod]
        _ = Ideal.span {qInt R δ m, qInt R δ (n % m)} := ideal_span_qInt_mul_add δ m (n / m) (n % m)
        _ = Ideal.span {qInt R δ (n % m), qInt R δ m} := by rw [Set.pair_comm]
        _ = Ideal.span {qInt R δ (Nat.gcd (n % m) m)} := ih (n % m) hlt m
        _ = Ideal.span {qInt R δ (Nat.gcd m n)} := by rw [← Nat.gcd_rec m n]

/-- Coprime indices yield coprime Chebyshev quantum integers in any commutative ring `R`. -/
theorem isCoprime_qInt_of_coprime {R : Type*} [CommRing R] (δ : R) {m n : ℕ}
    (h : Nat.Coprime m n) : IsCoprime (qInt R δ m) (qInt R δ n) := by
  rw [← Ideal.sup_eq_top_iff_isCoprime, ← Ideal.span_union, Set.singleton_union,
    ideal_span_qInt_pair, h.gcd_eq_one, qInt_one, Ideal.span_singleton_one]

private theorem ideal_span_laurentQuantumInteger_natAbs (a b : ℤ) :
    Ideal.span {laurentQuantumInteger a, laurentQuantumInteger b} =
      Ideal.span {laurentQuantumInteger (a.natAbs : ℤ), laurentQuantumInteger (b.natAbs : ℤ)} := by
  have key (x : ℤ) (y : ℤ[T;T⁻¹]) :
      Ideal.span {laurentQuantumInteger x, y} =
        Ideal.span {laurentQuantumInteger (x.natAbs : ℤ), y} := by
    rcases Int.natAbs_eq x with hx | hx
    · conv_lhs => rw [hx]
    · conv_lhs => rw [hx, laurentQuantumInteger_neg]
      rw [← Set.singleton_union, ← Set.singleton_union, Ideal.span_union, Ideal.span_union,
        Ideal.span_singleton_neg]
  rw [key a, Set.pair_comm, key b, Set.pair_comm]

/-- Ideal-span strong divisibility for Laurent quantum integers in `ℤ[T;T⁻¹]`:
`Ideal.span {[a]_v, [b]_v} = Ideal.span {[Int.gcd a b]_v}` for all `a, b : ℤ`. -/
theorem ideal_span_laurentQuantumInteger_pair (a b : ℤ) :
    Ideal.span {laurentQuantumInteger a, laurentQuantumInteger b} =
      Ideal.span {laurentQuantumInteger (Int.gcd a b)} := by
  have heval (k : ℕ) : laurentQuantumInteger k =
      qInt ℤ[T;T⁻¹] (genericUnit ℤ + ↑(genericUnit ℤ)⁻¹) k := by
    rw [qInt_add_inv_eq_laurentEval]
    have hid : laurentEval (R := ℤ) (genericUnit ℤ) = AlgHom.id ℤ ℤ[T;T⁻¹] :=
      (laurentEval_unique (genericUnit ℤ) (AlgHom.id ℤ ℤ[T;T⁻¹]) (by simp)).symm
    exact (DFunLike.congr_fun hid (laurentQuantumInteger k)).symm
  rw [ideal_span_laurentQuantumInteger_natAbs, heval, heval, ideal_span_qInt_pair, ← heval]
  rfl

/-- Integer indices with `Int.gcd a b = 1` yield coprime Laurent quantum integers in `ℤ[T;T⁻¹]`. -/
theorem isCoprime_laurentQuantumInteger_of_gcd_eq_one {a b : ℤ} (h : Int.gcd a b = 1) :
    IsCoprime (laurentQuantumInteger a) (laurentQuantumInteger b) := by
  rw [← Ideal.sup_eq_top_iff_isCoprime, ← Ideal.span_union, Set.singleton_union,
    ideal_span_laurentQuantumInteger_pair, h, Nat.cast_one, laurentQuantumInteger_one,
    Ideal.span_singleton_one]

end CassiniAndStrongDivisibility

/-! ### 4. Characteristic-free quantum order divisibility and boundary evaluations -/

section QuantumOrder

/-- Negating the loop parameter preserves the quantum order over any commutative ring `R`. -/
@[simp, grind =]
theorem quantumOrder_neg {R : Type*} [CommRing R] (δ : R) :
    quantumOrder (-δ) = quantumOrder δ := by
  simp only [quantumOrder_def, iInf_subtype, qInt_neg_eq_zero_iff]

/-- Over an arbitrary commutative ring `R` (without domain or unit-splitting assumptions), if the
quantum order of `δ : R` is a natural number `ℓ`, then `[n]_δ = 0` if and only if `ℓ ∣ n`. -/
theorem qInt_eq_zero_iff_dvd_of_quantumOrder_eq {R : Type*} [CommRing R] {δ : R} {ℓ : ℕ}
    (hℓ : quantumOrder δ = (ℓ : ℕ∞)) (n : ℕ) :
    qInt R δ n = 0 ↔ ℓ ∣ n := by
  obtain ⟨hℓpos, hℓzero, hℓmin⟩ := (quantumOrder_eq_natCast_iff δ ℓ).mp hℓ
  refine ⟨fun hn ↦ ?_, fun hdvd ↦ ?_⟩
  · have hspan := ideal_span_qInt_pair δ ℓ n
    rw [hℓzero, hn, Set.pair_eq_singleton, Ideal.span_singleton_zero] at hspan
    have hg0 : qInt R δ (Nat.gcd ℓ n) = 0 :=
      Ideal.span_singleton_eq_bot.mp hspan.symm
    have hgpos : 0 < Nat.gcd ℓ n := Nat.gcd_pos_of_pos_left n hℓpos
    have hgle : Nat.gcd ℓ n ≤ ℓ := Nat.le_of_dvd hℓpos (Nat.gcd_dvd_left ℓ n)
    have hgeq : Nat.gcd ℓ n = ℓ :=
      le_antisymm hgle (le_of_not_gt fun hlt ↦ hℓmin _ hgpos hlt hg0)
    exact hgeq ▸ Nat.gcd_dvd_right ℓ n
  · obtain ⟨k, rfl⟩ := hdvd
    rw [qInt_mul, hℓzero, zero_mul]

/-- Over a commutative ring `R` of nonzero characteristic (including the trivial ring of
characteristic `1`, where `2 = 0` and `[1]_2 = 1 = 0`), the quantum order of `2 : R` equals
`ringChar R`. -/
theorem quantumOrder_two_of_ringChar_ne_zero {R : Type*} [CommRing R]
    (hc : ringChar R ≠ 0) : quantumOrder (2 : R) = (ringChar R : ℕ∞) := by
  rw [quantumOrder_eq_natCast_iff]
  refine ⟨Nat.pos_of_ne_zero hc, ?_, ?_⟩
  · rw [qInt_two_left, ringChar.Nat.cast_ringChar]
  · intro k hk hkc hzero
    rw [qInt_two_left, ringChar.spec] at hzero
    exact (not_le_of_gt hkc) (Nat.le_of_dvd hk hzero)

/-- Over a commutative ring `R` of nonzero characteristic, the quantum order of `-2 : R` equals
`ringChar R`. -/
theorem quantumOrder_neg_two_of_ringChar_ne_zero {R : Type*} [CommRing R]
    (hc : ringChar R ≠ 0) : quantumOrder (-2 : R) = (ringChar R : ℕ∞) := by
  rw [show (-2 : R) = -(2 : R) by ring, quantumOrder_neg, quantumOrder_two_of_ringChar_ne_zero hc]

/-- Complete dichotomy for `quantumOrder (2 : R)` over any commutative ring `R`:
`⊤` in characteristic zero and `ringChar R` in positive characteristic. -/
theorem quantumOrder_two_eq_ite (R : Type*) [CommRing R] :
    quantumOrder (2 : R) = if ringChar R = 0 then ⊤ else (ringChar R : ℕ∞) := by
  split_ifs with hc
  · have : CharP R 0 := hc ▸ ringChar.charP R
    have : CharZero R := CharP.charP_to_charZero R
    exact quantumOrder_two
  · exact quantumOrder_two_of_ringChar_ne_zero hc

/-- Over `ℝ`, for every natural number `m ≥ 2`, the discrete cosine loop parameter
`2 * Real.cos (Real.pi / m)` has exact quantum order `m`. -/
theorem quantumOrder_two_mul_cos_pi_div {m : ℕ} (hm : 2 ≤ m) :
    quantumOrder (2 * Real.cos (Real.pi / m)) = (m : ℕ∞) := by
  rw [quantumOrder_eq_natCast_iff]
  exact ⟨by omega, qInt_two_mul_cos_pi_div_eq_zero hm,
    fun k hk hkm ↦ (qInt_two_mul_cos_pi_div_pos hk hkm).ne'⟩

/-- Concrete `[Nontrivial]` witness on `ZMod 6` (a commutative ring with zero divisors):
`quantumOrder (2 : ZMod 6) = 6`. -/
theorem quantumOrder_two_zmod_six : quantumOrder (2 : ZMod 6) = 6 := by
  have hc : ringChar (ZMod 6) = 6 := ZMod.ringChar_zmod_n 6
  rw [quantumOrder_two_of_ringChar_ne_zero (R := ZMod 6) (by omega), hc]
  rfl

/-- Concrete `[Nontrivial]` witness over `ℝ`: the golden-ratio loop parameter
`2 * Real.cos (Real.pi / 5)` has quantum order `5`. -/
theorem quantumOrder_two_mul_cos_pi_div_five :
    quantumOrder (2 * Real.cos (Real.pi / 5)) = 5 :=
  quantumOrder_two_mul_cos_pi_div (m := 5) (by omega)

end QuantumOrder

end TauCeti
