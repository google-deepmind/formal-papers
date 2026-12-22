module

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum

import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.ZMod.FinEquiv

/-!
# Generalized Quadratic and Half-Period Gauss Sums, CRT Factorization, and Kronecker Evaluation

This module defines the modular additive exponential `GaussSum.modAddExp`, the odd-integer Gauss
fourth-root sign `GaussSum.oddGaussSign`, the generalized quadratic Gauss sum
`GaussSum.genQuadGaussSum` with signed integer modulus, and the half-period quadratic Gauss sum
`GaussSum.halfPeriodGaussSum`, and establishes their symmetry, scaling, common-divisor reduction,
parity vanishing, Chinese Remainder twisted multiplicativity, Kronecker-symbol evaluation at zero
linear term, and completion of the square modulo powers of `2`.

## Main declarations

- `GaussSum.modAddExp`, `GaussSum.oddGaussSign`, `GaussSum.genQuadGaussSum`,
  `GaussSum.halfPeriodGaussSum`: the modular exponential $e_m(x)$, odd Gauss fourth-root sign
  $\varepsilon(d)$, generalized quadratic Gauss sum $G(a, b, c)$, and half-period sum $S(A, B, C)$.
- `GaussSum.oddGaussSign_mul_odd`, `GaussSum.oddGaussSign_mul_inv_of_pos_right`,
  `GaussSum.oddGaussSign_mul_neg`, `GaussSum.oddGaussSign_neg`: reciprocity and reflection laws for
  $\varepsilon(d)$ on odd integers.
- `GaussSum.genQuadGaussSum_mul_all`, `GaussSum.genQuadGaussSum_eq_zero_of_not_dvd`,
  `GaussSum.genQuadGaussSum_gcd_reduction`, `GaussSum.genQuadGaussSum_eq_zero_of_four_dvd_of_odd`:
  common-factor scaling, $\gcd(|a|, |c|)$-reduction, and parity vanishing.
- `GaussSum.genQuadGaussSum_mul_right_nat`, `GaussSum.genQuadGaussSum_mul_right`: Chinese Remainder
  twisted multiplicativity $G(a, b, c d) = G(a c, b, d)\,G(a d, b, c)$.
- `GaussSum.genQuadGaussSum_zero_linear`, `GaussSum.genQuadGaussSum_two_pow_even_linear`: unified
  Kronecker-symbol evaluation of $G(a, 0, c)$ and completion of the square modulo $2^k$.

## References

* Fanping Du, *Efficient DFT of Zadoff-Chu Sequences using lmFH Pattern*, arXiv:2507.23200
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GaussSum

open Complex Finset
open scoped Real

/-! ### Modular additive exponential, odd Gauss sign, and quadratic Gauss sums -/

section Definitions

/-- Modular additive exponential $e_m(x) := \exp(2\pi i x / m)$ for $m, x \in \mathbb{Z}$. -/
noncomputable def modAddExp (m x : ℤ) : ℂ := exp (2 * π * I * (x : ℂ) / (m : ℂ))

/-- Defining formula for `GaussSum.modAddExp`. -/
theorem modAddExp_def (m x : ℤ) : modAddExp m x = exp (2 * π * I * (x : ℂ) / (m : ℂ)) := rfl

/-- At numerator $x = 0$, $e_m(0) = 1$. -/
@[simp, grind =]
theorem modAddExp_zero_right (m : ℤ) : modAddExp m 0 = 1 := by simp [modAddExp]

/-- At modulus $m = 0$, $e_0(x) = 1$. -/
@[simp, grind =]
theorem modAddExp_zero_left (x : ℤ) : modAddExp 0 x = 1 := by simp [modAddExp]

/-- Negating the numerator inverts the modular exponential: $e_m(-x) = e_m(x)^{-1}$. -/
theorem modAddExp_neg_right (m x : ℤ) : modAddExp m (-x) = (modAddExp m x)⁻¹ := by
  rw [modAddExp, modAddExp, ← exp_neg]; congr 1; push_cast; ring

/-- Every value of `GaussSum.modAddExp` has complex norm $1$. -/
@[simp, grind =]
theorem norm_modAddExp (m x : ℤ) : ‖modAddExp m x‖ = 1 := by
  rw [modAddExp, show 2 * π * I * (x : ℂ) / (m : ℂ) =
    ((2 * π * (x : ℝ) / (m : ℝ) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

/-- Additive homomorphism law $e_m(x + y) = e_m(x)\,e_m(y)$ in the numerator argument. -/
theorem modAddExp_add (m x y : ℤ) : modAddExp m (x + y) = modAddExp m x * modAddExp m y := by
  rw [modAddExp, modAddExp, modAddExp, ← exp_add]; congr 1; push_cast; ring

/-- Shifting $x$ by $q m$ for a nonzero modulus $m \in \mathbb{Z}$ leaves $e_m(x)$ unchanged. -/
@[simp, grind =]
theorem modAddExp_add_mul {m : ℤ} (hm : m ≠ 0) (x q : ℤ) :
    modAddExp m (x + q * m) = modAddExp m x := by
  have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [modAddExp, modAddExp, show 2 * π * I * ((x + q * m : ℤ) : ℂ) / (m : ℂ) =
    2 * π * I * (x : ℂ) / (m : ℂ) + (q : ℂ) * (2 * π * I) by push_cast; field_simp,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Congruence invariance of `GaussSum.modAddExp` modulo a nonzero integer $m$. -/
theorem modAddExp_congr {m x y : ℤ} (hm : m ≠ 0) (hxy : x ≡ y [ZMOD m]) :
    modAddExp m x = modAddExp m y := by
  obtain ⟨k, hk⟩ := hxy.symm.dvd
  rw [show x = y + k * m by linarith, modAddExp_add_mul hm]

/-- Bridge between `modAddExp (q : ℤ) x` and `ZMod.stdAddChar` for nonzero $q \in \mathbb{N}$. -/
theorem modAddExp_natCast_eq_stdAddChar (q : ℕ) [NeZero q] (x : ℤ) :
    modAddExp (q : ℤ) x = ZMod.stdAddChar (x : ZMod q) := by
  rw [ZMod.stdAddChar_coe, modAddExp, Int.cast_natCast]

/-- The odd-integer Gauss fourth-root sign $\varepsilon(d) \in \mathbb{C}$ ($1$ for
$d \equiv 1 \pmod 4$, $i$ for $d \equiv 3 \pmod 4$, and $0$ for even $d$). -/
noncomputable def oddGaussSign (d : ℤ) : ℂ := if d % 4 = 1 then 1 else if d % 4 = 3 then I else 0

/-- Defining formula for `GaussSum.oddGaussSign`. -/
theorem oddGaussSign_def (d : ℤ) :
    oddGaussSign d = if d % 4 = 1 then 1 else if d % 4 = 3 then I else 0 := rfl

/-- When $d \equiv 1 \pmod 4$, $\varepsilon(d) = 1$. -/
@[simp, grind =]
theorem oddGaussSign_of_emod_four_eq_one {d : ℤ} (hd : d % 4 = 1) : oddGaussSign d = 1 :=
  ite_eq_left hd

/-- When $d \equiv 3 \pmod 4$, $\varepsilon(d) = i$. -/
@[simp, grind =]
theorem oddGaussSign_of_emod_four_eq_three {d : ℤ} (hd : d % 4 = 3) : oddGaussSign d = I := by
  simp [oddGaussSign, hd]

/-- For an even integer $d$, $\varepsilon(d) = 0$. -/
@[simp, grind =]
theorem oddGaussSign_of_even {d : ℤ} (hd : Even d) : oddGaussSign d = 0 := by
  obtain ⟨k, rfl⟩ := hd
  simp [oddGaussSign, show (k + k) % 4 ≠ 1 by omega, show (k + k) % 4 ≠ 3 by omega]

/-- Modulo-$4$ periodicity of `GaussSum.oddGaussSign`: $\varepsilon(d + 4 q) = \varepsilon(d)$. -/
@[simp, grind =]
theorem oddGaussSign_add_four_mul (d q : ℤ) : oddGaussSign (d + 4 * q) = oddGaussSign d := by
  simp [oddGaussSign, show (d + 4 * q) % 4 = d % 4 by omega]

/-- Congruence invariance of `GaussSum.oddGaussSign` modulo $4$. -/
theorem oddGaussSign_congr {d₁ d₂ : ℤ} (h : d₁ ≡ d₂ [ZMOD 4]) :
    oddGaussSign d₁ = oddGaussSign d₂ := by
  have hmod : d₁ % 4 = d₂ % 4 := h; simp [oddGaussSign, hmod]

/-- The generalized quadratic Gauss sum with signed integer modulus $c \in \mathbb{Z}$:
$G(a, b, c) := \sum_{n=0}^{|c|-1} \exp(2\pi i (a n^2 + b n) / c) \in \mathbb{C}$. -/
noncomputable def genQuadGaussSum (a b c : ℤ) : ℂ :=
  ∑ n ∈ range c.natAbs, exp (2 * π * I * ((a * (n : ℤ) ^ 2 + b * (n : ℤ) : ℤ) : ℂ) / (c : ℂ))

/-- Defining finite sum formula for `GaussSum.genQuadGaussSum`. -/
theorem genQuadGaussSum_def (a b c : ℤ) : genQuadGaussSum a b c =
    ∑ n ∈ range c.natAbs, exp (2 * π * I * ((a * (n : ℤ) ^ 2 + b * (n : ℤ) : ℤ) : ℂ) / c) := rfl

/-- At modulus $c = 0$, $G(a, b, 0) = 0$. -/
@[simp, grind =]
theorem genQuadGaussSum_zero_right (a b : ℤ) : genQuadGaussSum a b 0 = 0 := by
  simp [genQuadGaussSum]

/-- At modulus $c = 1$, $G(a, b, 1) = 1$. -/
@[simp, grind =]
theorem genQuadGaussSum_one_right (a b : ℤ) : genQuadGaussSum a b 1 = 1 := by
  simp [genQuadGaussSum]

/-- Negating the modulus negates both coefficients: $G(a, b, -c) = G(-a, -b, c)$. -/
@[simp, grind =]
theorem genQuadGaussSum_neg_right (a b c : ℤ) :
    genQuadGaussSum a b (-c) = genQuadGaussSum (-a) (-b) c := by
  simp only [genQuadGaussSum, Int.natAbs_neg, Int.cast_neg, div_neg]
  exact sum_congr rfl fun n _ ↦ by congr 1; push_cast; ring

/-- Complex conjugation negates both coefficients: $\overline{G(a, b, c)} = G(-a, -b, c)$. -/
theorem conj_genQuadGaussSum (a b c : ℤ) :
    starRingEnd ℂ (genQuadGaussSum a b c) = genQuadGaussSum (-a) (-b) c := by
  rw [genQuadGaussSum, genQuadGaussSum, map_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast]; push_cast; ring

/-- Bridge to `ZMod.quadGaussSum` at $b = 0$ and $q \in \mathbb{N}$: $G(a, 0, q) = G(a, q)$. -/
@[simp, grind =]
theorem genQuadGaussSum_zero_linear_natCast (a : ℤ) (q : ℕ) :
    genQuadGaussSum a 0 (q : ℤ) = ZMod.quadGaussSum a q := by
  rw [genQuadGaussSum, ZMod.quadGaussSum_def, Int.natAbs_natCast, Int.cast_natCast]
  exact sum_congr rfl fun n _ ↦ by congr 2; push_cast; ring

/-- The half-period quadratic Gauss sum of modulus $C \in \mathbb{N}$:
$S(A, B, C) := \sum_{n=0}^{C-1} \exp\!\left(\frac{\pi i (A n^2 + B n)}{C}\right) \in \mathbb{C}$. -/
noncomputable def halfPeriodGaussSum (A B : ℤ) (C : ℕ) : ℂ :=
  ∑ n ∈ range C, exp (π * I * ((A * (n : ℤ) ^ 2 + B * (n : ℤ) : ℤ) : ℂ) / (C : ℂ))

/-- Defining finite sum formula for `GaussSum.halfPeriodGaussSum`. -/
theorem halfPeriodGaussSum_def (A B : ℤ) (C : ℕ) : halfPeriodGaussSum A B C =
    ∑ n ∈ range C, exp (π * I * ((A * (n : ℤ) ^ 2 + B * (n : ℤ) : ℤ) : ℂ) / (C : ℂ)) := rfl

/-- At modulus $C = 0$, $S(A, B, 0) = 0$. -/
@[simp, grind =]
theorem halfPeriodGaussSum_zero_right (A B : ℤ) : halfPeriodGaussSum A B 0 = 0 := by
  simp [halfPeriodGaussSum]

/-- At modulus $C = 1$, $S(A, B, 1) = 1$. -/
@[simp, grind =]
theorem halfPeriodGaussSum_one_right (A B : ℤ) : halfPeriodGaussSum A B 1 = 1 := by
  simp [halfPeriodGaussSum]

/-- Doubling both coefficients gives $S(2 a, 2 b, C) = G(a, b, C)$. -/
@[simp, grind =]
theorem halfPeriodGaussSum_two_mul (a b : ℤ) (C : ℕ) :
    halfPeriodGaussSum (2 * a) (2 * b) C = genQuadGaussSum a b (C : ℤ) := by
  rw [halfPeriodGaussSum, genQuadGaussSum, Int.natAbs_natCast, Int.cast_natCast]
  exact sum_congr rfl fun n _ ↦ by congr 1; push_cast; ring

/-- Complex conjugation of $S(A, B, C)$: $\overline{S(A, B, C)} = S(-A, -B, C)$. -/
theorem conj_halfPeriodGaussSum (A B : ℤ) (C : ℕ) :
    starRingEnd ℂ (halfPeriodGaussSum A B C) = halfPeriodGaussSum (-A) (-B) C := by
  rw [halfPeriodGaussSum, halfPeriodGaussSum, map_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← exp_conj]; congr 1
  simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_intCast, map_natCast]; push_cast; ring

end Definitions

/-! ### Odd-integer Gauss sign laws, scaling, CRT factorization, and Kronecker evaluation -/

section KroneckerAndCRT

private lemma odd_emod_four_eq_one_or_three {d : ℤ} (hd : Odd d) : d % 4 = 1 ∨ d % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hd; omega

/-- For every odd integer $d \in \mathbb{Z}$, $\varepsilon(d) \ne 0$. -/
theorem oddGaussSign_ne_zero {d : ℤ} (hd : Odd d) : oddGaussSign d ≠ 0 := by
  rcases odd_emod_four_eq_one_or_three hd with h1 | h3 <;>
    [rw [oddGaussSign_of_emod_four_eq_one h1]; rw [oddGaussSign_of_emod_four_eq_three h3]] <;>
    [exact one_ne_zero; exact I_ne_zero]

/-- For every odd integer $d \in \mathbb{Z}$, $\|\varepsilon(d)\| = 1$. -/
@[simp, grind =]
theorem norm_oddGaussSign {d : ℤ} (hd : Odd d) : ‖oddGaussSign d‖ = 1 := by
  rcases odd_emod_four_eq_one_or_three hd with h1 | h3 <;>
    [rw [oddGaussSign_of_emod_four_eq_one h1, norm_one];
     rw [oddGaussSign_of_emod_four_eq_three h3, norm_I]]

/-- Reflection product law for odd $d \in \mathbb{Z}$: $\varepsilon(d)\,\varepsilon(-d) = i$. -/
theorem oddGaussSign_mul_neg {d : ℤ} (hd : Odd d) : oddGaussSign d * oddGaussSign (-d) = I := by
  rcases odd_emod_four_eq_one_or_three hd with h1 | h3
  · rw [oddGaussSign_of_emod_four_eq_one h1, oddGaussSign_of_emod_four_eq_three (by omega), one_mul]
  · rw [oddGaussSign_of_emod_four_eq_three h3, oddGaussSign_of_emod_four_eq_one (by omega), mul_one]

/-- Negation identity for odd $d \in \mathbb{Z}$: $\varepsilon(-d) = i\,\varepsilon(d)^{-1}$. -/
theorem oddGaussSign_neg {d : ℤ} (hd : Odd d) : oddGaussSign (-d) = I * (oddGaussSign d)⁻¹ := by
  rw [← oddGaussSign_mul_neg hd, mul_comm (oddGaussSign d),
    mul_inv_cancel_right₀ (oddGaussSign_ne_zero hd)]

/-- Multiplicative law for `GaussSum.oddGaussSign` on odd integers $d_1, d_2 \in \mathbb{Z}$:
$\varepsilon(d_1 d_2) =
(-1)^{\left|\frac{d_1 - 1}{2}\frac{d_2 - 1}{2}\right|} \varepsilon(d_1)\,\varepsilon(d_2)$. -/
theorem oddGaussSign_mul_odd {d₁ d₂ : ℤ} (hd₁ : Odd d₁) (hd₂ : Odd d₂) :
    oddGaussSign (d₁ * d₂) =
      ((-1 : ℂ) ^ (((d₁ - 1) / 2 * ((d₂ - 1) / 2)).natAbs)) *
        oddGaussSign d₁ * oddGaussSign d₂ := by
  have h1 (r : ℤ) : (2 * (r + r) + 1) % 4 = 1 := by omega
  have h3 (r : ℤ) : (2 * (2 * r + 1) + 1) % 4 = 3 := by omega
  obtain ⟨k₁, rfl⟩ := hd₁; obtain ⟨k₂, rfl⟩ := hd₂
  rw [show (2 * k₁ + 1 - 1) / 2 = k₁ by omega, show (2 * k₂ + 1 - 1) / 2 = k₂ by omega]
  rcases Int.even_or_odd k₁ with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases Int.even_or_odd k₂ with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [Even.neg_one_pow (Int.natAbs_even.mpr ⟨(r + r) * s, by ring⟩),
      oddGaussSign_of_emod_four_eq_one (h1 r), oddGaussSign_of_emod_four_eq_one (h1 s),
      oddGaussSign_of_emod_four_eq_one (by rw [Int.mul_emod, h1 r, h1 s]; rfl)]; ring
  · rw [Even.neg_one_pow (Int.natAbs_even.mpr ⟨r * (2 * s + 1), by ring⟩),
      oddGaussSign_of_emod_four_eq_one (h1 r), oddGaussSign_of_emod_four_eq_three (h3 s),
      oddGaussSign_of_emod_four_eq_three (by rw [Int.mul_emod, h1 r, h3 s]; rfl)]; ring
  · rw [Even.neg_one_pow (Int.natAbs_even.mpr ⟨(2 * r + 1) * s, by ring⟩),
      oddGaussSign_of_emod_four_eq_three (h3 r), oddGaussSign_of_emod_four_eq_one (h1 s),
      oddGaussSign_of_emod_four_eq_three (by rw [Int.mul_emod, h3 r, h1 s]; rfl)]; ring
  · rw [Odd.neg_one_pow (Int.natAbs_odd.mpr ⟨2 * r * s + r + s, by ring⟩),
      oddGaussSign_of_emod_four_eq_three (h3 r), oddGaussSign_of_emod_four_eq_three (h3 s),
      oddGaussSign_of_emod_four_eq_one (by rw [Int.mul_emod, h3 r, h3 s]; rfl)]
    ring_nf; rw [I_sq]; ring

/-- Inverse-product identity
$\varepsilon(d_1 d_2)^{-1}\,\varepsilon(d_2) =
(-1)^{\left|\frac{d_1 - 1}{2}\frac{d_2 - 1}{2}\right|} \varepsilon(d_1)^{-1}$ for odd integers
$d_1, d_2 \in \mathbb{Z}$. -/
theorem oddGaussSign_mul_inv_of_pos_right {d₁ d₂ : ℤ} (hd₁ : Odd d₁) (hd₂ : Odd d₂) :
    (oddGaussSign (d₁ * d₂))⁻¹ * oddGaussSign d₂ =
      ((-1 : ℂ) ^ (((d₁ - 1) / 2 * ((d₂ - 1) / 2)).natAbs)) * (oddGaussSign d₁)⁻¹ := by
  have hne1 := oddGaussSign_ne_zero hd₁
  have hne12 := oddGaussSign_ne_zero (hd₁.mul hd₂)
  have hsq : ((-1 : ℂ) ^ (((d₁ - 1) / 2 * ((d₂ - 1) / 2)).natAbs)) *
      ((-1 : ℂ) ^ (((d₁ - 1) / 2 * ((d₂ - 1) / 2)).natAbs)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  apply mul_left_cancel₀ hne12
  rw [← mul_assoc, mul_inv_cancel₀ hne12, one_mul, oddGaussSign_mul_odd hd₁ hd₂]
  linear_combination
    -oddGaussSign d₂ * ((-1 : ℂ) ^ (((d₁ - 1) / 2 * ((d₂ - 1) / 2)).natAbs)) ^ 2 *
      mul_inv_cancel₀ hne1 - oddGaussSign d₂ * hsq

/-- Common-factor scaling for `GaussSum.genQuadGaussSum`: for every positive integer $g > 0$ and all
$a, b, c \in \mathbb{Z}$, $G(g a, g b, g c) = g\,G(a, b, c)$. -/
theorem genQuadGaussSum_mul_all {g : ℕ} (hg : 0 < g) (a b c : ℤ) :
    genQuadGaussSum ((g : ℤ) * a) ((g : ℤ) * b) ((g : ℤ) * c) =
      (g : ℂ) * genQuadGaussSum a b c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hc0 : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [genQuadGaussSum, show ((g : ℤ) * c).natAbs = c.natAbs * g by
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm],
    Finset.sum_range_mul_eq_sum_sum _ c.natAbs g, sum_comm]
  have hterm : ∀ y ∈ range c.natAbs, ∀ z ∈ range g,
      exp (2 * π * I * ((((g : ℤ) * a * ((c.natAbs * z + y : ℕ) : ℤ) ^ 2 +
        (g : ℤ) * b * ((c.natAbs * z + y : ℕ) : ℤ) : ℤ) : ℂ)) / (((g : ℤ) * c : ℤ) : ℂ)) =
      exp (2 * π * I * ((a * (y : ℤ) ^ 2 + b * (y : ℤ) : ℤ) : ℂ) / (c : ℂ)) := by
    intro y _ z _
    have hexp : 2 * π * I * ((((g : ℤ) * a * ((c.natAbs * z + y : ℕ) : ℤ) ^ 2 +
          (g : ℤ) * b * ((c.natAbs * z + y : ℕ) : ℤ) : ℤ) : ℂ)) / (((g : ℤ) * c : ℤ) : ℂ) =
        2 * π * I * ((a * (y : ℤ) ^ 2 + b * (y : ℤ) : ℤ) : ℂ) / (c : ℂ) +
          ((((if 0 ≤ c then 1 else -1) *
            (2 * a * (y : ℤ) * (z : ℤ) + a * (c.natAbs : ℤ) * (z : ℤ) ^ 2 +
              b * (z : ℤ)) : ℤ) : ℂ) * (2 * π * I)) := by
      rcases le_or_gt 0 c with hc_nn | hc_neg
      · rw [ite_eq_left hc_nn]; push_cast [Int.natAbs_of_nonneg hc_nn]; field_simp; ring
      · rw [ite_eq_right (not_le.mpr hc_neg)]
        push_cast [Int.ofNat_natAbs_of_nonpos hc_neg.le]; field_simp; ring
    rw [hexp, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [sum_congr rfl fun y hy ↦ sum_congr rfl fun z hz ↦ hterm y hy z hz]
  simp [genQuadGaussSum, sum_const, mul_sum]

/-- Periodicity of `GaussSum.genQuadGaussSum` in the quadratic and linear coefficients mod $c$. -/
theorem genQuadGaussSum_congr_coeffs {a₁ a₂ b₁ b₂ c : ℤ} (ha : a₁ ≡ a₂ [ZMOD c])
    (hb : b₁ ≡ b₂ [ZMOD c]) :
    genQuadGaussSum a₁ b₁ c = genQuadGaussSum a₂ b₂ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨qa, hqa⟩ := ha.symm.dvd; obtain ⟨qb, hqb⟩ := hb.symm.dvd
  rw [show a₁ = a₂ + qa * c by linarith, show b₁ = b₂ + qb * c by linarith,
    genQuadGaussSum, genQuadGaussSum]
  refine sum_congr rfl fun n _ ↦ ?_
  have hc0 : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [show 2 * π * I * ((((a₂ + qa * c) * (n : ℤ) ^ 2 +
        (b₂ + qb * c) * (n : ℤ) : ℤ) : ℂ)) / (c : ℂ) =
      2 * π * I * ((a₂ * (n : ℤ) ^ 2 + b₂ * (n : ℤ) : ℤ) : ℂ) / (c : ℂ) +
        ((qa * (n : ℤ) ^ 2 + qb * (n : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; field_simp; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Sum representation of $G(a, b, q)$ over `ZMod q` for nonzero $q \in \mathbb{N}$. -/
theorem genQuadGaussSum_natCast_eq_sum_zmod (a b : ℤ) (q : ℕ) [NeZero q] :
    genQuadGaussSum a b (q : ℤ) =
      ∑ x : ZMod q, ZMod.stdAddChar ((a : ZMod q) * x ^ 2 + (b : ZMod q) * x) := by
  rw [genQuadGaussSum, Int.natAbs_natCast, Int.cast_natCast, ← ZMod.sum_val_eq_sum_range
    (fun n ↦ exp (2 * π * I * ((a * (n : ℤ) ^ 2 + b * (n : ℤ) : ℤ) : ℂ) / (q : ℂ)))]
  exact Fintype.sum_congr _ _ fun x ↦ by
    rw [show (a : ZMod q) * x ^ 2 + (b : ZMod q) * x =
      ((a * (x.val : ℤ) ^ 2 + b * (x.val : ℤ) : ℤ) : ZMod q) by simp, ZMod.stdAddChar_coe]

/-- Negating the linear coefficient leaves $G(a, b, c)$ invariant: $G(a, -b, c) = G(a, b, c)$. -/
@[simp, grind =]
theorem genQuadGaussSum_neg_mid (a b c : ℤ) : genQuadGaussSum a (-b) c = genQuadGaussSum a b c := by
  have hnat (a' b' : ℤ) (q : ℕ) : genQuadGaussSum a' (-b') q = genQuadGaussSum a' b' q := by
    rcases eq_zero_or_neZero q with rfl | _
    · simp
    rw [genQuadGaussSum_natCast_eq_sum_zmod, genQuadGaussSum_natCast_eq_sum_zmod,
      ← Equiv.sum_comp (Equiv.neg (ZMod q))]
    exact Fintype.sum_congr _ _ fun x ↦ by congr 1; simp only [Equiv.neg_apply, Int.cast_neg]; ring
  rcases Int.natAbs_eq c with hc | hc <;> rw [hc]
  · exact hnat a b c.natAbs
  · rw [genQuadGaussSum_neg_right, genQuadGaussSum_neg_right, neg_neg]; exact (hnat (-a) b _).symm

private lemma genQuadGaussSum_shift_mul {a b : ℤ} {q : ℕ} [NeZero q] (m₀ : ZMod q)
    (h2 : (a : ZMod q) * (2 * m₀) = 0) (hsq : (a : ZMod q) * m₀ ^ 2 = 0) :
    genQuadGaussSum a b (q : ℤ) =
      ZMod.stdAddChar ((b : ZMod q) * m₀) * genQuadGaussSum a b (q : ℤ) := by
  rw [genQuadGaussSum_natCast_eq_sum_zmod, mul_sum, ← Equiv.sum_comp (Equiv.addRight m₀)]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  have hpoly : (a : ZMod q) * (x + m₀) ^ 2 + (b : ZMod q) * (x + m₀) =
      (b : ZMod q) * m₀ + ((a : ZMod q) * x ^ 2 + (b : ZMod q) * x) := by
    linear_combination x * h2 + hsq
  simp only [Equiv.coe_addRight, hpoly, AddChar.map_add_eq_mul]

/-- Vanishing of `GaussSum.genQuadGaussSum` when $\gcd(|a|, |c|) \nmid b$: if $c \ne 0$ and
$\gcd(|a|, |c|)$ does not divide $b$, then $G(a, b, c) = 0$. -/
theorem genQuadGaussSum_eq_zero_of_not_dvd {a b c : ℤ} (hc : c ≠ 0)
    (hndvd : ¬ ((Nat.gcd a.natAbs c.natAbs : ℤ) ∣ b)) :
    genQuadGaussSum a b c = 0 := by
  suffices hpos : ∀ (a' b' : ℤ) (q : ℕ), 0 < q →
      ¬ ((Nat.gcd a'.natAbs q : ℤ) ∣ b') → genQuadGaussSum a' b' (q : ℤ) = 0 by
    rcases Int.natAbs_eq c with h | h <;> rw [h]
    · exact hpos a b c.natAbs (Int.natAbs_pos.mpr hc) hndvd
    · rw [genQuadGaussSum_neg_right]
      exact hpos (-a) (-b) c.natAbs (Int.natAbs_pos.mpr hc)
        (by simpa [Int.natAbs_neg, dvd_neg] using hndvd)
  intro a' b' q hq hnd
  have : NeZero q := ⟨hq.ne'⟩
  set g : ℕ := Nat.gcd a'.natAbs q; set m₀ : ℕ := q / g
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right a'.natAbs q
  have hgm₀ : g * m₀ = q := Nat.mul_div_cancel' hg_dvd_q
  obtain ⟨k, hk⟩ : (g : ℤ) ∣ a' :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a'.natAbs q)).trans Int.natAbs_dvd_self
  have ham₀ : (a' : ZMod q) * (m₀ : ZMod q) = 0 := by
    rw [show (a' : ZMod q) * (m₀ : ZMod q) = ((a' * (m₀ : ℤ) : ℤ) : ZMod q) by push_cast; rfl,
      ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨k, by rw [hk, ← hgm₀]; push_cast; ring⟩
  have hshift := genQuadGaussSum_shift_mul (a := a') (b := b') (m₀ : ZMod q)
    (by linear_combination 2 * ham₀) (by linear_combination (m₀ : ZMod q) * ham₀)
  have hchar_ne : ZMod.stdAddChar ((b' : ZMod q) * (m₀ : ZMod q)) ≠ 1 := fun h1 ↦ by
    set w : ZMod q := (b' : ZMod q) * (m₀ : ZMod q)
    have hz : w = 0 := by
      by_contra hne
      have hprim := AddChar.sum_mulShift w (ZMod.isPrimitive_stdAddChar q)
      have hterm : ∀ z : ZMod q, ZMod.stdAddChar (z * w) = 1 := fun z ↦ by
        rw [← z.natCast_zmod_val, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, h1, one_pow]
      rw [ite_eq_right hne, Nat.cast_zero] at hprim; simp [hterm, ZMod.card, hq.ne'] at hprim
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by simpa [w] using hz : ((b' * (m₀ : ℤ) : ℤ) : ZMod q) = 0)
    have hm₀_pos : 0 < m₀ :=
      Nat.div_pos (Nat.le_of_dvd hq hg_dvd_q) (Nat.gcd_pos_of_pos_right _ hq)
    refine hnd ⟨t, mul_right_cancel₀ (Nat.cast_ne_zero.mpr hm₀_pos.ne') ?_⟩
    calc b' * (m₀ : ℤ) = (q : ℤ) * t := ht
      _ = (g : ℤ) * t * (m₀ : ℤ) := by push_cast [← hgm₀]; ring
  exact (mul_eq_zero.mp (show (1 - ZMod.stdAddChar ((b' : ZMod q) * (m₀ : ZMod q))) *
    genQuadGaussSum a' b' (q : ℤ) = 0 by linear_combination hshift)).resolve_left
    (sub_ne_zero.mpr hchar_ne.symm)

/-- Common-divisor reduction of `GaussSum.genQuadGaussSum`: for $c \ne 0$ and
$g = \gcd(|a|, |c|)$, $G(a, b, c) = g\,G(a / g, b / g, c / g)$ if $g \mid b$ and $0$ otherwise. -/
theorem genQuadGaussSum_gcd_reduction {a b c : ℤ} (hc : c ≠ 0) :
    genQuadGaussSum a b c =
      if ((Nat.gcd a.natAbs c.natAbs : ℤ) ∣ b) then
        (Nat.gcd a.natAbs c.natAbs : ℂ) *
          genQuadGaussSum (a / (Nat.gcd a.natAbs c.natAbs : ℤ))
            (b / (Nat.gcd a.natAbs c.natAbs : ℤ))
            (c / (Nat.gcd a.natAbs c.natAbs : ℤ))
      else 0 := by
  set g : ℕ := Nat.gcd a.natAbs c.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.natAbs (Int.natAbs_pos.mpr hc)
  split_ifs with hdvd
  · have ha_dvd : (g : ℤ) ∣ a :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a.natAbs c.natAbs)).trans Int.natAbs_dvd_self
    have hc_dvd : (g : ℤ) ∣ c :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a.natAbs c.natAbs)).trans Int.natAbs_dvd_self
    conv_lhs =>
      rw [← Int.mul_ediv_cancel' ha_dvd, ← Int.mul_ediv_cancel' hdvd, ← Int.mul_ediv_cancel' hc_dvd]
    exact genQuadGaussSum_mul_all hg_pos _ _ _
  · exact genQuadGaussSum_eq_zero_of_not_dvd hc hdvd

/-- Vanishing of `GaussSum.genQuadGaussSum` at doubly-even modulus and odd linear coefficient: if
$c \ne 0$, $4 \mid c$, and $b$ is odd, then $G(a, b, c) = 0$. -/
theorem genQuadGaussSum_eq_zero_of_four_dvd_of_odd {a b c : ℤ} (hc : c ≠ 0) (hc4 : 4 ∣ c)
    (hb : Odd b) : genQuadGaussSum a b c = 0 := by
  suffices hpos : ∀ (a' b' : ℤ) (q : ℕ), 0 < q → 4 ∣ q →
      Odd b' → genQuadGaussSum a' b' (q : ℤ) = 0 by
    have hq4 : 4 ∣ c.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hc4)
    rcases Int.natAbs_eq c with h | h <;> rw [h]
    · exact hpos a b c.natAbs (Int.natAbs_pos.mpr hc) hq4 hb
    · rw [genQuadGaussSum_neg_right]
      exact hpos (-a) (-b) c.natAbs (Int.natAbs_pos.mpr hc) hq4 hb.neg
  intro a' b' q hq hq4 hb'; rcases hq4 with ⟨m, rfl⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : NeZero (4 * m) := ⟨hq.ne'⟩
  have hshift := genQuadGaussSum_shift_mul (a := a') (b := b') ((2 * m : ℕ) : ZMod (4 * m))
    (by rw [show 2 * ((2 * m : ℕ) : ZMod (4 * m)) = ((4 * m : ℕ) : ZMod (4 * m)) by push_cast; ring,
      ZMod.natCast_self, mul_zero])
    (by rw [← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr ⟨m, by ring⟩, mul_zero])
  obtain ⟨kb, hkb⟩ := hb'
  rw [show (b' : ZMod (4 * m)) * ((2 * m : ℕ) : ZMod (4 * m)) =
      ((b' * ((2 * m : ℕ) : ℤ) : ℤ) : ZMod (4 * m)) by push_cast; rfl, ZMod.stdAddChar_coe,
    show 2 * π * I * ((b' * ((2 * m : ℕ) : ℤ) : ℤ) : ℂ) / ((4 * m : ℕ) : ℂ) =
      π * I + (kb : ℂ) * (2 * π * I) by rw [hkb]; push_cast; field_simp; ring,
    exp_add, exp_pi_mul_I, exp_int_mul_two_pi_mul_I, mul_one] at hshift
  linear_combination (1 / 2 : ℂ) * hshift

/-- Chinese Remainder Theorem twisted multiplicativity of `GaussSum.genQuadGaussSum` on coprime
natural moduli: if $\gcd(c_1, c_2) = 1$, then
$G(a, b, c_1 c_2) = G(a c_2, b, c_1)\,G(a c_1, b, c_2)$. -/
theorem genQuadGaussSum_mul_right_nat (a b : ℤ) {c₁ c₂ : ℕ} (hcop : Nat.Coprime c₁ c₂) :
    genQuadGaussSum a b ((c₁ * c₂ : ℕ) : ℤ) =
      genQuadGaussSum (a * (c₂ : ℤ)) b (c₁ : ℤ) * genQuadGaussSum (a * (c₁ : ℤ)) b (c₂ : ℤ) := by
  rcases eq_zero_or_neZero c₁ with rfl | hc₁
  · simp
  rcases eq_zero_or_neZero c₂ with rfl | hc₂
  · simp
  have : NeZero (c₁ * c₂) := inferInstance
  rw [genQuadGaussSum_natCast_eq_sum_zmod, genQuadGaussSum_natCast_eq_sum_zmod,
    genQuadGaussSum_natCast_eq_sum_zmod,
    ← (Equiv.ofBijective (ZMod.crtCrossMap c₁ c₂) (ZMod.bijective_crtCrossMap hcop)).sum_comp,
    Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun x₁ _ ↦ sum_congr rfl fun x₂ _ ↦ ?_
  obtain ⟨p, hp⟩ := (ZMod.bijective_crtCrossMap hcop).2
    ((a : ZMod (c₁ * c₂)) * ZMod.crtCrossMap c₁ c₂ (x₁, x₂) ^ 2 +
      (b : ZMod (c₁ * c₂)) * ZMod.crtCrossMap c₁ c₂ (x₁, x₂))
  have hp_eq : p = (((a * (c₂ : ℤ) : ℤ) : ZMod c₁) * x₁ ^ 2 + (b : ZMod c₁) * x₁,
      ((a * (c₁ : ℤ) : ℤ) : ZMod c₂) * x₂ ^ 2 + (b : ZMod c₂) * x₂) := Prod.ext
    (((ZMod.isUnit_iff_coprime c₂ c₁).mpr hcop.symm).mul_left_cancel <| by
      have h₁ := congrArg (ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁)) hp
      rw [ZMod.castHom_fst_crtCrossMap, map_add, map_mul, map_mul, map_pow, map_intCast,
        map_intCast, ZMod.castHom_fst_crtCrossMap] at h₁
      exact h₁.trans (by push_cast; ring))
    (((ZMod.isUnit_iff_coprime c₁ c₂).mpr hcop).mul_left_cancel <| by
      have h₂ := congrArg (ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂)) hp
      rw [ZMod.castHom_snd_crtCrossMap, map_add, map_mul, map_mul, map_pow, map_intCast,
        map_intCast, ZMod.castHom_snd_crtCrossMap] at h₂
      exact h₂.trans (by push_cast; ring))
  simp only [Equiv.ofBijective_apply, ← hp, hp_eq, ZMod.stdAddChar_crtCrossMap]

/-- Signed Chinese Remainder twisted multiplicativity of `GaussSum.genQuadGaussSum`: for
$c, d \in \mathbb{Z}$ with $\gcd(|c|, |d|) = 1$ and $0 \le c \lor 0 \le d$,
$G(a, b, c d) = G(a c, b, d)\,G(a d, b, c)$. -/
theorem genQuadGaussSum_mul_right (a b : ℤ) {c d : ℤ} (hcop : Nat.Coprime c.natAbs d.natAbs)
    (hsign : 0 ≤ c ∨ 0 ≤ d) :
    genQuadGaussSum a b (c * d) =
      genQuadGaussSum (a * c) b d * genQuadGaussSum (a * d) b c := by
  have haux : ∀ {x y : ℤ}, Nat.Coprime x.natAbs y.natAbs → 0 ≤ x →
      genQuadGaussSum a b (x * y) =
        genQuadGaussSum (a * x) b y * genQuadGaussSum (a * y) b x := by
    intro x y hxy hx_nn
    have hx_eq : x = (x.natAbs : ℤ) := (Int.natAbs_of_nonneg hx_nn).symm
    rcases Int.natAbs_eq y with hy_eq | hy_eq
    · rw [hx_eq, hy_eq, ← Nat.cast_mul, genQuadGaussSum_mul_right_nat a b hxy, mul_comm]
    · rw [hx_eq, hy_eq, mul_neg, genQuadGaussSum_neg_right, genQuadGaussSum_neg_right,
        ← Nat.cast_mul, genQuadGaussSum_mul_right_nat (-a) (-b) hxy,
        genQuadGaussSum_neg_mid (-a * (x.natAbs : ℤ)) b (y.natAbs : ℤ),
        genQuadGaussSum_neg_mid (-a * (y.natAbs : ℤ)) b (x.natAbs : ℤ),
        genQuadGaussSum_neg_mid (-(a * (x.natAbs : ℤ))) b (y.natAbs : ℤ),
        show -a * (x.natAbs : ℤ) = -(a * (x.natAbs : ℤ)) by ring,
        show -a * (y.natAbs : ℤ) = a * -(y.natAbs : ℤ) by ring, mul_comm]
  rcases hsign with hc_nn | hd_nn
  · exact haux hcop hc_nn
  · rw [mul_comm c d, haux hcop.symm hd_nn, mul_comm]

private lemma oddGaussSign_natCast_eq_I_pow {m : ℕ} (hm : Odd m) :
    oddGaussSign (m : ℤ) = I ^ ((m - 1) / 2 % 2) := by
  obtain ⟨r, rfl⟩ := hm; rw [show (2 * r + 1 - 1) / 2 = r by omega]
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    [rw [oddGaussSign_of_emod_four_eq_one (by omega), hr, pow_zero];
     rw [oddGaussSign_of_emod_four_eq_three (by omega), hr, pow_one]]

private lemma quadGaussSum_step {a : ℤ} {L p d m M : ℕ} [NeZero p] (hm : m ≠ 0) (hd : 0 < d)
    (hM : M ≠ 0) (hL : L = m * d) (hLm : p ∣ L) (hdenom : d ^ 2 * M = L * p)
    (hdiv : ∀ y : ℕ, ((2 * a * (y : ℤ) : ℤ) : ZMod p) = 0 ↔ d ∣ y) :
    ZMod.quadGaussSum a (L * p) = (p : ℂ) * ∑ w ∈ range m,
      exp (2 * π * I * (a : ℂ) * (w : ℂ) ^ 2 / (M : ℂ)) := by
  obtain ⟨qL, hqL⟩ := hLm
  rw [ZMod.quadGaussSum_def, Finset.sum_range_mul_eq_sum_sum _ L p, sum_comm]
  have hinner : ∀ y ∈ range L,
      (∑ z ∈ range p,
        exp (2 * π * I * (a : ℂ) * ((L * z + y : ℕ) : ℂ) ^ 2 / ((L * p : ℕ) : ℂ))) =
      if d ∣ y then (p : ℂ) * exp (2 * π * I * (a : ℂ) * (y : ℂ) ^ 2 / ((L * p : ℕ) : ℂ))
      else 0 := by
    intro y _
    have hfactor : ∀ z ∈ range p,
        exp (2 * π * I * (a : ℂ) * ((L * z + y : ℕ) : ℂ) ^ 2 / ((L * p : ℕ) : ℂ)) =
        exp (2 * π * I * (a : ℂ) * (y : ℂ) ^ 2 / ((L * p : ℕ) : ℂ)) *
          ZMod.stdAddChar ((z : ZMod p) * ((2 * a * (y : ℤ) : ℤ) : ZMod p)) := by
      intro z _
      rw [show (z : ZMod p) * ((2 * a * (y : ℤ) : ℤ) : ZMod p) =
          (((z : ℤ) * (2 * a * (y : ℤ)) : ℤ) : ZMod p) by push_cast; rfl,
        ZMod.stdAddChar_coe, ← exp_add,
        ← mul_one (exp (2 * π * I * (a : ℂ) * ((L * z + y : ℕ) : ℂ) ^ 2 / ((L * p : ℕ) : ℂ))),
        ← exp_int_mul_two_pi_mul_I (-(a * (qL : ℤ) * (z : ℤ) ^ 2)), ← exp_add]; congr 1
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      have hqLC : (qL : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦
        mul_ne_zero hm hd.ne' (hL ▸ (by rw [hqL, h0, mul_zero] : L = 0))
      rw [hqL]; push_cast; field_simp; ring
    rw [sum_congr rfl hfactor, ← mul_sum,
      ← ZMod.sum_val_eq_sum_range (fun z : ℕ ↦
        ZMod.stdAddChar ((z : ZMod p) * ((2 * a * (y : ℤ) : ℤ) : ZMod p)))]
    simp_rw [ZMod.natCast_zmod_val]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases hy : d ∣ y
    · rw [ite_eq_left ((hdiv y).mpr hy), ite_eq_left hy, mul_comm]
    · rw [ite_eq_right (mt (hdiv y).mp hy), ite_eq_right hy, Nat.cast_zero, mul_zero]
  rw [sum_congr rfl hinner, sum_congr (congrArg range hL) fun _ _ ↦ rfl,
    mul_comm m d, Finset.sum_range_mul_eq_sum_sum _ d m]
  have houter : ∀ w ∈ range m,
      (∑ r ∈ range d, if d ∣ d * w + r then
        (p : ℂ) * exp (2 * π * I * (a : ℂ) * ((d * w + r : ℕ) : ℂ) ^ 2 / ((L * p : ℕ) : ℂ))
        else 0) = (p : ℂ) * exp (2 * π * I * (a : ℂ) * (w : ℂ) ^ 2 / (M : ℂ)) := fun w _ ↦ by
    rw [sum_eq_single 0 (fun r hr hr0 ↦ ite_eq_right fun h ↦ absurd
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) ((Nat.dvd_add_right (dvd_mul_right d w)).mp h))
      (not_le.mpr (mem_range.mp hr))) (fun h0 ↦ absurd (mem_range.mpr hd) h0)]
    simp only [add_zero, dvd_mul_right, ↓reduceIte]; congr 2
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    rw [← hdenom]; push_cast; field_simp
  rw [sum_congr rfl houter, ← mul_sum]

private lemma quadGaussSum_prime_sq_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (ha : Nat.Coprime a.natAbs p) {m : ℕ} (hm : m ≠ 0) :
    ZMod.quadGaussSum a (p ^ 2 * m) = (p : ℂ) * ZMod.quadGaussSum a m := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [show p ^ 2 * m = (m * p) * p by ring,
    quadGaussSum_step hm hp.pos hm rfl (dvd_mul_left p m) (by ring) fun y ↦ by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h2_cop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)
      refine ⟨fun hdvd ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨2 * a * (q : ℤ), by rw [hq]; push_cast; ring⟩⟩
      have hdvd_nat : p ∣ 2 * (a.natAbs * y) := by
        simpa [Int.natAbs_mul, mul_assoc] using Int.natCast_dvd.mp hdvd
      exact ha.symm.dvd_of_dvd_mul_left (h2_cop.symm.dvd_of_dvd_mul_left hdvd_nat),
    ← ZMod.quadGaussSum_def]

private lemma jacobiSym_mul_quadGaussSum_one {p k : ℕ} (hp : Odd p) (hk : Odd k)
    (hcop : Nat.Coprime p k) :
    ((jacobiSym (k : ℤ) p : ℂ) * ZMod.quadGaussSum 1 p) *
      ((jacobiSym (p : ℤ) k : ℂ) * ZMod.quadGaussSum 1 k) = ZMod.quadGaussSum 1 (p * k) := by
  have hqr : (jacobiSym (k : ℤ) p : ℂ) * (jacobiSym (p : ℤ) k : ℂ) =
      (-1 : ℂ) ^ (p / 2 * (k / 2)) := by
    exact_mod_cast (by
      rw [jacobiSym.quadratic_reciprocity hk hp, mul_assoc, ← sq,
        jacobiSym.sq_one (by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hcop.gcd_eq_one),
        mul_one, mul_comm (k / 2)] :
      jacobiSym (k : ℤ) p * jacobiSym (p : ℤ) k = (-1 : ℤ) ^ (p / 2 * (k / 2)))
  have heps := oddGaussSign_mul_odd ((Int.odd_natCast p).mpr hp) ((Int.odd_natCast k).mpr hk)
  have hdiv_eq : (((p : ℤ) - 1) / 2 * (((k : ℤ) - 1) / 2)).natAbs = p / 2 * (k / 2) := by
    rcases hp with ⟨r, hr⟩; rcases hk with ⟨s, hs⟩
    rw [show ((p : ℤ) - 1) / 2 = (r : ℤ) by omega, show ((k : ℤ) - 1) / 2 = (s : ℤ) by omega,
      ← Nat.cast_mul, Int.natAbs_natCast]; congr 1 <;> omega
  rw [← Nat.cast_mul, oddGaussSign_natCast_eq_I_pow (hp.mul hk),
    oddGaussSign_natCast_eq_I_pow hp, oddGaussSign_natCast_eq_I_pow hk, hdiv_eq] at heps
  rw [ZMod.quadGaussSum_one_of_odd_eq_I_pow hp, ZMod.quadGaussSum_one_of_odd_eq_I_pow hk,
    ZMod.quadGaussSum_one_of_odd_eq_I_pow (hp.mul hk),
    show (Real.sqrt (p * k : ℕ) : ℂ) = (Real.sqrt p : ℂ) * (Real.sqrt k : ℂ) by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity), ofReal_mul], heps]
  linear_combination (Real.sqrt p : ℂ) * (Real.sqrt k : ℂ) *
    I ^ ((p - 1) / 2 % 2) * I ^ ((k - 1) / 2 % 2) * hqr

/-- Kronecker-symbol evaluation of $G(a, 0, c)$ for positive odd $c$ and $\gcd(|a|, c) = 1$:
$G(a, 0, c) = \varepsilon(c)\sqrt{c}\left(\frac{a}{c}\right)$. -/
theorem genQuadGaussSum_zero_linear_of_odd {a : ℤ} {c : ℕ} (hc : Odd c)
    (ha : Nat.Coprime a.natAbs c) :
    genQuadGaussSum a 0 (c : ℤ) =
      oddGaussSign (c : ℤ) * (Real.sqrt c : ℂ) * (TauCeti.kroneckerSym a (c : ℤ) : ℂ) := by
  suffices hjac : ∀ (c' : ℕ), Odd c' → ∀ (a' : ℤ), Nat.Coprime a'.natAbs c' →
      genQuadGaussSum a' 0 (c' : ℤ) = (jacobiSym a' c' : ℂ) * ZMod.quadGaussSum 1 c' by
    rw [hjac c hc a ha, ZMod.quadGaussSum_one_of_odd_eq_I_pow hc,
      ← oddGaussSign_natCast_eq_I_pow hc, TauCeti.kroneckerSym_eq_jacobiSym a hc]; ring
  intro c'
  induction c' using Nat.recOnPosPrimePosCoprime with
  | zero => intro hc'; exact absurd rfl hc'.pos.ne'
  | one => simp
  | prime_pow p e hp he =>
    intro hc' a' ha'
    have hp_odd : Odd p := hp.odd_of_ne_two fun h2 ↦ by
      subst h2; exact Nat.not_odd_iff_even.mpr (even_two_mul (2 ^ (e - 1)))
        (by rwa [show 2 * 2 ^ (e - 1) = 2 ^ e by rw [← pow_succ', Nat.sub_add_cancel he]])
    have hp2 : p ≠ 2 := by obtain ⟨k, hk⟩ := hp_odd; omega
    have ha'_p : Nat.Coprime a'.natAbs p :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self p he.ne') ha'
    clear hc' ha' he
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      rcases e with _ | _ | e
      · simp
      · have : Fact p.Prime := ⟨hp⟩
        have hap : (a' : ZMod p) ≠ 0 := fun h0 ↦
          hp.not_dvd_one (ha'_p.gcd_eq_one ▸ Nat.dvd_gcd
            (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a' p).mp h0)) (dvd_refl p))
        rw [pow_one, genQuadGaussSum_zero_linear_natCast, ZMod.quadGaussSum_prime hp2 hap,
          ZMod.quadGaussSum_prime hp2 (by simp : ((1 : ℤ) : ZMod p) ≠ 0),
          legendreSym.at_one, Int.cast_one, one_mul, jacobiSym.legendreSym.to_jacobiSym, mul_assoc]
      · have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
        have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
        have ih_e := ih e (by omega)
        rw [genQuadGaussSum_zero_linear_natCast] at ih_e ⊢
        rw [show p ^ (e + 2) = p ^ 2 * p ^ e by ring,
          quadGaussSum_prime_sq_mul hp hp2 ha'_p (pow_ne_zero e hp.ne_zero),
          quadGaussSum_prime_sq_mul (a := 1) hp hp2 (Nat.coprime_one_left p)
            (pow_ne_zero e hp.ne_zero),
          ih_e, jacobiSym.mul_right, jacobiSym.pow_right a' p 2,
          show jacobiSym a' p ^ 2 = 1 from
            jacobiSym.sq_one (by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using ha'_p.gcd_eq_one)]
        push_cast; ring
  | coprime m n hm hn hcop ihm ihn =>
    intro hmn a' ha'
    have hm_odd : Odd m := (Nat.odd_mul.mp hmn).1; have hn_odd : Odd n := (Nat.odd_mul.mp hmn).2
    have : NeZero m := ⟨(Nat.zero_lt_of_lt hm).ne'⟩; have : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
    rw [genQuadGaussSum_mul_right_nat a' 0 hcop,
      ihm hm_odd _ (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact
        (ha'.coprime_dvd_right (dvd_mul_right m n)).mul_left hcop.symm),
      ihn hn_odd _ (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact
        (ha'.coprime_dvd_right (dvd_mul_left n m)).mul_left hcop),
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_right]
    push_cast; linear_combination (jacobiSym a' m : ℂ) * (jacobiSym a' n : ℂ) *
      jacobiSym_mul_quadGaussSum_one hm_odd hn_odd hcop

/-- Vanishing of $G(a, 0, c)$ when $c \equiv 2 \pmod 4$ and $\gcd(|a|, c) = 1$. -/
theorem genQuadGaussSum_zero_linear_of_mod_four_eq_two {a : ℤ} {c : ℕ} (hc : c % 4 = 2)
    (ha : Nat.Coprime a.natAbs c) : genQuadGaussSum a 0 (c : ℤ) = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, c = 2 * (2 * r + 1) := ⟨c / 4, by omega⟩
  have ha_odd : Odd a := Int.natAbs_odd.mp (Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 (2 * r + 1)) ha))
  obtain ⟨k, hk⟩ := ha_odd.mul (⟨r, by push_cast; ring⟩ : Odd ((2 * r + 1 : ℕ) : ℤ))
  rw [genQuadGaussSum_mul_right_nat a 0 (Nat.coprime_two_left.mpr ⟨r, rfl⟩),
    show ((2 : ℕ) : ℤ) = 2 from rfl]
  convert zero_mul _
  rw [genQuadGaussSum_congr_coeffs (by rw [Int.ModEq]; omega : _ ≡ 1 [ZMOD 2]) Int.ModEq.rfl,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, genQuadGaussSum_zero_linear_natCast,
    ZMod.quadGaussSum_eq_sum_stdAddChar]
  trans ∑ x ∈ range 2, ZMod.stdAddChar (((1 : ℤ) : ZMod 2) * (x : ZMod 2) ^ 2)
  · simpa only [ZMod.natCast_zmod_val] using ZMod.sum_val_eq_sum_range (n := 2)
      (fun x ↦ ZMod.stdAddChar (((1 : ℤ) : ZMod 2) * (x : ZMod 2) ^ 2))
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Int.cast_one,
    one_mul, sq, mul_zero, mul_one, AddChar.map_zero_eq_one]
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe,
    show 2 * π * I * ((1 : ℤ) : ℂ) / (2 : ℕ) = π * I by push_cast; ring, exp_pi_mul_I,
    add_neg_cancel]

/-- For every odd integer $u \in \mathbb{Z}$, $\left(\frac{4}{u}\right) = 1$. -/
theorem kroneckerSym_four_left_odd {u : ℤ} (hu : Odd u) : TauCeti.kroneckerSym 4 u = 1 := by
  have hu_ne : u ≠ 0 := by rintro rfl; exact Int.not_odd_zero hu
  have hodd4 : (4 : ℤ).oddPart = 1 := by simpa using Int.oddPart_two_pow_mul_of_odd 2 odd_one
  rw [TauCeti.kroneckerSym_reciprocity_of_pos (by decide) hu_ne (Or.inl (by decide)),
    hodd4, sub_self, Int.zero_ediv, zero_mul, Int.natAbs_zero, pow_zero, one_mul,
    show (4 : ℤ) = 2 ^ 2 from rfl, TauCeti.kroneckerSym_pow_right u 2 2,
    TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
  obtain ⟨k, rfl⟩ := hu
  rw [ite_eq_right (by omega)]; split_ifs <;> norm_num

private lemma genQuadGaussSum_odd_four {u : ℤ} (hu : Odd u) :
    genQuadGaussSum u 0 4 = 2 * (1 + I) * (oddGaussSign u)⁻¹ := by
  have eval4 (k : ℕ) : genQuadGaussSum ((2 * k + 1 : ℕ) : ℤ) 0 4 = 2 * (1 + I ^ (2 * k + 1)) := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, genQuadGaussSum_zero_linear_natCast,
      ZMod.quadGaussSum_eq_sum_stdAddChar]
    trans ∑ x ∈ range 4,
        ZMod.stdAddChar ((((2 * k + 1 : ℕ) : ℤ) : ZMod 4) * (x : ZMod 4) ^ 2)
    · simpa only [ZMod.natCast_zmod_val] using ZMod.sum_val_eq_sum_range (n := 4)
        (fun x ↦ ZMod.stdAddChar ((((2 * k + 1 : ℕ) : ℤ) : ZMod 4) * (x : ZMod 4) ^ 2))
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, show (0 : ZMod 4) ^ 2 = 0 by decide, show (1 : ZMod 4) ^ 2 = 1 by decide,
      show (2 : ZMod 4) ^ 2 = 0 by decide, show (3 : ZMod 4) ^ 2 = 1 by decide,
      mul_zero, mul_one, AddChar.map_zero_eq_one]
    rw [ZMod.stdAddChar_coe, show 2 * π * I * (((2 * k + 1 : ℕ) : ℤ) : ℂ) / (4 : ℕ) =
      (2 * k + 1 : ℕ) * (π / 2 * I) by push_cast; ring, exp_natCast_mul, exp_pi_div_two_mul_I]; ring
  rcases odd_emod_four_eq_one_or_three hu with h1 | h3
  · rw [genQuadGaussSum_congr_coeffs (a₂ := (2 * 0 + 1 : ℕ)) (by rw [Int.ModEq]; omega)
      Int.ModEq.rfl, eval4 0, oddGaussSign_of_emod_four_eq_one h1]; simp
  · rw [genQuadGaussSum_congr_coeffs (a₂ := (2 * 1 + 1 : ℕ)) (by rw [Int.ModEq]; omega)
      Int.ModEq.rfl, eval4 1,
      show I ^ (2 * 1 + 1) = -I by rw [show 2 * 1 + 1 = 2 + 1 from rfl, pow_add, I_sq]; ring,
      oddGaussSign_of_emod_four_eq_three h3, inv_I]; ring_nf; rw [I_sq]; ring

private lemma genQuadGaussSum_odd_eight {u : ℤ} (hu : Odd u) :
    genQuadGaussSum u 0 8 =
      (1 + I) * (oddGaussSign u)⁻¹ * (Real.sqrt 8 : ℂ) * (TauCeti.kroneckerSym 2 u : ℂ) := by
  have eval8 (k : ℕ) : genQuadGaussSum ((2 * k + 1 : ℕ) : ℤ) 0 8 =
      2 * (Real.sqrt 2 : ℂ) * (1 + I) * I ^ k := by
    rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, genQuadGaussSum_zero_linear_natCast,
      ZMod.quadGaussSum_eq_sum_stdAddChar]
    trans ∑ x ∈ range 8,
        ZMod.stdAddChar ((((2 * k + 1 : ℕ) : ℤ) : ZMod 8) * (x : ZMod 8) ^ 2)
    · simpa only [ZMod.natCast_zmod_val] using ZMod.sum_val_eq_sum_range (n := 8)
        (fun x ↦ ZMod.stdAddChar ((((2 * k + 1 : ℕ) : ℤ) : ZMod 8) * (x : ZMod 8) ^ 2))
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, show (0 : ZMod 8) ^ 2 = 0 by decide, show (1 : ZMod 8) ^ 2 = 1 by decide,
      show (2 : ZMod 8) ^ 2 = 4 by decide, show (3 : ZMod 8) ^ 2 = 1 by decide,
      show (4 : ZMod 8) ^ 2 = 0 by decide, show (5 : ZMod 8) ^ 2 = 1 by decide,
      show (6 : ZMod 8) ^ 2 = 4 by decide, show (7 : ZMod 8) ^ 2 = 1 by decide,
      mul_zero, mul_one, AddChar.map_zero_eq_one,
      show (((2 * k + 1 : ℕ) : ℤ) : ZMod 8) * 4 = 4 by
        rw [show (((2 * k + 1 : ℕ) : ℤ) : ZMod 8) * 4 = ((8 * k + 4 : ℕ) : ZMod 8) by
          push_cast; ring, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]; rfl,
      show ZMod.stdAddChar (4 : ZMod 8) = -1 by
        rw [show (4 : ZMod 8) = ((4 : ℤ) : ZMod 8) by rfl, ZMod.stdAddChar_coe,
          show 2 * π * I * ((4 : ℤ) : ℂ) / (8 : ℕ) = π * I by push_cast; ring, exp_pi_mul_I]]
    rw [ZMod.stdAddChar_coe, show 2 * π * I * (((2 * k + 1 : ℕ) : ℤ) : ℂ) / (8 : ℕ) =
      (k : ℕ) * (π / 2 * I) + ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      exp_add, exp_natCast_mul, exp_pi_div_two_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  have hsqrt8 : (Real.sqrt 8 : ℂ) = 2 * (Real.sqrt 2 : ℂ) := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two, ofReal_mul, ofReal_ofNat]
  rw [TauCeti.kroneckerSym_two_left u, ZMod.χ₈_int_eq_if_mod_eight, hsqrt8]
  obtain ⟨k, hk⟩ := hu
  have hred (r : ℕ) (h : k % 4 = r) : genQuadGaussSum u 0 8 =
      2 * (Real.sqrt 2 : ℂ) * (1 + I) * I ^ r := by
    rw [genQuadGaussSum_congr_coeffs (show u ≡ ((2 * r + 1 : ℕ) : ℤ) [ZMOD 8] by
      rw [Int.ModEq]; omega) Int.ModEq.rfl, eval8 r]
  rw [ite_eq_right (by omega)]
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with hr | hr | hr | hr
  · rw [hred 0 hr, oddGaussSign_of_emod_four_eq_one (by omega), ite_eq_left (Or.inl (by omega))]
    simp; ring
  · rw [hred 1 hr, oddGaussSign_of_emod_four_eq_three (by omega), ite_eq_right (by omega)]
    simp only [pow_one, inv_I, Int.cast_neg, Int.cast_one]; ring
  · rw [hred 2 hr, oddGaussSign_of_emod_four_eq_one (by omega), ite_eq_right (by omega)]
    simp only [I_sq, inv_one, Int.cast_neg, Int.cast_one]; ring
  · rw [hred 3 hr, show I ^ 3 = -I by rw [show 3 = 2 + 1 from rfl, pow_add, I_sq, pow_one]; ring,
      oddGaussSign_of_emod_four_eq_three (by omega), ite_eq_left (Or.inr (by omega)), inv_I,
      Int.cast_one]; ring

private lemma genQuadGaussSum_odd_mul_sixteen {u : ℤ} (hu : Odd u) (k : ℕ) :
    genQuadGaussSum u 0 ((16 * k : ℕ) : ℤ) = 2 * genQuadGaussSum u 0 ((4 * k : ℕ) : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [genQuadGaussSum_zero_linear_natCast, genQuadGaussSum_zero_linear_natCast]
  have h4 : ZMod.quadGaussSum u (4 * k) =
      ((2 : ℕ) : ℂ) * ∑ w ∈ range (2 * k),
        exp (2 * π * I * (u : ℂ) * (w : ℂ) ^ 2 / ((4 * k : ℕ) : ℂ)) := by
    rw [show 4 * k = (2 * k) * 2 by ring]
    exact (quadGaussSum_step (a := u) (L := 2 * k) (p := 2) (d := 1) (m := 2 * k) (M := 4 * k)
      (by omega) zero_lt_one (by omega) (mul_one (2 * k)).symm (dvd_mul_right 2 k) (by ring)
      fun y ↦ ⟨fun _ ↦ one_dvd y, fun _ ↦ by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨u * (y : ℤ), by push_cast; ring⟩⟩).trans
      (by rw [show (2 * k) * 2 = 4 * k by ring])
  have h16 : ZMod.quadGaussSum u (16 * k) =
      ((4 : ℕ) : ℂ) * ∑ w ∈ range (2 * k),
        exp (2 * π * I * (u : ℂ) * (w : ℂ) ^ 2 / ((4 * k : ℕ) : ℂ)) := by
    rw [show 16 * k = (4 * k) * 4 by ring]
    exact quadGaussSum_step (a := u) (L := 4 * k) (p := 4) (d := 2) (m := 2 * k) (M := 4 * k)
      (by omega) zero_lt_two (by omega) (by ring) (dvd_mul_right 4 k) (by ring)
      fun y ↦ by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨u * (q : ℤ), by rw [hq]; push_cast; ring⟩⟩
        obtain ⟨ku, rfl⟩ := hu
        exact Int.natCast_dvd_natCast.mp ⟨q - ku * (y : ℤ), by push_cast at hq ⊢; linarith⟩
  rw [h16, h4]; push_cast; ring

private lemma genQuadGaussSum_odd_two_pow {u : ℤ} (hu : Odd u) {v : ℕ} (hv : 2 ≤ v) :
    genQuadGaussSum u 0 ((2 ^ v : ℕ) : ℤ) =
      (1 + I) * (oddGaussSign u)⁻¹ * (Real.sqrt (2 ^ v : ℕ) : ℂ) *
        (TauCeti.kroneckerSym ((2 ^ v : ℕ) : ℤ) u : ℂ) := by
  obtain ⟨d, rfl⟩ : ∃ d, v = d + 2 := ⟨v - 2, by omega⟩; clear hv
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d
    · rw [show ((2 ^ (0 + 2) : ℕ) : ℤ) = 4 from rfl, genQuadGaussSum_odd_four hu,
        kroneckerSym_four_left_odd hu, show (Real.sqrt (2 ^ (0 + 2) : ℕ) : ℂ) = 2 by
          rw [show ((2 ^ (0 + 2) : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
            ofReal_ofNat]]; push_cast; ring
    · rw [show ((2 ^ (0 + 1 + 2) : ℕ) : ℤ) = 8 from rfl,
        show ((2 ^ (0 + 1 + 2) : ℕ) : ℝ) = 8 by norm_num,
        show TauCeti.kroneckerSym 8 u = TauCeti.kroneckerSym 2 u by
          rw [show (8 : ℤ) = 4 * 2 from rfl,
            TauCeti.kroneckerSym_mul_left (by decide) two_ne_zero u,
            kroneckerSym_four_left_odd hu, one_mul]]
      exact genQuadGaussSum_odd_eight hu
    · rw [show 2 ^ (d + 1 + 1 + 2) = 16 * 2 ^ d by ring, genQuadGaussSum_odd_mul_sixteen hu (2 ^ d),
        show 4 * 2 ^ d = 2 ^ (d + 2) by ring, ih d (by omega),
        show (Real.sqrt (16 * 2 ^ d : ℕ) : ℂ) = 2 * (Real.sqrt (2 ^ (d + 2) : ℕ) : ℂ) by
          rw [show (16 * 2 ^ d : ℕ) = 4 * 2 ^ (d + 2) by ring, Nat.cast_mul,
            Real.sqrt_mul (by positivity), show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two, ofReal_mul, ofReal_ofNat],
        show TauCeti.kroneckerSym ((16 * 2 ^ d : ℕ) : ℤ) u =
            TauCeti.kroneckerSym ((2 ^ (d + 2) : ℕ) : ℤ) u by
          rw [show ((16 * 2 ^ d : ℕ) : ℤ) = 4 * ((2 ^ (d + 2) : ℕ) : ℤ) by push_cast; ring,
            TauCeti.kroneckerSym_mul_left (by decide) (by positivity) u,
            kroneckerSym_four_left_odd hu, one_mul]]; ring

/-- Kronecker-symbol evaluation of $G(a, 0, c)$ when $c > 0$, $c \equiv 0 \pmod 4$, and
$\gcd(|a|, c) = 1$: $G(a, 0, c) = (1 + i)\,\varepsilon(a)^{-1}\sqrt{c}\left(\frac{c}{a}\right)$. -/
theorem genQuadGaussSum_zero_linear_of_mod_four_eq_zero {a : ℤ} {c : ℕ} (hc_pos : 0 < c)
    (hc : c % 4 = 0) (ha : Nat.Coprime a.natAbs c) :
    genQuadGaussSum a 0 (c : ℤ) =
      (1 + I) * (oddGaussSign a)⁻¹ * (Real.sqrt c : ℂ) *
        (TauCeti.kroneckerSym (c : ℤ) a : ℂ) := by
  set v : ℕ := c.factorization 2; set c' : ℕ := ordCompl[2] c
  have hc_decomp : 2 ^ v * c' = c := Nat.ordProj_mul_ordCompl_eq_self c 2
  have hc'_odd : Odd c' := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hc_pos.ne'
  have hv_ge : 2 ≤ v := by
    by_contra hlt; obtain ⟨k, hk⟩ := hc'_odd
    rcases (by omega : v = 0 ∨ v = 1) with hv0 | hv1
    · have : c = c' := by simpa [hv0] using hc_decomp.symm
      omega
    · have : c = 2 * c' := by simpa [hv1] using hc_decomp.symm
      omega
  have ha_odd : Odd a := Int.natAbs_odd.mp (Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (by omega : 2 ∣ c) ha))
  have ha_ne : a ≠ 0 := by rintro rfl; exact Int.not_odd_zero ha_odd
  have hcop_2c' : Nat.Coprime (2 ^ v) c' := (Nat.coprime_two_left.mpr hc'_odd).pow_left v
  have hc'_oddZ : Odd (c' : ℤ) := (Int.odd_natCast c').mpr hc'_odd
  have h2a_c' : Nat.Coprime (a * ((2 ^ v : ℕ) : ℤ)).natAbs c' := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.Coprime.coprime_dvd_right ⟨2 ^ v, by rw [mul_comm, hc_decomp]⟩ ha).mul_left hcop_2c'
  have hc'_pos : (0 : ℤ) < (c' : ℤ) := Nat.cast_pos.mpr hc'_odd.pos
  have h2v_ne : ((2 ^ v : ℕ) : ℤ) ≠ 0 := by positivity
  have heps := oddGaussSign_mul_inv_of_pos_right ha_odd hc'_oddZ
  have hqr : (TauCeti.kroneckerSym a (c' : ℤ) : ℂ) =
      ((-1 : ℂ) ^ (((a - 1) / 2 * (((c' : ℤ) - 1) / 2)).natAbs)) *
        (TauCeti.kroneckerSym (c' : ℤ) a : ℂ) := by
    have hqrZ := TauCeti.kroneckerSym_reciprocity_of_pos ha_ne hc'_pos.ne' (Or.inr hc'_pos)
    rw [Int.oddPart_of_odd ha_odd, Int.oddPart_of_odd hc'_oddZ] at hqrZ; exact_mod_cast hqrZ
  have hkr_2_sq : (TauCeti.kroneckerSym ((2 ^ v : ℕ) : ℤ) (c' : ℤ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by
      rw [TauCeti.kroneckerSym_eq_jacobiSym _ hc'_odd]
      exact jacobiSym.sq_one (by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hcop_2c'.gcd_eq_one) :
      TauCeti.kroneckerSym ((2 ^ v : ℕ) : ℤ) (c' : ℤ) ^ 2 = 1)
  have hsign_sq : ((-1 : ℂ) ^ (((a - 1) / 2 * (((c' : ℤ) - 1) / 2)).natAbs)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [← hc_decomp, genQuadGaussSum_mul_right_nat a 0 hcop_2c',
    genQuadGaussSum_odd_two_pow (ha_odd.mul hc'_oddZ) hv_ge,
    genQuadGaussSum_zero_linear_of_odd hc'_odd h2a_c',
    show (Real.sqrt (2 ^ v * c' : ℕ) : ℂ) = (Real.sqrt (2 ^ v : ℕ) : ℂ) * (Real.sqrt c' : ℂ) by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity), ofReal_mul],
    show TauCeti.kroneckerSym ((2 ^ v * c' : ℕ) : ℤ) a =
        TauCeti.kroneckerSym ((2 ^ v : ℕ) : ℤ) a * TauCeti.kroneckerSym (c' : ℤ) a by
      rw [Nat.cast_mul, TauCeti.kroneckerSym_mul_left h2v_ne hc'_pos.ne' a],
    TauCeti.kroneckerSym_mul_left ha_ne h2v_ne (c' : ℤ),
    TauCeti.kroneckerSym_mul_right _ ha_ne hc'_pos.ne', Int.cast_mul, Int.cast_mul, Int.cast_mul,
    hqr]
  set sgn : ℂ := (-1 : ℂ) ^ (((a - 1) / 2 * (((c' : ℤ) - 1) / 2)).natAbs)
  set S : ℂ := (1 + I) * (Real.sqrt (2 ^ v : ℕ) : ℂ) * (Real.sqrt c' : ℂ) *
    (TauCeti.kroneckerSym ((2 ^ v : ℕ) : ℤ) a : ℂ) * (TauCeti.kroneckerSym (c' : ℤ) a : ℂ)
  linear_combination
    S * sgn * heps +
      S * (oddGaussSign (a * (c' : ℤ)))⁻¹ * oddGaussSign (c' : ℤ) * sgn * hkr_2_sq +
      S * (oddGaussSign a)⁻¹ * hsign_sq

/-- Unified Kronecker-symbol evaluation of $G(a, 0, c)$ for all $c > 0$ and $\gcd(|a|, c) = 1$. -/
theorem genQuadGaussSum_zero_linear {a : ℤ} {c : ℕ} (hc : 0 < c) (ha : Nat.Coprime a.natAbs c) :
    genQuadGaussSum a 0 (c : ℤ) =
      if c % 4 = 2 then 0
      else if c % 2 = 1 then
        oddGaussSign (c : ℤ) * (Real.sqrt c : ℂ) * (TauCeti.kroneckerSym a (c : ℤ) : ℂ)
      else (1 + I) * (oddGaussSign a)⁻¹ * (Real.sqrt c : ℂ) *
        (TauCeti.kroneckerSym (c : ℤ) a : ℂ) := by
  split_ifs with h2 h1
  · exact genQuadGaussSum_zero_linear_of_mod_four_eq_two h2 ha
  · exact genQuadGaussSum_zero_linear_of_odd (Nat.odd_iff.mpr h1) ha
  · exact genQuadGaussSum_zero_linear_of_mod_four_eq_zero hc (by omega) ha

/-- Completing the square modulo $2^k$ ($k \ge 2$) for odd $M \in \mathbb{Z}$ with
$M \overline{M} \equiv 1 \pmod{2^k}$ and even linear term $2 b_0$:
$G(M, 2 b_0, 2^k) = (1 + i)\,e_{2^k}(-\overline{M} b_0^2)\,\varepsilon(M)^{-1}\sqrt{2^k}(2^k/M)$. -/
theorem genQuadGaussSum_two_pow_even_linear {k : ℕ} (hk : 2 ≤ k) {M Mbar : ℤ} (hM : Odd M)
    (hinv : M * Mbar ≡ 1 [ZMOD (2 ^ k : ℕ)]) (b₀ : ℤ) :
    genQuadGaussSum M (2 * b₀) ((2 ^ k : ℕ) : ℤ) =
      (1 + I) * modAddExp ((2 ^ k : ℕ) : ℤ) (-Mbar * b₀ ^ 2) * (oddGaussSign M)⁻¹ *
        (Real.sqrt (2 ^ k : ℕ) : ℂ) * (TauCeti.kroneckerSym ((2 ^ k : ℕ) : ℤ) M : ℂ) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hMbar : (M : ZMod (2 ^ k)) * (Mbar : ZMod (2 ^ k)) = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff (M * Mbar) 1 (2 ^ k)).mpr hinv
  have hsq : genQuadGaussSum M (2 * b₀) ((2 ^ k : ℕ) : ℤ) =
      modAddExp ((2 ^ k : ℕ) : ℤ) (-Mbar * b₀ ^ 2) * genQuadGaussSum M 0 ((2 ^ k : ℕ) : ℤ) := by
    rw [genQuadGaussSum_natCast_eq_sum_zmod, genQuadGaussSum_natCast_eq_sum_zmod,
      modAddExp_natCast_eq_stdAddChar]
    set s : ZMod (2 ^ k) := (Mbar : ZMod (2 ^ k)) * (b₀ : ZMod (2 ^ k))
    rw [← Equiv.sum_comp (Equiv.addRight s) (fun x : ZMod (2 ^ k) ↦
      ZMod.stdAddChar ((M : ZMod (2 ^ k)) * x ^ 2 + ((0 : ℤ) : ZMod (2 ^ k)) * x)), mul_sum]
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    have hpoly : (M : ZMod (2 ^ k)) * x ^ 2 + ((2 * b₀ : ℤ) : ZMod (2 ^ k)) * x =
        ((-Mbar * b₀ ^ 2 : ℤ) : ZMod (2 ^ k)) +
          ((M : ZMod (2 ^ k)) * (x + s) ^ 2 + ((0 : ℤ) : ZMod (2 ^ k)) * (x + s)) := by
      dsimp only [s]; push_cast
      linear_combination -(b₀ : ZMod (2 ^ k)) * (2 * x + (Mbar : ZMod (2 ^ k)) * b₀) * hMbar
    simp only [Equiv.coe_addRight, hpoly, AddChar.map_add_eq_mul]
  rw [hsq, genQuadGaussSum_odd_two_pow hM hk]; ring

end KroneckerAndCRT

end GaussSum
