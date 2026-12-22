/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaussSum.Basic

import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity

/-!
# Two-Adic Valuation Decomposition of the Index-2 Jacobi Gauss Sum

This module formalizes the $2$-adic valuation decomposition of the index-$2$ Jacobi Gauss sum
$G(2\bar{d}, -r' + \bar{d}, c)$ across arbitrary positive moduli $c = 2^\ell c'$ ($c'$ odd),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Building on Chinese Remainder twisted multiplicativity, common-factor reduction, parity vanishing,
Kronecker-symbol evaluation, and dyadic square-completion formulas from
`PaperLib.NumberTheory.GaussSum.Basic`, we introduce the five-regime dyadic factor
`GaussSum.indexTwoJacobiDyadicFactor`, establish its regime evaluation API and $16$-divisibility
guard, evaluate both the $2$-power factor $G(2 c' \bar{d}, \bar{d} - r', 2^\ell)$ and the odd
factor $G(2^{\ell + 1}\bar{d}, \bar{d} - r', c')$, and deduce the complete index-$2$ Jacobi Gauss
sum decomposition in both factored ($c = 2^\ell c'$) and canonical $2$-adic (`c.factorization 2` /
`ordCompl[2] c`) forms.

## Main definitions

- `GaussSum.indexTwoJacobiDyadicFactor`: the explicit five-regime dyadic factor
  $\beta(\ell, c', d, \bar{d}, \overline{c'}, r') \in \mathbb{C}$ governing the $2$-adic
  component of $G(2\bar{d}, -r' + \bar{d}, c)$.

## Main results

- `GaussSum.indexTwoJacobiDyadicFactor_def`, `GaussSum.indexTwoJacobiDyadicFactor_zero`,
  `GaussSum.indexTwoJacobiDyadicFactor_of_two_dvd`, `GaussSum.indexTwoJacobiDyadicFactor_one`,
  `GaussSum.indexTwoJacobiDyadicFactor_two`, `GaussSum.indexTwoJacobiDyadicFactor_of_three_le`:
  defining branching formula and complete regime evaluation API across cases (a)--(e).
- `GaussSum.sixteen_dvd_sq_sub_of_modEq_four`: exact $16 \mid (\bar{d} - r')^2$ divisibility guard
  for Regime (e).
- `GaussSum.genQuadGaussSum_two_pow_index_two`: evaluation of the dyadic factor
  $G(2 c' \bar{d}, \bar{d} - r', 2^\ell) = \beta(\ell, c', d, \bar{d}, \overline{c'}, r')$.
- `GaussSum.genQuadGaussSum_odd_part_index_two`: completion of the square on the odd factor
  $G(2^{\ell + 1}\bar{d}, \bar{d} - r', c')$.
- `GaussSum.genQuadGaussSum_index_two_jacobi_of_eq_two_pow_mul`,
  `GaussSum.genQuadGaussSum_index_two_jacobi`: full $2$-adic valuation decomposition of
  $G(2\bar{d}, -r' + \bar{d}, c)$ in factored and `factorization 2` / `ordCompl[2]` forms.

## References

- Bruce C. Berndt, Ronald J. Evans, and Kenneth S. Williams, *Gauss and Jacobi Sums*, Canadian
  Mathematical Society Series of Monographs and Advanced Texts, John Wiley & Sons, New York, 1998.
- Tom M. Apostol, *Introduction to Analytic Number Theory*, Undergraduate Texts in Mathematics,
  Springer, New York, 1976, `doi:10.1007/978-1-4757-5579-4`.
* Helen W. J. Zhang, Ying Zhong, *Asymptotics for k-crank of k-colored partitions*,
  arXiv:2304.06316 (2023) (source licensed under CC BY 4.0).

## Tags

quadratic Gauss sum, Jacobi sum, two-adic valuation, Kronecker symbol
-/

public section

namespace GaussSum

open Complex Finset
open scoped Real

/-! ### Explicit five-regime dyadic factor and divisibility guard -/

section DyadicFactor

/-- The dyadic factor $\beta(\ell, c', d, \bar{d}, \overline{c'}, r') \in \mathbb{C}$ in the
$2$-adic valuation decomposition of the index-$2$ Jacobi Gauss sum $G(2\bar{d}, -r' + \bar{d}, c)$
at $c = 2^\ell c'$ ($c'$ odd):
- (a) $1$ if $\ell = 0$;
- (b) $0$ if $\ell \ge 1$ and $2 \mid r'$;
- (c) $2$ if $\ell = 1$ and $2 \nmid r'$;
- (d) $0$ if $\ell = 2$, $2 \nmid r'$, and $\bar{d} \equiv r' \pmod 4$, and $4$ if $\ell = 2$,
  $2 \nmid r'$, and $\bar{d} \not\equiv r' \pmod 4$;
- (e) $2(1 + i)\,e_{2^{\ell - 1}}(-\overline{c'} d (\bar{d} - r')^2 / 16)\,\varepsilon(d c')^{-1}
  \sqrt{2^{\ell - 1}}\left(\frac{2^{\ell - 1}}{c' d}\right)$ if $\ell \ge 3$, $2 \nmid r'$, and
  $\bar{d} \equiv r' \pmod 4$, and $0$ if $\ell \ge 3$, $2 \nmid r'$, and
  $\bar{d} \not\equiv r' \pmod 4$. -/
@[expose] noncomputable def indexTwoJacobiDyadicFactor (ℓ c' : ℕ) (d dbar c'bar r' : ℤ) : ℂ :=
  if ℓ = 0 then 1
  else if 2 ∣ r' then 0
  else if ℓ = 1 then 2
  else if ℓ = 2 then
    if dbar ≡ r' [ZMOD 4] then 0 else 4
  else
    if dbar ≡ r' [ZMOD 4] then
      2 * (1 + I) * modAddExp ((2 ^ (ℓ - 1) : ℕ) : ℤ) (-c'bar * d * ((dbar - r') ^ 2 / 16)) *
        (oddGaussSign (d * (c' : ℤ)))⁻¹ * (Real.sqrt (2 ^ (ℓ - 1) : ℕ) : ℂ) *
        (TauCeti.kroneckerSym ((2 ^ (ℓ - 1) : ℕ) : ℤ) ((c' : ℤ) * d) : ℂ)
    else 0

/-- Defining branching formula for `GaussSum.indexTwoJacobiDyadicFactor`. -/
theorem indexTwoJacobiDyadicFactor_def (ℓ c' : ℕ) (d dbar c'bar r' : ℤ) :
    indexTwoJacobiDyadicFactor ℓ c' d dbar c'bar r' =
      if ℓ = 0 then 1
      else if 2 ∣ r' then 0
      else if ℓ = 1 then 2
      else if ℓ = 2 then
        if dbar ≡ r' [ZMOD 4] then 0 else 4
      else
        if dbar ≡ r' [ZMOD 4] then
          2 * (1 + I) *
            modAddExp ((2 ^ (ℓ - 1) : ℕ) : ℤ) (-c'bar * d * ((dbar - r') ^ 2 / 16)) *
            (oddGaussSign (d * (c' : ℤ)))⁻¹ * (Real.sqrt (2 ^ (ℓ - 1) : ℕ) : ℂ) *
            (TauCeti.kroneckerSym ((2 ^ (ℓ - 1) : ℕ) : ℤ) ((c' : ℤ) * d) : ℂ)
        else 0 :=
  rfl

/-- Regime (a): at $\ell = 0$, the dyadic factor `indexTwoJacobiDyadicFactor` equals $1$. -/
@[simp, grind =]
theorem indexTwoJacobiDyadicFactor_zero (c' : ℕ) (d dbar c'bar r' : ℤ) :
    indexTwoJacobiDyadicFactor 0 c' d dbar c'bar r' = 1 := by
  simp [indexTwoJacobiDyadicFactor_def]

/-- Regime (b): when $\ell \ge 1$ and $2 \mid r'$, `indexTwoJacobiDyadicFactor` vanishes. -/
@[simp, grind =]
theorem indexTwoJacobiDyadicFactor_of_two_dvd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c' : ℕ)
    (d dbar c'bar : ℤ) {r' : ℤ} (hr' : 2 ∣ r') :
    indexTwoJacobiDyadicFactor ℓ c' d dbar c'bar r' = 0 := by
  rw [indexTwoJacobiDyadicFactor_def, ite_eq_right (by omega), ite_eq_left hr']

/-- Regime (c): when $\ell = 1$ and $2 \nmid r'$, `indexTwoJacobiDyadicFactor` equals $2$. -/
@[simp, grind =]
theorem indexTwoJacobiDyadicFactor_one (c' : ℕ) (d dbar c'bar : ℤ) {r' : ℤ} (hr' : ¬ 2 ∣ r') :
    indexTwoJacobiDyadicFactor 1 c' d dbar c'bar r' = 2 := by
  simp [indexTwoJacobiDyadicFactor_def, hr']

/-- Regime (d): when $\ell = 2$ and $2 \nmid r'$, `indexTwoJacobiDyadicFactor` equals $0$ if
$\bar{d} \equiv r' \pmod 4$ and $4$ otherwise. -/
@[simp, grind =]
theorem indexTwoJacobiDyadicFactor_two (c' : ℕ) (d dbar c'bar : ℤ) {r' : ℤ} (hr' : ¬ 2 ∣ r') :
    indexTwoJacobiDyadicFactor 2 c' d dbar c'bar r' =
      if dbar ≡ r' [ZMOD 4] then 0 else 4 := by
  simp [indexTwoJacobiDyadicFactor_def, hr']

/-- Regime (e): when $\ell \ge 3$ and $2 \nmid r'$, `indexTwoJacobiDyadicFactor` evaluates to the
twisted $2^{\ell - 1}$-modulus Gauss expression when $\bar{d} \equiv r' \pmod 4$ and $0$
otherwise. -/
@[simp, grind =]
theorem indexTwoJacobiDyadicFactor_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (c' : ℕ)
    (d dbar c'bar : ℤ) {r' : ℤ} (hr' : ¬ 2 ∣ r') :
    indexTwoJacobiDyadicFactor ℓ c' d dbar c'bar r' =
      if dbar ≡ r' [ZMOD 4] then
        2 * (1 + I) * modAddExp ((2 ^ (ℓ - 1) : ℕ) : ℤ) (-c'bar * d * ((dbar - r') ^ 2 / 16)) *
          (oddGaussSign (d * (c' : ℤ)))⁻¹ * (Real.sqrt (2 ^ (ℓ - 1) : ℕ) : ℂ) *
          (TauCeti.kroneckerSym ((2 ^ (ℓ - 1) : ℕ) : ℤ) ((c' : ℤ) * d) : ℂ)
      else 0 := by
  rw [indexTwoJacobiDyadicFactor_def, ite_eq_right (by omega), ite_eq_right hr',
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Exact divisibility guard for Regime (e): whenever $\bar{d} \equiv r' \pmod 4$, $16$ divides
$(\bar{d} - r')^2$, so the integer division `(dbar - r') ^ 2 / 16` is exact. -/
theorem sixteen_dvd_sq_sub_of_modEq_four {dbar r' : ℤ} (h : dbar ≡ r' [ZMOD 4]) :
    16 ∣ (dbar - r') ^ 2 := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  exact ⟨k ^ 2, by rw [hk]; ring⟩

end DyadicFactor

/-! ### Dyadic and odd-modulus factor evaluations -/

section FactorEvaluations

private lemma exp_pi_mul_I_int_of_even {n : ℤ} (hn : Even n) :
    exp (π * I * (n : ℂ)) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [show π * I * ((k + k : ℤ) : ℂ) = (k : ℂ) * (2 * π * I) by push_cast; ring,
    exp_int_mul_two_pi_mul_I]

private lemma exp_pi_mul_I_int_of_odd {n : ℤ} (hn : Odd n) :
    exp (π * I * (n : ℂ)) = -1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [show π * I * ((2 * k + 1 : ℤ) : ℂ) = π * I + (k : ℂ) * (2 * π * I) by push_cast; ring,
    exp_add, exp_pi_mul_I, exp_int_mul_two_pi_mul_I, mul_one]

private lemma genQuadGaussSum_two_right (a b : ℤ) :
    genQuadGaussSum a b 2 = 1 + exp (π * I * ((a + b : ℤ) : ℂ)) := by
  rw [genQuadGaussSum_def, show (2 : ℤ).natAbs = 2 from rfl, sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Int.cast_zero, zero_pow two_ne_zero,
    one_pow, mul_zero, mul_one, add_zero, zero_div, exp_zero]
  congr 2
  push_cast
  ring

private lemma odd_of_mul_modEq_one_two_pow {d dbar : ℤ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hinv : d * dbar ≡ 1 [ZMOD ((2 ^ ℓ : ℕ) : ℤ)]) :
    Odd d ∧ Odd dbar := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have h2_dvd : (2 : ℤ) ∣ ((2 ^ (k + 1) : ℕ) : ℤ) := ⟨(2 : ℤ) ^ k, by push_cast; ring⟩
  have h2 : (d * dbar) % 2 = 1 := hinv.of_dvd h2_dvd
  rw [Int.mul_emod] at h2
  refine ⟨Int.odd_iff.mpr ?_, Int.odd_iff.mpr ?_⟩
  · rcases Int.emod_two_eq_zero_or_one d with h0 | h1
    · rw [h0, zero_mul, Int.zero_emod] at h2; omega
    · exact h1
  · rcases Int.emod_two_eq_zero_or_one dbar with h0 | h1
    · rw [h0, mul_zero, Int.zero_emod] at h2; omega
    · exact h1

private lemma gcd_two_mul_odd_two_pow {M : ℤ} (hM : Odd M) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Nat.gcd (2 * M).natAbs ((2 ^ ℓ : ℕ) : ℤ).natAbs = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 from rfl, pow_succ',
    Nat.gcd_mul_left]
  have hcop : Nat.Coprime M.natAbs (2 ^ k) :=
    (Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hM)).pow_right k
  rw [hcop.gcd_eq_one, mul_one]

private lemma modEq_eight_of_mul_modEq_one_two_pow {d dbar : ℤ} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hinv : d * dbar ≡ 1 [ZMOD ((2 ^ ℓ : ℕ) : ℤ)]) :
    d ≡ dbar [ZMOD 8] := by
  have hd_odd : Odd d := (odd_of_mul_modEq_one_two_pow (by omega) hinv).1
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 3 := ⟨ℓ - 3, by omega⟩
  have h8_dvd : (8 : ℤ) ∣ ((2 ^ (k + 3) : ℕ) : ℤ) := ⟨(2 : ℤ) ^ k, by push_cast; ring⟩
  have h8 : d * dbar ≡ 1 [ZMOD 8] := hinv.of_dvd h8_dvd
  obtain ⟨u, rfl⟩ := hd_odd
  have hsq : (2 * u + 1) * (2 * u + 1) ≡ 1 [ZMOD 8] := by
    rw [Int.modEq_iff_dvd]
    rcases Int.even_or_odd u with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨-(2 * r ^ 2 + r), by ring⟩
    · exact ⟨-(2 * r ^ 2 + 3 * r + 1), by ring⟩
  calc 2 * u + 1 ≡ 1 * (2 * u + 1) [ZMOD 8] := by rw [one_mul]
    _ ≡ ((2 * u + 1) * dbar) * (2 * u + 1) [ZMOD 8] := h8.symm.mul_right (2 * u + 1)
    _ = ((2 * u + 1) * (2 * u + 1)) * dbar := by ring
    _ ≡ 1 * dbar [ZMOD 8] := hsq.mul_right dbar
    _ = dbar := one_mul dbar

private lemma kroneckerSym_two_pow_left_congr_eight_of_odd (k : ℕ) {x y : ℤ} (hx : Odd x)
    (h : x ≡ y [ZMOD 8]) :
    TauCeti.kroneckerSym ((2 ^ k : ℕ) : ℤ) x = TauCeti.kroneckerSym ((2 ^ k : ℕ) : ℤ) y := by
  have h2 := TauCeti.kroneckerSym_congr_right_of_odd 2 hx h
  rw [Nat.cast_pow, Nat.cast_ofNat, TauCeti.kroneckerSym_pow_left,
    TauCeti.kroneckerSym_pow_left, h2]

private lemma kroneckerSym_mul_eq_of_mul_modEq_one {c' : ℕ} (hc'_odd : Odd c')
    {d dbar : ℤ} (a : ℤ) (hd_cop : Nat.Coprime d.natAbs c')
    (hdbar : d * dbar ≡ 1 [ZMOD (c' : ℤ)]) :
    TauCeti.kroneckerSym (a * dbar) (c' : ℤ) = TauCeti.kroneckerSym (a * d) (c' : ℤ) := by
  have hc'_pos : (0 : ℤ) < (c' : ℤ) := Nat.cast_pos.mpr hc'_odd.pos
  have hddbar_kr : TauCeti.kroneckerSym (d * dbar) (c' : ℤ) = 1 := by
    rw [TauCeti.kroneckerSym_eq_jacobiSym _ hc'_odd, jacobiSym.mod_left, hdbar.eq,
      ← jacobiSym.mod_left, jacobiSym.one_left]
  have hd_sq : TauCeti.kroneckerSym (d ^ 2) (c' : ℤ) = 1 :=
    TauCeti.kroneckerSym_sq_one (by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hd_cop.gcd_eq_one)
  calc TauCeti.kroneckerSym (a * dbar) (c' : ℤ)
      = TauCeti.kroneckerSym (a * dbar) (c' : ℤ) * TauCeti.kroneckerSym (d ^ 2) (c' : ℤ) := by
        rw [hd_sq, mul_one]
    _ = TauCeti.kroneckerSym ((a * d) * (d * dbar)) (c' : ℤ) := by
        rw [← TauCeti.kroneckerSym_mul_left_of_pos hc'_pos]; congr 1; ring
    _ = TauCeti.kroneckerSym (a * d) (c' : ℤ) * TauCeti.kroneckerSym (d * dbar) (c' : ℤ) :=
        TauCeti.kroneckerSym_mul_left_of_pos hc'_pos _ _
    _ = TauCeti.kroneckerSym (a * d) (c' : ℤ) := by rw [hddbar_kr, mul_one]

/-- **Dyadic factor evaluation for the index-$2$ Jacobi Gauss sum.** For any $\ell \in \mathbb{N}$,
any odd $c' \in \mathbb{N}$, and integers $d, \bar{d}, \overline{c'}, r' \in \mathbb{Z}$ such that
$d \bar{d} \equiv 1 \pmod{2^\ell}$ and (when $3 \le \ell$)
$c' \overline{c'} \equiv 1 \pmod{2^{\ell - 1}}$,
$G(2 c' \bar{d}, \bar{d} - r', 2^\ell) = \beta(\ell, c', d, \bar{d}, \overline{c'}, r')$. -/
theorem genQuadGaussSum_two_pow_index_two {ℓ c' : ℕ} (hc'_odd : Odd c')
    {d dbar c'bar : ℤ} (r' : ℤ)
    (hdbar : d * dbar ≡ 1 [ZMOD ((2 ^ ℓ : ℕ) : ℤ)])
    (hc'bar : 3 ≤ ℓ → (c' : ℤ) * c'bar ≡ 1 [ZMOD ((2 ^ (ℓ - 1) : ℕ) : ℤ)]) :
    genQuadGaussSum (2 * (c' : ℤ) * dbar) (dbar - r') ((2 ^ ℓ : ℕ) : ℤ) =
      indexTwoJacobiDyadicFactor ℓ c' d dbar c'bar r' := by
  -- Step 1: Handle regime (a) `ℓ = 0`, then extract oddness of `M = c' * dbar` for `ℓ ≥ 1`.
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
  have hdbar_odd : Odd dbar := (odd_of_mul_modEq_one_two_pow hℓ1 hdbar).2
  have hc'_oddZ : Odd (c' : ℤ) := (Int.odd_natCast c').mpr hc'_odd
  have hM_odd : Odd ((c' : ℤ) * dbar) := hc'_oddZ.mul hdbar_odd
  -- Step 2: Handle regime (b) `2 ∣ r'` via the gcd non-divisibility vanishing criterion.
  by_cases hr' : 2 ∣ r'
  · rw [indexTwoJacobiDyadicFactor_of_two_dvd hℓ1 c' d dbar c'bar hr']
    apply genQuadGaussSum_eq_zero_of_not_dvd (by positivity)
    rw [show 2 * (c' : ℤ) * dbar = 2 * ((c' : ℤ) * dbar) by ring,
      gcd_two_mul_odd_two_pow hM_odd hℓ1, Nat.cast_ofNat]
    obtain ⟨kd, hkd⟩ := hdbar_odd
    obtain ⟨kr, hkr⟩ := hr'
    omega
  -- Step 3: For odd `r'`, factor out the common factor `2` and split into regimes (c), (d), (e).
  · have hr'_odd : Odd r' := Int.odd_iff.mpr (by omega)
    obtain ⟨u, hu⟩ : Even (dbar - r') := hdbar_odd.sub_odd hr'_odd
    have hsub : dbar - r' = 2 * u := by linarith
    have hscale : genQuadGaussSum (2 * (c' : ℤ) * dbar) (dbar - r') ((2 ^ ℓ : ℕ) : ℤ) =
        2 * genQuadGaussSum ((c' : ℤ) * dbar) u ((2 ^ (ℓ - 1) : ℕ) : ℤ) := by
      have hpow : ((2 ^ ℓ : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * ((2 ^ (ℓ - 1) : ℕ) : ℤ) := by
        obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
        push_cast
        ring
      rw [show 2 * (c' : ℤ) * dbar = ((2 : ℕ) : ℤ) * ((c' : ℤ) * dbar) by push_cast; ring,
        hsub, show (2 * u : ℤ) = ((2 : ℕ) : ℤ) * u by push_cast; ring, hpow,
        genQuadGaussSum_mul_all zero_lt_two]
      norm_num
    rcases (by omega : ℓ = 1 ∨ ℓ = 2 ∨ 3 ≤ ℓ) with rfl | rfl | hℓ3
    · rw [hscale, indexTwoJacobiDyadicFactor_one c' d dbar c'bar hr']; simp
    · rw [hscale, indexTwoJacobiDyadicFactor_two c' d dbar c'bar hr',
        show ((2 ^ (2 - 1) : ℕ) : ℤ) = 2 from rfl, genQuadGaussSum_two_right]
      split_ifs with hmod4
      · obtain ⟨k, hk⟩ := hmod4.symm.dvd
        have hu_even : Even u := ⟨k, by omega⟩
        rw [exp_pi_mul_I_int_of_odd (hM_odd.add_even hu_even), add_neg_cancel, mul_zero]
      · rw [Int.ModEq] at hmod4
        have hu_odd : Odd u := Int.odd_iff.mpr (by omega : u % 2 = 1)
        rw [exp_pi_mul_I_int_of_even (hM_odd.add_odd hu_odd)]
        norm_num
    · rw [hscale, indexTwoJacobiDyadicFactor_of_three_le hℓ3 c' d dbar c'bar hr']
      split_ifs with hmod4
      · obtain ⟨b₀, hb₀⟩ := hmod4.symm.dvd
        have hu_eq : u = 2 * b₀ := by omega
        have hdiv16 : (dbar - r') ^ 2 / 16 = b₀ ^ 2 := by
          rw [hb₀, show (4 * b₀) ^ 2 = 16 * b₀ ^ 2 by ring,
            Int.mul_ediv_cancel_left _ (by norm_num)]
        have hd_sub : d * dbar ≡ 1 [ZMOD ((2 ^ (ℓ - 1) : ℕ) : ℤ)] :=
          hdbar.of_dvd ⟨2, by
            obtain ⟨t, rfl⟩ : ∃ t, ℓ = t + 1 := ⟨ℓ - 1, by omega⟩
            push_cast
            ring⟩
        have hM_inv : ((c' : ℤ) * dbar) * (c'bar * d) ≡ 1 [ZMOD ((2 ^ (ℓ - 1) : ℕ) : ℤ)] := by
          calc ((c' : ℤ) * dbar) * (c'bar * d)
              = ((c' : ℤ) * c'bar) * (d * dbar) := by ring
            _ ≡ 1 * 1 [ZMOD ((2 ^ (ℓ - 1) : ℕ) : ℤ)] := (hc'bar hℓ3).mul hd_sub
            _ = 1 := one_mul 1
        have hd8 : d ≡ dbar [ZMOD 8] := modEq_eight_of_mul_modEq_one_two_pow hℓ3 hdbar
        have heps : oddGaussSign ((c' : ℤ) * dbar) = oddGaussSign (d * (c' : ℤ)) := by
          rw [mul_comm d (c' : ℤ)]
          exact oddGaussSign_congr ((hd8.symm.of_dvd ⟨2, by norm_num⟩).mul_left (c' : ℤ))
        have hkr : TauCeti.kroneckerSym ((2 ^ (ℓ - 1) : ℕ) : ℤ) ((c' : ℤ) * dbar) =
            TauCeti.kroneckerSym ((2 ^ (ℓ - 1) : ℕ) : ℤ) ((c' : ℤ) * d) :=
          kroneckerSym_two_pow_left_congr_eight_of_odd (ℓ - 1) hM_odd
            (hd8.symm.mul_left (c' : ℤ))
        rw [hu_eq, genQuadGaussSum_two_pow_even_linear (by omega) hM_odd hM_inv b₀,
          hdiv16, show -(c'bar * d) * b₀ ^ 2 = -c'bar * d * b₀ ^ 2 by ring, heps, hkr]
        ring
      · rw [Int.ModEq] at hmod4
        have hu_odd : Odd u := Int.odd_iff.mpr (by omega)
        obtain ⟨m, hm⟩ : ∃ m, ℓ - 1 = m + 2 := ⟨ℓ - 3, by omega⟩
        rw [hm, genQuadGaussSum_eq_zero_of_four_dvd_of_odd (by positivity)
          ⟨(2 : ℤ) ^ m, by push_cast; ring⟩ hu_odd, mul_zero]

/-- **Odd-modulus completion of the square for the index-$2$ Jacobi Gauss sum.** For any
$\ell \in \mathbb{N}$, any odd $c' \in \mathbb{N}$, and integers $d, \bar{d}, \bar{2}, r' \in
\mathbb{Z}$ with $\gcd(|d|, c') = 1$, $d \bar{d} \equiv 1 \pmod{c'}$, and
$2 \bar{2} \equiv 1 \pmod{c'}$,
$G(2^{\ell + 1}\bar{d}, \bar{d} - r', c') = e_{c'}(-\bar{2}^{\ell + 3} d (\bar{d} - r')^2)\,
\varepsilon(c')\sqrt{c'}\left(\frac{2^{\ell + 1} d}{c'}\right)$. -/
theorem genQuadGaussSum_odd_part_index_two (ℓ : ℕ) {c' : ℕ} (hc'_odd : Odd c')
    {d dbar twobar : ℤ} (r' : ℤ)
    (hd_cop : Nat.Coprime d.natAbs c')
    (hdbar : d * dbar ≡ 1 [ZMOD (c' : ℤ)])
    (htwobar : 2 * twobar ≡ 1 [ZMOD (c' : ℤ)]) :
    genQuadGaussSum ((2 : ℤ) ^ (ℓ + 1) * dbar) (dbar - r') (c' : ℤ) =
      modAddExp (c' : ℤ) (-twobar ^ (ℓ + 3) * d * (dbar - r') ^ 2) *
        oddGaussSign (c' : ℤ) * (Real.sqrt c' : ℂ) *
        (TauCeti.kroneckerSym ((2 : ℤ) ^ (ℓ + 1) * d) (c' : ℤ) : ℂ) := by
  have : NeZero c' := ⟨hc'_odd.pos.ne'⟩
  have hd_zmod : (d : ZMod c') * (dbar : ZMod c') = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff (d * dbar) 1 c').mpr hdbar
  have h2_zmod : (2 : ZMod c') * (twobar : ZMod c') = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff (2 * twobar) 1 c').mpr htwobar
  -- Step 1: Complete the square in `ZMod c'` by shifting `x ↦ x + twobar ^ (ℓ + 2) * d * b`.
  have hsq : genQuadGaussSum ((2 : ℤ) ^ (ℓ + 1) * dbar) (dbar - r') (c' : ℤ) =
      modAddExp (c' : ℤ) (-twobar ^ (ℓ + 3) * d * (dbar - r') ^ 2) *
        genQuadGaussSum ((2 : ℤ) ^ (ℓ + 1) * dbar) 0 (c' : ℤ) := by
    rw [genQuadGaussSum_natCast_eq_sum_zmod, genQuadGaussSum_natCast_eq_sum_zmod,
      modAddExp_natCast_eq_stdAddChar]
    set a : ZMod c' := (2 : ZMod c') ^ (ℓ + 1) * (dbar : ZMod c')
    set b : ZMod c' := ((dbar - r' : ℤ) : ZMod c')
    set s : ZMod c' := (twobar : ZMod c') ^ (ℓ + 2) * (d : ZMod c') * b
    have h2as : 2 * a * s = b := by
      have h2pow : 2 * (2 : ZMod c') ^ (ℓ + 1) * (twobar : ZMod c') ^ (ℓ + 2) = 1 := by
        rw [show 2 * (2 : ZMod c') ^ (ℓ + 1) = (2 : ZMod c') ^ (ℓ + 2) by ring, ← mul_pow,
          h2_zmod, one_pow]
      calc 2 * a * s
          = (2 * (2 : ZMod c') ^ (ℓ + 1) * (twobar : ZMod c') ^ (ℓ + 2)) *
              ((d : ZMod c') * (dbar : ZMod c')) * b := by dsimp only [a, s]; ring
        _ = 1 * 1 * b := by rw [h2pow, hd_zmod]
        _ = b := by ring
    have has2 : a * s ^ 2 = (twobar : ZMod c') ^ (ℓ + 3) * (d : ZMod c') * b ^ 2 := by
      calc a * s ^ 2
          = a * s ^ 2 * 1 := (mul_one _).symm
        _ = a * s ^ 2 * (2 * (twobar : ZMod c')) := by rw [h2_zmod]
        _ = (2 * a * s) * s * (twobar : ZMod c') := by ring
        _ = b * ((twobar : ZMod c') ^ (ℓ + 2) * (d : ZMod c') * b) * (twobar : ZMod c') := by
              rw [h2as]
        _ = (twobar : ZMod c') ^ (ℓ + 3) * (d : ZMod c') * b ^ 2 := by ring
    rw [← Equiv.sum_comp (Equiv.addRight s) (fun x : ZMod c' ↦
      ZMod.stdAddChar ((((2 : ℤ) ^ (ℓ + 1) * dbar : ℤ) : ZMod c') * x ^ 2 +
        ((0 : ℤ) : ZMod c') * x)), mul_sum]
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    have hpoly : (((2 : ℤ) ^ (ℓ + 1) * dbar : ℤ) : ZMod c') * x ^ 2 + b * x =
        ((-twobar ^ (ℓ + 3) * d * (dbar - r') ^ 2 : ℤ) : ZMod c') +
          ((((2 : ℤ) ^ (ℓ + 1) * dbar : ℤ) : ZMod c') * (x + s) ^ 2 +
            ((0 : ℤ) : ZMod c') * (x + s)) := by
      have ha_cast : (((2 : ℤ) ^ (ℓ + 1) * dbar : ℤ) : ZMod c') = a := by
        dsimp only [a]; push_cast; rfl
      have hc_cast : ((-twobar ^ (ℓ + 3) * d * (dbar - r') ^ 2 : ℤ) : ZMod c') =
          -((twobar : ZMod c') ^ (ℓ + 3) * (d : ZMod c') * b ^ 2) := by
        dsimp only [b]; push_cast; ring
      rw [ha_cast, hc_cast, ← has2]
      linear_combination x * h2as.symm
    simp only [Equiv.coe_addRight, hpoly, AddChar.map_add_eq_mul]
  -- Step 2: Evaluate the pure odd-modulus Gauss sum and replace `dbar` with `d` in Kronecker.
  have hdbar_cop : Nat.Coprime dbar.natAbs c' := by
    obtain ⟨k, hk⟩ := hdbar.symm.dvd
    exact Int.isCoprime_iff_nat_coprime.mp (⟨d, -k, by linarith⟩ : IsCoprime dbar (c' : ℤ))
  have ha_cop : Nat.Coprime ((2 : ℤ) ^ (ℓ + 1) * dbar).natAbs c' := by
    rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl]
    exact ((Nat.coprime_two_left.mpr hc'_odd).pow_left (ℓ + 1)).mul_left hdbar_cop
  have hkr_eq :=
    kroneckerSym_mul_eq_of_mul_modEq_one hc'_odd ((2 : ℤ) ^ (ℓ + 1)) hd_cop hdbar
  rw [hsq, genQuadGaussSum_zero_linear_of_odd hc'_odd ha_cop, hkr_eq]
  ring

end FactorEvaluations

/-! ### Complete two-adic valuation decomposition of $G(2\bar{d}, -r' + \bar{d}, c)$ -/

section MainDecomposition

/-- **Two-adic valuation decomposition of the index-$2$ Jacobi Gauss sum (factored form).** Let
$c = 2^\ell c'$ with $\ell \in \mathbb{N}$ and $c' \in \mathbb{N}$ odd, let $d, \bar{d}, r' \in
\mathbb{Z}$ satisfy $\gcd(|d|, c) = 1$ and $d \bar{d} \equiv 1 \pmod c$, let $\bar{2} \in
\mathbb{Z}$ satisfy $2 \bar{2} \equiv 1 \pmod{c'}$, and when $3 \le \ell$ let $\overline{c'} \in
\mathbb{Z}$ satisfy $c' \overline{c'} \equiv 1 \pmod{2^{\ell - 1}}$. Then
$G(2\bar{d}, -r' + \bar{d}, c) = e_{c'}(-\bar{2}^{\ell + 3} d (\bar{d} - r')^2)\,\varepsilon(c')
\sqrt{c'}\left(\frac{2^{\ell + 1} d}{c'}\right)\beta(\ell, c', d, \bar{d}, \overline{c'}, r')$. -/
theorem genQuadGaussSum_index_two_jacobi_of_eq_two_pow_mul {c ℓ c' : ℕ}
    (hc : c = 2 ^ ℓ * c') (hc'_odd : Odd c')
    {d dbar twobar c'bar : ℤ} (r' : ℤ)
    (hd_cop : Nat.Coprime d.natAbs c)
    (hdbar : d * dbar ≡ 1 [ZMOD (c : ℤ)])
    (htwobar : 2 * twobar ≡ 1 [ZMOD (c' : ℤ)])
    (hc'bar : 3 ≤ ℓ → (c' : ℤ) * c'bar ≡ 1 [ZMOD ((2 ^ (ℓ - 1) : ℕ) : ℤ)]) :
    genQuadGaussSum (2 * dbar) (-r' + dbar) (c : ℤ) =
      modAddExp (c' : ℤ) (-twobar ^ (ℓ + 3) * d * (dbar - r') ^ 2) *
        oddGaussSign (c' : ℤ) * (Real.sqrt c' : ℂ) *
        (TauCeti.kroneckerSym ((2 : ℤ) ^ (ℓ + 1) * d) (c' : ℤ) : ℂ) *
        indexTwoJacobiDyadicFactor ℓ c' d dbar c'bar r' := by
  subst hc
  have hcop : Nat.Coprime (2 ^ ℓ) c' := (Nat.coprime_two_left.mpr hc'_odd).pow_left ℓ
  have hd_cop_c' : Nat.Coprime d.natAbs c' :=
    hd_cop.coprime_dvd_right (dvd_mul_left c' (2 ^ ℓ))
  have hdbar_c' : d * dbar ≡ 1 [ZMOD (c' : ℤ)] :=
    hdbar.of_dvd ⟨(2 ^ ℓ : ℕ), by push_cast; ring⟩
  have hdbar_2 : d * dbar ≡ 1 [ZMOD ((2 ^ ℓ : ℕ) : ℤ)] :=
    hdbar.of_dvd ⟨(c' : ℤ), by push_cast; rfl⟩
  rw [show -r' + dbar = dbar - r' by ring,
    genQuadGaussSum_mul_right_nat (2 * dbar) (dbar - r') hcop,
    show 2 * dbar * (c' : ℤ) = 2 * (c' : ℤ) * dbar by ring,
    show 2 * dbar * ((2 ^ ℓ : ℕ) : ℤ) = (2 : ℤ) ^ (ℓ + 1) * dbar by push_cast; ring,
    genQuadGaussSum_two_pow_index_two hc'_odd r' hdbar_2 hc'bar,
    genQuadGaussSum_odd_part_index_two ℓ hc'_odd r' hd_cop_c' hdbar_c' htwobar]
  ring

/-- **Two-adic valuation decomposition of the index-$2$ Jacobi Gauss sum (`factorization 2` /
`ordCompl[2]` form).** For any positive integer $c > 0$ with $2$-adic valuation
$\ell = v_2(c) = c.\mathrm{factorization}\,2$ and odd part $c' = \mathrm{ordCompl}[2]\,c$, any
$d, \bar{d}, r' \in \mathbb{Z}$ with $\gcd(|d|, c) = 1$ and $d \bar{d} \equiv 1 \pmod c$, any
$\bar{2} \in \mathbb{Z}$ with $2 \bar{2} \equiv 1 \pmod{c'}$, and any $\overline{c'} \in
\mathbb{Z}$ satisfying $c' \overline{c'} \equiv 1 \pmod{2^{\ell - 1}}$ when $3 \le \ell$,
$G(2\bar{d}, -r' + \bar{d}, c) = e_{c'}(-\bar{2}^{\ell + 3} d (\bar{d} - r')^2)\,\varepsilon(c')
\sqrt{c'}\left(\frac{2^{\ell + 1} d}{c'}\right)\beta(\ell, c', d, \bar{d}, \overline{c'}, r')$. -/
theorem genQuadGaussSum_index_two_jacobi {c : ℕ} (hc : 0 < c)
    {d dbar twobar c'bar : ℤ} (r' : ℤ)
    (hd_cop : Nat.Coprime d.natAbs c)
    (hdbar : d * dbar ≡ 1 [ZMOD (c : ℤ)])
    (htwobar : 2 * twobar ≡ 1 [ZMOD ((ordCompl[2] c : ℕ) : ℤ)])
    (hc'bar : 3 ≤ c.factorization 2 →
      ((ordCompl[2] c : ℕ) : ℤ) * c'bar ≡
        1 [ZMOD ((2 ^ (c.factorization 2 - 1) : ℕ) : ℤ)]) :
    genQuadGaussSum (2 * dbar) (-r' + dbar) (c : ℤ) =
      modAddExp ((ordCompl[2] c : ℕ) : ℤ)
          (-twobar ^ (c.factorization 2 + 3) * d * (dbar - r') ^ 2) *
        oddGaussSign ((ordCompl[2] c : ℕ) : ℤ) * (Real.sqrt (ordCompl[2] c : ℕ) : ℂ) *
        (TauCeti.kroneckerSym ((2 : ℤ) ^ (c.factorization 2 + 1) * d)
          ((ordCompl[2] c : ℕ) : ℤ) : ℂ) *
        indexTwoJacobiDyadicFactor (c.factorization 2) (ordCompl[2] c) d dbar c'bar r' := by
  have hc_decomp : c = 2 ^ (c.factorization 2) * ordCompl[2] c :=
    (Nat.ordProj_mul_ordCompl_eq_self c 2).symm
  have hc'_odd : Odd (ordCompl[2] c) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hc.ne'
  exact genQuadGaussSum_index_two_jacobi_of_eq_two_pow_mul hc_decomp hc'_odd r' hd_cop hdbar
    htwobar hc'bar

end MainDecomposition

end GaussSum
