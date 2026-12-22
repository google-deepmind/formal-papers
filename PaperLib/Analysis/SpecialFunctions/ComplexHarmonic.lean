module

public import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.Bernoulli.Hyperharmonic.Analytic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Complex Gamma-Binomial Reciprocals and Complex Generalized Harmonic Numbers

This module extends `Complex.gammaChoose`
(from `PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial`) and
`PaperLib.Complex.analyticHarmonic` (from
`PaperLib.NumberTheory.Bernoulli.Hyperharmonic.Analytic`) to reciprocal factorizations, Euler
reflection and Legendre duplication identities, higher-order complex generalized harmonic numbers,
and complex derivatives:

1. **Reciprocal factorizations and duplication for `Complex.gammaChoose`**:
   Pochhammer product factorization `inv_gammaChoose_add_nat_right`, unconditional reciprocal
   quotient `inv_gammaChoose_nat_eq_Gamma_div`, Euler reflection sine product
   `inv_gammaChoose_nat_eq_sin_prod`, and Legendre duplication identity `gammaChoose_sub_half_self`;
2. **Euler reflection and complex generalized harmonic numbers**
   `PaperLib.Complex.analyticHarmonic_one_sub_neg` and `PaperLib.Complex.genHarmonic r z`
   ($r \in \mathbb{N}$), taking `genHarmonic 0 z = z` (extending `∑_{j=1}^n j^0 = n`),
   agreeing with `PaperLib.Complex.analyticHarmonic` at order `r = 1`, and defined via
   `Complex.polygamma` for `r ≥ 2`, with unconditional shift recurrences and natural-number
   evaluations across all `r : ℕ`;
3. **Complex derivative identities** for `PaperLib.Complex.analyticHarmonic`,
   `PaperLib.Complex.genHarmonic`, reciprocal `Complex.gammaChoose`, and general Gamma ratios
   `w ↦ Gamma (w + a) / Gamma (w + b)`.

## Main declarations

* `PaperLib.Complex.inv_gammaChoose_add_nat_right`,
  `PaperLib.Complex.inv_gammaChoose_nat_eq_Gamma_div`,
  `PaperLib.Complex.inv_gammaChoose_nat_eq_sin_prod`,
  `PaperLib.Complex.gammaChoose_sub_half_self`: reciprocal Gamma-binomial factorizations, Euler
  reflection product, and Legendre duplication.
* `PaperLib.Complex.analyticHarmonic_one_sub_neg`, `PaperLib.Complex.genHarmonic`,
  `PaperLib.Complex.genHarmonic_def`, `PaperLib.Complex.genHarmonic_zero_left`,
  `PaperLib.Complex.genHarmonic_one`, `PaperLib.Complex.genHarmonic_zero_right`,
  `PaperLib.Complex.genHarmonic_add_one`, `PaperLib.Complex.genHarmonic_natCast`,
  `PaperLib.Complex.genHarmonic_add_nat`: Euler reflection and complex generalized harmonic API.
* `PaperLib.Complex.hasDerivAt_analyticHarmonic`, `PaperLib.Complex.hasDerivAt_genHarmonic_zero`,
  `PaperLib.Complex.hasDerivAt_genHarmonic`,
  `PaperLib.Complex.hasDerivAt_inv_gammaChoose_add_nat_right`,
  `PaperLib.Complex.hasDerivAt_inv_gammaChoose_nat_right`,
  `PaperLib.Complex.hasDerivAt_gamma_add_div_gamma_add`,
  `PaperLib.Complex.hasDerivAt_gamma_add_one_div_gamma_add_half`: complex derivative identities.

## References

* Kunle Adegoke, Robert Frontczak, *Series associated with a forgotten identity of N\"orlund*,
  arXiv:2410.22343 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat Real Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Reciprocal Complex Gamma-Binomial Identities and Duplication -/

private theorem Gamma_add_nat_eq_prod_mul_Gamma {w : ℂ} (hw : ∀ k : ℕ, w + k ≠ 0) (n : ℕ) :
    Gamma (w + n) = (∏ j ∈ Finset.range n, (w + j)) * Gamma w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ (hw n), ih, Finset.prod_range_succ]
    ring

private theorem prod_range_add_ne_zero {w : ℂ} (hw : ∀ k : ℕ, w + k ≠ 0) (n : ℕ) :
    ∏ j ∈ Finset.range n, (w + j) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ hw j

/-- Product factorization of the reciprocal `(gammaChoose (z + n) n)⁻¹` when `z + 1 ∉ -ℕ`. -/
theorem inv_gammaChoose_add_nat_right {z : ℂ} (hz : ∀ k : ℕ, z + 1 + k ≠ 0) (n : ℕ) :
    (gammaChoose (z + n) n)⁻¹ = (n ! : ℂ) / ∏ j ∈ Finset.range n, (z + j + 1) := by
  have h1 : ∀ k : ℕ, z + 1 ≠ -(k : ℂ) := fun k h ↦ hz k (by linear_combination h)
  have hΓ : Gamma (z + 1) ≠ 0 := Gamma_ne_zero h1
  have hprod : ∏ j ∈ Finset.range n, (z + 1 + j) ≠ 0 := prod_range_add_ne_zero hz n
  rw [gammaChoose_def, add_sub_cancel_right, Gamma_nat_eq_factorial,
    show z + n + 1 = (z + 1) + n by ring, Gamma_add_nat_eq_prod_mul_Gamma hz n]
  have hprod_eq : (∏ j ∈ Finset.range n, (z + 1 + j)) =
      ∏ j ∈ Finset.range n, (z + j + 1) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hprod_eq] at hprod ⊢
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hΓ, hprod, hn_ne]

/-- Reciprocal formula `(gammaChoose n h)⁻¹ = Γ(h + 1) Γ(n - h + 1) / n!` for all `n : ℕ` and
`h : ℂ`. -/
theorem inv_gammaChoose_nat_eq_Gamma_div (n : ℕ) (h : ℂ) :
    (gammaChoose n h)⁻¹ = Gamma (h + 1) * Gamma (n - h + 1) / (n ! : ℂ) := by
  rw [gammaChoose_def, Gamma_nat_eq_factorial, inv_div]

/-- Euler reflection product form of `(gammaChoose n h)⁻¹` for non-integer `h : ℂ`. -/
theorem inv_gammaChoose_nat_eq_sin_prod (n : ℕ) {h : ℂ} (hh : ∀ k : ℤ, h ≠ k) :
    (gammaChoose n h)⁻¹ =
      (Real.pi * h / _root_.Complex.sin (Real.pi * h)) *
        ∏ j ∈ Finset.range n, (1 - h / ((j : ℂ) + 1)) := by
  rw [inv_gammaChoose_nat_eq_Gamma_div]
  have h0 : h ≠ 0 := by simpa using hh 0
  have href :
      Gamma (h + 1) * Gamma (1 - h) = Real.pi * h / _root_.Complex.sin (Real.pi * h) := by
    rw [Gamma_add_one h h0, mul_assoc, Gamma_mul_Gamma_one_sub]
    ring
  induction n with
  | zero =>
    simpa [sub_zero, zero_add, sub_eq_add_neg, add_comm] using href
  | succ n ih =>
    have hnh : (n : ℂ) - h + 1 ≠ 0 := by
      intro heq
      exact hh (n + 1 : ℕ) (by push_cast; linear_combination -heq)
    rw [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul,
      show (n : ℂ) + 1 - h + 1 = ((n : ℂ) - h + 1) + 1 by ring,
      Gamma_add_one _ hnh, Finset.prod_range_succ]
    have heq : (Gamma (h + 1) * (((n : ℂ) - h + 1) * Gamma ((n : ℂ) - h + 1))) /
        (((n + 1 : ℕ) : ℂ) * (n ! : ℂ)) =
        (Gamma (h + 1) * Gamma (n - h + 1) / (n ! : ℂ)) * (1 - h / ((n : ℂ) + 1)) := by
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast
      field_simp [hn1, hn_ne]
      ring
    rw [heq, ih]
    ring

/-- Legendre duplication identity for `gammaChoose`: when `Γ(z + 1) ≠ 0`,
`gammaChoose (z - 1 / 2) z = gammaChoose (2 * z) z / (2 : ℂ) ^ (2 * z)`. -/
theorem gammaChoose_sub_half_self {z : ℂ} (hz : Gamma (z + 1) ≠ 0) :
    gammaChoose (z - 1 / 2) z = gammaChoose (2 * z) z / (2 : ℂ) ^ (2 * z) := by
  have h12 : Gamma (1 / 2 : ℂ) = (Real.pi.sqrt : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, _root_.Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hdup := _root_.Complex.Gamma_mul_Gamma_add_half (z + 1 / 2)
  rw [show z + 1 / 2 + 1 / 2 = z + 1 by ring, show 2 * (z + 1 / 2) = 2 * z + 1 by ring,
    show 1 - (2 * z + 1) = -(2 * z) by ring, cpow_neg] at hdup
  have hpi : (Real.pi.sqrt : ℂ) ≠ 0 :=
    _root_.Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2z : (2 : ℂ) ^ (2 * z) ≠ 0 := by simp [_root_.Complex.cpow_eq_zero_iff]
  rw [gammaChoose_def, gammaChoose_def,
    show z - 1 / 2 + 1 = z + 1 / 2 by ring,
    show z - 1 / 2 - z + 1 = 1 / 2 by ring,
    show 2 * z - z + 1 = z + 1 by ring, h12]
  have hGam : Gamma (z + 1 / 2) =
      Gamma (2 * z + 1) * ((2 : ℂ) ^ (2 * z))⁻¹ * (Real.pi.sqrt : ℂ) / Gamma (z + 1) := by
    rw [← hdup, mul_div_cancel_right₀ _ hz]
  rw [hGam]
  field_simp [hz, hpi, h2z]

/-! ### Euler Reflection and Complex Generalized Harmonic Numbers -/

/-- Euler reflection identity for `PaperLib.Complex.analyticHarmonic`: for `z ∉ ℤ`,
`H_{-z} = H_{z - 1} + π * cot(π * z)`. -/
theorem analyticHarmonic_one_sub_neg {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) :
    analyticHarmonic (-z) =
      analyticHarmonic (z - 1) + Real.pi * _root_.Complex.cot (Real.pi * z) := by
  rw [analyticHarmonic_def, analyticHarmonic_def, show -z + 1 = 1 - z by ring,
    show z - 1 + 1 = z by ring, digamma_one_sub hz]
  ring

/-- Complex generalized harmonic numbers `H_z^{(r)}` of integer order `r : ℕ`, equal to
`z` for `r = 0` (interpolating `∑_{j=1}^n j^0 = n`), `PaperLib.Complex.analyticHarmonic z` for
`r = 1`, and `ζ(r) + (-1)^(r - 1) / (r - 1)! * ψ^{(r - 1)}(z + 1)` for `r ≥ 2`. -/
def genHarmonic : ℕ → ℂ → ℂ
  | 0, z => z
  | 1, z => analyticHarmonic z
  | m + 2, z =>
      riemannZeta ((m + 2 : ℕ) : ℂ) +
        (-1 : ℂ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℂ) * polygamma (m + 1) (z + 1)

/-- Definitional unfolding of `PaperLib.Complex.genHarmonic` for `r ≥ 2`. -/
theorem genHarmonic_def (m : ℕ) (z : ℂ) :
    genHarmonic (m + 2) z =
      riemannZeta ((m + 2 : ℕ) : ℂ) +
        (-1 : ℂ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℂ) * polygamma (m + 1) (z + 1) := (rfl)

/-- Order zero `genHarmonic 0 z` equals `z`. -/
@[simp, grind =]
theorem genHarmonic_zero_left (z : ℂ) : genHarmonic 0 z = z := (rfl)

/-- Order one `genHarmonic 1 z` equals `PaperLib.Complex.analyticHarmonic z`. -/
@[simp, grind =]
theorem genHarmonic_one (z : ℂ) : genHarmonic 1 z = analyticHarmonic z := (rfl)

private theorem polygamma_one_val_eq_zeta (m : ℕ) :
    polygamma (m + 1) 1 = (-1 : ℂ) ^ (m + 2) * (((m + 1).factorial : ℕ) : ℂ) *
      riemannZeta ((m + 2 : ℕ) : ℂ) := by
  have hz1 : ∀ k : ℕ, (1 : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have hr := congrArg _root_.Complex.re hk
    simp only [one_re, neg_re, natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp := (hasSum_polygamma (by omega : 1 ≤ m + 1) hz1).tsum_eq
  have hre : 1 < ((m + 2 : ℕ) : ℂ).re := by
    simp only [natCast_re]
    exact_mod_cast (by omega : 1 < m + 2)
  rw [← hp, show m + 1 + 1 = m + 2 by omega,
    _root_.zeta_eq_tsum_one_div_nat_add_one_cpow hre, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [cpow_natCast, mul_div_assoc', mul_one]

/-- At `z = 0`, `PaperLib.Complex.genHarmonic r 0 = 0` for every `r : ℕ`. -/
@[simp, grind =]
theorem genHarmonic_zero_right (r : ℕ) : genHarmonic r 0 = 0 := by
  rcases r with _ | _ | m
  · rfl
  · exact analyticHarmonic_zero
  · rw [genHarmonic_def, zero_add, polygamma_one_val_eq_zeta]
    have hfac : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 2) = -1 := by
      rw [← pow_add, show m + 1 + (m + 2) = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    calc
      riemannZeta ((m + 2 : ℕ) : ℂ) +
          (-1 : ℂ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℂ) *
            ((-1 : ℂ) ^ (m + 2) * (((m + 1).factorial : ℕ) : ℂ) * riemannZeta ((m + 2 : ℕ) : ℂ))
        = riemannZeta ((m + 2 : ℕ) : ℂ) +
            ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 2)) * riemannZeta ((m + 2 : ℕ) : ℂ) := by
          field_simp [hfac]
      _ = 0 := by rw [hpow]; ring

/-- Shift recurrence for `PaperLib.Complex.genHarmonic`:
`H_{z + 1}^{(r)} = H_z^{(r)} + (z + 1)⁻¹ ^ r` for every `r : ℕ`. -/
theorem genHarmonic_add_one (r : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z + 1 + k ≠ 0) :
    genHarmonic r (z + 1) = genHarmonic r z + (z + 1)⁻¹ ^ r := by
  rcases r with _ | _ | m
  · simp
  · simpa using analyticHarmonic_add_one fun k h ↦ hz k (by linear_combination h)
  · rw [genHarmonic_def, genHarmonic_def, show z + 1 + 1 = (z + 1) + 1 by ring,
      polygamma_add_one (by omega : 1 ≤ m + 1) hz]
    have hfac : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
      rw [← pow_add, show m + 1 + (m + 1) = 2 * (m + 1) by omega, pow_mul]
      norm_num
    rw [show m + 1 + 1 = m + 2 by omega]
    calc
      riemannZeta ((m + 2 : ℕ) : ℂ) +
          (-1 : ℂ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℂ) *
            (polygamma (m + 1) (z + 1) +
              (-1 : ℂ) ^ (m + 1) * (((m + 1).factorial : ℕ) : ℂ) / (z + 1) ^ (m + 2))
        = riemannZeta ((m + 2 : ℕ) : ℂ) +
            (-1 : ℂ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℂ) * polygamma (m + 1) (z + 1) +
            ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) / (z + 1) ^ (m + 2) := by
          field_simp [hfac]
          ring
      _ = genHarmonic (m + 2) z + (z + 1)⁻¹ ^ (m + 2) := by
          rw [hpow, genHarmonic_def, one_div, inv_pow]

/-- At natural numbers `n : ℕ`,
`PaperLib.Complex.genHarmonic r (n : ℂ) = ∑ j ∈ Icc 1 n, (j : ℂ)⁻¹ ^ r` for every `r : ℕ`. -/
theorem genHarmonic_natCast (r n : ℕ) :
    genHarmonic r (n : ℂ) = ∑ j ∈ Finset.Icc 1 n, ((j : ℂ)⁻¹) ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hreg : ∀ k : ℕ, (n : ℂ) + 1 + k ≠ 0 := fun k hk ↦ by
      have hre := congrArg _root_.Complex.re hk
      simp only [add_re, natCast_re, one_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    rw [Nat.cast_succ, genHarmonic_add_one r hreg, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    push_cast
    rfl

/-- Iterated shift recurrence for `PaperLib.Complex.genHarmonic` for every `r : ℕ`. -/
theorem genHarmonic_add_nat (r : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z + 1 + k ≠ 0) (n : ℕ) :
    genHarmonic r (z + n) = genHarmonic r z + ∑ k ∈ Finset.range n, (z + k + 1)⁻¹ ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn : ∀ k : ℕ, z + (n : ℂ) + 1 + k ≠ 0 := fun k hk ↦
      hz (n + k) (by push_cast; linear_combination hk)
    rw [Nat.cast_succ, ← add_assoc, genHarmonic_add_one r hzn, ih, Finset.sum_range_succ]
    ring

/-! ### Complex Derivatives of Harmonic Numbers and Binomial Reciprocals -/

/-- Complex derivative of `PaperLib.Complex.analyticHarmonic`: `d/dz H_z = ζ(2) - H_z^{(2)}`. -/
theorem hasDerivAt_analyticHarmonic {z : ℂ} (hz : ∀ k : ℕ, z + 1 + k ≠ 0) :
    HasDerivAt analyticHarmonic (riemannZeta 2 - genHarmonic 2 z) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ digamma (w + 1) + Real.eulerMascheroniConstant)
      (polygamma 1 (z + 1)) z := by
    have hz' : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) := fun m hm ↦ hz m (by linear_combination hm)
    have hdg : HasDerivAt digamma (polygamma 1 (z + 1)) (z + 1) :=
      polygamma_zero ▸ hasDerivAt_polygamma 0 hz'
    have hcomp := hdg.comp z ((hasDerivAt_id' z).add_const (1 : ℂ))
    rw [mul_one] at hcomp
    simpa using hcomp.add_const (Real.eulerMascheroniConstant : ℂ)
  rw [show analyticHarmonic = fun w : ℂ ↦ digamma (w + 1) + Real.eulerMascheroniConstant from
    funext analyticHarmonic_def]
  refine hd.congr_deriv ?_
  rw [show riemannZeta 2 - genHarmonic 2 z =
      riemannZeta ((0 + 2 : ℕ) : ℂ) - genHarmonic (0 + 2) z by norm_num, genHarmonic_def]
  simp

/-- Complex derivative of `PaperLib.Complex.genHarmonic 0`: `d/dz H_z^{(0)} = 1`. -/
theorem hasDerivAt_genHarmonic_zero (z : ℂ) : HasDerivAt (genHarmonic 0) 1 z := by
  exact (hasDerivAt_id' z).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Complex derivative of `PaperLib.Complex.genHarmonic r` for `1 ≤ r`:
`d/dz H_z^{(r)} = r * (ζ(r + 1) - H_z^{(r + 1)})`. -/
theorem hasDerivAt_genHarmonic {r : ℕ} (hr : 1 ≤ r) {z : ℂ} (hz : ∀ k : ℕ, z + 1 + k ≠ 0) :
    HasDerivAt (genHarmonic r)
      ((r : ℂ) * (riemannZeta ((r + 1 : ℕ) : ℂ) - genHarmonic (r + 1) z)) z := by
  rcases r with _ | _ | m
  · omega
  · simpa [funext genHarmonic_one] using hasDerivAt_analyticHarmonic hz
  · have hz' : ∀ k : ℕ, z + 1 ≠ -(k : ℂ) := fun k hk ↦ hz k (by linear_combination hk)
    have hcomp := (hasDerivAt_polygamma (m + 1) hz').comp z ((hasDerivAt_id' z).add_const (1 : ℂ))
    rw [mul_one] at hcomp
    have hd := (hcomp.const_mul
      ((-1 : ℂ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℂ))).const_add
      (riemannZeta ((m + 2 : ℕ) : ℂ))
    refine hd.congr_deriv ?_
    rw [show (m + 2 + 1 : ℕ) = m + 1 + 2 by omega, genHarmonic_def (m + 1) z]
    have hfac1 : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : (((m + 2).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    have hfac_eq : (((m + 2).factorial : ℕ) : ℂ) =
        ((m + 2 : ℕ) : ℂ) * (((m + 1).factorial : ℕ) : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow : (-1 : ℂ) ^ (m + 2) = -(-1 : ℂ) ^ (m + 1) := by rw [pow_succ]; ring
    rw [show m + 1 + 1 = m + 2 by omega, hfac_eq, hpow]
    push_cast
    field_simp [hfac1, hfac2, hm2]
    ring

private lemma hasDerivAt_prod_range_add (a : ℂ) {z : ℂ} (hz : ∀ k : ℕ, z + a + k ≠ 0) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ ∏ j ∈ Finset.range n, (w + a + j))
      ((∏ j ∈ Finset.range n, (z + a + j)) * ∑ j ∈ Finset.range n, (z + a + j)⁻¹) z := by
  induction n with
  | zero => simp [hasDerivAt_const]
  | succ m ih =>
    have hzm : z + a + (m : ℂ) ≠ 0 := hz m
    have hP_ne : (∏ j ∈ Finset.range m, (z + a + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j
    have hm_d : HasDerivAt (fun w : ℂ ↦ w + a + (m : ℂ)) 1 z := by
      simpa using ((hasDerivAt_id' z).add_const a).add_const (m : ℂ)
    have hmul := ih.mul hm_d
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · simp [Finset.prod_range_succ]
    · rw [Finset.prod_range_succ, Finset.sum_range_succ]
      field_simp [hP_ne, hzm]

/-- Complex derivative of `w ↦ (gammaChoose (w + n) n)⁻¹`. -/
theorem hasDerivAt_inv_gammaChoose_add_nat_right {z : ℂ} (hz : ∀ k : ℕ, z + 1 + k ≠ 0) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ (gammaChoose (w + n) n)⁻¹)
      (-(gammaChoose (z + n) n)⁻¹ * (analyticHarmonic (z + n) - analyticHarmonic z)) z := by
  have hz' : ∀ k : ℕ, z + 1 ≠ -(k : ℂ) := fun k hk ↦ hz k (by linear_combination hk)
  have hz_shift : ∀ k : ℕ, z + 1 + k ≠ 0 := hz
  have ho : IsOpen {w : ℂ | ∀ k : ℕ, w + 1 + k ≠ 0} := by
    have heq : {w : ℂ | ∀ k : ℕ, w + 1 + k ≠ 0} =
        (fun w : ℂ ↦ w + 1) ⁻¹' {u : ℂ | ∀ k : ℕ, u + k ≠ 0} := by
      ext w; simp [add_assoc]
    rw [heq]
    exact isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)
  have hev : (fun w : ℂ ↦ (gammaChoose (w + n) n)⁻¹) =ᶠ[𝓝 z]
      fun w ↦ (n ! : ℂ) / ∏ j ∈ Finset.range n, (w + j + 1) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact inv_gammaChoose_add_nat_right hw n
  have hP_ne : (∏ j ∈ Finset.range n, (z + j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by rw [add_right_comm]; exact hz_shift j
  have hP_deriv : HasDerivAt (fun w : ℂ ↦ ∏ j ∈ Finset.range n, (w + j + 1))
      ((∏ j ∈ Finset.range n, (z + j + 1)) * ∑ j ∈ Finset.range n, (z + j + 1)⁻¹) z := by
    have hd := hasDerivAt_prod_range_add 1 hz_shift n
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · refine Finset.prod_congr rfl fun j _ ↦ ?_; ring
    · have h1 : (∏ j ∈ Finset.range n, (z + 1 + j)) =
          ∏ j ∈ Finset.range n, (z + j + 1) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      have h2 : ∑ j ∈ Finset.range n, (z + 1 + j)⁻¹ =
          ∑ j ∈ Finset.range n, (z + j + 1)⁻¹ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [add_right_comm]
      rw [h1, h2]
  have hdiv := (hasDerivAt_const z (n ! : ℂ)).div hP_deriv hP_ne
  have hev' : (fun w : ℂ ↦ (gammaChoose (w + n) n)⁻¹) =ᶠ[𝓝 z]
      ((fun _ : ℂ ↦ (n ! : ℂ)) / fun w : ℂ ↦ ∏ j ∈ Finset.range n, (w + j + 1)) := by
    filter_upwards [hev] with w hw
    exact hw
  refine (hdiv.congr_of_eventuallyEq hev').congr_deriv ?_
  have hsum : ∑ k ∈ Finset.range n, (z + 1 + k)⁻¹ = ∑ j ∈ Finset.range n, (z + j + 1)⁻¹ :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [add_right_comm]
  rw [inv_gammaChoose_add_nat_right hz n, analyticHarmonic_add_nat hz' n, hsum]
  field_simp [hP_ne]
  ring

/-- Complex derivative of `w ↦ (gammaChoose n w)⁻¹` away from the Gamma poles at negative
integers (`h + 1 ∉ -ℕ` and `n - h + 1 ∉ -ℕ`, permitting integers `h ∈ {0, ..., n}`). -/
theorem hasDerivAt_inv_gammaChoose_nat_right (n : ℕ) {h : ℂ}
    (hh1 : ∀ k : ℕ, h + 1 + k ≠ 0) (hh2 : ∀ k : ℕ, (n : ℂ) - h + 1 + k ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (gammaChoose (n : ℂ) w)⁻¹)
      ((gammaChoose (n : ℂ) h)⁻¹ * (analyticHarmonic h - analyticHarmonic (n - h))) h := by
  have h1 : ∀ k : ℕ, h + 1 ≠ -(k : ℂ) := fun k hk ↦ hh1 k (by linear_combination hk)
  have h2 : ∀ k : ℕ, (n : ℂ) - h + 1 ≠ -(k : ℂ) := fun k hk ↦ hh2 k (by linear_combination hk)
  have hd1 : HasDerivAt (fun w : ℂ ↦ Gamma (w + 1)) (Gamma (h + 1) * digamma (h + 1)) h := by
    have hg := (differentiableAt_Gamma _ h1).hasDerivAt.comp h ((hasDerivAt_id' h).add_const 1)
    rw [mul_one] at hg
    refine hg.congr_deriv ?_
    rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero h1)]
  have hd2 : HasDerivAt (fun w : ℂ ↦ Gamma ((n : ℂ) - w + 1))
      (-Gamma ((n : ℂ) - h + 1) * digamma ((n : ℂ) - h + 1)) h := by
    have hg := (differentiableAt_Gamma _ h2).hasDerivAt.comp h
      (((hasDerivAt_id' h).const_sub (n : ℂ)).add_const 1)
    refine hg.congr_deriv ?_
    rw [digamma_def, logDeriv_apply]
    have hne : Gamma ((n : ℂ) - h + 1) ≠ 0 := Gamma_ne_zero h2
    field_simp [hne]
  have hprod := (hd1.mul hd2).div_const (n ! : ℂ)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    inv_gammaChoose_nat_eq_Gamma_div n w)).congr_deriv ?_
  rw [inv_gammaChoose_nat_eq_Gamma_div, analyticHarmonic_def, analyticHarmonic_def]
  ring

/-- Complex derivative of `w ↦ Gamma (w + a) / Gamma (w + b)` away from the poles `z + a ∉ -ℕ`
and `z + b ∉ -ℕ`. -/
theorem hasDerivAt_gamma_add_div_gamma_add (a b : ℂ) {z : ℂ}
    (ha : ∀ k : ℕ, z + a + k ≠ 0) (hb : ∀ k : ℕ, z + b + k ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ Gamma (w + a) / Gamma (w + b))
      ((Gamma (z + a) / Gamma (z + b)) *
        (analyticHarmonic (z + a - 1) - analyticHarmonic (z + b - 1))) z := by
  have ha' : ∀ k : ℕ, z + a ≠ -(k : ℂ) := fun k hk ↦ ha k (by linear_combination hk)
  have hb' : ∀ k : ℕ, z + b ≠ -(k : ℂ) := fun k hk ↦ hb k (by linear_combination hk)
  have hd1 : HasDerivAt (fun w : ℂ ↦ Gamma (w + a)) (Gamma (z + a) * digamma (z + a)) z := by
    have hg := (differentiableAt_Gamma _ ha').hasDerivAt.comp z ((hasDerivAt_id' z).add_const a)
    rw [mul_one] at hg
    refine hg.congr_deriv ?_
    rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero ha')]
  have hd2 : HasDerivAt (fun w : ℂ ↦ Gamma (w + b)) (Gamma (z + b) * digamma (z + b)) z := by
    have hg := (differentiableAt_Gamma _ hb').hasDerivAt.comp z ((hasDerivAt_id' z).add_const b)
    rw [mul_one] at hg
    refine hg.congr_deriv ?_
    rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero hb')]
  have hne : Gamma (z + b) ≠ 0 := Gamma_ne_zero hb'
  refine (hd1.div hd2 hne).congr_deriv ?_
  rw [analyticHarmonic_def, analyticHarmonic_def, sub_add_cancel, sub_add_cancel]
  field_simp [hne]
  ring

/-- Complex derivative of `w ↦ Gamma (w + 1) / Gamma (w + n + 1 / 2)`. -/
theorem hasDerivAt_gamma_add_one_div_gamma_add_half {z : ℂ} (n : ℕ)
    (hz1 : ∀ k : ℕ, z + 1 + k ≠ 0) (hz2 : ∀ k : ℕ, z + n + 1 / 2 + k ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ Gamma (w + 1) / Gamma (w + n + 1 / 2))
      ((Gamma (z + 1) / Gamma (z + n + 1 / 2)) *
        (analyticHarmonic z - analyticHarmonic (z + n - 1 / 2))) z := by
  have hb : ∀ k : ℕ, z + ((n : ℂ) + 1 / 2) + k ≠ 0 := fun k hk ↦
    hz2 k (by linear_combination hk)
  have h := hasDerivAt_gamma_add_div_gamma_add 1 ((n : ℂ) + 1 / 2) hz1 hb
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by ring_nf)).congr_deriv ?_
  have h1 : z + 1 - 1 = z := by ring
  have h2 : z + ((n : ℂ) + 1 / 2) - 1 = z + n - 1 / 2 := by ring
  have h3 : z + ((n : ℂ) + 1 / 2) = z + n + 1 / 2 := by ring
  rw [h1, h2, h3]

end PaperLib.Complex
