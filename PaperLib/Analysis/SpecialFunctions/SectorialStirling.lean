module

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Arbitrary-Order Sectorial Stirling Asymptotics for `logGamma` and `Gamma`

Building on `TauCeti.logGamma` and `TauCeti.logGamma_add_one`
(`TauCeti.Analysis.SpecialFunctions.Gamma.Log`), the leading sectorial bound
`TauCeti.norm_stirlingRemainder_lt_of_abs_arg_le`
(`TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector`), and the periodic Bernoulli kernels
`Asymptotics.periodicBernoulli` and envelope constants `Asymptotics.bernoulliPolyBound`
(`PaperLib.Analysis.Asymptotics.EulerMaclaurin`), this module develops the all-orders complex
Stirling–Bernoulli asymptotic expansion on every closed sector `|s.arg| ≤ π - δ` (`0 < δ < π`):

1. **Truncated Stirling–Bernoulli series and remainders**: defines `Complex.stirlingApprox` and
   `Complex.stirlingRemainder`, proves odd-Bernoulli parity invariance
   `Complex.stirlingApprox_two_mul_eq`, bridges to even-Bernoulli sums on `Finset.range M` and
   `Real.log` on `(0, ∞)`, and reconciles `Complex.stirlingRemainder 2` with the second-order
   right-half-plane remainder.
2. **All-orders periodic Bernoulli integral representation**: proves for every `p ≥ 1` the exact
   unit-shift difference formula `Complex.stirlingRemainder_sub_add_one` and for every `p ≥ 2` and
   `s ∈ slitPlane` the convergent improper integral identity
   `Complex.stirlingRemainder_eq_integral`:
   `stirlingRemainder p s = -p⁻¹ * ∫ t > 0, periodicBernoulli p t / (s + t) ^ p dt`.
3. **Uniform sectorial error bounds and multiplicative Gamma asymptotics**: establishes explicit
   and `IsBigO` $O(\|s\|^{-N})$ and even-order $O(\|s\|^{-2M})$ bounds for `TauCeti.logGamma` on
   `|s.arg| ≤ π - δ`, together with relative multiplicative bounds for
   `Complex.Gamma s / Complex.exp (Complex.stirlingApprox N s) - 1`, nontrivial real-axis
   witnesses, and a negative-axis pole sharpness witness showing `0 < δ` cannot be omitted.

## Main declarations

* `Complex.stirlingApprox`, `Complex.stirlingApprox_def`, `Complex.stirlingApprox_zero`,
  `Complex.stirlingApprox_succ`, `Complex.stirlingApprox_one`,
  `Complex.stirlingApprox_two_mul_eq`, `Complex.stirlingApprox_two_eq_one`,
  `Complex.stirlingApprox_two_mul_sub_one_eq_sum_range`, `Complex.stirlingApprox_ofReal`:
  truncated complex Stirling–Bernoulli series, parity collapses, and positive-real compatibility.
* `Complex.stirlingRemainder`, `Complex.stirlingRemainder_def`,
  `Complex.stirlingRemainder_zero`, `Complex.stirlingRemainder_one`,
  `Complex.stirlingRemainder_two`, `Complex.stirlingRemainder_succ_succ`,
  `Complex.stirlingRemainder_ofReal`: order-`p` Stirling–Bernoulli remainder on `ℂ`.
* `Complex.stirlingRemainder_sub_add_one`,
  `Complex.integrableOn_periodicBernoulli_div_add_pow`,
  `Complex.stirlingRemainder_eq_integral`: unit-shift Bernoulli integral identity (`1 ≤ p`) and
  exact half-line periodic Bernoulli integral representation (`2 ≤ p`, `s ∈ slitPlane`).
* `Complex.stirlingSectorConst`, `Complex.stirlingSectorConst_def`,
  `Complex.stirlingSectorConst_nonneg`, `Complex.norm_logGamma_sub_stirlingApprox_le`,
  `Complex.norm_logGamma_sub_stirlingApprox_even_le`,
  `Complex.exists_norm_logGamma_sub_stirlingApprox_le`,
  `Complex.exists_norm_logGamma_sub_stirlingApprox_even_le`,
  `Complex.isBigO_logGamma_sub_stirlingApprox`,
  `Complex.isBigO_logGamma_sub_stirlingApprox_even`: explicit, existential, and `IsBigO`
  sectorial Stirling error bounds of arbitrary order `N` and even order `2M`.
* `Complex.norm_Gamma_div_exp_stirlingApprox_sub_one_le`,
  `Complex.exists_norm_Gamma_div_exp_stirlingApprox_sub_one_le`,
  `Complex.exists_norm_Gamma_div_exp_stirlingApprox_even_sub_one_le`: relative multiplicative
  sectorial Stirling bounds for `Complex.Gamma s`.
* `Complex.norm_stirlingRemainder_two_one_lt`,
  `Complex.not_exists_uniform_bound_Gamma_div_exp_stirlingApprox_all_arg`: concrete real-axis
  evaluation witness and negative-real-axis pole sharpness counterexample.

## References

* Alexander K. Hartmann, Alexandre Krajenbrink, Pierre Le Doussal, *Probing the large deviations
  for the Beta random walk in random medium*, arXiv:2307.15041 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral Asymptotics Bornology
open scoped Nat

namespace Complex

private theorem add_ofReal_mem_slitPlane_of_nonneg {s : ℂ} (hs : s ∈ slitPlane) {t : ℝ}
    (ht : 0 ≤ t) : s + (t : ℂ) ∈ slitPlane := by
  simpa only [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht

private theorem add_ofReal_ne_zero_of_mem_slitPlane {s : ℂ} (hs : s ∈ slitPlane) {t : ℝ}
    (ht : 0 ≤ t) : s + (t : ℂ) ≠ 0 :=
  slitPlane_ne_zero (add_ofReal_mem_slitPlane_of_nonneg hs ht)

/-! ### 1. Truncated Stirling–Bernoulli series and remainders -/

/-- The `K`-th truncated complex Stirling–Bernoulli approximation to `TauCeti.logGamma s`:
`(s - 1 / 2) * log s - s + log (2 * π) / 2 + ∑ k ∈ Icc 1 K, B_{k + 1} / (k * (k + 1) * s ^ k)`. -/
noncomputable def stirlingApprox (K : ℕ) (s : ℂ) : ℂ :=
  (s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ) +
    ∑ k ∈ Finset.Icc 1 K,
      ((_root_.bernoulli (k + 1) : ℝ) : ℂ) / ((k : ℂ) * ((k : ℂ) + 1) * s ^ k)

/-- Definitional unfolding of `Complex.stirlingApprox`. -/
theorem stirlingApprox_def (K : ℕ) (s : ℂ) :
    stirlingApprox K s =
      (s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ) +
        ∑ k ∈ Finset.Icc 1 K,
          ((_root_.bernoulli (k + 1) : ℝ) : ℂ) / ((k : ℂ) * ((k : ℂ) + 1) * s ^ k) :=
  rfl

@[simp, grind =]
theorem stirlingApprox_zero (s : ℂ) :
    stirlingApprox 0 s =
      (s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ) := by
  simp [stirlingApprox_def]

/-- Successor recurrence in the truncation degree `K` for `Complex.stirlingApprox`. -/
theorem stirlingApprox_succ (K : ℕ) (s : ℂ) :
    stirlingApprox (K + 1) s =
      stirlingApprox K s +
        ((_root_.bernoulli (K + 2) : ℝ) : ℂ) /
          (((K : ℂ) + 1) * ((K : ℂ) + 2) * s ^ (K + 1)) := by
  rw [stirlingApprox_def, stirlingApprox_def,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 K)]
  push_cast
  ring

/-- First-order Stirling–Bernoulli approximation `(s - 1/2) log s - s + log(2π)/2 + (12 s)⁻¹`. -/
theorem stirlingApprox_one (s : ℂ) :
    stirlingApprox 1 s =
      (s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * s)⁻¹ := by
  rw [stirlingApprox_succ 0 s, stirlingApprox_zero]
  simp only [Nat.cast_zero, zero_add, pow_one, _root_.bernoulli_two,
    Rat.cast_inv, Rat.cast_ofNat, ofReal_inv, ofReal_ofNat]
  ring

/-- Because odd Bernoulli numbers `B_{2M + 1}` vanish for `M ≥ 1`, truncating `stirlingApprox` at
even degree `2 * M` equals truncating at `2 * M - 1`. -/
theorem stirlingApprox_two_mul_eq {M : ℕ} (hM : 1 ≤ M) (s : ℂ) :
    stirlingApprox (2 * M) s = stirlingApprox (2 * M - 1) s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hsub : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
  have hrew : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
  rw [hsub, hrew, stirlingApprox_succ]
  have hodd : _root_.bernoulli (2 * d + 1 + 2) = 0 :=
    _root_.bernoulli_eq_zero_of_odd ⟨d + 1, by ring⟩ (by omega)
  simp [hodd]

/-- Specialization of `stirlingApprox_two_mul_eq` at `M = 1`: `stirlingApprox 2 = stirlingApprox 1`
since `B_3 = 0`. -/
@[simp]
theorem stirlingApprox_two_eq_one (s : ℂ) :
    stirlingApprox 2 s = stirlingApprox 1 s :=
  stirlingApprox_two_mul_eq le_rfl s

/-- Equivalence between the odd-cutoff sum `stirlingApprox (2 * M - 1)` and the `Finset.range M`
sum over even Bernoulli numbers `B_{2(j + 1)}` (for all `M : ℕ`, including `M = 0`). -/
theorem stirlingApprox_two_mul_sub_one_eq_sum_range (M : ℕ) (s : ℂ) :
    stirlingApprox (2 * M - 1) s =
      (s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ) +
        ∑ j ∈ Finset.range M,
          ((_root_.bernoulli (2 * (j + 1)) : ℝ) : ℂ) /
            ((2 * ((j : ℂ) + 1)) * (2 * (j : ℂ) + 1) * s ^ (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases eq_or_ne M 0 with rfl | hM0
    · rw [show 2 * (0 + 1) - 1 = 1 by rfl, stirlingApprox_one, Finset.range_one,
        Finset.sum_singleton]
      simp only [Nat.cast_zero, zero_add, mul_one, mul_zero, pow_one,
        _root_.bernoulli_two, Rat.cast_inv, Rat.cast_ofNat, ofReal_inv, ofReal_ofNat]
      ring
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have htop : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
      rw [htop, stirlingApprox_succ (2 * M) s, stirlingApprox_two_mul_eq hM1 s, ih,
        Finset.sum_range_succ, add_assoc]
      congr 2
      rw [show 2 * M + 2 = 2 * (M + 1) by omega]
      congr 1
      push_cast
      ring

/-- Compatibility of `Complex.stirlingApprox` with real-valued Stirling sums along `(0, ∞)`. -/
theorem stirlingApprox_ofReal (K : ℕ) {x : ℝ} (hx : 0 < x) :
    stirlingApprox K (x : ℂ) =
      (((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2 +
        ∑ k ∈ Finset.Icc 1 K,
          (_root_.bernoulli (k + 1) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * x ^ k) : ℝ) : ℂ) := by
  rw [stirlingApprox_def, ← Complex.ofReal_log hx.le]
  push_cast
  rfl

/-- The order-`p` complex Stirling–Bernoulli remainder
`TauCeti.logGamma s - Complex.stirlingApprox (p - 1) s` (`p ≥ 1` corresponds to truncating after
`p - 1` inverse powers of `s`). -/
noncomputable def stirlingRemainder (p : ℕ) (s : ℂ) : ℂ :=
  TauCeti.logGamma s - stirlingApprox (p - 1) s

/-- Definitional unfolding of `Complex.stirlingRemainder`. -/
theorem stirlingRemainder_def (p : ℕ) (s : ℂ) :
    stirlingRemainder p s = TauCeti.logGamma s - stirlingApprox (p - 1) s :=
  rfl

@[simp, grind =]
theorem stirlingRemainder_zero (s : ℂ) :
    stirlingRemainder 0 s =
      TauCeti.logGamma s -
        ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ)) := by
  simp [stirlingRemainder_def]

@[simp, grind =]
theorem stirlingRemainder_one (s : ℂ) :
    stirlingRemainder 1 s =
      TauCeti.logGamma s -
        ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ)) := by
  simp [stirlingRemainder_def]

/-- Second-order Stirling remainder formula. -/
theorem stirlingRemainder_two (s : ℂ) :
    stirlingRemainder 2 s =
      TauCeti.logGamma s -
        ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * s)⁻¹) := by
  rw [stirlingRemainder_def, show 2 - 1 = 1 by rfl, stirlingApprox_one]

/-- Step recurrence between consecutive Stirling remainders `p + 1` and `p + 2`. -/
theorem stirlingRemainder_succ_succ (p : ℕ) (s : ℂ) :
    stirlingRemainder (p + 2) s =
      stirlingRemainder (p + 1) s -
        ((_root_.bernoulli (p + 2) : ℝ) : ℂ) /
          (((p : ℂ) + 1) * ((p : ℂ) + 2) * s ^ (p + 1)) := by
  rw [stirlingRemainder_def, stirlingRemainder_def,
    show p + 2 - 1 = p + 1 by omega, show p + 1 - 1 = p by omega, stirlingApprox_succ]
  ring

/-- Compatibility of `Complex.stirlingRemainder` with `Real.log (Real.Gamma x)` on `(0, ∞)`. -/
theorem stirlingRemainder_ofReal (p : ℕ) {x : ℝ} (hx : 0 < x) :
    stirlingRemainder p (x : ℂ) =
      ((Real.log (Real.Gamma x) -
        ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2 +
          ∑ k ∈ Finset.Icc 1 (p - 1),
            (_root_.bernoulli (k + 1) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * x ^ k)) : ℝ) : ℂ) := by
  rw [stirlingRemainder_def, TauCeti.logGamma_ofReal hx, stirlingApprox_ofReal (p - 1) hx]
  push_cast
  rfl

/-! ### 2. Unit-shift difference and periodic Bernoulli integral representation -/

private theorem hasDerivAt_inv_add_ofReal_pow {s : ℂ} {u : ℝ} (hne : s + (u : ℂ) ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) :
    HasDerivAt (fun y : ℝ ↦ ((s + (y : ℂ)) ^ p)⁻¹)
      (-(p : ℂ) / (s + (u : ℂ)) ^ (p + 1)) u := by
  have hadd : HasDerivAt (fun z : ℂ ↦ s + z) 1 (u : ℂ) := (hasDerivAt_id (u : ℂ)).const_add s
  have hpow :
      HasDerivAt (fun z : ℂ ↦ (s + z) ^ p) ((p : ℂ) * (s + (u : ℂ)) ^ (p - 1)) (u : ℂ) := by
    simpa [Pi.pow_def] using hadd.pow p
  have h := (hpow.inv (pow_ne_zero p hne)).comp_ofReal
  refine h.congr_deriv ?_
  have hpow2 : ((s + (u : ℂ)) ^ p) ^ 2 = (s + (u : ℂ)) ^ (p - 1) * (s + (u : ℂ)) ^ (p + 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hpow2]
  have hne1 : (s + (u : ℂ)) ^ (p - 1) ≠ 0 := pow_ne_zero _ hne
  have hne2 : (s + (u : ℂ)) ^ (p + 1) ≠ 0 := pow_ne_zero _ hne
  field_simp [hne1, hne2]

private theorem stirlingRemainder_one_sub_add_one {s : ℂ} (hs : s ∈ slitPlane) :
    stirlingRemainder 1 s - stirlingRemainder 1 (s + 1) =
      -∫ u in (0 : ℝ)..1, (bernoulliFun 1 u : ℂ) / (s + (u : ℂ)) := by
  let G : ℝ → ℂ := fun u ↦ (u : ℂ) - (s + 1 / 2) * Complex.log (s + (u : ℂ))
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G ((bernoulliFun 1 u : ℂ) / (s + (u : ℂ))) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hsu : s + (u : ℂ) ∈ slitPlane := add_ofReal_mem_slitPlane_of_nonneg hs hu.1
    have hne : s + (u : ℂ) ≠ 0 := slitPlane_ne_zero hsu
    have h_ofR : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 u := (hasDerivAt_id (u : ℂ)).comp_ofReal
    have h_log : HasDerivAt (fun y : ℝ ↦ Complex.log (s + (y : ℂ))) ((s + (u : ℂ))⁻¹) u := by
      simpa using ((Complex.hasDerivAt_log hsu).comp (u : ℂ)
        ((hasDerivAt_id (u : ℂ)).const_add s)).comp_ofReal
    refine (h_ofR.sub (h_log.const_mul (s + 1 / 2))).congr_deriv ?_
    rw [bernoulliFun_one]
    push_cast
    field_simp [hne]
    ring
  have hcont : ContinuousOn (fun u : ℝ ↦ (bernoulliFun 1 u : ℂ) / (s + (u : ℂ))) (Icc 0 1) :=
    (continuous_ofReal.comp (continuous_bernoulliFun 1)).continuousOn.div
      (continuousOn_const.add continuous_ofReal.continuousOn)
      fun _ hu ↦ add_ofReal_ne_zero_of_mem_slitPlane hs hu.1
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [hint, stirlingRemainder_one, stirlingRemainder_one, TauCeti.logGamma_add_one hs]
  simp only [G, ofReal_one, ofReal_zero, add_zero]
  ring

private theorem integral_bernoulliFun_div_step {s : ℂ} (hs : s ∈ slitPlane) {p : ℕ}
    (hp : 1 ≤ p) :
    -((p : ℂ)⁻¹) * (∫ u in (0 : ℝ)..1, (bernoulliFun p u : ℂ) / (s + (u : ℂ)) ^ p) =
      ((_root_.bernoulli (p + 1) : ℝ) : ℂ) /
          ((p : ℂ) * ((p : ℂ) + 1) * s ^ p) -
        ((_root_.bernoulli (p + 1) : ℝ) : ℂ) /
          ((p : ℂ) * ((p : ℂ) + 1) * (s + 1) ^ p) -
        (((p : ℂ) + 1)⁻¹) *
          ∫ u in (0 : ℝ)..1, (bernoulliFun (p + 1) u : ℂ) / (s + (u : ℂ)) ^ (p + 1) := by
  let H : ℝ → ℂ := fun u ↦
    ((bernoulliFun (p + 1) u / ((p : ℝ) + 1) : ℝ) : ℂ) * ((s + (u : ℂ)) ^ p)⁻¹
  have hp1_ne : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_pos p).ne'
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt H
        ((bernoulliFun p u : ℂ) / (s + (u : ℂ)) ^ p -
          ((p : ℂ) / ((p : ℂ) + 1)) *
            ((bernoulliFun (p + 1) u : ℂ) / (s + (u : ℂ)) ^ (p + 1))) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hne : s + (u : ℂ) ≠ 0 := add_ofReal_ne_zero_of_mem_slitPlane hs hu.1
    have hbp : HasDerivAt (fun y : ℝ ↦ bernoulliFun (p + 1) y / ((p : ℝ) + 1))
        ((((p + 1 : ℕ) : ℝ) * bernoulliFun p u) / ((p : ℝ) + 1)) u :=
      (hasDerivAt_bernoulliFun (p + 1) u).div_const ((p : ℝ) + 1)
    have hbpC : HasDerivAt (fun y : ℝ ↦ ((bernoulliFun (p + 1) y / ((p : ℝ) + 1) : ℝ) : ℂ))
        (bernoulliFun p u : ℂ) u := by
      refine hbp.ofReal_comp.congr_deriv ?_
      have hp1R : ((p : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hp1R]
    have hprod := hbpC.mul (hasDerivAt_inv_add_ofReal_pow hne hp)
    refine hprod.congr_deriv ?_
    simp only [ofReal_div, ofReal_add, ofReal_natCast, ofReal_one]
    field_simp [hp1_ne, pow_ne_zero p hne, pow_ne_zero (p + 1) hne]
    ring
  have hcont1 : ContinuousOn
      (fun u : ℝ ↦ (bernoulliFun p u : ℂ) / (s + (u : ℂ)) ^ p) (Icc 0 1) :=
    (continuous_ofReal.comp (continuous_bernoulliFun p)).continuousOn.div
      ((continuousOn_const.add continuous_ofReal.continuousOn).pow p)
      fun _ hu ↦ pow_ne_zero p (add_ofReal_ne_zero_of_mem_slitPlane hs hu.1)
  have hcont2 : ContinuousOn
      (fun u : ℝ ↦ ((p : ℂ) / ((p : ℂ) + 1)) *
        ((bernoulliFun (p + 1) u : ℂ) / (s + (u : ℂ)) ^ (p + 1))) (Icc 0 1) :=
    continuousOn_const.mul
      ((continuous_ofReal.comp (continuous_bernoulliFun (p + 1))).continuousOn.div
        ((continuousOn_const.add continuous_ofReal.continuousOn).pow (p + 1))
        fun _ hu ↦ pow_ne_zero (p + 1) (add_ofReal_ne_zero_of_mem_slitPlane hs hu.1))
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ (bernoulliFun p u : ℂ) / (s + (u : ℂ)) ^ p) volume 0 1 :=
    hcont1.intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ ((p : ℂ) / ((p : ℂ) + 1)) *
        ((bernoulliFun (p + 1) u : ℂ) / (s + (u : ℂ)) ^ (p + 1))) volume 0 1 :=
    hcont2.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hend : bernoulliFun (p + 1) 1 = (_root_.bernoulli (p + 1) : ℝ) := by
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega : p + 1 ≠ 1)]
    exact bernoulliFun_eval_zero (p + 1)
  have hH1 : H 1 = ((_root_.bernoulli (p + 1) : ℝ) : ℂ) / (((p : ℂ) + 1) * (s + 1) ^ p) := by
    simp only [H, hend, ofReal_div, ofReal_add, ofReal_natCast, ofReal_one, ofReal_ratCast]
    field_simp [hp1_ne, pow_ne_zero p (add_ofReal_ne_zero_of_mem_slitPlane hs zero_le_one)]
  have hH0 : H 0 = ((_root_.bernoulli (p + 1) : ℝ) : ℂ) / (((p : ℂ) + 1) * s ^ p) := by
    simp only [H, bernoulliFun_eval_zero, ofReal_div, ofReal_add, ofReal_natCast, ofReal_one,
      ofReal_zero, add_zero, ofReal_ratCast]
    field_simp [hp1_ne, pow_ne_zero p (slitPlane_ne_zero hs)]
  rw [hH1, hH0] at hftc
  have hs0 : s ^ p ≠ 0 := pow_ne_zero p (slitPlane_ne_zero hs)
  have hs1 : (s + 1) ^ p ≠ 0 := pow_ne_zero p (add_ofReal_ne_zero_of_mem_slitPlane hs zero_le_one)
  have hrat :
      -((p : ℂ)⁻¹) *
          (((_root_.bernoulli (p + 1) : ℝ) : ℂ) / (((p : ℂ) + 1) * (s + 1) ^ p) -
            ((_root_.bernoulli (p + 1) : ℝ) : ℂ) / (((p : ℂ) + 1) * s ^ p)) =
        ((_root_.bernoulli (p + 1) : ℝ) : ℂ) / ((p : ℂ) * ((p : ℂ) + 1) * s ^ p) -
          ((_root_.bernoulli (p + 1) : ℝ) : ℂ) / ((p : ℂ) * ((p : ℂ) + 1) * (s + 1) ^ p) := by
    field_simp [hp_ne, hp1_ne, hs0, hs1]
    ring
  have hp_cancel : -((p : ℂ)⁻¹) * ((p : ℂ) / ((p : ℂ) + 1)) = -(((p : ℂ) + 1)⁻¹) := by
    field_simp [hp_ne, hp1_ne]
  linear_combination -((p : ℂ)⁻¹) * hftc + hrat +
    hp_cancel * (∫ u in (0 : ℝ)..1, (bernoulliFun (p + 1) u : ℂ) / (s + (u : ℂ)) ^ (p + 1))

/-- Exact unit-shift Bernoulli polynomial integral identity for `Complex.stirlingRemainder`:
for every `p ≥ 1` and `s ∈ slitPlane`,
`stirlingRemainder p s - stirlingRemainder p (s + 1) = -p⁻¹ * ∫_0^1 B_p(u) / (s + u)^p du`. -/
theorem stirlingRemainder_sub_add_one {p : ℕ} (hp : 1 ≤ p) {s : ℂ} (hs : s ∈ slitPlane) :
    stirlingRemainder p s - stirlingRemainder p (s + 1) =
      -((p : ℂ)⁻¹) * ∫ u in (0 : ℝ)..1, (bernoulliFun p u : ℂ) / (s + (u : ℂ)) ^ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction m with
  | zero =>
    simpa using stirlingRemainder_one_sub_add_one hs
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hstep := integral_bernoulliFun_div_step hs hm1
    have hih := ih hm1
    have hrec_s := stirlingRemainder_succ_succ m s
    have hrec_s1 := stirlingRemainder_succ_succ m (s + 1)
    rw [← hih] at hstep
    rw [show m + 1 + 1 = m + 2 by omega] at hstep ⊢
    have hcast1 : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
    have hcast2 : ((m + 2 : ℕ) : ℂ) = (m : ℂ) + 2 := by push_cast; ring
    have hrew : ((m : ℂ) + 1 + 1) = (m : ℂ) + 2 := by ring
    rw [hcast1, hrew] at hstep
    rw [hcast2]
    linear_combination hrec_s - hrec_s1 + hstep

/-- Half-line power integral `∫_{t > 0} ((a + t) ^ (m + 2))⁻¹ dt = ((m + 1) * a ^ (m + 1))⁻¹` for
`0 < a` and `m : ℕ`, bundled with `IntegrableOn`. -/
private theorem integrableOn_and_integral_Ioi_inv_add_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ ((a + t) ^ (m + 2))⁻¹) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ((a + t) ^ (m + 2))⁻¹ =
        (((m : ℝ) + 1) * a ^ (m + 1))⁻¹ := by
  let F : ℝ → ℝ := fun t ↦ -(((m : ℝ) + 1) * (a + t) ^ (m + 1))⁻¹
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    have hden_ne : ((m : ℝ) + 1) * (a + 0) ^ (m + 1) ≠ 0 := by positivity
    exact ((continuousAt_const.mul
      ((continuousAt_const.add continuousAt_id).pow (m + 1))).inv₀ hden_ne).neg
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (((a + t) ^ (m + 2))⁻¹) t := by
    intro t (ht : 0 < t)
    have hat : 0 < a + t := by linarith
    have hd_inner : HasDerivAt (fun y : ℝ ↦ ((m : ℝ) + 1) * (a + y) ^ (m + 1))
        (((m : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) * (a + t) ^ m)) t := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (a + y) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (a + t) ^ m) t := by
        simpa [Pi.pow_def] using ((hasDerivAt_id t).const_add a).pow (m + 1)
      exact h1.const_mul ((m : ℝ) + 1)
    have hinv := (hd_inner.inv (by positivity)).neg
    refine hinv.congr_deriv ?_
    push_cast
    have hpow : ((a + t) ^ (m + 1)) ^ 2 = (a + t) ^ m * (a + t) ^ (m + 2) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [mul_pow, hpow]
    field_simp [hm1_pos.ne', pow_ne_zero m hat.ne', pow_ne_zero (m + 2) hat.ne']
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hatTop : Tendsto (fun t : ℝ ↦ ((m : ℝ) + 1) * (a + t) ^ (m + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hm1_pos
        ((tendsto_pow_atTop (Nat.succ_ne_zero m)).comp
          (tendsto_atTop_add_const_left atTop a tendsto_id))
    simpa [F] using (tendsto_inv_atTop_zero.comp hatTop).neg
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ ((a + t) ^ (m + 2))⁻¹ := fun t (ht : 0 < t) ↦ by
    have : 0 < a + t := by linarith
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim]
  simp [F]

private theorem exists_sector_margin_of_mem_slitPlane {s : ℂ} (hs : s ∈ slitPlane) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ |s.arg| ≤ Real.pi - δ := by
  have hlt : |s.arg| < Real.pi := by
    rcases lt_or_eq_of_le (abs_arg_le_pi s) with h | h
    · exact h
    · exfalso
      rcases (abs_eq Real.pi_pos.le).mp h with hpos | hneg
      · exact (mem_slitPlane_iff_arg.mp hs).1 hpos
      · linarith [neg_pi_lt_arg s]
  refine ⟨(Real.pi - |s.arg|) / 2, by linarith, by linarith [abs_nonneg s.arg], by linarith⟩

/-- Integrability of `t ↦ periodicBernoulli p t / (s + t) ^ p` on `(0, ∞)` for every `p ≥ 2` and
every `s ∈ slitPlane`. -/
theorem integrableOn_periodicBernoulli_div_add_pow {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hs : s ∈ slitPlane) :
    IntegrableOn
      (fun t : ℝ ↦ (Asymptotics.periodicBernoulli p t : ℂ) / (s + (t : ℂ)) ^ p)
      (Ioi 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨δ, hδ0, hδπ, hs_arg⟩ := exists_sector_margin_of_mem_slitPlane hs
  set c : ℝ := (1 - Real.cos δ) / 2
  have hc : 0 < c := half_pos (TauCeti.one_sub_cos_pos hδ0 (by linarith))
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (slitPlane_ne_zero hs)
  have hmaj := (integrableOn_and_integral_Ioi_inv_add_pow hs0 m).1.const_mul
    (Asymptotics.bernoulliPolyBound (m + 2) / c ^ (m + 2))
  have hm_num : Measurable (fun t : ℝ ↦ (Asymptotics.periodicBernoulli (m + 2) t : ℂ)) :=
    continuous_ofReal.measurable.comp (Asymptotics.measurable_periodicBernoulli (m + 2))
  have hm_den : Measurable (fun t : ℝ ↦ (s + (t : ℂ)) ^ (m + 2)) :=
    ((continuous_const.add continuous_ofReal).pow (m + 2)).measurable
  refine hmaj.mono' (hm_num.div hm_den).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hpb := Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound (m + 2) t
  have hden : c * (‖s‖ + t) ≤ ‖s + (t : ℂ)‖ :=
    mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ0.le hs_arg
  have hpow : (c * (‖s‖ + t)) ^ (m + 2) ≤ ‖s + (t : ℂ)‖ ^ (m + 2) :=
    pow_le_pow_left₀ (by positivity) hden (m + 2)
  have hpos_lhs : 0 < (c * (‖s‖ + t)) ^ (m + 2) := by positivity
  calc
    |Asymptotics.periodicBernoulli (m + 2) t| / ‖s + (t : ℂ)‖ ^ (m + 2)
        ≤ Asymptotics.bernoulliPolyBound (m + 2) / (c * (‖s‖ + t)) ^ (m + 2) :=
          div_le_div₀ (Asymptotics.bernoulliPolyBound_nonneg _) hpb hpos_lhs hpow
    _ = Asymptotics.bernoulliPolyBound (m + 2) / c ^ (m + 2) * ((‖s‖ + t) ^ (m + 2))⁻¹ := by
          rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv]

private theorem tendsto_stirlingRemainder_add_natCast (p : ℕ) {s : ℂ} (hs : s ∈ slitPlane) :
    Tendsto (fun N : ℕ ↦ stirlingRemainder p (s + (N : ℂ))) atTop (𝓝 0) := by
  let _ := hs
  have hnorm_atTop : Tendsto (fun N : ℕ ↦ ‖s + (N : ℂ)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun N : ℕ ↦ ?_)
      (tendsto_atTop_add_const_left atTop s.re tendsto_natCast_atTop_atTop)
    have hre : (s + (N : ℂ)).re = s.re + (N : ℝ) := by simp
    rw [← hre]
    exact Complex.re_le_norm _
  have h0 : Tendsto (fun N : ℕ ↦ stirlingRemainder 1 (s + (N : ℂ))) atTop (𝓝 0) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-s.re)
    have hbd : Tendsto (fun N : ℕ ↦ (1 / 6 : ℝ) / ‖s + (N : ℂ)‖) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnorm_atTop
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hre_pos : 0 < (s + (N : ℂ)).re := by
      simp only [add_re, natCast_re]
      linarith [(Nat.cast_le (α := ℝ)).mpr hN]
    have hne : s + (N : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_re] at hre_pos
      exact lt_irrefl 0 hre_pos
    have hst := (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hre_pos.le hne).le
    rw [TauCeti.stirlingRemainder_def, ← stirlingRemainder_one, ← div_div] at hst
    exact hst
  have htail : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (p - 1),
        ((_root_.bernoulli (k + 1) : ℝ) : ℂ) /
          ((k : ℂ) * ((k : ℂ) + 1) * (s + (N : ℂ)) ^ k))
      atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.Icc 1 (p - 1))
      (f := fun k (N : ℕ) ↦
        ((_root_.bernoulli (k + 1) : ℝ) : ℂ) /
          ((k : ℂ) * ((k : ℂ) + 1) * (s + (N : ℂ)) ^ k))
      (a := fun _ ↦ (0 : ℂ)) fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpow_top : Tendsto (fun N : ℕ ↦ ‖s + (N : ℂ)‖ ^ k) atTop atTop :=
          (tendsto_pow_atTop (by omega : k ≠ 0)).comp hnorm_atTop
        have hinv0 : Tendsto (fun N : ℕ ↦ ((s + (N : ℂ)) ^ k)⁻¹) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hcomp : Tendsto (fun N : ℕ ↦ (‖s + (N : ℂ)‖ ^ k)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp hpow_top
          exact hcomp.congr fun N ↦ by simp [norm_pow]
        have hmul0 := hinv0.const_mul
          (((_root_.bernoulli (k + 1) : ℝ) : ℂ) / ((k : ℂ) * ((k : ℂ) + 1)))
        rw [mul_zero] at hmul0
        exact hmul0.congr fun N ↦ by rw [← div_eq_mul_inv, div_div]
    simpa only [Finset.sum_const_zero] using hsum
  have hsub := h0.sub htail
  rw [sub_zero] at hsub
  refine hsub.congr fun N ↦ ?_
  rw [stirlingRemainder_one, stirlingRemainder_def, stirlingApprox_def]
  ring

/-- **All-orders periodic Bernoulli integral representation** of `Complex.stirlingRemainder`:
for every `p ≥ 2` and `s ∈ slitPlane`,
`stirlingRemainder p s = -p⁻¹ * ∫_{t > 0} periodicBernoulli p t / (s + t) ^ p dt`. -/
theorem stirlingRemainder_eq_integral {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : s ∈ slitPlane) :
    stirlingRemainder p s =
      -((p : ℂ)⁻¹) *
        ∫ t in Ioi (0 : ℝ),
          (Asymptotics.periodicBernoulli p t : ℂ) / (s + (t : ℂ)) ^ p := by
  let f : ℝ → ℂ := fun t ↦ (Asymptotics.periodicBernoulli p t : ℂ) / (s + (t : ℂ)) ^ p
  have hint : IntegrableOn f (Ioi 0) := integrableOn_periodicBernoulli_div_add_pow hp hs
  have hp1 : 1 ≤ p := by omega
  have hstep (k : ℕ) :
      stirlingRemainder p (s + (k : ℂ)) - stirlingRemainder p (s + ((k + 1 : ℕ) : ℂ)) =
        -((p : ℂ)⁻¹) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := by
    have hsk : s + (k : ℂ) ∈ slitPlane := by
      simpa only [ofReal_natCast] using add_ofReal_mem_slitPlane_of_nonneg hs (Nat.cast_nonneg k)
    have hdiff := stirlingRemainder_sub_add_one hp1 hsk
    rw [show s + (k : ℂ) + 1 = s + ((k + 1 : ℕ) : ℂ) by push_cast; ring] at hdiff
    rw [hdiff]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right (f := f) (a := (0 : ℝ)) (b := 1) (k : ℝ)
    rw [zero_add, show (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu ↦ ?_
    have hmem : u + (k : ℝ) ∈ Ioo ((k : ℤ) : ℝ) ((k : ℤ) + 1) := by
      simp only [Int.cast_natCast, mem_Ioo]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hpb : Asymptotics.periodicBernoulli p (u + (k : ℝ)) = bernoulliFun p u := by
      rw [Asymptotics.periodicBernoulli_eq_of_mem_Ioo p hmem]
      simp
    simp only [f, hpb, ofReal_add, ofReal_natCast]
    ring_nf
  have htele (N : ℕ) :
      stirlingRemainder p s - stirlingRemainder p (s + (N : ℂ)) =
        -((p : ℂ)⁻¹) * ∫ t in (0 : ℝ)..(N : ℝ), f t := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hInt1 : IntervalIntegrable f volume (0 : ℝ) (N : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).2
          (hint.mono_set Ioc_subset_Ioi_self)
      have hInt2 : IntervalIntegrable f volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).2
          (hint.mono_set fun t ht ↦ lt_of_le_of_lt (Nat.cast_nonneg N) ht.1)
      calc
        stirlingRemainder p s - stirlingRemainder p (s + ((N + 1 : ℕ) : ℂ))
            = (stirlingRemainder p s - stirlingRemainder p (s + (N : ℂ))) +
              (stirlingRemainder p (s + (N : ℂ)) -
                stirlingRemainder p (s + ((N + 1 : ℕ) : ℂ))) := by
              ring
        _ = -((p : ℂ)⁻¹) * (∫ t in (0 : ℝ)..(N : ℝ), f t) +
              -((p : ℂ)⁻¹) * (∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), f t) := by
              rw [ih, hstep N]
        _ = -((p : ℂ)⁻¹) * ((∫ t in (0 : ℝ)..(N : ℝ), f t) +
              (∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), f t)) := by ring
        _ = -((p : ℂ)⁻¹) * ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), f t := by
              rw [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have hlim_lhs : Tendsto (fun N : ℕ ↦ stirlingRemainder p s - stirlingRemainder p (s + (N : ℂ)))
      atTop (𝓝 (stirlingRemainder p s)) := by
    simpa using tendsto_const_nhds.sub (tendsto_stirlingRemainder_add_natCast p hs)
  have hlim_rhs : Tendsto (fun N : ℕ ↦ -((p : ℂ)⁻¹) * ∫ t in (0 : ℝ)..(N : ℝ), f t)
      atTop (𝓝 (-((p : ℂ)⁻¹) * ∫ t in Ioi (0 : ℝ), f t)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).comp
      tendsto_natCast_atTop_atTop).const_mul (-((p : ℂ)⁻¹))
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N ↦ (htele N).symm)

/-! ### 3. Uniform sectorial Stirling bounds for `logGamma` and `Gamma` -/

/-- Explicit sectorial Stirling error constant of order `N` at angular margin `δ`:
`2 / (1 - cos δ) ^ 3` at `N = 0`, and
`bernoulliPolyBound (N + 1) / ((N + 1) * N * ((1 - cos δ) / 2) ^ (N + 1))` for `N ≥ 1`. -/
noncomputable def stirlingSectorConst (N : ℕ) (δ : ℝ) : ℝ :=
  if N = 0 then
    2 / (1 - Real.cos δ) ^ 3
  else
    Asymptotics.bernoulliPolyBound (N + 1) /
      (((N : ℝ) + 1) * (N : ℝ) * ((1 - Real.cos δ) / 2) ^ (N + 1))

/-- Definitional unfolding of `Complex.stirlingSectorConst`. -/
theorem stirlingSectorConst_def (N : ℕ) (δ : ℝ) :
    stirlingSectorConst N δ =
      if N = 0 then
        2 / (1 - Real.cos δ) ^ 3
      else
        Asymptotics.bernoulliPolyBound (N + 1) /
          (((N : ℝ) + 1) * (N : ℝ) * ((1 - Real.cos δ) / 2) ^ (N + 1)) :=
  rfl

@[simp, grind =]
theorem stirlingSectorConst_zero (δ : ℝ) :
    stirlingSectorConst 0 δ = 2 / (1 - Real.cos δ) ^ 3 :=
  rfl

/-- Nonnegativity of `Complex.stirlingSectorConst N δ` for `0 < δ < π`. -/
theorem stirlingSectorConst_nonneg (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    0 ≤ stirlingSectorConst N δ := by
  have hcos : 0 < 1 - Real.cos δ := TauCeti.one_sub_cos_pos hδ (by linarith)
  rw [stirlingSectorConst_def]
  split_ifs with hN
  · positivity
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hpb := Asymptotics.bernoulliPolyBound_nonneg (N + 1)
    positivity

private theorem norm_stirlingRemainder_succ_le_of_one_le {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hs : |s.arg| ≤ Real.pi - δ) (hs0 : s ≠ 0) :
    ‖stirlingRemainder (N + 1) s‖ ≤
      Asymptotics.bernoulliPolyBound (N + 1) /
        (((N : ℝ) + 1) * (N : ℝ) * ((1 - Real.cos δ) / 2) ^ (N + 1)) /
        ‖s‖ ^ N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hslit : s ∈ slitPlane := mem_slitPlane_of_abs_arg_le hδ hs hs0
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  set c : ℝ := (1 - Real.cos δ) / 2
  have hc : 0 < c := half_pos (TauCeti.one_sub_cos_pos hδ (by linarith))
  have hp2 : 2 ≤ m + 1 + 1 := by omega
  rw [stirlingRemainder_eq_integral hp2 hslit, norm_mul, norm_neg, norm_inv]
  have hcast_norm : ‖((m + 1 + 1 : ℕ) : ℂ)‖ = (m : ℝ) + 1 + 1 := by
    rw [Complex.norm_natCast]
    push_cast
    ring
  rw [hcast_norm]
  have hpair := integrableOn_and_integral_Ioi_inv_add_pow hsn m
  have hint_le :
      ‖∫ t in Ioi (0 : ℝ),
          (Asymptotics.periodicBernoulli (m + 1 + 1) t : ℂ) / (s + (t : ℂ)) ^ (m + 1 + 1)‖ ≤
        ∫ t in Ioi (0 : ℝ),
          (Asymptotics.bernoulliPolyBound (m + 1 + 1) / c ^ (m + 1 + 1)) *
            ((‖s‖ + t) ^ (m + 2))⁻¹ := by
    refine norm_integral_le_of_norm_le (hpair.1.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hpb := Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound (m + 1 + 1) t
    have hden : c * (‖s‖ + t) ≤ ‖s + (t : ℂ)‖ :=
      mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ.le hs
    have hpow : (c * (‖s‖ + t)) ^ (m + 1 + 1) ≤ ‖s + (t : ℂ)‖ ^ (m + 1 + 1) :=
      pow_le_pow_left₀ (by positivity) hden (m + 1 + 1)
    calc
      |Asymptotics.periodicBernoulli (m + 1 + 1) t| / ‖s + (t : ℂ)‖ ^ (m + 1 + 1)
          ≤ Asymptotics.bernoulliPolyBound (m + 1 + 1) / (c * (‖s‖ + t)) ^ (m + 1 + 1) :=
            div_le_div₀ (Asymptotics.bernoulliPolyBound_nonneg _) hpb (by positivity) hpow
      _ = (Asymptotics.bernoulliPolyBound (m + 1 + 1) / c ^ (m + 1 + 1)) *
            ((‖s‖ + t) ^ (m + 2))⁻¹ := by
            rw [show m + 1 + 1 = m + 2 by omega, mul_pow, div_mul_eq_div_div, div_eq_mul_inv]
  calc
    ((m : ℝ) + 1 + 1)⁻¹ *
        ‖∫ t in Ioi (0 : ℝ),
            (Asymptotics.periodicBernoulli (m + 1 + 1) t : ℂ) / (s + (t : ℂ)) ^ (m + 1 + 1)‖
        ≤ ((m : ℝ) + 1 + 1)⁻¹ *
            ∫ t in Ioi (0 : ℝ),
              (Asymptotics.bernoulliPolyBound (m + 1 + 1) / c ^ (m + 1 + 1)) *
                ((‖s‖ + t) ^ (m + 2))⁻¹ := by gcongr
    _ = ((m : ℝ) + 1 + 1)⁻¹ *
          ((Asymptotics.bernoulliPolyBound (m + 1 + 1) / c ^ (m + 1 + 1)) *
            (((m : ℝ) + 1) * ‖s‖ ^ (m + 1))⁻¹) := by
          rw [MeasureTheory.integral_const_mul, hpair.2]
    _ = Asymptotics.bernoulliPolyBound (m + 1 + 1) /
          ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * c ^ (m + 1 + 1)) /
          ‖s‖ ^ (m + 1) := by
          push_cast
          field_simp [hc.ne', hsn.ne']

/-- **Arbitrary-order sectorial Stirling bound for `TauCeti.logGamma`**:
for every `N : ℕ`, `0 < δ < π`, and nonzero `s` with `|s.arg| ≤ π - δ`,
`‖TauCeti.logGamma s - stirlingApprox N s‖ ≤ stirlingSectorConst N δ / ‖s‖ ^ max N 1`. -/
theorem norm_logGamma_sub_stirlingApprox_le (N : ℕ) {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (hs : |s.arg| ≤ Real.pi - δ) (hs0 : s ≠ 0) :
    ‖TauCeti.logGamma s - stirlingApprox N s‖ ≤
      stirlingSectorConst N δ / ‖s‖ ^ (max N 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [show max 0 1 = 1 by rfl, pow_one, stirlingApprox_zero, stirlingSectorConst_zero]
    have hu_pos : 0 < 1 - Real.cos δ := TauCeti.one_sub_cos_pos hδ (by linarith)
    have hsq : (1 - Real.cos δ) ^ 2 ≤ 12 := by nlinarith [Real.neg_one_le_cos δ]
    have hconst : 1 / (12 * Real.sin (δ / 2) ^ 2) ≤ 2 / (1 - Real.cos δ) ^ 3 := by
      rw [TauCeti.sin_half_sq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hsq hu_pos.le]
    have hst := (TauCeti.norm_stirlingRemainder_lt_of_abs_arg_le hδ hs hs0).le
    rw [TauCeti.stirlingRemainder_def, ← div_div] at hst
    exact hst.trans (div_le_div_of_nonneg_right hconst (norm_nonneg s))
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    rw [max_eq_left hN1, stirlingSectorConst_def, ite_eq_right hN]
    simpa only [stirlingRemainder_def, Nat.add_sub_cancel] using
      norm_stirlingRemainder_succ_le_of_one_le hN1 hδ hδπ hs hs0

/-- **Even-order sectorial Stirling bound** ([DLMF 5.11.1](https://dlmf.nist.gov/5.11.E1)):
for every `M ≥ 1`, `0 < δ < π`, and nonzero `s` with `|s.arg| ≤ π - δ`,
`‖TauCeti.logGamma s - stirlingApprox (2 * M - 1) s‖` is bounded by
`stirlingSectorConst (2 * M) δ / ‖s‖ ^ (2 * M)`. -/
theorem norm_logGamma_sub_stirlingApprox_even_le {M : ℕ} (hM : 1 ≤ M) {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (hs : |s.arg| ≤ Real.pi - δ) (hs0 : s ≠ 0) :
    ‖TauCeti.logGamma s - stirlingApprox (2 * M - 1) s‖ ≤
      stirlingSectorConst (2 * M) δ / ‖s‖ ^ (2 * M) := by
  rw [← stirlingApprox_two_mul_eq hM s]
  have h := norm_logGamma_sub_stirlingApprox_le (2 * M) hδ hδπ hs hs0
  rwa [max_eq_left (by omega : 1 ≤ 2 * M)] at h

/-- Existential arbitrary-order sectorial Stirling bound: for every `N : ℕ` and `0 < δ < π`,
there exists `C ≥ 0` such that `‖TauCeti.logGamma s - stirlingApprox N s‖ ≤ C / ‖s‖ ^ N` for all
`s` with `|s.arg| ≤ π - δ` and `1 ≤ ‖s‖` (and for `N ≥ 1`, all `s ≠ 0`). -/
theorem exists_norm_logGamma_sub_stirlingApprox_le (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → 1 ≤ ‖s‖ →
      ‖TauCeti.logGamma s - stirlingApprox N s‖ ≤ C / ‖s‖ ^ N := by
  refine ⟨stirlingSectorConst N δ, stirlingSectorConst_nonneg N hδ hδπ, fun s hs hsn ↦ ?_⟩
  have hs0 : s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hsn)
  have h := norm_logGamma_sub_stirlingApprox_le N hδ hδπ hs hs0
  refine h.trans ?_
  rcases eq_or_ne N 0 with rfl | hN
  · rw [show max 0 1 = 1 by rfl, pow_one, pow_zero, div_one]
    exact div_le_self (stirlingSectorConst_nonneg 0 hδ hδπ) hsn
  · rw [max_eq_left (Nat.pos_of_ne_zero hN)]

/-- Existential even-order sectorial Stirling bound on the entire punctured sector `s ≠ 0` for
`M ≥ 1`: `‖TauCeti.logGamma s - stirlingApprox (2 * M - 1) s‖ ≤ C / ‖s‖ ^ (2 * M)`. -/
theorem exists_norm_logGamma_sub_stirlingApprox_even_le {M : ℕ} (hM : 1 ≤ M) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → s ≠ 0 →
      ‖TauCeti.logGamma s - stirlingApprox (2 * M - 1) s‖ ≤ C / ‖s‖ ^ (2 * M) :=
  ⟨stirlingSectorConst (2 * M) δ, stirlingSectorConst_nonneg (2 * M) hδ hδπ,
    fun _ hs hs0 ↦ norm_logGamma_sub_stirlingApprox_even_le hM hδ hδπ hs hs0⟩

/-- Filter `IsBigO` form of the arbitrary-order sectorial Stirling expansion as `s → ∞` in
`{s : ℂ | |s.arg| ≤ π - δ}`. -/
theorem isBigO_logGamma_sub_stirlingApprox (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    (fun s : ℂ ↦ TauCeti.logGamma s - stirlingApprox N s)
      =O[cobounded ℂ ⊓ 𝓟 {s : ℂ | |s.arg| ≤ Real.pi - δ}]
      (fun s : ℂ ↦ (‖s‖ ^ N)⁻¹) := by
  obtain ⟨C, _, hC⟩ := exists_norm_logGamma_sub_stirlingApprox_le N hδ hδπ
  refine IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with s hsn hs
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg s) N)), ← div_eq_mul_inv]
  exact hC s hs hsn

/-- Filter `IsBigO` form of the even-order sectorial Stirling expansion (`M : ℕ`, valid including
`M = 0`) as `s → ∞` in `{s : ℂ | |s.arg| ≤ π - δ}`. -/
theorem isBigO_logGamma_sub_stirlingApprox_even (M : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    (fun s : ℂ ↦ TauCeti.logGamma s - stirlingApprox (2 * M - 1) s)
      =O[cobounded ℂ ⊓ 𝓟 {s : ℂ | |s.arg| ≤ Real.pi - δ}]
      (fun s : ℂ ↦ (‖s‖ ^ (2 * M))⁻¹) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using isBigO_logGamma_sub_stirlingApprox 0 hδ hδπ
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    refine (isBigO_logGamma_sub_stirlingApprox (2 * M) hδ hδπ).congr_left fun s ↦ ?_
    rw [stirlingApprox_two_mul_eq hM1 s]

/-- Explicit relative multiplicative sectorial Stirling bound for `Complex.Gamma s`:
whenever `|s.arg| ≤ π - δ`, `s ≠ 0`, and `stirlingSectorConst N δ ≤ ‖s‖ ^ max N 1`,
`‖Gamma s / exp (stirlingApprox N s) - 1‖ ≤ 2 * stirlingSectorConst N δ / ‖s‖ ^ max N 1`. -/
theorem norm_Gamma_div_exp_stirlingApprox_sub_one_le (N : ℕ) {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (hs : |s.arg| ≤ Real.pi - δ) (hs0 : s ≠ 0)
    (hlarge : stirlingSectorConst N δ ≤ ‖s‖ ^ (max N 1)) :
    ‖Complex.Gamma s / Complex.exp (stirlingApprox N s) - 1‖ ≤
      2 * stirlingSectorConst N δ / ‖s‖ ^ (max N 1) := by
  have hslit : s ∈ slitPlane := mem_slitPlane_of_abs_arg_le hδ hs hs0
  have hsn_pos : 0 < ‖s‖ ^ (max N 1) := pow_pos (norm_pos_iff.mpr hs0) _
  set Δ : ℂ := TauCeti.logGamma s - stirlingApprox N s
  have hΔ_le : ‖Δ‖ ≤ stirlingSectorConst N δ / ‖s‖ ^ (max N 1) :=
    norm_logGamma_sub_stirlingApprox_le N hδ hδπ hs hs0
  have hΔ_one : ‖Δ‖ ≤ 1 := hΔ_le.trans ((div_le_one hsn_pos).mpr hlarge)
  have hexp : Complex.exp Δ = Complex.Gamma s / Complex.exp (stirlingApprox N s) := by
    rw [show Δ = TauCeti.logGamma s - stirlingApprox N s from rfl,
      Complex.exp_sub, TauCeti.exp_logGamma hslit]
  rw [← hexp]
  calc
    ‖Complex.exp Δ - 1‖ ≤ 2 * ‖Δ‖ := Complex.norm_exp_sub_one_le hΔ_one
    _ ≤ 2 * (stirlingSectorConst N δ / ‖s‖ ^ (max N 1)) := by gcongr
    _ = 2 * stirlingSectorConst N δ / ‖s‖ ^ (max N 1) := by ring

/-- Existential relative multiplicative sectorial Stirling bound of arbitrary order `N : ℕ` on
`|s.arg| ≤ π - δ` for `R₀ ≤ ‖s‖`. -/
theorem exists_norm_Gamma_div_exp_stirlingApprox_sub_one_le (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R₀ ≤ ‖s‖ →
        ‖Complex.Gamma s / Complex.exp (stirlingApprox N s) - 1‖ ≤ C / ‖s‖ ^ N := by
  set K : ℝ := stirlingSectorConst N δ
  have hK : 0 ≤ K := stirlingSectorConst_nonneg N hδ hδπ
  refine ⟨max 1 (K + 1), le_max_left _ _, 2 * K, by positivity, fun s hs hR ↦ ?_⟩
  have hsn1 : 1 ≤ ‖s‖ := (le_max_left 1 (K + 1)).trans hR
  have hsnK : K ≤ ‖s‖ := by linarith [(le_max_right 1 (K + 1)).trans hR]
  have hs0 : s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hsn1)
  have hpow_ge : ‖s‖ ≤ ‖s‖ ^ (max N 1) :=
    le_self_pow₀ hsn1 (by omega : max N 1 ≠ 0)
  have hlarge : K ≤ ‖s‖ ^ (max N 1) := hsnK.trans hpow_ge
  have h := norm_Gamma_div_exp_stirlingApprox_sub_one_le N hδ hδπ hs hs0 hlarge
  refine h.trans ?_
  rcases eq_or_ne N 0 with rfl | hN
  · rw [show max 0 1 = 1 by rfl, pow_one, pow_zero, div_one]
    exact div_le_self (by positivity) hsn1
  · rw [max_eq_left (Nat.pos_of_ne_zero hN)]

/-- Existential even-order relative multiplicative sectorial Stirling bound (`M ≥ 1`):
`‖Gamma s / exp (stirlingApprox (2 * M - 1) s) - 1‖ ≤ C / ‖s‖ ^ (2 * M)` for `R₀ ≤ ‖s‖` and
`|s.arg| ≤ π - δ`. -/
theorem exists_norm_Gamma_div_exp_stirlingApprox_even_sub_one_le {M : ℕ} (hM : 1 ≤ M) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R₀ ≤ ‖s‖ →
        ‖Complex.Gamma s / Complex.exp (stirlingApprox (2 * M - 1) s) - 1‖ ≤
          C / ‖s‖ ^ (2 * M) := by
  obtain ⟨R₀, hR₀, C, hC, hbound⟩ :=
    exists_norm_Gamma_div_exp_stirlingApprox_sub_one_le (2 * M) hδ hδπ
  refine ⟨R₀, hR₀, C, hC, fun s hs hR ↦ ?_⟩
  rw [← stirlingApprox_two_mul_eq hM s]
  exact hbound s hs hR

/-! ### 4. Concrete witness and negative-real-axis sharpness -/

/-- Concrete evaluation bound at `s = 1`: the second-order Stirling remainder satisfies
`‖stirlingRemainder 2 1‖ = |log (2π) / 2 - 11 / 12| < 1`, witnessing non-vacuity of the sectorial
machinery on `Complex.slitPlane`. -/
theorem norm_stirlingRemainder_two_one_lt :
    ‖stirlingRemainder 2 1‖ < 1 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hexp : stirlingRemainder 2 (1 : ℂ) =
      ((-(Real.log (2 * Real.pi) / 2 - 11 / 12) : ℝ) : ℂ) := by
    rw [stirlingRemainder_two, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      TauCeti.logGamma_ofReal h1, Real.Gamma_one, Real.log_one, ofReal_zero, ofReal_one,
      Complex.log_one]
    push_cast
    ring
  rw [hexp, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have h2pi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have h2pi_lt : 2 * Real.pi < Real.exp 3 := by
    have he3 : (8 : ℝ) < Real.exp 3 := by
      have he1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      have hpow : (2 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_natCast_mul] at hpow
      norm_num at hpow
      exact hpow
    linarith [Real.pi_lt_d2]
  have hlog_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos h2pi_gt
  have hlog_lt : Real.log (2 * Real.pi) < 3 := by
    simpa using Real.log_lt_log (by positivity) h2pi_lt
  rw [abs_lt]
  constructor <;> linarith

/-- **Negative-real-axis pole sharpness**: the angular margin `0 < δ` in
`exists_norm_Gamma_div_exp_stirlingApprox_sub_one_le` cannot be omitted (`δ = 0`), because at every
negative integer `s = -(m + 1)` (`m : ℕ`) of arbitrarily large norm `‖s‖ = m + 1`, `Complex.Gamma s`
vanishes by totalization at its simple poles while `Complex.exp (stirlingApprox N s)` is nonzero,
making `‖Gamma s / exp (stirlingApprox N s) - 1‖ = 1`. -/
theorem not_exists_uniform_bound_Gamma_div_exp_stirlingApprox_all_arg (N : ℕ) :
    ¬ ∃ R₀ : ℝ, ∃ C : ℝ, ∀ s : ℂ, R₀ ≤ ‖s‖ →
      ‖Complex.Gamma s / Complex.exp (stirlingApprox N s) - 1‖ ≤ C / ‖s‖ ^ (max N 1) := by
  rintro ⟨R₀, C, hbound⟩
  let m : ℕ := ⌈max R₀ (max C 0)⌉₊ + 1
  let s : ℂ := -((m : ℕ) : ℂ)
  have hm_gt_R : R₀ ≤ (m : ℝ) := by
    have h1 : R₀ ≤ max R₀ (max C 0) := le_max_left _ _
    have h2 : max R₀ (max C 0) ≤ ⌈max R₀ (max C 0)⌉₊ := Nat.le_ceil _
    dsimp [m]
    push_cast
    linarith
  have hm_gt_C : max C 0 < (m : ℝ) := by
    have h1 : max C 0 ≤ max R₀ (max C 0) := le_max_right _ _
    have h2 : max R₀ (max C 0) ≤ ⌈max R₀ (max C 0)⌉₊ := Nat.le_ceil _
    dsimp [m]
    push_cast
    linarith
  have hm_ge_one : (1 : ℝ) ≤ m := by
    dsimp [m]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈max R₀ (max C 0)⌉₊]
  have hs_norm : ‖s‖ = (m : ℝ) := by
    simp [s]
  have h1 := hbound s (by rwa [hs_norm])
  have hG : Complex.Gamma s = 0 := Complex.Gamma_neg_nat_eq_zero m
  rw [hG, zero_div, zero_sub, norm_neg, norm_one, hs_norm] at h1
  have hpow_ge : (m : ℝ) ≤ (m : ℝ) ^ (max N 1) :=
    le_self_pow₀ hm_ge_one (by omega : max N 1 ≠ 0)
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (max N 1) := by positivity
  rw [le_div_iff₀ hpow_pos, one_mul] at h1
  linarith [le_max_left C 0]

end Complex
