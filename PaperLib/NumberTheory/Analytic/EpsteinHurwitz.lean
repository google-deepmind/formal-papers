/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexOrder

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# 1D Inhomogeneous Epstein–Hurwitz Zeta Function and Analytic Continuation

Schwinger–Gamma integral representations, one-sided Gaussian theta inversion, and meromorphic
continuation of `Z(s; κ) = ∑_{n ≥ 1} (n² + κ²)⁻ˢ` via Bessel–Macdonald series (`Complex.*` and
`Real.*`), proved unconditionally under standard Lean axioms.

## Main definitions

* `Complex.epsteinHurwitzZeta`: the 1D inhomogeneous Epstein–Hurwitz zeta series
  `∑' n : ℕ, ((n + 1)² + κ²) ^ (-s)`.
* `Complex.epsteinHurwitzZetaCont`: the explicit meromorphic continuation formula via the
  complex-order modified Bessel series `K_{s - 1/2}(2π(j + 1)κ)`.

## Main results

* `Complex.integrableOn_rpow_mul_exp_neg_mul`, `Complex.cpow_neg_eq_schwinger_integral`,
  `Complex.cpow_neg_eq_schwinger_sq_integral`, `Complex.hasDerivAt_inv_Gamma_zero`: linear and
  quadratic Schwinger–Gamma integral representations and derivative of `(Gamma s)⁻¹` at `s = 0`.
* `Real.summable_exp_neg_mul_nat_sq`, `Real.tsum_exp_neg_mul_nat_sq`: summability and one-sided
  Gaussian theta inversion via Poisson summation.
* `Complex.integrableOn_epsteinHurwitzBesselIntegrand`, `Complex.epsteinHurwitzBesselIntegral`:
  evaluation of the Bessel-kernel Schwinger integral in terms of `Complex.besselKOrder`.
* `Complex.differentiableOn_epsteinHurwitzZeta`, `Complex.epsteinHurwitzZeta_eq_continuation`:
  holomorphy of `Z(s; κ)` on `1 / 2 < s.re` and identity with `Complex.epsteinHurwitzZetaCont`.
* `Complex.differentiableAt_epsteinHurwitzZetaCont`,
  `Complex.differentiableOn_epsteinHurwitzZetaCont`,
  `Complex.epsteinHurwitzZeta_shift_eq_continuation`, `Complex.Gamma_sub_two_div_Gamma`,
  `Complex.tendsto_Gamma_sub_two_div_Gamma_nhdsNE_zero`: meromorphic regularity, shifted
  continuation identity, and limit behavior of `Gamma (s - 2) * (Gamma s)⁻¹` at `s = 0`.

## References

* [E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*][WW21] (2021), 5th edition,
  Cambridge University Press, Ch. XII and XVII, doi:10.1017/9781009004091, ISBN 978-1-316-51893-9.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), American Mathematical Society
  Colloquium Publications 53, Ch. 4–5, doi:10.1090/coll/053, ISBN 978-0-8218-3633-0.
* A. J. D. Farias Junior, A. Smirnov, Herondy F. Santana Mota, E. R. Bezerra de Mello, *Vacuum
  Energy and Topological Mass in Interacting Elko and Scalar Field Theories*, arXiv:2512.08750
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Complex

/-! ### Schwinger–Gamma integral representations and reciprocal Gamma derivative at zero -/

/-- Integrability of the Schwinger–Gamma integrand `t ↦ t ^ (s - 1) * exp (-w * t)` on
`(0, ∞)` for `0 < s.re` and `0 < w`. -/
theorem integrableOn_rpow_mul_exp_neg_mul {s : ℂ} (hs : 0 < s.re) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-w * t) : ℂ)) (Ioi 0) := by
  have hreal : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1) * Real.exp (-w * t)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (by linarith) one_pos
      hw).congr_fun (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
  refine hreal.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
  · refine ContinuousOn.mul (continuousOn_of_forall_continuousAt fun t ht ↦ ?_) (by fun_prop)
    exact (continuousAt_cpow_const (ofReal_mem_slitPlane.2 ht)).comp continuous_ofReal.continuousAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]

/-- **Schwinger–Gamma integral representation**: for `0 < s.re` and `0 < w`,
`(w : ℂ) ^ (-s) = (Gamma s)⁻¹ * ∫ t in Ioi 0, t ^ (s - 1) * exp (-w * t)`. -/
theorem cpow_neg_eq_schwinger_integral {s : ℂ} (hs : 0 < s.re) {w : ℝ} (hw : 0 < w) :
    (w : ℂ) ^ (-s) =
      (Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Real.exp (-w * t) : ℂ) := by
  have hint :
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Real.exp (-w * t) : ℂ) =
        (1 / (w : ℂ)) ^ s * Gamma s := by
    convert integral_cpow_mul_exp_neg_mul_Ioi hs hw using 2
    ext t; rw [ofReal_exp]; push_cast; ring_nf
  have hpow : (1 / (w : ℂ)) ^ s = (w : ℂ) ^ (-s) := by
    rw [one_div, inv_cpow_ofReal_nonneg hw.le s, cpow_neg]
  rw [hint, hpow, mul_comm ((w : ℂ) ^ (-s)), ← mul_assoc,
    inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos hs), one_mul]

/-- **Quadratic Schwinger–Gamma integral representation**: for `0 < s.re` and `0 < w`,
`(w : ℂ) ^ (-s) = 2 * (Gamma s)⁻¹ * ∫ ρ in Ioi 0, ρ ^ (2 * s - 1) * exp (-w * ρ ^ 2)`. -/
theorem cpow_neg_eq_schwinger_sq_integral {s : ℂ} (hs : 0 < s.re) {w : ℝ} (hw : 0 < w) :
    (w : ℂ) ^ (-s) = 2 * (Gamma s)⁻¹ *
        ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (2 * s - 1) * (Real.exp (-w * ρ ^ 2) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-w * t) : ℂ)
  have hsubst :
      ∫ ρ in Ioi (0 : ℝ), (2 * ρ ^ (2 - 1 : ℝ)) • g (ρ ^ (2 : ℝ)) = ∫ t in Ioi (0 : ℝ), g t :=
    integral_comp_rpow_Ioi_of_pos (g := g) zero_lt_two
  have hcongr :
      ∫ ρ in Ioi (0 : ℝ), (2 * ρ ^ (2 - 1 : ℝ)) • g (ρ ^ (2 : ℝ)) =
        2 * ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (2 * s - 1) * (Real.exp (-w * ρ ^ 2) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
    have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
    have hcpow : (ρ : ℂ) * ((ρ ^ 2 : ℝ) : ℂ) ^ (s - 1) = (ρ : ℂ) ^ (2 * s - 1) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (sq_pos_of_pos hρ).ne'),
        cpow_def_of_ne_zero hρc, ← ofReal_log (sq_pos_of_pos hρ).le, Real.log_pow, Nat.cast_ofNat]
      nth_rw 1 [← exp_log hρc]; rw [← exp_add, ← ofReal_log hρ.le]; congr 1; push_cast; ring
    simp only [g, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, real_smul,
      ofReal_mul, ofReal_ofNat]
    rw [mul_assoc 2 (ρ : ℂ), ← mul_assoc (ρ : ℂ), hcpow]
  rw [cpow_neg_eq_schwinger_integral hs hw]
  dsimp only [g] at hsubst hcongr; rw [← hsubst, hcongr]; ring

/-- The reciprocal Gamma function `s ↦ (Gamma s)⁻¹` has derivative `1` at `s = 0`. -/
theorem hasDerivAt_inv_Gamma_zero : HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹) 1 0 := by
  have hdiff : DifferentiableAt ℂ (fun s : ℂ ↦ (Gamma (s + 1))⁻¹) 0 :=
    (differentiable_one_div_Gamma.comp (differentiable_id.add_const (1 : ℂ))) 0
  have heq : (fun s : ℂ ↦ (Gamma s)⁻¹) = fun s : ℂ ↦ s * (Gamma (s + 1))⁻¹ :=
    funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  rw [heq]
  exact ((hasDerivAt_id (0 : ℂ)).mul hdiff.hasDerivAt).congr_deriv (by simp)

end Complex

namespace Real

/-! ### One-sided Gaussian theta inversion -/

/-- Summability of the one-sided positive Gaussian theta series `∑_{n ≥ 1} exp (-t n²)` for
`0 < t`. -/
theorem summable_exp_neg_mul_nat_sq {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ ↦ (exp (-t)) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).comp_injective Nat.succ_injective
  refine hgeom.of_nonneg_of_le (fun _ ↦ (exp_pos _).le) fun n ↦ ?_
  rw [← exp_natCast_mul]; refine exp_le_exp.mpr ?_
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  nlinarith [mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ))]

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ ↦ exp (-c * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ ↦ exp (-c * (n : ℝ) ^ 2)) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_exp_neg_mul_nat_sq hc).congr fun n ↦ by push_cast; rfl
  exact Summable.of_nat_of_neg hnat (by simpa [Int.cast_neg] using hnat)

private lemma tsum_exp_neg_mul_int_sq_eq {c : ℝ} (hc : 0 < c) :
    ∑' n : ℤ, exp (-c * (n : ℝ) ^ 2) = 1 + 2 * ∑' n : ℕ, exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat (f := fun n : ℤ ↦ exp (-c * (n : ℝ) ^ 2))
    (fun n ↦ by simp) (summable_exp_neg_mul_int_sq hc)
  have hpnat : (∑' n : ℕ+, exp (-c * ((n : ℤ) : ℝ) ^ 2)) =
      ∑' n : ℕ, exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ exp (-c * ((n : ℤ) : ℝ) ^ 2))]
    exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hsplit, nsmul_eq_mul, hpnat]; simp

/-- **One-sided Gaussian theta inversion**: for `0 < t`,
`∑_{n ≥ 1} exp (-t n²) = -1/2 + √π / (2 √t) + √(π / t) ∑_{j ≥ 1} exp (-π² j² / t)`. -/
theorem tsum_exp_neg_mul_nat_sq {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) =
      -1 / 2 + √π / (2 * √t) +
        √(π / t) * ∑' j : ℕ, exp (-π ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t) := by
  have hinv := Real.tsum_exp_neg_mul_int_sq (div_pos ht pi_pos)
  have h1 : (∑' n : ℤ, exp (-π * (t / π) * (n : ℝ) ^ 2)) = ∑' n : ℤ, exp (-t * (n : ℝ) ^ 2) :=
    tsum_congr fun n ↦ by congr 1; field_simp [pi_ne_zero]
  have h2 : (∑' n : ℤ, exp (-π / (t / π) * (n : ℝ) ^ 2)) =
      ∑' n : ℤ, exp (-(π ^ 2 / t) * (n : ℝ) ^ 2) :=
    tsum_congr fun n ↦ by congr 1; field_simp [pi_ne_zero, ht.ne']
  have h3 : (1 : ℝ) / (t / π) ^ (1 / 2 : ℝ) = √(π / t) := by
    rw [← sqrt_eq_rpow, sqrt_div ht.le, one_div_div, sqrt_div pi_pos.le]
  rw [h1, h2, h3, tsum_exp_neg_mul_int_sq_eq ht,
    tsum_exp_neg_mul_int_sq_eq (div_pos (sq_pos_of_pos pi_pos) ht)] at hinv
  have h4 : √(π / t) / 2 = √π / (2 * √t) := by rw [sqrt_div pi_pos.le]; ring
  have h5 : (∑' j : ℕ, exp (-(π ^ 2 / t) * ((j + 1 : ℕ) : ℝ) ^ 2)) =
      ∑' j : ℕ, exp (-π ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t) :=
    tsum_congr fun j ↦ by congr 1; ring
  rw [h5] at hinv; linarith

end Real

namespace Complex

/-! ### 1D Inhomogeneous Epstein–Hurwitz zeta function and analytic continuation -/

/-- The 1D inhomogeneous Epstein–Hurwitz zeta function
`Z(s; κ) = ∑_{n = 0}^∞ ((n + 1)² + κ²)⁻ˢ`. -/
@[pp_nodot]
def epsteinHurwitzZeta (s : ℂ) (κ : ℝ) : ℂ :=
  ∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2 : ℝ) : ℂ) ^ (-s)

/-- Unfolds `Complex.epsteinHurwitzZeta` to its defining Dirichlet-type series. -/
theorem epsteinHurwitzZeta_def (s : ℂ) (κ : ℝ) :
    epsteinHurwitzZeta s κ =
      ∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2 : ℝ) : ℂ) ^ (-s) := by rfl

private lemma summable_epsteinHurwitz_real {σ : ℝ} (hσ : 1 / 2 < σ) (κ : ℝ) :
    Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) ^ (-σ)) := by
  have hbase : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 * σ)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Nat.succ_injective
  refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  calc (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) ^ (-σ)
      ≤ (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (by positivity))
          (by linarith [sq_nonneg κ]) (by linarith)
    _ = ((n + 1 : ℕ) : ℝ) ^ (-2 * σ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring

/-- Absolute summability of `Complex.epsteinHurwitzZeta s κ` for `1 / 2 < s.re` and all
`κ : ℝ`. -/
theorem summable_epsteinHurwitzZeta {s : ℂ} (hs : 1 / 2 < s.re) (κ : ℝ) :
    Summable (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2 : ℝ) : ℂ) ^ (-s)) := by
  refine (summable_epsteinHurwitz_real hs κ).of_norm_bounded fun n ↦ ?_
  rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]

/-- Analytic continuation formula for the 1D inhomogeneous Epstein–Hurwitz zeta function:
`-(κ⁻²ˢ / 2) + (√π / 2) (Γ(s - 1/2) / Γ(s)) κ¹⁻²ˢ` plus the exponentially convergent
`K_{s - 1/2}(2π j κ)` series. -/
@[pp_nodot]
def epsteinHurwitzZetaCont (s : ℂ) (κ : ℝ) : ℂ :=
  -(κ : ℂ) ^ (-2 * s) / 2 +
    ((Real.sqrt Real.pi : ℂ) / 2) * (Gamma (s - 1 / 2) * (Gamma s)⁻¹) * (κ : ℂ) ^ (1 - 2 * s) +
    2 * (κ : ℂ) ^ (1 / 2 - s) * (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ *
      ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) ^ (s - 1 / 2) *
        besselKOrder (s - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ)

/-- Unfolds `Complex.epsteinHurwitzZetaCont` to its explicit meromorphic continuation formula. -/
theorem epsteinHurwitzZetaCont_def (s : ℂ) (κ : ℝ) :
    epsteinHurwitzZetaCont s κ =
      -(κ : ℂ) ^ (-2 * s) / 2 +
        ((Real.sqrt Real.pi : ℂ) / 2) * (Gamma (s - 1 / 2) * (Gamma s)⁻¹) * (κ : ℂ) ^ (1 - 2 * s) +
        2 * (κ : ℂ) ^ (1 / 2 - s) * (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ *
          ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) ^ (s - 1 / 2) *
            besselKOrder (s - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ) := by rfl

private lemma epsteinHurwitzBessel_subst_eq (s : ℂ) {κ : ℝ} (hκ : 0 < κ) (j : ℕ) {u : ℝ}
    (hu : 0 < u) :
    let c : ℝ := Real.pi * ((j + 1 : ℕ) : ℝ) / κ
    let x : ℝ := 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * κ
    (c : ℝ) • (((c * u : ℝ) : ℂ) ^ (s - 3 / 2) *
        (Real.exp (-(c * u) * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / (c * u)) : ℂ)) =
      (c : ℂ) ^ (s - 1 / 2) *
        ((u : ℂ) ^ ((s - 1 / 2) - 1) * exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹))) := by
  intro c x
  have hc : 0 < c := by dsimp [c]; positivity
  have hpow : (c : ℂ) * ((c * u : ℝ) : ℂ) ^ (s - 3 / 2) =
      (c : ℂ) ^ (s - 1 / 2) * (u : ℂ) ^ ((s - 1 / 2) - 1) := by
    rw [ofReal_mul, ofReal_mul_cpow hc.le, ← mul_assoc]
    have hc1 : (c : ℂ) * (c : ℂ) ^ (s - 3 / 2) = (c : ℂ) ^ (s - 1 / 2) := by
      nth_rw 1 [← cpow_one (c : ℂ)]; rw [← cpow_add _ _ (ofReal_ne_zero.mpr hc.ne')]; congr 1; ring
    rw [hc1]; congr 2; ring
  have hexp :
      (Real.exp (-(c * u) * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / (c * u)) : ℂ) =
        exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹)) := by
    rw [ofReal_exp]; congr 1; dsimp [c, x]
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hκc : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ.ne'
    have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    push_cast; field_simp [hπ, hj, hκc, huc]; ring
  rw [real_smul, ← mul_assoc, hpow, hexp, mul_assoc]

/-- Integrability of each Bessel-kernel integrand
`t ↦ t ^ (s - 3 / 2) * exp (-t κ² - π² (j + 1)² / t)` on `(0, ∞)` for `0 < κ` and all
`s : ℂ`. -/
theorem integrableOn_epsteinHurwitzBesselIntegrand (s : ℂ) {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 3 / 2) *
        (Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t) : ℂ)) (Ioi 0) := by
  let c : ℝ := Real.pi * ((j + 1 : ℕ) : ℝ) / κ
  have hc : 0 < c := by dsimp [c]; positivity
  have hint_basset := (integrableOn_bassetMacdonald_complexOrder (s - 1 / 2)
    (x := 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * κ) (by positivity)).const_mul ((c : ℂ) ^ (s - 1 / 2))
  have hint_scaled : Integrable (fun u : ℝ ↦ (c : ℝ) • (((c * u : ℝ) : ℂ) ^ (s - 3 / 2) *
      (Real.exp (-(c * u) * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / (c * u)) : ℂ)))
      (volume.restrict (Ioi 0)) :=
    hint_basset.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      (epsteinHurwitzBessel_subst_eq s hκ j hu).symm)
  have hint_mul : IntegrableOn (fun u : ℝ ↦ ((c * u : ℝ) : ℂ) ^ (s - 3 / 2) *
      (Real.exp (-(c * u) * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / (c * u)) : ℂ))
      (Ioi 0) :=
    (hint_scaled.smul (c⁻¹ : ℝ)).congr (Eventually.of_forall fun u ↦ by
      dsimp only [Pi.smul_apply]; rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul])
  simpa only [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff _ 0 hc).mp hint_mul

/-- Evaluation of the Bessel-kernel Schwinger integral: for `0 < κ`, `j : ℕ`, and all `s : ℂ`,
`∫₀^∞ t ^ (s - 3 / 2) exp (-t κ² - π² (j + 1)² / t) dt` equals
`2 π^(s - 1/2) κ^(1/2 - s) (j + 1)^(s - 1/2) K_{s - 1/2}(2π (j + 1) κ)`. -/
theorem epsteinHurwitzBesselIntegral (s : ℂ) {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 3 / 2) *
        (Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t) : ℂ) =
      2 * (Real.pi : ℂ) ^ (s - 1 / 2) * (κ : ℂ) ^ (1 / 2 - s) *
        ((j + 1 : ℕ) : ℂ) ^ (s - 1 / 2) *
        besselKOrder (s - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ) := by
  let c : ℝ := Real.pi * ((j + 1 : ℕ) : ℝ) / κ
  let x : ℝ := 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * κ
  have hc : 0 < c := by dsimp [c]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 3 / 2) *
    (Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t) : ℂ)
  have hchange : ∫ t in Ioi (0 : ℝ), g t = (c : ℝ) • ∫ u in Ioi (0 : ℝ), g (c * u) := by
    simpa only [mul_zero] using (integral_comp_mul_left_Ioi' g 0 hc).symm
  have hcongr : (c : ℝ) • ∫ u in Ioi (0 : ℝ), g (c * u) = (c : ℂ) ^ (s - 1 / 2) *
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((s - 1 / 2) - 1) *
        exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹)) := by
    rw [← integral_smul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ epsteinHurwitzBessel_subst_eq s hκ j hu
  have hI : ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((s - 1 / 2) - 1) *
      exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹)) = 2 * besselKOrder (s - 1 / 2) x := by
    linear_combination 2 * (besselKOrder_eq_basset_integral (s - 1 / 2) hx).symm
  have hcpow_split : (c : ℂ) ^ (s - 1 / 2) =
      (Real.pi : ℂ) ^ (s - 1 / 2) * (κ : ℂ) ^ (1 / 2 - s) * ((j + 1 : ℕ) : ℂ) ^ (s - 1 / 2) := by
    dsimp [c]
    rw [div_eq_mul_inv, ofReal_mul,
      ofReal_mul_cpow (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)),
      ofReal_mul, ofReal_mul_cpow Real.pi_pos.le, ofReal_inv,
      inv_cpow_ofReal_nonneg hκ.le, ← cpow_neg, show -(s - 1 / 2) = 1 / 2 - s by ring,
      ofReal_natCast]
    ring
  change ∫ t in Ioi (0 : ℝ), g t = _
  rw [hchange, hcongr, hI, hcpow_split]; dsimp [x]; ring

private lemma integrable_and_integral_tsum_nonneg_of_summable_integral {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} (hf_int : ∀ n, Integrable (f n) μ)
    (hf_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x) (hsum : Summable (fun n ↦ ∫ x, f n x ∂μ)) :
    Integrable (fun x ↦ ∑' n, f n x) μ ∧ ∫ x, (∑' n, f n x) ∂μ = ∑' n, ∫ x, f n x ∂μ := by
  have hae : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f n x := ae_all_iff.mpr hf_nn
  have htsum_eq : ∀ᵐ x ∂μ, (∑' n, ENNReal.ofReal (f n x)).toReal = ∑' n, f n x := by
    refine hae.mono fun x hx ↦ ?_
    by_cases hs : Summable (fun n ↦ f n x)
    · rw [← ENNReal.ofReal_tsum_of_nonneg hx hs, ENNReal.toReal_ofReal (tsum_nonneg hx)]
    · have htop : ∑' n, ENNReal.ofReal (f n x) = ⊤ := by
        by_contra hne
        have htr := ENNReal.summable_toReal hne
        simp only [ENNReal.toReal_ofReal (hx _)] at htr; exact hs htr
      rw [htop, ENNReal.toReal_top, tsum_eq_zero_of_not_summable hs]
  have hmeas_n (n : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (f n x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hf_int n).aemeasurable
  have hmeas : AEMeasurable (fun x ↦ ∑' n, ENNReal.ofReal (f n x)) μ := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact AEMeasurable.iSup fun N ↦ Finset.aemeasurable_fun_sum (Finset.range N) fun n _ ↦ hmeas_n n
  have hlint : ∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ = ENNReal.ofReal (∑' n, ∫ x, f n x ∂μ) := by
    rw [lintegral_tsum hmeas_n]
    simp_rw [fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hf_int n) (hf_nn n)).symm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg_of_ae (hf_nn n)) hsum).symm
  have hint : Integrable (fun x ↦ ∑' n, f n x) μ := by
    refine ⟨hmeas.ennreal_toReal.aestronglyMeasurable.congr htsum_eq, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_mono_ae ((hae.and htsum_eq).mono fun x ⟨hx, hteq⟩ ↦ ?_)).trans_lt
      (hlint ▸ ENNReal.ofReal_lt_top)
    rw [Real.eNorm_eq_ofReal (tsum_nonneg hx), ← hteq]; exact ENNReal.ofReal_toReal_le
  refine ⟨hint, (integral_tsum_of_summable_integral_norm hf_int (hsum.congr fun n ↦ ?_)).symm⟩
  exact integral_congr_ae ((hf_nn n).mono fun x hx ↦ (Real.norm_of_nonneg hx).symm)

private lemma real_epsteinHurwitzBesselIntegral (σ : ℝ) {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (σ - 3 / 2) *
        Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (σ - 3 / 2) *
          Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t) =
        2 * Real.pi ^ (σ - 1 / 2) * κ ^ (1 / 2 - σ) * ((j + 1 : ℕ) : ℝ) ^ (σ - 1 / 2) *
          Real.besselK (σ - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ) := by
  have hintR : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 3 / 2) *
      Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t)) (Ioi 0) :=
    (integrableOn_epsteinHurwitzBesselIntegrand (σ : ℂ) hκ j).norm.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        dsimp only
        rw [norm_mul, show (σ : ℂ) - 3 / 2 = ((σ - 3 / 2 : ℝ) : ℂ) by push_cast; ring,
          norm_cpow_eq_rpow_re_of_pos ht, ofReal_re, norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)])
  refine ⟨hintR, ?_⟩
  have hC := epsteinHurwitzBesselIntegral (σ : ℂ) hκ j
  have hlhs : ∫ t in Ioi (0 : ℝ), ((t ^ (σ - 3 / 2) *
        Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t) : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ), t ^ (σ - 3 / 2) *
        Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t) : ℝ) : ℂ) :=
    integral_ofReal
  have hlhs' : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((σ : ℂ) - 3 / 2) *
        (Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t) : ℂ) =
      ((∫ t in Ioi (0 : ℝ), t ^ (σ - 3 / 2) *
        Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t) : ℝ) : ℂ) := by
    rw [← hlhs]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [ofReal_mul, ofReal_cpow ht.le]; push_cast; rfl
  have hrhs : 2 * (Real.pi : ℂ) ^ ((σ : ℂ) - 1 / 2) * (κ : ℂ) ^ (1 / 2 - (σ : ℂ)) *
        ((j + 1 : ℕ) : ℂ) ^ ((σ : ℂ) - 1 / 2) *
        besselKOrder ((σ : ℂ) - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ) =
      ((2 * Real.pi ^ (σ - 1 / 2) * κ ^ (1 / 2 - σ) * ((j + 1 : ℕ) : ℝ) ^ (σ - 1 / 2) *
        Real.besselK (σ - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ) : ℝ) : ℂ) := by
    rw [show (σ : ℂ) - 1 / 2 = ((σ - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show 1 / 2 - (σ : ℂ) = ((1 / 2 - σ : ℝ) : ℂ) by push_cast; ring, besselKOrder_ofReal,
      ← ofReal_cpow Real.pi_pos.le, ← ofReal_cpow hκ.le, ← ofReal_natCast (j + 1),
      ← ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [hlhs', hrhs, ofReal_inj] at hC; exact hC

private lemma real_integral_rpow_exp_neg_w {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-w * t) = w ^ (-a) * Real.Gamma a := by
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-w * t) =
      ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(w * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hw, one_div, Real.inv_rpow hw.le,
    ← Real.rpow_neg hw.le]

private lemma epsteinHurwitzZeta_eq_continuation_of_real {σ : ℝ} (hσ : 1 / 2 < σ) {κ : ℝ}
    (hκ : 0 < κ) : epsteinHurwitzZeta (σ : ℂ) κ = epsteinHurwitzZetaCont (σ : ℂ) κ := by
  -- Step 1: Express `Z(σ; κ)` via Schwinger–Gamma and Tonelli's theorem.
  have hσ0 : 0 < σ := by linarith
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hκpow (a : ℝ) : (κ ^ 2) ^ (-a) = κ ^ (-2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; congr 1; ring
  let F : ℕ → ℝ → ℝ := fun n t ↦ t ^ (σ - 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) * t)
  have hF_int (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (by linarith) one_pos
      (by positivity : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2)).congr_fun
      (fun t _ ↦ by simp only [F, Real.rpow_one, neg_mul]) measurableSet_Ioi
  have hF_eval (n : ℕ) :
      ∫ t in Ioi (0 : ℝ), F n t = Real.Gamma σ * (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) ^ (-σ) := by
    rw [show ∫ t in Ioi (0 : ℝ), F n t = _ from rfl,
      real_integral_rpow_exp_neg_w hσ0 (by positivity), mul_comm]
  have hswap1 := (integrable_and_integral_tsum_nonneg_of_summable_integral hF_int
    (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)
    (by simp_rw [hF_eval]; exact (summable_epsteinHurwitz_real hσ κ).mul_left (Real.Gamma σ))).2
  -- Step 2: Apply one-sided Gaussian theta inversion to split the integrand into `g₁ + g₂ + g₃`.
  let g₁ : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * (t ^ (σ - 1) * Real.exp (-κ ^ 2 * t))
  let g₂ : ℝ → ℝ :=
    fun t ↦ (Real.sqrt Real.pi / 2) * (t ^ ((σ - 1 / 2) - 1) * Real.exp (-κ ^ 2 * t))
  let G : ℕ → ℝ → ℝ := fun j t ↦
    t ^ (σ - 3 / 2) * Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t)
  let g₃ : ℝ → ℝ := fun t ↦ Real.sqrt Real.pi * ∑' j : ℕ, G j t
  have hg₁_int : IntegrableOn g₁ (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (by linarith) one_pos
      hκ2).congr_fun (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi).const_mul _
  have hg₂_int : IntegrableOn g₂ (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (σ - 1 / 2) - 1) (by linarith) one_pos
      hκ2).congr_fun (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi).const_mul _
  have hG_eval (j : ℕ) := (real_epsteinHurwitzBesselIntegral σ hκ j).2
  have hG_tonelli := integrable_and_integral_tsum_nonneg_of_summable_integral
    (fun j ↦ (real_epsteinHurwitzBesselIntegral σ hκ j).1)
    (fun j ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)
    (by
      rw [show (fun j : ℕ ↦ ∫ t in Ioi (0 : ℝ), t ^ (σ - 3 / 2) *
          Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t)) = fun j ↦
          2 * Real.pi ^ (σ - 1 / 2) * κ ^ (1 / 2 - σ) * (((j + 1 : ℕ) : ℝ) ^ (σ - 1 / 2) *
            Real.besselK (σ - 1 / 2) ((2 * Real.pi * κ) * (j + 1 : ℕ))) from funext fun j ↦ by
          rw [hG_eval, show 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * κ = 2 * Real.pi * κ * (j + 1 : ℕ) by
            ring]; ring]
      exact (Real.summable_rpow_mul_besselK (σ - 1 / 2) (σ - 1 / 2)
        (by positivity : 0 < 2 * Real.pi * κ)).mul_left _)
  have hg₃_int : IntegrableOn g₃ (Ioi 0) := hG_tonelli.1.const_mul (Real.sqrt Real.pi)
  have htsum_F_eq : ∀ t ∈ Ioi (0 : ℝ), (∑' n : ℕ, F n t) = g₁ t + g₂ t + g₃ t := by
    intro t (ht : 0 < t)
    have hsplit_F : (∑' n : ℕ, F n t) = (t ^ (σ - 1) * Real.exp (-κ ^ 2 * t)) *
        ∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by dsimp only [F]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hpow1 : t ^ (σ - 1) / Real.sqrt t = t ^ ((σ - 1 / 2) - 1) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
      congr 1; ring
    have hpow2 : t ^ (σ - 1) * Real.sqrt (Real.pi / t) = Real.sqrt Real.pi * t ^ (σ - 3 / 2) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow t, div_eq_mul_inv, ← Real.rpow_neg ht.le,
        mul_left_comm, ← Real.rpow_add ht]; congr 2; ring
    have hpiece3 : (t ^ (σ - 1) * Real.exp (-κ ^ 2 * t)) * (Real.sqrt (Real.pi / t) *
        ∑' j : ℕ, Real.exp (-Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t)) = g₃ t := by
      dsimp only [g₃, G]; simp_rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
      calc (t ^ (σ - 1) * Real.exp (-κ ^ 2 * t)) *
            (Real.sqrt (Real.pi / t) * Real.exp (-Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t))
          = (t ^ (σ - 1) * Real.sqrt (Real.pi / t)) *
              (Real.exp (-κ ^ 2 * t) * Real.exp (-Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t)) := by
            ring
        _ = Real.sqrt Real.pi * (t ^ (σ - 3 / 2) *
              Real.exp (-t * κ ^ 2 - Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / t)) := by
            rw [hpow2, ← Real.exp_add]; ring_nf
    rw [hsplit_F, Real.tsum_exp_neg_mul_nat_sq ht, mul_add, mul_add, hpiece3]; congr 1
    dsimp only [g₁, g₂]
    rw [show t ^ (σ - 1) * Real.exp (-κ ^ 2 * t) * (Real.sqrt Real.pi / (2 * Real.sqrt t)) =
        (Real.sqrt Real.pi / 2) * ((t ^ (σ - 1) / Real.sqrt t) * Real.exp (-κ ^ 2 * t)) by ring,
      hpow1]; ring_nf
  -- Step 3: Evaluate the integrals of `g₁`, `g₂`, and `g₃` and divide by `Γ(σ)`.
  have hint_total : ∫ t in Ioi (0 : ℝ), (∑' n : ℕ, F n t) =
      (∫ t in Ioi (0 : ℝ), g₁ t) + (∫ t in Ioi (0 : ℝ), g₂ t) + (∫ t in Ioi (0 : ℝ), g₃ t) := by
    have hg₁₂ : IntegrableOn (fun t ↦ g₁ t + g₂ t) (Ioi 0) := hg₁_int.add hg₂_int
    rw [setIntegral_congr_fun measurableSet_Ioi htsum_F_eq, integral_add hg₁₂ hg₃_int,
      integral_add hg₁_int hg₂_int]
  have hg₁_eval : ∫ t in Ioi (0 : ℝ), g₁ t = -(1 / 2 : ℝ) * (κ ^ (-2 * σ) * Real.Gamma σ) := by
    dsimp only [g₁]; rw [integral_const_mul, real_integral_rpow_exp_neg_w hσ0 hκ2, hκpow]
  have hg₂_eval : ∫ t in Ioi (0 : ℝ), g₂ t =
      (Real.sqrt Real.pi / 2) * (κ ^ (1 - 2 * σ) * Real.Gamma (σ - 1 / 2)) := by
    dsimp only [g₂]
    rw [integral_const_mul, real_integral_rpow_exp_neg_w (by linarith) hκ2, hκpow,
      show -2 * (σ - 1 / 2) = 1 - 2 * σ by ring]
  have hg₃_eval : ∫ t in Ioi (0 : ℝ), g₃ t = 2 * κ ^ (1 / 2 - σ) * Real.pi ^ σ *
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (σ - 1 / 2) *
        Real.besselK (σ - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ) := by
    dsimp only [g₃, G]; rw [integral_const_mul, hG_tonelli.2]; simp_rw [hG_eval]
    have hpi : Real.sqrt Real.pi * Real.pi ^ (σ - 1 / 2) = Real.pi ^ σ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
    rw [← tsum_mul_left, ← hpi, ← tsum_mul_left]; exact tsum_congr fun j ↦ by ring
  have hΓne : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ0).ne'
  have hreal_id : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) ^ (-σ) = -(κ ^ (-2 * σ)) / 2 +
      (Real.sqrt Real.pi / 2) * (Real.Gamma (σ - 1 / 2) * (Real.Gamma σ)⁻¹) * κ ^ (1 - 2 * σ) +
      2 * κ ^ (1 / 2 - σ) * Real.pi ^ σ * (Real.Gamma σ)⁻¹ * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^
        (σ - 1 / 2) * Real.besselK (σ - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ) := by
    have hsum_F := hswap1.symm.trans hint_total
    simp_rw [hF_eval, tsum_mul_left] at hsum_F; rw [hg₁_eval, hg₂_eval, hg₃_eval] at hsum_F
    have hsum' := congrArg ((Real.Gamma σ)⁻¹ * ·) hsum_F
    rw [← mul_assoc, inv_mul_cancel₀ hΓne, one_mul, mul_add, mul_add] at hsum'
    rw [hsum', show (Real.Gamma σ)⁻¹ * (-(1 / 2 : ℝ) * (κ ^ (-2 * σ) * Real.Gamma σ)) =
      -(κ ^ (-2 * σ)) / 2 by rw [show -(1 / 2 : ℝ) * (κ ^ (-2 * σ) * Real.Gamma σ) =
        Real.Gamma σ * (-(κ ^ (-2 * σ)) / 2) by ring, ← mul_assoc, inv_mul_cancel₀ hΓne,
        one_mul]]; ring
  -- Step 4: Lift the real-axis identity to `ℂ`.
  rw [epsteinHurwitzZeta_def, epsteinHurwitzZetaCont_def]
  have hlhsC : (∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2 : ℝ) : ℂ) ^ (-(σ : ℂ))) =
      ((∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) ^ (-σ) : ℝ) : ℂ) := by
    rw [ofReal_tsum]; exact tsum_congr fun n ↦ by rw [← ofReal_neg, ← ofReal_cpow (by positivity)]
  have htsumC : (∑' j : ℕ, ((j + 1 : ℕ) : ℂ) ^ ((σ : ℂ) - 1 / 2) *
        besselKOrder ((σ : ℂ) - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ)) =
      ((∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (σ - 1 / 2) *
        Real.besselK (σ - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ) : ℝ) : ℂ) := by
    rw [ofReal_tsum]; exact tsum_congr fun j ↦ by
      rw [show ((σ : ℂ) - 1 / 2) = ((σ - 1 / 2 : ℝ) : ℂ) by push_cast; ring, besselKOrder_ofReal,
        ← ofReal_natCast (j + 1), ← ofReal_cpow (by positivity), ← ofReal_mul]
  have hrhsC : -(κ : ℂ) ^ (-2 * (σ : ℂ)) / 2 +
        ((Real.sqrt Real.pi : ℂ) / 2) * (Gamma ((σ : ℂ) - 1 / 2) * (Gamma (σ : ℂ))⁻¹) *
          (κ : ℂ) ^ (1 - 2 * (σ : ℂ)) +
        2 * (κ : ℂ) ^ (1 / 2 - (σ : ℂ)) * (Real.pi : ℂ) ^ (σ : ℂ) * (Gamma (σ : ℂ))⁻¹ *
          ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) ^ ((σ : ℂ) - 1 / 2) *
            besselKOrder ((σ : ℂ) - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ) =
      ((-(κ ^ (-2 * σ)) / 2 +
        (Real.sqrt Real.pi / 2) * (Real.Gamma (σ - 1 / 2) * (Real.Gamma σ)⁻¹) * κ ^ (1 - 2 * σ) +
        2 * κ ^ (1 / 2 - σ) * Real.pi ^ σ * (Real.Gamma σ)⁻¹ * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^
          (σ - 1 / 2) * Real.besselK (σ - 1 / 2) (2 * Real.pi * (j + 1 : ℕ) * κ) : ℝ) : ℂ) := by
    rw [htsumC, show ((σ : ℂ) - 1 / 2) = ((σ - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show -2 * (σ : ℂ) = ((-2 * σ : ℝ) : ℂ) by push_cast; ring,
      show 1 - 2 * (σ : ℂ) = ((1 - 2 * σ : ℝ) : ℂ) by push_cast; ring,
      show 1 / 2 - (σ : ℂ) = ((1 / 2 - σ : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal, Gamma_ofReal,
      ← ofReal_cpow Real.pi_pos.le, ← ofReal_cpow hκ.le, ← ofReal_cpow hκ.le, ← ofReal_cpow hκ.le]
    push_cast; rfl
  rw [hlhsC, hrhsC, hreal_id]

/-- Holomorphy of `Complex.epsteinHurwitzZeta · κ` on the half-plane `1 / 2 < s.re`. -/
theorem differentiableOn_epsteinHurwitzZeta (κ : ℝ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ epsteinHurwitzZeta s κ) {s : ℂ | 1 / 2 < s.re} := by
  rw [show (fun s : ℂ ↦ epsteinHurwitzZeta s κ) = _ from funext fun s ↦ epsteinHurwitzZeta_def s κ]
  intro s₀ (hs₀ : 1 / 2 < s₀.re)
  set σ₀ : ℝ := (1 / 2 + s₀.re) / 2
  let F : ℕ → ℂ → ℂ := fun n w ↦ ((((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2 : ℝ) : ℂ) ^ (-w)
  let u : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 * σ₀)
  have hu : Summable u :=
    (Real.summable_nat_rpow.mpr (by dsimp [σ₀]; linarith)).comp_injective Nat.succ_injective
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) {w : ℂ | σ₀ < w.re} := fun n ↦
    Differentiable.differentiableOn fun w ↦
      differentiableAt_id.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr (by positivity)))
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ {w : ℂ | σ₀ < w.re} → ‖F n w‖ ≤ u n := by
    intro n w (hw : σ₀ < w.re)
    have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2 := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [sq_nonneg κ]
    rw [show ‖F n w‖ = (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) ^ (-w.re) by
      dsimp [F]; rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]]
    calc (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) ^ (-w.re)
        ≤ (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) ^ (-σ₀) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      _ ≤ (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ₀) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (by positivity))
            (by linarith [sq_nonneg κ]) (by dsimp [σ₀]; linarith)
      _ = u n := by
          dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hdiffV := differentiableOn_tsum_of_summable_norm hu hF_diff (isOpen_re_gt σ₀) hF_le
  exact (hdiffV.differentiableAt ((isOpen_re_gt σ₀).mem_nhds
    (by change σ₀ < s₀.re; dsimp [σ₀]; linarith))).differentiableWithinAt

/-- Complex differentiability of `Complex.epsteinHurwitzZetaCont · κ` at any `s : ℂ` outside the
half-integer poles `1 / 2 - m` (`m : ℕ`). -/
theorem differentiableAt_epsteinHurwitzZetaCont {κ : ℝ} (hκ : 0 < κ) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ 1 / 2 - (m : ℂ)) :
    DifferentiableAt ℂ (fun z : ℂ ↦ epsteinHurwitzZetaCont z κ) s := by
  rw [show (fun z : ℂ ↦ epsteinHurwitzZetaCont z κ) = fun z : ℂ ↦ -(κ : ℂ) ^ (-2 * z) / 2 +
      ((Real.sqrt Real.pi : ℂ) / 2) * (Gamma (z - 1 / 2) * (Gamma z)⁻¹) * (κ : ℂ) ^ (1 - 2 * z) +
      2 * (κ : ℂ) ^ (1 / 2 - z) * (Real.pi : ℂ) ^ z * (Gamma z)⁻¹ *
        ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) ^ (z - 1 / 2) *
          besselKOrder (z - 1 / 2) ((2 * Real.pi * κ) * ((j + 1 : ℕ) : ℝ)) by
    ext z; rw [epsteinHurwitzZetaCont_def]; congr 2; exact tsum_congr fun j ↦ by congr 2; ring]
  have hκc : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ.ne'
  have hπc : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓhalf : DifferentiableAt ℂ (fun z : ℂ ↦ Gamma (z - 1 / 2)) s :=
    (differentiableAt_Gamma (s - 1 / 2) fun m hm ↦ hs m (by linear_combination hm)).comp s
      (differentiableAt_id.sub_const (1 / 2 : ℂ))
  have hinvΓ : DifferentiableAt ℂ (fun z : ℂ ↦ (Gamma z)⁻¹) s := differentiable_one_div_Gamma s
  have hseries : DifferentiableAt ℂ (fun z : ℂ ↦ ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) ^ (z - 1 / 2) *
      besselKOrder (z - 1 / 2) ((2 * Real.pi * κ) * ((j + 1 : ℕ) : ℝ))) s := by
    simpa only [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl] using
      differentiable_tsum_cpow_mul_besselKOrder (a := 2 * Real.pi * κ) (by positivity) (1 / 2) s
  exact (((((differentiableAt_id.const_mul (-2 : ℂ)).const_cpow (Or.inl hκc)).neg).div_const 2).add
    (((differentiableAt_const _).mul (hΓhalf.mul hinvΓ)).mul
      (((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.const_mul 2)).const_cpow
        (Or.inl hκc)))).add
    (((((differentiableAt_const (2 : ℂ)).mul (((differentiableAt_const (1 / 2 : ℂ)).sub
      differentiableAt_id).const_cpow (Or.inl hκc))).mul
        (differentiableAt_id.const_cpow (Or.inl hπc))).mul hinvΓ).mul hseries)

/-- Holomorphy of `Complex.epsteinHurwitzZetaCont · κ` away from the half-integer poles
`1 / 2 - m` (`m : ℕ`) and negative integers. -/
theorem differentiableOn_epsteinHurwitzZetaCont {κ : ℝ} (hκ : 0 < κ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ epsteinHurwitzZetaCont s κ)
      {s : ℂ | ∀ m : ℕ, s ≠ 1 / 2 - (m : ℂ) ∧ (s ≠ 0 → ∀ k : ℕ, s ≠ -(k : ℂ))} :=
  fun _ hs ↦ (differentiableAt_epsteinHurwitzZetaCont hκ fun m ↦ (hs m).1).differentiableWithinAt

/-- **Analytic continuation identity**: for all `s : ℂ` with `1 / 2 < s.re` and `0 < κ`,
`Complex.epsteinHurwitzZeta s κ = Complex.epsteinHurwitzZetaCont s κ`. -/
theorem epsteinHurwitzZeta_eq_continuation {s : ℂ} (hs : 1 / 2 < s.re) {κ : ℝ} (hκ : 0 < κ) :
    epsteinHurwitzZeta s κ = epsteinHurwitzZetaCont s κ := by
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
  have han_lhs := (differentiableOn_epsteinHurwitzZeta κ).analyticOnNhd (isOpen_re_gt (1 / 2))
  have han_rhs : AnalyticOnNhd ℂ (fun z : ℂ ↦ epsteinHurwitzZetaCont z κ) U := by
    refine DifferentiableOn.analyticOnNhd (fun z (hz : 1 / 2 < z.re) ↦ ?_) (isOpen_re_gt (1 / 2))
    refine (differentiableAt_epsteinHurwitzZetaCont hκ fun m hm ↦ ?_).differentiableWithinAt
    have hre := congrArg re hm
    simp only [sub_re, div_ofNat_re, one_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcoe : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ ht ↦ ofReal_ne_one.mpr ht)⟩
  have hev : ∀ᶠ σ : ℝ in 𝓝[≠] 1,
      epsteinHurwitzZeta (σ : ℂ) κ = epsteinHurwitzZetaCont (σ : ℂ) κ := by
    filter_upwards [(eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with σ hσ
    exact epsteinHurwitzZeta_eq_continuation_of_real hσ hκ
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq han_lhs han_rhs
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected (by simp; norm_num)
    (hcoe.frequently hev.frequently) hs

/-- Shifted Epstein–Hurwitz continuation identity: for `2 < s.re` and `0 < κ`,
`Complex.epsteinHurwitzZeta (s - 3 / 2) κ = Complex.epsteinHurwitzZetaCont (s - 3 / 2) κ`. -/
theorem epsteinHurwitzZeta_shift_eq_continuation {s : ℂ} (hs : 2 < s.re) {κ : ℝ} (hκ : 0 < κ) :
    epsteinHurwitzZeta (s - 3 / 2) κ = epsteinHurwitzZetaCont (s - 3 / 2) κ :=
  epsteinHurwitzZeta_eq_continuation (by rw [sub_re]; norm_num; linarith) hκ

/-- Algebraic identity `Gamma (s - 2) * (Gamma s)⁻¹ = ((s - 2) * (s - 1))⁻¹` away from
`s ∈ {2, 1, 0, -1, -2, ...}`. -/
theorem Gamma_sub_two_div_Gamma {s : ℂ} (hs2 : s ≠ 2) (hs1 : s ≠ 1) (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    Gamma (s - 2) * (Gamma s)⁻¹ = ((s - 2) * (s - 1))⁻¹ := by
  have hs_sub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hs_sub2 : s - 2 ≠ 0 := sub_ne_zero.mpr hs2
  have hG1 : Gamma s = (s - 1) * Gamma (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring, Gamma_add_one _ hs_sub1]
  have hG2 : Gamma (s - 1) = (s - 2) * Gamma (s - 2) := by
    conv_lhs => rw [show s - 1 = (s - 2) + 1 by ring, Gamma_add_one _ hs_sub2]
  have hGs2_ne : Gamma (s - 2) ≠ 0 := Gamma_ne_zero fun m hm ↦ by
    rcases m with _ | _ | k
    · exact hs_sub2 (by simpa using hm)
    · exact hs_sub1 (by linear_combination hm)
    · exact hs k (by push_cast at hm ⊢; linear_combination hm)
  rw [hG1, hG2]; field_simp [hs_sub1, hs_sub2, hGs2_ne]

/-- On a punctured neighborhood of `s = 0`, `Gamma (s - 2) * (Gamma s)⁻¹` coincides with the
holomorphic rational function `((s - 2) * (s - 1))⁻¹`. -/
theorem Gamma_sub_two_div_Gamma_eventuallyEq_nhdsNE_zero :
    (fun s : ℂ ↦ Gamma (s - 2) * (Gamma s)⁻¹) =ᶠ[𝓝[≠] 0] fun s : ℂ ↦ ((s - 2) * (s - 1))⁻¹ := by
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s ⟨hs0, hb⟩
  have hnorm : ‖s‖ < 1 := by simpa [Metric.mem_ball] using hb
  refine Gamma_sub_two_div_Gamma (fun h ↦ by subst h; norm_num at hnorm)
    (fun h ↦ by subst h; norm_num at hnorm) ?_
  rintro (_ | k) h
  · exact hs0 (by simpa using h)
  · have hk : (1 : ℝ) ≤ ‖-((k + 1 : ℕ) : ℂ)‖ := by
      rw [norm_neg, norm_natCast]; exact_mod_cast Nat.succ_pos k
    rw [← h] at hk; linarith

/-- Complex differentiability of the rational factor `z ↦ ((z - 2) * (z - 1))⁻¹` away from
`z = 2` and `z = 1`. -/
theorem differentiableAt_inv_sub_two_mul_sub_one {s : ℂ} (hs2 : s ≠ 2) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ((z - 2) * (z - 1))⁻¹) s :=
  ((differentiableAt_id.sub_const 2).mul (differentiableAt_id.sub_const 1)).inv
    (mul_ne_zero (sub_ne_zero.mpr hs2) (sub_ne_zero.mpr hs1))

/-- Derivative of `z ↦ ((z - 2) * (z - 1))⁻¹` at `z = 0`, equal to `3 / 4`. -/
theorem hasDerivAt_inv_sub_two_mul_sub_one_zero :
    HasDerivAt (fun z : ℂ ↦ ((z - 2) * (z - 1))⁻¹) (3 / 4 : ℂ) 0 := by
  have hprod := ((hasDerivAt_id (0 : ℂ)).sub_const 2).mul ((hasDerivAt_id (0 : ℂ)).sub_const 1)
  exact (hprod.inv (by norm_num)).congr_deriv (by norm_num)

/-- Limit value of `Gamma (s - 2) * (Gamma s)⁻¹` as `s → 0` (`s ≠ 0`), equal to `1 / 2`. -/
theorem tendsto_Gamma_sub_two_div_Gamma_nhdsNE_zero :
    Tendsto (fun s : ℂ ↦ Gamma (s - 2) * (Gamma s)⁻¹) (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) := by
  have hc := (differentiableAt_inv_sub_two_mul_sub_one
    (by norm_num : (0 : ℂ) ≠ 2) (by norm_num : (0 : ℂ) ≠ 1)).continuousAt
  have ht : Tendsto (fun z : ℂ ↦ ((z - 2) * (z - 1))⁻¹) (𝓝 0) (𝓝 (1 / 2 : ℂ)) := by
    convert hc.tendsto; norm_num
  exact (ht.mono_left nhdsWithin_le_nhds).congr'
    Gamma_sub_two_div_Gamma_eventuallyEq_nhdsNE_zero.symm

end Complex

end
