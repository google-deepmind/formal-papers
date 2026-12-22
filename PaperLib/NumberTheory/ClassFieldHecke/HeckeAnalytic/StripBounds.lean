/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.Analysis.Meromorphic.Counting.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.LFunctions.Hecke.EulerCorrection.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Rat
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Cancellation

/-!
# Analytic Strip Bounds, Euler Corrections, and Band Zero Counts for Hecke `L`-Functions

This module provides the analytic infrastructure for Part 3 of the prime-ideal / Chebotarev
pipeline, unconditionally from a parametric Hecke–Tate analytic-continuation hypothesis `hHT`
for primitive ray class characters:

1. **Dirichlet-series, logarithmic-derivative, and Euler-correction bounds**:
   - prime-power expansion of `Re (-L'/L)(s)` on `Re s > 1`;
   - uniform `O([K : ℚ])` bound on `‖logDeriv L(s, χ)‖` on `Re s ≥ 3 / 2`;
   - `‖(-L'_{prim}/L_{prim})(s) - (-L_χ'/L_χ)(s)‖ ≤ log N(𝔪_f)` on `Re s > 1`.
2. **Hadamard real-part bounds, band zero counts, and `Re s = -1 / 2` estimates**:
   - Lagarias–Odlyzko band zero counts
     `N(T, χ) ≤ C_LO (log Q_χ + [K : ℚ] log (|T| + 3))`;
   - `Re s = -1 / 2` logarithmic-derivative bound via the functional equation;
   - nonvanishing on `[-1 / 2, 0] \ {0}` and origin zero-order bound `≤ [K : ℚ]`;
   - Hadamard real-part upper bounds (dropping zeros, retaining one zero, retaining a conjugate
     pair, and retaining a double real zero or two distinct real zeros).

## Main results

* `TauCeti.LFunctions.re_neg_logDeriv_LSeries_eq_tsum`: real-part prime-power expansion of
  `-L'/L` on `Re s > 1`.
* `TauCeti.LFunctions.euler_correction_logDeriv_bound`: bound on the logarithmic derivative of
  the Euler correction between primitive and imprimitive ray class `L`-series.
* `TauCeti.LFunctions.hecke_strip_and_band_bounds`: unified strip, band-count, `-1 / 2 + it`,
  origin-order, and Hadamard zero-retaining bounds from `hHT`.
-/

public noncomputable section

open Complex ComplexConjugate Filter IsDedekindDomain Metric Set Topology
open scoped BigOperators NumberField Real

namespace TauCeti.LFunctions

open PaperLib.LSeries

private abbrev HeckeTateSpec (K : Type) [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) (d : AnalyticLFunctionData) : Prop :=
  d.degree = Module.finrank ℚ K ∧
  (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart ∧
  d.coeff = TauCeti.normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
  (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧
  (∀ ν ∈ d.gammaC, ν = 0) ∧
  (ψ.character ≠ 1 → d.polarOrder = 0) ∧
  (ψ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
  d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
  d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
  (ψ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
  (ψ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)

/-! ### 1. Dirichlet-Series, Logarithmic-Derivative, and Euler-Correction Bounds -/

private lemma one_le_log_abs_add_three (t : ℝ) : (1 : ℝ) ≤ Real.log (|t| + 3) :=
  (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
    (Real.exp_one_lt_d9.le.trans (by linarith [abs_nonneg t])))

private lemma norm_LSeries_unitary_le_of_two_le_re {K : Type} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) :
    ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s‖ ≤ M := by
  have hsum1 : LSeriesSummable (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) 2 :=
    (TauCeti.LSeriesSummable_normCoeff_one_iff K (s := (2 : ℂ))).mpr (by norm_num)
  refine ⟨∑' n : ℕ, ‖LSeries.term (TauCeti.normCoeff K 1) 2 n‖, fun s hs ↦ ?_⟩
  have hterm (n : ℕ) :
      ‖LSeries.term (TauCeti.normCoeff K w.toIdealArithmeticFunction) s n‖ ≤
        ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) 2 n‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      simpa using div_le_div₀ (norm_nonneg _)
        (TauCeti.UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K w n)
        (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le h1 hs)
  have hsum_w := hsum1.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_w).trans (hsum_w.tsum_le_tsum hterm hsum1.norm)

private lemma summable_prime_pow_logDeriv_norm {K : Type} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ‖w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s‖ ^ (pe.2 + 1) := by
  obtain ⟨σ₀, h1σ, hσs⟩ := exists_between hs
  have hsum0 : Summable (TauCeti.idealTerm K w.val.toIdealArithmeticFunction (σ₀ : ℂ)) := by
    rw [← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w (by simpa)
  exact w.val.summable_log_absNorm_mul_norm_prime_pow (s := (σ₀ : ℂ)) (s' := s)
    (by simpa using hσs) hsum0

private lemma neg_logDeriv_LSeries_eq_tsum {K : Type} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
          (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) := by
  have hbdd (I : nonZeroDivisors (Ideal (𝓞 K))) : ‖w.val.toIdealArithmeticFunction I‖ ≤ 1 := by
    rw [← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply]; exact w.norm_le_one I
  rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    w.val.logDeriv_LSeries_eq_tsum_prime_pow
      (TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded hbdd hs), ← tsum_neg]
  exact tsum_congr fun pe ↦ by ring

/-- **Real-part prime-power expansion of `-L'/L`** for a unitary ideal weight on `Re s > 1`. -/
theorem re_neg_logDeriv_LSeries_eq_tsum {K : Type} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re) ∧
    (-logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s).re =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re := by
  have hcsum : Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) := by
    refine Summable.of_norm ((summable_prime_pow_logDeriv_norm w hs).congr fun pe ↦ ?_)
    have hN : (1 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
      one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1)
    rw [norm_mul, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by linarith),
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hN)]
  have hcongr : ∀ pe : HeightOneSpectrum (𝓞 K) × ℕ,
      (Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re =
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re := fun pe ↦ by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.re_ofReal_mul]
  refine ⟨(Complex.reCLM.summable hcsum).congr hcongr, ?_⟩
  rw [neg_logDeriv_LSeries_eq_tsum w hs, Complex.re_tsum hcsum]
  exact tsum_congr hcongr

private lemma norm_logDeriv_LSeries_le_of_three_halves_le_re :
    ∃ C_dir > (0 : ℝ), ∀ (K : Type) [Field K] [NumberField K]
      (w : TauCeti.UnitaryIdealWeight K) (s : ℂ), 3 / 2 ≤ s.re →
      ‖logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s‖ ≤
        C_dir * (Module.finrank ℚ K : ℝ) := by
  set C54 : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(5 / 4 : ℝ))
  have hC54_nn : 0 ≤ C54 := tsum_nonneg fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _
  refine ⟨8 * C54 + 1, by linarith, fun K _ _ w s hs ↦ ?_⟩
  have hs1 : 1 < s.re := by linarith
  rw [← norm_neg, neg_logDeriv_LSeries_eq_tsum w hs1]
  let N : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)
  have hN2 (P : HeightOneSpectrum (𝓞 K)) : 2 ≤ N P := TauCeti.two_le_absNorm_asIdeal_real P
  have hlog_nn (P : HeightOneSpectrum (𝓞 K)) : 0 ≤ Real.log (N P) :=
    Real.log_nonneg (one_le_two.trans (hN2 P))
  have hcsum_norm : Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      ‖Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)‖ :=
    (summable_prime_pow_logDeriv_norm w hs1).congr fun pe ↦ by
      rw [norm_mul, norm_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (by linarith [hN2 pe.1]),
        Complex.norm_real, Real.norm_of_nonneg (hlog_nn pe.1)]
  have hterm_le (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      ‖Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)‖ ≤
      Real.log (N pe.1) * (N pe.1 ^ (-(3 / 2 : ℝ))) ^ (pe.2 + 1) := by
    have hNpos : 0 < N pe.1 := by linarith [hN2 pe.1]
    rw [norm_mul, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_log hNpos.le,
      Complex.norm_real, Real.norm_of_nonneg (hlog_nn pe.1)]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (hlog_nn pe.1)
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    calc ‖w.val pe.1.asIdeal‖ / N pe.1 ^ s.re
        ≤ 1 / N pe.1 ^ (3 / 2 : ℝ) := div_le_div₀ zero_le_one (w.norm_le_one _)
          (Real.rpow_pos_of_pos hNpos _)
          (Real.rpow_le_rpow_of_exponent_le (by linarith [hN2 pe.1]) hs)
      _ = N pe.1 ^ (-(3 / 2 : ℝ)) := by rw [one_div, Real.rpow_neg hNpos.le]
  have hP_sum (P : HeightOneSpectrum (𝓞 K)) :
      HasSum (fun e : ℕ ↦ Real.log (N P) * (N P ^ (-(3 / 2 : ℝ))) ^ (e + 1))
        (Real.log (N P) * (N P ^ (-(3 / 2 : ℝ)) * (1 - N P ^ (-(3 / 2 : ℝ)))⁻¹)) := by
    set r : ℝ := N P ^ (-(3 / 2 : ℝ))
    have hgeo := (hasSum_geometric_of_lt_one (r := r) (Real.rpow_nonneg (by linarith [hN2 P]) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [hN2 P])
        (by norm_num : -(3 / 2 : ℝ) < 0))).mul_left r
    rw [show (fun e : ℕ ↦ r * r ^ e) = fun e : ℕ ↦ r ^ (e + 1) from
      funext fun e ↦ (pow_succ' r e).symm] at hgeo
    exact hgeo.mul_left _
  have hP_le (P : HeightOneSpectrum (𝓞 K)) :
      Real.log (N P) * (N P ^ (-(3 / 2 : ℝ)) * (1 - N P ^ (-(3 / 2 : ℝ)))⁻¹) ≤
        8 * N P ^ (-(5 / 4 : ℝ)) := by
    have hNpos : 0 < N P := by linarith [hN2 P]
    have hr_half : N P ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [hN2 P])
        (by norm_num : -(3 / 2 : ℝ) ≤ -1)).trans
        (by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ zero_lt_two (hN2 P))
    have hinv : (1 - N P ^ (-(3 / 2 : ℝ)))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    have hlog : Real.log (N P) ≤ 4 * N P ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1 / 4 : ℝ))
      rw [Real.log_rpow hNpos] at h1; linarith
    have hrpow : N P ^ (1 / 4 : ℝ) * N P ^ (-(3 / 2 : ℝ)) = N P ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    have hr_nn : 0 ≤ N P ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hNpos.le _
    calc Real.log (N P) * (N P ^ (-(3 / 2 : ℝ)) * (1 - N P ^ (-(3 / 2 : ℝ)))⁻¹)
        ≤ (4 * N P ^ (1 / 4 : ℝ)) * (N P ^ (-(3 / 2 : ℝ)) * 2) :=
          mul_le_mul hlog (mul_le_mul_of_nonneg_left hinv hr_nn)
            (mul_nonneg hr_nn (inv_nonneg.mpr (by linarith))) (by positivity)
      _ = 8 * (N P ^ (1 / 4 : ℝ) * N P ^ (-(3 / 2 : ℝ))) := by ring
      _ = 8 * N P ^ (-(5 / 4 : ℝ)) := by rw [hrpow]
  have h54_sum : Summable fun P : HeightOneSpectrum (𝓞 K) ↦ 8 * N P ^ (-(5 / 4 : ℝ)) :=
    (summable_of_sum_le (c := (Module.finrank ℚ K : ℝ) * C54)
      (fun P ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun F ↦
        TauCeti.sum_absNorm_rpow_le_finrank_mul_tsum (by norm_num : (1 : ℝ) < 5 / 4) F).mul_left 8
  have houter_sum : Summable fun P : HeightOneSpectrum (𝓞 K) ↦
      ∑' e : ℕ, Real.log (N P) * (N P ^ (-(3 / 2 : ℝ))) ^ (e + 1) :=
    h54_sum.of_nonneg_of_le (fun P ↦ tsum_nonneg fun e ↦
        mul_nonneg (hlog_nn P) (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _))
      fun P ↦ by rw [(hP_sum P).tsum_eq]; exact hP_le P
  have hdom_sum : Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (N pe.1) * (N pe.1 ^ (-(3 / 2 : ℝ))) ^ (pe.2 + 1) :=
    (summable_prod_of_nonneg fun pe ↦
      mul_nonneg (hlog_nn pe.1) (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)).mpr
      ⟨fun P ↦ (hP_sum P).summable, houter_sum⟩
  have htsum_le : ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      ‖Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)‖ ≤
      8 * ((Module.finrank ℚ K : ℝ) * C54) := by
    calc _ ≤ ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
            Real.log (N pe.1) * (N pe.1 ^ (-(3 / 2 : ℝ))) ^ (pe.2 + 1) :=
          hcsum_norm.tsum_le_tsum hterm_le hdom_sum
      _ = ∑' P : HeightOneSpectrum (𝓞 K),
            ∑' e : ℕ, Real.log (N P) * (N P ^ (-(3 / 2 : ℝ))) ^ (e + 1) := hdom_sum.tsum_prod
      _ ≤ ∑' P : HeightOneSpectrum (𝓞 K), 8 * N P ^ (-(5 / 4 : ℝ)) :=
          houter_sum.tsum_le_tsum (fun P ↦ by rw [(hP_sum P).tsum_eq]; exact hP_le P) h54_sum
      _ = 8 * ∑' P : HeightOneSpectrum (𝓞 K), N P ^ (-(5 / 4 : ℝ)) := tsum_mul_left
      _ ≤ 8 * ((Module.finrank ℚ K : ℝ) * C54) := mul_le_mul_of_nonneg_left
          (TauCeti.tsum_absNorm_rpow_le_finrank_mul_tsum (by norm_num : (1 : ℝ) < 5 / 4))
          (by norm_num)
  have htri := norm_tsum_le_tsum_norm hcsum_norm
  have hfin_pos : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Euler-correction logarithmic-derivative bound.** On `Re s > 1`, the logarithmic derivative of
the Euler correction factor deleting primes in `𝔪.support \ χ₀.conductor.support` has norm at most
`log N(𝔪_f)`, so `-L'_{prim}/L_{prim}` and `-L_χ'/L_χ` differ by at most `log N(𝔪_f)`. -/
theorem euler_correction_logDeriv_bound {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv ((PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪) s‖ ≤
        Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) ∧
    ‖(-logDeriv (LSeries (TauCeti.normCoeff K
        (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction))
          s) -
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) s)‖ ≤
        Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) := by
  set ψ := PrimitiveRayClassCharacter.of χ
  have hbound1 : ‖logDeriv (ψ.character.eulerCorrection 𝔪) s‖ ≤
      Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) :=
    ψ.character.norm_logDeriv_eulerCorrection_le 𝔪 hs.le
  refine ⟨hbound1, ?_⟩
  have hev : LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) =ᶠ[𝓝 s]
      fun z ↦ LSeries (TauCeti.normCoeff K
          ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) z *
        ψ.character.eulerCorrection 𝔪 z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have h := ψ.character.LSeries_induced (PrimitiveRayClassCharacter.conductor_of_dvd χ) hz
    simpa [ψ, PrimitiveRayClassCharacter.induced_character_of] using h
  have hld_eq : logDeriv (LSeries (TauCeti.normCoeff K
        χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) s =
      logDeriv (fun z ↦ LSeries (TauCeti.normCoeff K
          ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) z *
        ψ.character.eulerCorrection 𝔪 z) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hL_ne : LSeries (TauCeti.normCoeff K
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s ≠ 0 := by
    have hsum : Summable (TauCeti.idealTerm K
        ψ.character.toMultiplicativeIdealWeight.toIdealArithmeticFunction s) := by
      rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
        ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
      exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re ψ.character.toUnitaryIdealWeight hs
    rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
    exact ψ.character.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum
  have hL_diff : DifferentiableAt ℂ (LSeries (TauCeti.normCoeff K
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction)) s :=
    (TauCeti.analyticOnNhd_LSeries_of_unitary
      ψ.character.toUnitaryIdealWeight s hs).differentiableAt
  rw [hld_eq, logDeriv_fun_mul s hL_ne (ψ.character.eulerCorrection_ne_zero 𝔪 (by linarith))
    hL_diff ((ψ.character.differentiable_eulerCorrection 𝔪) s)]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hbound1

/-! ### 2. Single-Character Continuation, Zero Orders, and Conjugation Symmetry -/

private lemma primitiveCharacter_eq_one_iff {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) :
    (PrimitiveRayClassCharacter.of χ).character = 1 ↔ χ = 1 :=
  ⟨fun h ↦ by rw [← PrimitiveRayClassCharacter.induced_character_of χ, h, map_one],
   by rintro rfl; rw [PrimitiveRayClassCharacter.of_one, PrimitiveRayClassCharacter.character_one]⟩

private lemma primitive_isReal_of_isReal {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪}
    (hreal : χ ^ 2 = 1) : (PrimitiveRayClassCharacter.of χ).character ^ 2 = 1 := by
  apply GlobalNumberFields.RayClassCharacter.induced_injective
    (PrimitiveRayClassCharacter.conductor_of_dvd χ)
  rw [map_pow, PrimitiveRayClassCharacter.induced_character_of χ, hreal, map_one]

private lemma polarOrder_eq_zero_of_ne_zero_one {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) : d.polarOrder s = 0 := by
  by_cases h1 : ψ.character = 1
  · rw [h.2.2.2.2.2.2.1 h1, add_apply, Finsupp.single_eq_of_ne hs0,
      Finsupp.single_eq_of_ne hs1, add_zero]
  · rw [h.2.2.2.2.2.1 h1]; simp

private lemma heckeLFunctionC_eq_lFunction {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d) :
    lFunction d = heckeLFunctionC ψ.character := by
  have hpole : ∀ s : ℂ, 1 < s.re → d.polarOrder s = 0 := fun s hs ↦
    polarOrder_eq_zero_of_ne_zero_one h (fun h0 ↦ by subst h0; norm_num at hs)
      (fun h1 ↦ by subst h1; norm_num at hs)
  rw [heckeLFunctionC_def, ← h.2.2.1]
  exact HasDirichletAgreement.lFunction_eq_meromorphicContinuation
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 hpole
    (fun s hs ↦ gammaFactor_ne_zero_of_re_pos h.2.2.2.1 h.2.2.2.2.1 (by linarith))

private lemma entireCompletion_ne_zero_of_one_le_re {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs : 1 ≤ s.re) : d.entireCompletion s ≠ 0 := by
  have hspec := h
  obtain ⟨_, _, hcoeff, hR, hC, hP0, hP1, hD, hM, _, _, hL0, hL1⟩ := h
  have hγ : d.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC (by linarith)
  have hL_eq_dir : ∀ z : ℂ, 1 < z.re → lFunction d z = LSeries d.coeff z := fun z hz ↦
    HasDirichletAgreement.lFunction_eq_LSeries hD hM hz
      (polarOrder_eq_zero_of_ne_zero_one hspec (fun h0 ↦ by subst h0; norm_num at hz)
        (fun h1 ↦ by subst h1; norm_num at hz))
      (gammaFactor_ne_zero_of_re_pos hR hC (by linarith))
  have hfinish (hps : d.polarOrder s = 0) (hLs : lFunction d s ≠ 0) : d.entireCompletion s ≠ 0 := by
    rw [hM.entireCompletion_eq hps,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hps hγ]
    have hpoly_ne : d.polarPolynomial.eval s ≠ 0 := by
      rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not]
    have hN0 : ((d.conductor : ℕ) : ℂ) ^ (s / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))
    exact mul_ne_zero hpoly_ne (mul_ne_zero (mul_ne_zero hN0 hγ) hLs)
  by_cases h1 : ψ.character = 1
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact hM.entireCompletion_ne_zero_of_pole (by rw [hP1 h1]; simp)
    · refine hfinish (polarOrder_eq_zero_of_ne_zero_one hspec
        (fun h0 ↦ by subst h0; norm_num at hs) hs1) ?_
      have hψ1 := (PrimitiveRayClassCharacter.character_eq_one_iff ψ).mp h1
      have hdir_zeta (z : ℂ) (hz : 1 < z.re) : lFunction d z = NumberField.dedekindZeta K z := by
        rw [hL_eq_dir z hz, hcoeff, hψ1, PrimitiveRayClassCharacter.character_one,
          GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
          TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
          TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
      rcases hs.eq_or_lt with hre1 | hre_gt
      · exact TauCeti.ne_zero_of_eqOn_dedekindZeta hre1.symm hs1 (hL1 h1 s hs1).differentiableAt
          (fun z hz ↦ hdir_zeta z hz)
      · have hsum : Summable (TauCeti.idealTerm K
            ψ.character.toMultiplicativeIdealWeight.toIdealArithmeticFunction s) := by
          rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
            ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
          exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re
            ψ.character.toUnitaryIdealWeight hre_gt
        rw [hL_eq_dir s hre_gt, hcoeff, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
        exact ψ.character.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum
  · refine hfinish (by rw [hP0 h1]; simp) ?_
    have hcanc := GlobalNumberFields.RayClassCharacter.hasCancellation_toUnitaryIdealWeight h1
    set U : Set ℂ := {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re}
    have ha1 : AnalyticOnNhd ℂ (lFunction d) U := fun z _ ↦ (hL0 h1).analyticAt z
    have ha2 : AnalyticOnNhd ℂ
        (TauCeti.continuedLFunctionOfWeight ψ.character.toUnitaryIdealWeight) U :=
      (TauCeti.differentiableOn_continuedLFunctionOfWeight hcanc).analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_re)
    have hev2 : lFunction d =ᶠ[𝓝 (2 : ℂ)]
        TauCeti.continuedLFunctionOfWeight ψ.character.toUnitaryIdealWeight := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
      rw [hL_eq_dir z hz, hcoeff, TauCeti.continuedLFunctionOfWeight_eq_LSeries _ hz]
    have heqU := ha1.eqOn_of_preconnected_of_eventuallyEq ha2
      (convex_halfSpace_re_gt (1 - 1 / (Module.finrank ℚ K : ℝ))).isPreconnected
      ((TauCeti.cancellationExponent_lt_one (K := K)).trans (by norm_num)) hev2
    rw [heqU ((TauCeti.cancellationExponent_lt_one (K := K)).trans_le hs)]
    exact ClassFieldTheory.continuedLFunctionOfWeight_rayClassCharacter_ne_zero h1 hs

private lemma entireCompletion_ne_zero_of_re_le_zero {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs : s.re ≤ 0) : d.entireCompletion s ≠ 0 :=
  h.2.2.2.2.2.2.2.2.2.1.entireCompletion_ne_zero_of_re_nonpos h.2.2.2.2.2.2.2.2.1
    (fun _ hz ↦ entireCompletion_ne_zero_of_one_le_re h hz) hs

private lemma analyticOrderNatAt_entireCompletion_eq_lFunction {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    (hM : d.HasMeromorphicContinuation) (h0 : d.entireCompletion 0 ≠ 0)
    {ρ : ℂ} (hρ_re : 0 < ρ.re) (hρp : d.polarOrder ρ = 0) :
    (d.entireCompletion ρ = 0 ↔ lFunction d ρ = 0) ∧
    analyticOrderNatAt d.entireCompletion ρ = analyticOrderNatAt (lFunction d) ρ ∧
    (MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat =
      analyticOrderNatAt d.entireCompletion ρ ∧
    analyticOrderAt (lFunction d) ρ ≠ ⊤ := by
  have hγ : d.gammaFactor ρ ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC hρ_re
  have hN0 : ((d.conductor : ℕ) : ℂ) ^ (ρ / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))
  have hpoly_ne : d.polarPolynomial.eval ρ ≠ 0 := by
    rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not]
  have hev_p : ∀ᶠ z in 𝓝 ρ, d.polarOrder z = 0 := by
    have hopen : IsOpen ((d.polarOrder.support : Set ℂ)ᶜ) :=
      d.polarOrder.support.finite_toSet.isClosed.isOpen_compl
    filter_upwards [hopen.mem_nhds (by simp [hρp])] with z hz; simpa using hz
  have hev_γ : ∀ᶠ z in 𝓝 ρ, d.gammaFactor z ≠ 0 :=
    (d.analyticAt_gammaFactor hγ).continuousAt.eventually_ne hγ
  let u : ℂ → ℂ := fun z ↦
    d.polarPolynomial.eval z * (((d.conductor : ℕ) : ℂ) ^ (z / 2) * d.gammaFactor z)
  have hcpow_an : AnalyticAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2)) ρ :=
    ((differentiable_id.div_const 2).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))).analyticAt ρ
  have hu_an : AnalyticAt ℂ u ρ :=
    (AnalyticOnNhd.eval_polynomial d.polarPolynomial ρ trivial).mul
      (hcpow_an.mul (d.analyticAt_gammaFactor hγ))
  have hu_ne : u ρ ≠ 0 := mul_ne_zero hpoly_ne (mul_ne_zero hN0 hγ)
  have hev : d.entireCompletion =ᶠ[𝓝 ρ] fun z ↦ u z * lFunction d z := by
    filter_upwards [hev_p, hev_γ] with z hzp hzγ
    rw [hM.entireCompletion_eq hzp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hzp hzγ]
    dsimp only [u]; ring
  have hL_an : AnalyticAt ℂ (lFunction d) ρ :=
    HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hρp
  have hE_ord : analyticOrderAt d.entireCompletion ρ = analyticOrderAt (lFunction d) ρ := by
    rw [analyticOrderAt_congr hev,
      show (fun z ↦ u z * lFunction d z) = u * lFunction d from rfl,
      analyticOrderAt_mul hu_an hL_an, hu_an.analyticOrderAt_eq_zero.mpr hu_ne, zero_add]
  have hE_an : AnalyticOnNhd ℂ d.entireCompletion Set.univ :=
    fun z _ ↦ hM.differentiable_entireCompletion.analyticAt z
  have hE_ntop : analyticOrderAt d.entireCompletion ρ ≠ ⊤ := fun htop ↦
    h0 (hE_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (mem_univ 0))
  have hdiv : (MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat =
      analyticOrderNatAt d.entireCompletion ρ := by
    rw [MeromorphicOn.divisor_apply (meromorphicOn_lFunction d) (mem_univ ρ),
      hL_an.meromorphicOrderAt_eq, ← hE_ord]
    cases ho : analyticOrderAt d.entireCompletion ρ with
    | top => exact absurd ho hE_ntop
    | coe n => simp [analyticOrderNatAt, ho]
  exact ⟨by rw [hev.eq_of_nhds, mul_eq_zero, or_iff_right hu_ne],
    by simp only [analyticOrderNatAt, hE_ord], hdiv, hE_ord ▸ hE_ntop⟩

private lemma one_le_analyticOrderNatAt_of_eq_zero {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (h0 : d.entireCompletion 0 ≠ 0)
    {ρ : ℂ} (hρ : d.entireCompletion ρ = 0) :
    1 ≤ analyticOrderNatAt d.entireCompletion ρ := by
  have hE_ntop : analyticOrderAt d.entireCompletion ρ ≠ ⊤ := fun htop ↦
    h0 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ ↦ hM.differentiable_entireCompletion.analyticAt z)
      isPreconnected_univ (mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (mem_univ 0))
  have hne0 : analyticOrderAt d.entireCompletion ρ ≠ 0 := by
    rw [Ne, (hM.differentiable_entireCompletion.analyticAt ρ).analyticOrderAt_eq_zero]
    exact not_not.mpr hρ
  cases ho : analyticOrderAt d.entireCompletion ρ with
  | top => exact absurd ho hE_ntop
  | coe n =>
    simp only [analyticOrderNatAt, ho, ENat.toNat_natCast]
    exact Nat.pos_of_ne_zero fun h ↦ hne0 (by simp [ho, h])

private lemma deriv_ne_zero_of_analyticOrderNatAt_eq_one {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hfz : f z = 0) (hntop : analyticOrderAt f z ≠ ⊤)
    (h1 : analyticOrderNatAt f z = 1) : deriv f z ≠ 0 := by
  intro hd0
  have hord_f : analyticOrderAt f z = 1 := by
    cases ho : analyticOrderAt f z with
    | top => exact absurd ho hntop
    | coe n => simp only [analyticOrderNatAt, ho, ENat.toNat_natCast] at h1; simp [h1]
  have hderiv_ord := hf.analyticOrderAt_deriv_add_one
  simp only [hfz, sub_zero, hord_f] at hderiv_ord
  have hderiv_pos : 1 ≤ analyticOrderAt (deriv f) z :=
    Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (by
      rw [Ne, hf.deriv.analyticOrderAt_eq_zero]; exact not_not.mpr hd0))
  have hge2 : (2 : ℕ∞) ≤ analyticOrderAt (deriv f) z + 1 := by
    simpa [one_add_one_eq_two, add_comm] using add_le_add_right hderiv_pos 1
  exact absurd (hderiv_ord ▸ hge2) (by decide)

private lemma realChar_lFunction_conj {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    (hreal : ψ.character ^ 2 = 1) {ρ : ℂ} (hρ : ρ ∈ criticalStrip) :
    lFunction d (conj ρ) = conj (lFunction d ρ) := by
  have hspec := h
  obtain ⟨_, _, hcoeff, hR, hC, _, _, hD, hM, _, _, hL0, hL1⟩ := h
  have hcoeff_real (n : ℕ) : conj (d.coeff n) = d.coeff n := by
    rw [hcoeff, TauCeti.normCoeff_eq_sum_absNormFiber, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hsq : (ψ.character.toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) ^ 2 =
        (1 : GlobalNumberFields.RayClassCharacter ψ.conductor).toMultiplicativeIdealWeight
          (I : Ideal (𝓞 K)) := by
      rw [sq, ← TauCeti.MultiplicativeIdealWeight.mul_apply,
        ← GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_mul]
      rw [← sq, hreal]
    have hsq_val : (ψ.character.toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) ^ 2 = 0 ∨
        (ψ.character.toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) ^ 2 = 1 := by
      rw [hsq]
      by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) ψ.conductor.support
      · right
        rw [GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _
          hI, GlobalNumberFields.RayClassCharacter.onIdeals_apply, MonoidHom.one_apply,
          Units.val_one]
      · left
        rw [GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
          _ hI]
    rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
    rcases hsq_val with h0 | h1
    · rw [sq_eq_zero_iff.mp h0, map_zero]
    · rcases sq_eq_one_iff.mp h1 with hv | hv <;> simp [hv]
  have hL_an : AnalyticOnNhd ℂ (lFunction d) ({(1 : ℂ)}ᶜ) := fun z hz ↦ by
    by_cases h1 : ψ.character = 1
    · exact hL1 h1 z hz
    · exact (hL0 h1).analyticAt z
  let g : ℂ → ℂ := (conj : ℂ → ℂ) ∘ lFunction d ∘ (conj : ℂ → ℂ)
  have hg_an : AnalyticOnNhd ℂ g ({(1 : ℂ)}ᶜ) := fun z hz ↦ by
    have hc := (hL_an (conj z) (fun hc ↦ hz (by simpa using congrArg conj hc))).conj_conj
    simpa only [Complex.conj_conj] using hc
  have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp : (1 : Cardinal) < Module.rank ℝ ℂ) (1 : ℂ)).isPreconnected
  have hev : g =ᶠ[𝓝 (2 : ℂ)] lFunction d := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hzp := polarOrder_eq_zero_of_ne_zero_one hspec (s := z)
      (fun h0 ↦ by subst h0; norm_num at hz) (fun h1 ↦ by subst h1; norm_num at hz)
    have hcz : 1 < (conj z).re := by simpa using hz
    have hczp := polarOrder_eq_zero_of_ne_zero_one hspec (s := conj z)
      (fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith)
      (fun h1 ↦ by have := congrArg Complex.re h1; simp at this; linarith)
    simp only [g, Function.comp_apply]
    rw [HasDirichletAgreement.lFunction_eq_LSeries hD hM hcz hczp
        (gammaFactor_ne_zero_of_re_pos hR hC (by linarith)),
      HasDirichletAgreement.lFunction_eq_LSeries hD hM hz hzp
        (gammaFactor_ne_zero_of_re_pos hR hC (by linarith)),
      LSeries, LSeries, Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, hcoeff_real n,
        ← Complex.ofReal_natCast,
        ← TauCeti.ofReal_cpow_conj (Nat.cast_nonneg n) (conj z), Complex.conj_conj]
  rw [mem_criticalStrip_iff] at hρ
  have hρ_ne1 : ρ ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := fun h1 ↦ by
    have := congrArg Complex.re h1; simp at this; linarith [hρ.2]
  have hEq := congrArg conj
    (hg_an.eqOn_of_preconnected_of_eventuallyEq hL_an hconn (by norm_num) hev hρ_ne1)
  simpa [g] using hEq

/-! ### 3. Hadamard Real-Part Bounds, Band Zero Counts, and `Re s = -1 / 2` Bounds -/

private lemma re_neg_logDeriv_heckeL_le_single {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {Cγ : ℝ} (hCγ_pos : 0 < Cγ)
    (hCγ : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv d.gammaFactor s‖ ≤ Cγ * (d.degree : ℝ) * Real.log (|s.im| + 3))
    {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re ≤ 2) {P : ℝ}
    (hP1 : ψ.character = 1 → P = ((s - 1)⁻¹).re) (hP0 : ψ.character ≠ 1 → P = 0) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re) ∧
    (∀ ρ : ℂ, 0 ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re) ∧
    (-logDeriv (LSeries d.coeff) s).re ≤
      P + (Cγ + 2) * (Real.log (d.conductor : ℕ) +
        (Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 3)) -
        ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re := by
  have hspec := h
  obtain ⟨hdeg, _, hcoeff, hR, hC, hP0d, hP1d, hD, hM, hFE, hFO, _, _⟩ := h
  have hpole2 : ∀ z : ℂ, 2 ≤ z.re → d.polarOrder z = 0 := fun z hz ↦
    polarOrder_eq_zero_of_ne_zero_one hspec (fun h0 ↦ by subst h0; norm_num at hz)
      (fun h1 ↦ by subst h1; norm_num at hz)
  have hord := orderLE_entireCompletion_one hR hC hD hM hFE hFO hpole2
    (hcoeff ▸ norm_LSeries_unitary_le_of_two_le_re ψ.character.toUnitaryIdealWeight)
  have h0 := entireCompletion_ne_zero_of_re_le_zero hspec (s := 0) (by norm_num)
  have hzeros : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 < ρ.re ∧ ρ.re < 1 := fun ρ hρ ↦
    ⟨by by_contra hle; push Not at hle; exact entireCompletion_ne_zero_of_re_le_zero hspec hle hρ,
     by by_contra hge; push Not at hge; exact entireCompletion_ne_zero_of_one_le_re hspec hge hρ⟩
  obtain ⟨hsum, hre_had⟩ := re_logDeriv_entireCompletion_eq_tsum hM hFE hord h0
    (fun ρ hρ ↦ ⟨(hzeros ρ hρ).1.le, (hzeros ρ hρ).2.le⟩)
    (entireCompletion_ne_zero_of_one_le_re hspec hs1.le)
  have hnonneg : ∀ ρ : ℂ, 0 ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re := by
    intro ρ
    by_cases hρ0 : d.entireCompletion ρ = 0
    · rw [Complex.inv_re]
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (by simp; linarith [(hzeros ρ hρ0).2]) (Complex.normSq_nonneg _))
    · have hord0 : analyticOrderNatAt d.entireCompletion ρ = 0 := by
        rw [analyticOrderNatAt,
          (hM.differentiable_entireCompletion.analyticAt ρ).analyticOrderAt_eq_zero.mpr hρ0]; simp
      simp [hord0]
  have hps := polarOrder_eq_zero_of_ne_zero_one hspec (s := s)
    (fun h0 ↦ by subst h0; norm_num at hs1) (fun h1 ↦ by subst h1; norm_num at hs1)
  have hγ := gammaFactor_ne_zero_of_re_pos hR hC (s := s) (by linarith)
  have hLs_eq : lFunction d =ᶠ[𝓝 s] LSeries d.coeff := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs1] with z hz
    exact HasDirichletAgreement.lFunction_eq_LSeries hD hM hz
      (polarOrder_eq_zero_of_ne_zero_one hspec (fun h0 ↦ by subst h0; norm_num at hz)
        (fun h1 ↦ by subst h1; norm_num at hz))
      (gammaFactor_ne_zero_of_re_pos hR hC (by linarith))
  have hLs_ne : lFunction d s ≠ 0 := by
    have hsum_id : Summable (TauCeti.idealTerm K
        ψ.character.toMultiplicativeIdealWeight.toIdealArithmeticFunction s) := by
      rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
        ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
      exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re ψ.character.toUnitaryIdealWeight hs1
    rw [hLs_eq.eq_of_nhds, hcoeff, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
    exact ψ.character.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum_id
  have hdecomp := logDeriv_entireCompletion_eq_add_logDeriv_lFunction hM hps hγ hLs_ne
  rw [show logDeriv (lFunction d) s = logDeriv (LSeries d.coeff) s by
    rw [logDeriv_apply, logDeriv_apply, hLs_eq.deriv_eq, hLs_eq.eq_of_nhds]] at hdecomp
  have hre_decomp := congrArg Complex.re hdecomp
  rw [logDeriv_apply, hre_had] at hre_decomp
  have hpolar_re : (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)).re ≤ P + 1 := by
    by_cases h1 : ψ.character = 1
    · rw [hP1 h1, hP1d h1]
      have hsupp : (Finsupp.single (0 : ℂ) 1 + Finsupp.single (1 : ℂ) 1).support = {0, 1} := by
        ext p; simp only [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply,
          Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
        by_cases hp0 : p = 0 <;> by_cases hp1 : p = 1 <;> simp [hp0, hp1, Ne.symm]
      rw [hsupp, Finset.sum_pair (by norm_num : (0 : ℂ) ≠ 1)]
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by norm_num : (0 : ℂ) ≠ 1),
        Finsupp.single_eq_of_ne (by norm_num : (1 : ℂ) ≠ 0), add_zero, zero_add, Nat.cast_one,
        sub_zero, one_div, Complex.add_re]
      have hs0_re : (s⁻¹).re ≤ 1 := by
        rw [Complex.inv_re]
        exact (div_le_one (by rw [Complex.normSq_apply]; nlinarith [sq_nonneg s.im])).mpr
          (by rw [Complex.normSq_apply]; nlinarith [sq_nonneg s.im])
      linarith
    · rw [hP0 h1, hP0d h1]; simp
  have hγ_re : (logDeriv d.gammaFactor s).re ≤
      Cγ * (Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 3) := by
    calc _ ≤ ‖logDeriv d.gammaFactor s‖ := Complex.re_le_norm _
      _ ≤ Cγ * (d.degree : ℝ) * Real.log (|s.im| + 3) := hCγ s (by linarith) (by linarith)
      _ = _ := by rw [hdeg]
  have h1_le : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 3) := by
    have hn1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
    nlinarith [one_le_log_abs_add_three s.im]
  have hlogN_nn : 0 ≤ Real.log (d.conductor : ℕ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr d.conductor.pos)
  refine ⟨hsum, hnonneg, ?_⟩
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.neg_re] at hre_decomp ⊢
  nlinarith

private lemma norm_polarSum_le_four {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (h0 : (1 / 2 : ℝ) ≤ ‖s‖) (h1 : (1 / 2 : ℝ) ≤ ‖s - 1‖) :
    ‖∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)‖ ≤ 4 := by
  by_cases hψ : ψ.character = 1
  · rw [h.2.2.2.2.2.2.1 hψ]
    have hsupp : (Finsupp.single (0 : ℂ) 1 + Finsupp.single (1 : ℂ) 1).support = {0, 1} := by
      ext p; simp only [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply,
        Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases hp0 : p = 0 <;> by_cases hp1 : p = 1 <;> simp [hp0, hp1, Ne.symm]
    rw [hsupp, Finset.sum_pair (by norm_num : (0 : ℂ) ≠ 1)]
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by norm_num : (0 : ℂ) ≠ 1),
      Finsupp.single_eq_of_ne (by norm_num : (1 : ℂ) ≠ 0), add_zero, zero_add, Nat.cast_one,
      sub_zero, one_div]
    have ha : ‖s⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hb : ‖(s - 1)⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact (norm_add_le _ _).trans (by linarith)
  · rw [h.2.2.2.2.2.1 hψ]; simp

private lemma single_char_band_and_neg_half_bounds {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {Cγ Cdir : ℝ} (hCγ_pos : 0 < Cγ) (hCdir_pos : 0 < Cdir)
    (hCγ1 : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv d.gammaFactor s‖ ≤ Cγ * (d.degree : ℝ) * Real.log (|s.im| + 3))
    (hCγ2 : ∀ t : ℝ,
      ‖logDeriv d.gammaFactor (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
        Cγ * (d.degree : ℝ) * Real.log (|t| + 3))
    (hCdir : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖logDeriv (LSeries d.coeff) s‖ ≤
      Cdir * (Module.finrank ℚ K : ℝ)) :
    (∀ t : ℝ, (TauCeti.zeroCount (heckeLFunctionC ψ.character) Set.univ
        (criticalHorizontalBand t 1) : ℝ) ≤
        5 * (Cγ + Cdir + 4) * (Real.log (d.conductor : ℕ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
    (∀ t : ℝ, ‖-(deriv (heckeLFunctionC ψ.character) (-1 / 2 + (t : ℂ) * Complex.I) /
        heckeLFunctionC ψ.character (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
        (2 * Cγ + Cdir + 8) * (Real.log (d.conductor : ℕ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
    (∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → s ≠ 0 → heckeLFunctionC ψ.character s ≠ 0) ∧
    analyticOrderNatAt (heckeLFunctionC ψ.character) 0 ≤ Module.finrank ℚ K := by
  have hspec := h
  obtain ⟨hdeg, _, hcoeff, hR, hC, _, _, hD, hM, hFE, _, hL0, hL1⟩ := h
  rw [← heckeLFunctionC_eq_lFunction hspec]
  have h0 := entireCompletion_ne_zero_of_re_le_zero hspec (s := 0) (by norm_num)
  have h1_le (t : ℝ) : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3) := by
    have hn1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
    nlinarith [one_le_log_abs_add_three t]
  have hlogN_nn : 0 ≤ Real.log (d.conductor : ℕ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr d.conductor.pos)
  have hneg_half_ne : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → s ≠ 0 → lFunction d s ≠ 0 := by
    intro s hlo hhi hs0
    have hps := polarOrder_eq_zero_of_ne_zero_one hspec hs0 (fun h1 ↦ by subst h1; norm_num at hhi)
    have hE := entireCompletion_ne_zero_of_re_le_zero hspec hhi
    rw [hM.entireCompletion_eq hps,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hps
        (gammaFactor_ne_zero_of_neg_half_le_re hR hC hlo hs0)] at hE
    exact right_ne_zero_of_mul (right_ne_zero_of_mul hE)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, hneg_half_ne, ?_⟩
  · classical
    set s : ℂ := 2 + (t : ℂ) * Complex.I
    have hs_re : s.re = 2 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    obtain ⟨hsum, hnn, hle⟩ := re_neg_logDeriv_heckeL_le_single hspec hCγ_pos hCγ1 (s := s)
      (by simp [hs_re]) (by simp [hs_re])
      (P := if ψ.character = 1 then ((s - 1)⁻¹).re else 0)
      (fun h1 ↦ by simp [h1]) (fun h0' ↦ by simp [h0'])
    rw [hs_im] at hle
    have hpole_le : (if ψ.character = 1 then ((s - 1)⁻¹).re else 0) ≤ 1 := by
      by_cases h1 : ψ.character = 1
      · simp only [h1, ↓reduceIte, Complex.inv_re]
        have hre : (s - 1).re = 1 := by simp [hs_re]; norm_num
        rw [hre]
        exact (div_le_one (by rw [Complex.normSq_apply, hre]; nlinarith [sq_nonneg (s - 1).im])).mpr
          (by rw [Complex.normSq_apply, hre]; nlinarith [sq_nonneg (s - 1).im])
      · simp [h1]
    have hdir_neg_re : -(-logDeriv (LSeries d.coeff) s).re ≤ Cdir * (Module.finrank ℚ K : ℝ) := by
      rw [Complex.neg_re, neg_neg]
      exact (Complex.re_le_norm _).trans (hCdir s (by linarith))
    have htsum_upper : ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re ≤
        (Cγ + Cdir + 4) * (Real.log (d.conductor : ℕ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)) := by
      have hCdir_le : Cdir * (Module.finrank ℚ K : ℝ) ≤
          Cdir * (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3) := by
        have h0' : 0 ≤ Cdir * (Module.finrank ℚ K : ℝ) := by positivity
        nlinarith [one_le_log_abs_add_three t]
      nlinarith [h1_le t]
    have hband_sub : criticalHorizontalBand t 1 ⊆ closedBall (0 : ℂ) (|t| + 3) := by
      intro z hz
      rw [mem_criticalHorizontalBand_iff] at hz
      rw [mem_closedBall, dist_zero_right]
      have htri := Complex.norm_le_abs_re_add_abs_im z
      have hre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], hz.2.1.le⟩
      have him : |z.im| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub z.im t, hz.2.2]
      linarith
    have hfin_supp : (criticalHorizontalBand t 1 ∩
        Function.support fun z ↦ (MeromorphicOn.divisor (lFunction d) Set.univ z).toNat).Finite :=
      TauCeti.zeroCount_support_finite
        (MeromorphicOn.divisor_finite_inter_support (isBounded_closedBall.subset hband_sub)
          (subset_univ _))
    set F : Finset ℂ := hfin_supp.toFinset
    have hcount_eq : (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand t 1) : ℝ) =
        ∑ z ∈ F, (analyticOrderNatAt d.entireCompletion z : ℝ) := by
      rw [TauCeti.zeroCount_def, ← finsum_mem_inter_support,
        finsum_mem_eq_finite_toFinset_sum _ hfin_supp, Nat.cast_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzm := (hfin_supp.mem_toFinset.mp hz).1
      rw [mem_criticalHorizontalBand_iff] at hzm
      have hzp := polarOrder_eq_zero_of_ne_zero_one hspec (s := z)
        (fun h0' ↦ by subst h0'; simp at hzm)
        (fun h1' ↦ by subst h1'; simp at hzm)
      rw [(analyticOrderNatAt_entireCompletion_eq_lFunction hR hC hM h0 hzm.1 hzp).2.2.1]
    have hfifth : (1 / 5 : ℝ) * (∑ z ∈ F, (analyticOrderNatAt d.entireCompletion z : ℝ)) ≤
        ∑ z ∈ F, (analyticOrderNatAt d.entireCompletion z : ℝ) * ((s - z)⁻¹).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have hzm := (hfin_supp.mem_toFinset.mp hz).1
      rw [mem_criticalHorizontalBand_iff] at hzm
      have hre_ge : 1 ≤ (s - z).re := by simp [hs_re]; linarith [hzm.2.1]
      have hre_le : (s - z).re ≤ 2 := by simp [hs_re]; linarith [hzm.1]
      have him_abs : |(s - z).im| ≤ 1 := by
        rw [show (s - z).im = t - z.im by simp [hs_im], abs_sub_comm]; exact hzm.2.2
      have hsq_le : Complex.normSq (s - z) ≤ 5 := by
        rw [Complex.normSq_apply]
        have h2 : (s - z).im ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - z).im]
        nlinarith
      have hinv_ge : (1 / 5 : ℝ) ≤ ((s - z)⁻¹).re := by
        rw [Complex.inv_re, div_le_div_iff₀ (by norm_num)
          (by rw [Complex.normSq_apply]; nlinarith [sq_nonneg (s - z).im])]
        linarith
      calc (1 / 5 : ℝ) * (analyticOrderNatAt d.entireCompletion z : ℝ)
          = (analyticOrderNatAt d.entireCompletion z : ℝ) * (1 / 5) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hinv_ge (Nat.cast_nonneg _)
    have hsum_le := hsum.sum_le_tsum F fun ρ _ ↦ hnn ρ
    rw [hcount_eq]; linarith
  · set s₁ : ℂ := -1 / 2 + (t : ℂ) * Complex.I
    set s₂ : ℂ := 3 / 2 + (t : ℂ) * Complex.I
    have h1sub : 1 - conj s₁ = s₂ := by
      apply Complex.ext
      · simp only [s₁, s₂, sub_re, one_re, conj_re, add_re, div_ofNat_re, neg_re, mul_re,
          ofReal_re, I_re, ofReal_im, I_im]; norm_num
      · simp only [s₁, s₂, sub_im, one_im, conj_im, add_im, div_ofNat_im, neg_im, mul_im,
          ofReal_re, I_re, ofReal_im, I_im]; norm_num
    have hs₁_re : s₁.re = -1 / 2 := by simp [s₁]
    have hs₂_re : s₂.re = 3 / 2 := by simp [s₂]
    have hs₂_im : s₂.im = t := by simp [s₂]
    have hs₁0 : s₁ ≠ 0 := fun hc ↦ by
      have := congrArg Complex.re hc; rw [hs₁_re, zero_re] at this; norm_num at this
    have hs₁p := polarOrder_eq_zero_of_ne_zero_one hspec hs₁0
      (fun hc ↦ by have := congrArg Complex.re hc; rw [hs₁_re, one_re] at this; norm_num at this)
    have hs₂p := polarOrder_eq_zero_of_ne_zero_one hspec (s := s₂)
      (fun hc ↦ by have := congrArg Complex.re hc; rw [hs₂_re, zero_re] at this; norm_num at this)
      (fun hc ↦ by have := congrArg Complex.re hc; rw [hs₂_re, one_re] at this; norm_num at this)
    have hLs₂_eq : lFunction d =ᶠ[𝓝 s₂] LSeries d.coeff := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by linarith : 1 < s₂.re)] with z hz
      exact HasDirichletAgreement.lFunction_eq_LSeries hD hM hz
        (polarOrder_eq_zero_of_ne_zero_one hspec (fun hc ↦ by subst hc; norm_num at hz)
          (fun hc ↦ by subst hc; norm_num at hz))
        (gammaFactor_ne_zero_of_re_pos hR hC (by linarith))
    have hL₂ : lFunction d s₂ ≠ 0 := by
      have hsum_id : Summable (TauCeti.idealTerm K
          ψ.character.toMultiplicativeIdealWeight.toIdealArithmeticFunction s₂) := by
        rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
          ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
        exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re ψ.character.toUnitaryIdealWeight
          (by linarith)
      rw [hLs₂_eq.eq_of_nhds, hcoeff, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
      exact ψ.character.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum_id
    have hfe := hFE.logDeriv_entireCompletion_one_sub_conj hM s₁
    rw [h1sub] at hfe
    have hdec₁ := logDeriv_entireCompletion_eq_add_logDeriv_lFunction hM hs₁p
      (gammaFactor_ne_zero_of_neg_half_le_re hR hC (by linarith) hs₁0)
      (hneg_half_ne s₁ (by linarith) (by linarith) hs₁0)
    have hdec₂ := logDeriv_entireCompletion_eq_add_logDeriv_lFunction hM hs₂p
      (gammaFactor_ne_zero_of_re_pos hR hC (by linarith)) hL₂
    rw [show logDeriv (lFunction d) s₂ = logDeriv (LSeries d.coeff) s₂ by
      rw [logDeriv_apply, logDeriv_apply, hLs₂_eq.deriv_eq, hLs₂_eq.eq_of_nhds]] at hdec₂
    have hL1_expr : -logDeriv (lFunction d) s₁ =
        (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s₁ - p)) +
        conj (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s₂ - p)) +
        (Real.log (d.conductor : ℕ) : ℂ) +
        logDeriv d.gammaFactor s₁ + conj (logDeriv d.gammaFactor s₂) +
        conj (logDeriv (LSeries d.coeff) s₂) := by
      have hconj_fe :
          logDeriv d.entireCompletion s₁ + conj (logDeriv d.entireCompletion s₂) = 0 := by
        have hc := congrArg conj hfe; simp only [map_neg, Complex.conj_conj] at hc
        linear_combination hc
      rw [hdec₁, hdec₂] at hconj_fe
      simp only [map_add, map_div₀, Complex.conj_ofReal, map_ofNat] at hconj_fe
      linear_combination -hconj_fe
    have hpol₁ := norm_polarSum_le_four hspec (s := s₁)
      (by have := Complex.abs_re_le_norm s₁; rw [hs₁_re] at this; norm_num at this; exact this)
      (by
        have := Complex.abs_re_le_norm (s₁ - 1)
        rw [sub_re, hs₁_re, one_re] at this; norm_num at this; linarith)
    have hpol₂ := norm_polarSum_le_four hspec (s := s₂)
      (by linarith [Complex.re_le_norm s₂])
      (by have := Complex.re_le_norm (s₂ - 1); rw [sub_re, hs₂_re, one_re] at this; linarith)
    have hg1 : ‖logDeriv d.gammaFactor s₁‖ ≤
        Cγ * (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3) := by
      rw [← hdeg]; exact hCγ2 t
    have hg2 : ‖logDeriv d.gammaFactor s₂‖ ≤
        Cγ * (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3) := by
      rw [← hdeg, ← hs₂_im]; exact hCγ1 s₂ (by linarith) (by linarith)
    have hdir2 : ‖logDeriv (LSeries d.coeff) s₂‖ ≤
        Cdir * (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3) := by
      have h0' : 0 ≤ Cdir * (Module.finrank ℚ K : ℝ) := by positivity
      calc _ ≤ Cdir * (Module.finrank ℚ K : ℝ) := hCdir s₂ (by linarith)
        _ ≤ _ := by nlinarith [one_le_log_abs_add_three t]
    rw [show -(deriv (lFunction d) s₁ / lFunction d s₁) = -logDeriv (lFunction d) s₁ by
        rw [logDeriv_apply], hL1_expr]
    have htri : ‖(∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s₁ - p)) +
        conj (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s₂ - p)) +
        (Real.log (d.conductor : ℕ) : ℂ) +
        logDeriv d.gammaFactor s₁ + conj (logDeriv d.gammaFactor s₂) +
        conj (logDeriv (LSeries d.coeff) s₂)‖ ≤
        ‖∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s₁ - p)‖ +
        ‖conj (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s₂ - p))‖ +
        ‖(Real.log (d.conductor : ℕ) : ℂ)‖ +
        ‖logDeriv d.gammaFactor s₁‖ + ‖conj (logDeriv d.gammaFactor s₂)‖ +
        ‖conj (logDeriv (LSeries d.coeff) s₂)‖ := by
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ _ + _ + _ := by gcongr; exact norm_add_le _ _
        _ ≤ _ + _ + _ + _ := by gcongr; exact norm_add_le _ _
        _ ≤ _ + _ + _ + _ + _ := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    simp only [Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hlogN_nn] at htri
    nlinarith [h1_le t]
  · have hL_an0 : AnalyticAt ℂ (lFunction d) 0 := by
      by_cases h1 : ψ.character = 1
      · exact hL1 h1 0 (by norm_num)
      · exact (hL0 h1).analyticAt 0
    have hL_ntop : analyticOrderAt (lFunction d) 0 ≠ ⊤ := by
      intro htop
      have hL2 : lFunction d 2 ≠ 0 := by
        have hsum_id : Summable (TauCeti.idealTerm K
            ψ.character.toMultiplicativeIdealWeight.toIdealArithmeticFunction 2) := by
          rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
            ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
          exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re ψ.character.toUnitaryIdealWeight
            (by norm_num)
        rw [HasDirichletAgreement.lFunction_eq_LSeries hD hM (by norm_num)
            (polarOrder_eq_zero_of_ne_zero_one hspec (by norm_num) (by norm_num))
            (gammaFactor_ne_zero_of_re_pos hR hC (by norm_num)),
          hcoeff, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
        exact ψ.character.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum_id
      have hL_an_c : AnalyticOnNhd ℂ (lFunction d) ({(1 : ℂ)}ᶜ) := fun z hz ↦ by
        by_cases h1 : ψ.character = 1
        · exact hL1 h1 z hz
        · exact (hL0 h1).analyticAt z
      have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
        (isConnected_compl_singleton_of_one_lt_rank
          (by simp : (1 : Cardinal) < Module.rank ℝ ℂ) (1 : ℂ)).isPreconnected
      exact hL2 (hL_an_c.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
        (by norm_num) (analyticOrderAt_eq_top.mp htop) (by norm_num))
    have hinv_an_u : AnalyticOnNhd ℂ d.invGammaFactor Set.univ :=
      fun z _ ↦ d.differentiable_invGammaFactor.analyticAt z
    have hinv_ntop : analyticOrderAt d.invGammaFactor 0 ≠ ⊤ := fun htop ↦ by
      have h1 : d.invGammaFactor 1 ≠ 0 := by
        rw [Ne, d.invGammaFactor_eq_zero_iff]
        exact gammaFactor_ne_zero_of_re_pos hR hC (by norm_num)
      exact h1 (hinv_an_u.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ 0) (analyticOrderAt_eq_top.mp htop) (mem_univ 1))
    have hord_l := HasMeromorphicContinuation.meromorphicOrderAt_lFunction hM 0
    have hord_c : meromorphicOrderAt d.completed 0 ≤ 0 := by
      have hE0 : meromorphicOrderAt d.entireCompletion 0 = 0 := by
        rw [(hM.differentiable_entireCompletion.analyticAt 0).meromorphicOrderAt_eq,
          (hM.differentiable_entireCompletion.analyticAt 0).analyticOrderAt_eq_zero.mpr h0]; rfl
      have hpoly_an : AnalyticAt ℂ (fun z : ℂ ↦ d.polarPolynomial.eval z) 0 :=
        AnalyticOnNhd.eval_polynomial d.polarPolynomial 0 trivial
      have hev_ec : d.entireCompletion =ᶠ[𝓝[≠] (0 : ℂ)]
          fun z ↦ d.polarPolynomial.eval z * d.completed z := by
        have hopen : IsOpen (((d.polarOrder.support : Set ℂ) \ {0})ᶜ) :=
          (d.polarOrder.support.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)),
          self_mem_nhdsWithin] with z hz hz0
        exact hM.entireCompletion_eq
          (by by_contra hne; exact hz ⟨Finsupp.mem_support_iff.mpr hne, hz0⟩)
      have hmul_ord := meromorphicOrderAt_congr hev_ec
      rw [hE0,
        show (fun z ↦ d.polarPolynomial.eval z * d.completed z) =
          (fun z ↦ d.polarPolynomial.eval z) * d.completed from rfl,
        meromorphicOrderAt_mul hpoly_an.meromorphicAt (hM.meromorphic 0)] at hmul_ord
      have hpoly_nn : 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ d.polarPolynomial.eval z) 0 := by
        rw [hpoly_an.meromorphicOrderAt_eq]
        cases analyticOrderAt (fun z : ℂ ↦ d.polarPolynomial.eval z) 0 with
        | top => exact le_top
        | coe n => exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg n)
      cases hc : meromorphicOrderAt d.completed 0 with
      | top => rw [hc, add_top] at hmul_ord; exact absurd hmul_ord.symm WithTop.top_ne_zero
      | coe c =>
        cases hp : meromorphicOrderAt (fun z : ℂ ↦ d.polarPolynomial.eval z) 0 with
        | top => rw [hp, top_add] at hmul_ord; exact absurd hmul_ord.symm WithTop.top_ne_zero
        | coe p =>
          rw [hp] at hpoly_nn
          rw [hp, hc, ← WithTop.coe_add, eq_comm, WithTop.coe_eq_zero] at hmul_ord
          have hp0 : 0 ≤ p := WithTop.coe_le_coe.mp hpoly_nn
          exact WithTop.coe_le_coe.mpr (by omega)
    rw [hL_an0.meromorphicOrderAt_eq,
      (d.analyticAt_invGammaFactor 0).meromorphicOrderAt_eq] at hord_l
    cases hl : analyticOrderAt (lFunction d) 0 with
    | top => exact absurd hl hL_ntop
    | coe nl =>
      cases hi : analyticOrderAt d.invGammaFactor 0 with
      | top => exact absurd hi hinv_ntop
      | coe ni =>
        cases hc : meromorphicOrderAt d.completed 0 with
        | top => rw [hc] at hord_c; exact absurd hord_c (by simp)
        | coe nc =>
          rw [hl, hi, hc, ENat.map_natCast, ENat.map_natCast] at hord_l
          rw [hc] at hord_c
          have hnc : nc ≤ 0 := WithTop.coe_le_coe.mp hord_c
          have heq_z : (nl : ℤ) = (ni : ℤ) + nc := by
            simpa [← WithTop.coe_add] using WithTop.coe_eq_coe.mp hord_l
          have hle_nat : nl ≤ ni := by omega
          rw [show analyticOrderNatAt (lFunction d) 0 = nl by simp [analyticOrderNatAt, hl], ← hdeg]
          exact hle_nat.trans ((show analyticOrderNatAt d.invGammaFactor 0 = ni by
            simp [analyticOrderNatAt, hi]) ▸ analyticOrderNatAt_invGammaFactor_zero_le_degree d)

private lemma re_neg_logDeriv_rayClass_le {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (η : GlobalNumberFields.RayClassCharacter 𝔪)
    {d : AnalyticLFunctionData} (h : HeckeTateSpec K (PrimitiveRayClassCharacter.of η) d)
    {Cγ : ℝ} (hCγ_pos : 0 < Cγ)
    (hCγ : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv d.gammaFactor s‖ ≤ Cγ * (d.degree : ℝ) * Real.log (|s.im| + 3))
    {σ t γ P : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (ht : |t| ≤ 2 * |γ|)
    (hP1 : η = 1 → P = ((((σ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹).re) (hP0 : η ≠ 1 → P = 0) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) *
      ((((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹).re) ∧
    (∀ ρ : ℂ, 0 ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) *
      ((((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹).re) ∧
    (-logDeriv (LSeries (TauCeti.normCoeff K η.toUnitaryIdealWeight.toIdealArithmeticFunction))
        ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
      P + (2 * Cγ + 6) * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
          (|γ| + 3) ^ (Module.finrank ℚ K)) -
        ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) *
          ((((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹).re := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  obtain ⟨hsum, hnn, hle⟩ := re_neg_logDeriv_heckeL_le_single h hCγ_pos hCγ (s := s)
    (by rwa [hs_re]) (by rwa [hs_re]) (P := P)
    (fun h1 ↦ hP1 ((primitiveCharacter_eq_one_iff η).mp h1))
    (fun h0 ↦ hP0 (fun h1 ↦ h0 ((primitiveCharacter_eq_one_iff η).mpr h1)))
  have heul := (euler_correction_logDeriv_bound η (s := s) (by rwa [hs_re])).2
  rw [← h.2.2.1] at heul
  have heul_re : (-logDeriv (LSeries (TauCeti.normCoeff K
        η.toUnitaryIdealWeight.toIdealArithmeticFunction)) s).re ≤
      (-logDeriv (LSeries d.coeff) s).re + Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) := by
    have hdiff := Complex.abs_re_le_norm
      ((-logDeriv (LSeries d.coeff) s) -
        (-logDeriv (LSeries (TauCeti.normCoeff K
          η.toUnitaryIdealWeight.toIdealArithmeticFunction)) s))
    rw [Complex.sub_re] at hdiff
    linarith [(abs_le.mp (hdiff.trans heul)).1]
  set Qm : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
    (Module.finrank ℚ K) ^ (Module.finrank ℚ K)
  have hQm1 : 1 ≤ Qm := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
    (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)))
    (Nat.one_le_pow _ _ Module.finrank_pos)
  have hnorm_dvd : Ideal.absNorm (PrimitiveRayClassCharacter.of η).conductor.finitePart ≤
      Ideal.absNorm 𝔪.finitePart := by
    obtain ⟨J, hJ⟩ := (GlobalNumberFields.Modulus.dvd_iff.mp
      (PrimitiveRayClassCharacter.conductor_of_dvd η)).1
    have hJ0 : Ideal.absNorm J ≠ 0 := fun h0 ↦ 𝔪.finitePart_ne_zero
      (Ideal.absNorm_eq_zero_iff.mp (by rw [hJ, map_mul, h0, mul_zero]))
    rw [hJ, map_mul]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hJ0)
  have hlog_cond : Real.log (d.conductor : ℕ) ≤ Real.log (Qm : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr d.conductor.pos) (Nat.cast_le.mpr (by
      rw [h.2.1]; exact (Nat.mul_le_mul_left _ hnorm_dvd).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos Module.finrank_pos))))
  have hlog_fin : Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ Real.log (Qm : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero))) (Nat.cast_le.mpr (by
      have hd1 : 1 ≤ (NumberField.discr K).natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
      calc Ideal.absNorm 𝔪.finitePart = 1 * Ideal.absNorm 𝔪.finitePart := (one_mul _).symm
        _ ≤ (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart := Nat.mul_le_mul_right _ hd1
        _ ≤ Qm := Nat.le_mul_of_pos_right _ (Nat.pow_pos Module.finrank_pos)))
  have hlog_t : Real.log (|t| + 3) ≤ 2 * Real.log (|γ| + 3) := by
    have hlg := Real.log_le_log (by positivity) (by linarith : |t| + 3 ≤ 2 * (|γ| + 3))
    rw [Real.log_mul (by norm_num) (by positivity)] at hlg
    have h2le : Real.log 2 ≤ Real.log (|γ| + 3) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg γ])
    linarith
  rw [hs_im] at hle
  refine ⟨hsum, hnn, ?_⟩
  rw [Real.log_mul (Nat.cast_pos.mpr hQm1).ne' (by positivity), Real.log_pow]
  have hlogQm_nn : 0 ≤ Real.log (Qm : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hQm1)
  have hlogγ_nn : 0 ≤ Real.log (|γ| + 3) := by linarith [one_le_log_abs_add_three γ]
  have hn_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hmt : (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3) ≤
      2 * ((Module.finrank ℚ K : ℝ) * Real.log (|γ| + 3)) := by nlinarith
  have hc1 : (Cγ + 2) * Real.log (d.conductor : ℕ) + Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) ≤
      (2 * Cγ + 6) * Real.log (Qm : ℝ) := by nlinarith
  have hc2 : (Cγ + 2) * ((Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)) ≤
      (2 * Cγ + 6) * ((Module.finrank ℚ K : ℝ) * Real.log (|γ| + 3)) := by nlinarith
  linarith

/-- **Unified analytic strip, band-count, `-1 / 2 + it`, origin-order, and Hadamard zero-retaining
bounds** from the Hecke–Tate continuation hypothesis `hHT`. -/
theorem hecke_strip_and_band_bounds
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        d.degree = Module.finrank ℚ K ∧
        (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
        d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
        (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧
        (∀ ν ∈ d.gammaC, ν = 0) ∧
        (χ.character ≠ 1 → d.polarOrder = 0) ∧
        (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
        d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) :
    ∃ (C_LO A : ℝ), 0 < C_LO ∧ 1 ≤ A ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (t : ℝ),
          (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
            Set.univ (criticalHorizontalBand t 1) : ℝ) ≤ C_LO *
            (Real.log ((NumberField.discr K).natAbs *
              Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
             (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (t : ℝ),
          ‖-(deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                (-1 / 2 + (t : ℂ) * Complex.I) /
              heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character
                (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤ C_LO *
            (Real.log ((NumberField.discr K).natAbs *
              Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
             (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (s : ℂ),
          -1 / 2 ≤ s.re → s.re ≤ 0 → s ≠ 0 →
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character s ≠ 0) ∧
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪),
          analyticOrderNatAt (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) 0 ≤
            Module.finrank ℚ K) ∧
        (∀ (η : GlobalNumberFields.RayClassCharacter 𝔪) {σ t γ P : ℝ},
          1 < σ → σ ≤ 2 → |t| ≤ 2 * |γ| →
          (η = 1 → P = ((((σ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹).re) →
          (η ≠ 1 → P = 0) →
          (-logDeriv (LSeries (TauCeti.normCoeff K
              η.toUnitaryIdealWeight.toIdealArithmeticFunction))
              ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
            P + A * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (|γ| + 3) ^ (Module.finrank ℚ K))) ∧
        (∀ (η : GlobalNumberFields.RayClassCharacter 𝔪) {ρ : ℂ},
          ρ ∈ criticalStrip →
          heckeLFunctionC (PrimitiveRayClassCharacter.of η).character ρ = 0 →
          ∀ {σ t γ P : ℝ}, 1 < σ → σ ≤ 2 → |t| ≤ 2 * |γ| →
          (η = 1 → P = ((((σ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹).re) →
          (η ≠ 1 → P = 0) →
          (-logDeriv (LSeries (TauCeti.normCoeff K
              η.toUnitaryIdealWeight.toIdealArithmeticFunction))
              ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
            P + A * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (|γ| + 3) ^ (Module.finrank ℚ K)) -
            ((((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹).re) ∧
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪), χ ^ 2 = 1 →
          ∀ {ρ : ℂ}, ρ ∈ criticalStrip → ρ.im ≠ 0 →
          heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character ρ = 0 →
          ∀ {σ P : ℝ}, 1 < σ → σ ≤ 2 → (χ = 1 → P = (σ - 1)⁻¹) → (χ ≠ 1 → P = 0) →
          (-logDeriv (LSeries (TauCeti.normCoeff K
              χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
            P + A * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (|ρ.im| + 3) ^ (Module.finrank ℚ K)) -
            2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2)) ∧
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) {β₁ : ℝ}, 0 < β₁ → β₁ < 1 →
          heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character (β₁ : ℂ) = 0 →
          deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) (β₁ : ℂ) = 0 →
          ∀ {σ P : ℝ}, 1 < σ → σ ≤ 2 → (χ = 1 → P = (σ - 1)⁻¹) → (χ ≠ 1 → P = 0) →
          (-logDeriv (LSeries (TauCeti.normCoeff K
              χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
            P + A * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (3 : ℝ) ^ (Module.finrank ℚ K)) - 2 * (σ - β₁)⁻¹) ∧
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) {β₁ β₂ : ℝ},
          0 < β₁ → β₁ < 1 → 0 < β₂ → β₂ < 1 → β₁ ≠ β₂ →
          heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character (β₁ : ℂ) = 0 →
          heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character (β₂ : ℂ) = 0 →
          ∀ {σ P : ℝ}, 1 < σ → σ ≤ 2 → (χ = 1 → P = (σ - 1)⁻¹) → (χ ≠ 1 → P = 0) →
          (-logDeriv (LSeries (TauCeti.normCoeff K
              χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
            P + A * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (3 : ℝ) ^ (Module.finrank ℚ K)) - ((σ - β₁)⁻¹ + (σ - β₂)⁻¹)) := by
  obtain ⟨Cγ, hCγ_pos, hCγ⟩ := norm_logDeriv_gammaFactor_le
  obtain ⟨Cdir, hCdir_pos, hCdir⟩ := norm_logDeriv_LSeries_le_of_three_halves_le_re
  set C_LO : ℝ := 5 * (Cγ + Cdir + 4) + 2 * Cγ + Cdir + 8
  set A : ℝ := 2 * Cγ + 6
  refine ⟨C_LO, A, by positivity, by dsimp only [A]; linarith, fun K _ _ 𝔪 ↦ ?_⟩
  have hsb_of (χ : GlobalNumberFields.RayClassCharacter 𝔪) :
      (∀ t : ℝ, (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
          Set.univ (criticalHorizontalBand t 1) : ℝ) ≤ C_LO *
          (Real.log ((NumberField.discr K).natAbs *
            Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
           (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
      (∀ t : ℝ, ‖-(deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
              (-1 / 2 + (t : ℂ) * Complex.I) /
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character
              (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤ C_LO *
          (Real.log ((NumberField.discr K).natAbs *
            Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
           (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
      (∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → s ≠ 0 →
          heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character s ≠ 0) ∧
      analyticOrderNatAt (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) 0 ≤
          Module.finrank ℚ K := by
    obtain ⟨d, hspec⟩ := hHT K (PrimitiveRayClassCharacter.of χ)
    have hgb := hCγ d hspec.2.2.2.1 hspec.2.2.2.2.1
    have hsb := single_char_band_and_neg_half_bounds hspec hCγ_pos hCdir_pos hgb.1 hgb.2
      (fun s hs ↦ by rw [hspec.2.2.1]; exact hCdir K _ s hs)
    have hcond : Real.log (d.conductor : ℕ) = Real.log ((NumberField.discr K).natAbs *
        Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) := by
      rw [hspec.2.1, Nat.cast_mul]
    have hlog_nn (t : ℝ) : 0 ≤ Real.log (d.conductor : ℕ) +
        (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3) := by
      have h1 := Real.log_nonneg (Nat.one_le_cast.mpr d.conductor.pos)
      have h3 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
      nlinarith [one_le_log_abs_add_three t]
    exact ⟨fun t ↦ (hcond ▸ hsb.1 t).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_LO]; linarith) (hcond ▸ hlog_nn t)),
      fun t ↦ (hcond ▸ hsb.2.1 t).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_LO]; linarith) (hcond ▸ hlog_nn t)),
      hsb.2.2.1, hsb.2.2.2⟩
  have hp0 (σ : ℝ) : ((((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) - 1)⁻¹).re = (σ - 1)⁻¹ := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hval_r (σ β : ℝ) : ((((σ : ℂ) - (β : ℂ))⁻¹)).re = (σ - β)⁻¹ := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hm1_of {η : GlobalNumberFields.RayClassCharacter 𝔪} {d : AnalyticLFunctionData}
      (hspec : HeckeTateSpec K (PrimitiveRayClassCharacter.of η) d) {ρ : ℂ}
      (hρ : ρ ∈ criticalStrip) (hρ0 : lFunction d ρ = 0) :
      (1 : ℝ) ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) := by
    rw [mem_criticalStrip_iff] at hρ
    have h0 := entireCompletion_ne_zero_of_re_le_zero hspec (s := 0) (by norm_num)
    have hρp := polarOrder_eq_zero_of_ne_zero_one hspec (s := ρ)
      (fun hc ↦ by subst hc; simp at hρ) (fun hc ↦ by subst hc; simp at hρ)
    exact Nat.one_le_cast.mpr (one_le_analyticOrderNatAt_of_eq_zero hspec.2.2.2.2.2.2.2.2.1 h0
      ((analyticOrderNatAt_entireCompletion_eq_lFunction hspec.2.2.2.1 hspec.2.2.2.2.1
        hspec.2.2.2.2.2.2.2.2.1 h0 hρ.1 hρp).1.mpr hρ0))
  refine ⟨fun χ ↦ (hsb_of χ).1, fun χ ↦ (hsb_of χ).2.1,
    fun χ ↦ (hsb_of χ).2.2.1, fun χ ↦ (hsb_of χ).2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro η σ t γ P hσ1 hσ2 ht hP1 hP0
    obtain ⟨d, hspec⟩ := hHT K (PrimitiveRayClassCharacter.of η)
    obtain ⟨_, hnn, hle⟩ := re_neg_logDeriv_rayClass_le η hspec hCγ_pos
      (hCγ d hspec.2.2.2.1 hspec.2.2.2.2.1).1 hσ1 hσ2 ht hP1 hP0
    have htsum_nn : 0 ≤ ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) *
        ((((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹).re := tsum_nonneg hnn
    linarith
  · intro η ρ hρ hρ0 σ t γ P hσ1 hσ2 ht hP1 hP0
    obtain ⟨d, hspec⟩ := hHT K (PrimitiveRayClassCharacter.of η)
    obtain ⟨hsum, hnn, hle⟩ := re_neg_logDeriv_rayClass_le η hspec hCγ_pos
      (hCγ d hspec.2.2.2.1 hspec.2.2.2.2.1).1 hσ1 hσ2 ht hP1 hP0
    have hm1 := hm1_of hspec hρ (by rw [heckeLFunctionC_eq_lFunction hspec]; exact hρ0)
    have hterm_nn : 0 ≤ ((((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg (by simp; linarith [((mem_criticalStrip_iff ρ).mp hρ).2])
        (Complex.normSq_nonneg _)
    have hge := hsum.sum_le_tsum ({ρ} : Finset ℂ) fun z _ ↦ hnn z
    rw [Finset.sum_singleton] at hge; nlinarith
  · intro χ hreal ρ hρ him hρ0 σ P hσ1 hσ2 hP1 hP0
    obtain ⟨d, hspec⟩ := hHT K (PrimitiveRayClassCharacter.of χ)
    obtain ⟨hsum, hnn, hle⟩ := re_neg_logDeriv_rayClass_le χ hspec hCγ_pos
      (hCγ d hspec.2.2.2.1 hspec.2.2.2.2.1).1 (t := 0) (γ := ρ.im) hσ1 hσ2 (by simp)
      (fun h1 ↦ (hP1 h1).trans (hp0 σ).symm) hP0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hsum hnn hle
    rw [← heckeLFunctionC_eq_lFunction hspec] at hρ0
    have hm1 := hm1_of hspec hρ hρ0
    have hconj := realChar_lFunction_conj hspec (primitive_isReal_of_isReal hreal) hρ
    rw [hρ0, map_zero] at hconj
    have hm2 := hm1_of hspec (by rw [mem_criticalStrip_iff] at hρ ⊢; simpa using hρ) hconj
    have hne_conj : ρ ≠ conj ρ := fun hc ↦ him (by
      have := congrArg Complex.im hc; simp at this; linarith)
    have hval1 : ((((σ : ℂ) - ρ)⁻¹)).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
      rw [Complex.inv_re, Complex.normSq_apply]; simp [sq]
    have hval2 : ((((σ : ℂ) - conj ρ)⁻¹)).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
      rw [Complex.inv_re, Complex.normSq_apply]; simp [sq]
    have hval_nn : 0 ≤ (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) :=
      div_nonneg (by linarith [((mem_criticalStrip_iff ρ).mp hρ).2]) (by positivity)
    have hsum_pair := hsum.sum_le_tsum ({ρ, conj ρ} : Finset ℂ) fun z _ ↦ hnn z
    rw [Finset.sum_pair hne_conj, hval1, hval2] at hsum_pair; rw [mul_div_assoc]; nlinarith
  · intro χ β₁ hβ₁_pos hβ₁_lt1 hβ₁_zero hderiv0 σ P hσ1 hσ2 hP1 hP0
    obtain ⟨d, hspec⟩ := hHT K (PrimitiveRayClassCharacter.of χ)
    obtain ⟨hsum, hnn, hle⟩ := re_neg_logDeriv_rayClass_le χ hspec hCγ_pos
      (hCγ d hspec.2.2.2.1 hspec.2.2.2.2.1).1 (t := 0) (γ := 0) hσ1 hσ2 (by simp)
      (fun h1 ↦ (hP1 h1).trans (hp0 σ).symm) hP0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hsum hnn hle
    have hL_eq := heckeLFunctionC_eq_lFunction hspec
    have h0 := entireCompletion_ne_zero_of_re_le_zero hspec (s := 0) (by norm_num)
    have hβ₁p := polarOrder_eq_zero_of_ne_zero_one hspec (s := (β₁ : ℂ))
      (by exact_mod_cast hβ₁_pos.ne') (by exact_mod_cast hβ₁_lt1.ne)
    have hord1 := analyticOrderNatAt_entireCompletion_eq_lFunction hspec.2.2.2.1 hspec.2.2.2.2.1
      hspec.2.2.2.2.2.2.2.2.1 h0 (by simpa using hβ₁_pos) hβ₁p
    have hm_ge1 := one_le_analyticOrderNatAt_of_eq_zero hspec.2.2.2.2.2.2.2.2.1 h0
      (hord1.1.mpr (by rw [hL_eq]; exact hβ₁_zero))
    have hm_ne1 : analyticOrderNatAt d.entireCompletion (β₁ : ℂ) ≠ 1 := fun h1 ↦
      (deriv_ne_zero_of_analyticOrderNatAt_eq_one
        (HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
          hspec.2.2.2.2.2.2.2.2.1 hβ₁p)
        (by rw [hL_eq]; exact hβ₁_zero) hord1.2.2.2 (hord1.2.1.symm.trans h1))
        (by rw [hL_eq]; exact hderiv0)
    have hm2 : (2 : ℝ) ≤ (analyticOrderNatAt d.entireCompletion (β₁ : ℂ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ analyticOrderNatAt d.entireCompletion (β₁ : ℂ))
    have hsingle_le := hsum.sum_le_tsum ({(β₁ : ℂ)} : Finset ℂ) fun z _ ↦ hnn z
    rw [Finset.sum_singleton, hval_r] at hsingle_le
    have hpos : 0 ≤ (σ - β₁)⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith
  · intro χ β₁ β₂ hβ₁_pos hβ₁_lt1 hβ₂_pos hβ₂_lt1 hne hβ₁_zero hβ₂_zero σ P hσ1 hσ2 hP1 hP0
    obtain ⟨d, hspec⟩ := hHT K (PrimitiveRayClassCharacter.of χ)
    obtain ⟨hsum, hnn, hle⟩ := re_neg_logDeriv_rayClass_le χ hspec hCγ_pos
      (hCγ d hspec.2.2.2.1 hspec.2.2.2.2.1).1 (t := 0) (γ := 0) hσ1 hσ2 (by simp)
      (fun h1 ↦ (hP1 h1).trans (hp0 σ).symm) hP0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hsum hnn hle
    have hL_eq := heckeLFunctionC_eq_lFunction hspec
    have hm1 := hm1_of hspec (ρ := (β₁ : ℂ))
      (by rw [mem_criticalStrip_iff]; exact ⟨by simpa, by simpa⟩) (by rw [hL_eq]; exact hβ₁_zero)
    have hm2 := hm1_of hspec (ρ := (β₂ : ℂ))
      (by rw [mem_criticalStrip_iff]; exact ⟨by simpa, by simpa⟩) (by rw [hL_eq]; exact hβ₂_zero)
    have hpair := hsum.sum_le_tsum ({(β₁ : ℂ), (β₂ : ℂ)} : Finset ℂ) fun z _ ↦ hnn z
    rw [Finset.sum_pair (fun hc ↦ hne (Complex.ofReal_injective hc)), hval_r, hval_r] at hpair
    have hpos1 : 0 ≤ (σ - β₁)⁻¹ := inv_nonneg.mpr (by linarith)
    have hpos2 : 0 ≤ (σ - β₂)⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith

end TauCeti.LFunctions
