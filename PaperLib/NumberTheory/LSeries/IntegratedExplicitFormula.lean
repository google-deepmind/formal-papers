/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import PaperLib.NumberTheory.LSeries.PerronRiesz
import PaperLib.NumberTheory.LSeries.ZetaLeftBounds
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Ingham's Integrated Explicit Formula for Chebyshev's Function `ψ₁(x)`

This module proves Ingham's exact integrated explicit formula for
`ψ₁(x) = ∫ t in 0..x, Chebyshev.psi t` (`x > 1`) unconditionally from Perron–Riesz inversion
of order `1` (`LSeries.perronRiesz_inversion`) and rectangular contour shifting of
`(-logDeriv riemannZeta s) * x ^ (s + 1) / (s * (s + 1))` to `Re s = -∞`.

## Main results

- `PaperLib.LSeries.integral_psi_eq_sum_vonMangoldt`:
  `∫ t in 0..x, ψ(t) = ∑_{1 ≤ n ≤ x} Λ(n) (x - n)`.
- `PaperLib.LSeries.integral_psi_eq_explicit_formula`: Ingham's exact integrated explicit formula
  for `∫ t in 0..x, Chebyshev.psi t` (`x > 1`).

## References

- A. E. Ingham (1932), *The Distribution of Prime Numbers*, Cambridge Tracts in Mathematics and
  Mathematical Physics 30, Cambridge University Press, Chapter IV, Theorem 28, pp. 73–76,
  ISBN `0-521-39789-8`, zbMATH `0006.39702` / `0715.11045`, MR `1074573`.
- E. Landau (1909), *Handbuch der Lehre von der Verteilung der Primzahlen*, Teubner, Vol. 1,
  §91, pp. 345–353.
- H. L. Montgomery and R. C. Vaughan (2006), *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, Chapter 12,
  Exercise 12.1.1(b), ISBN `978-0-521-84903-6`, DOI `10.1017/cbo9780511618314`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ArithmeticFunction

namespace PaperLib.LSeries

/-! ### 1. Integrated von Mangoldt Sum and Perron–Riesz Representation -/

/-- Exact integrated von Mangoldt identity: for `x ≥ 0`,
`∫ t in 0..x, Chebyshev.psi t = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x - n)`. -/
theorem integral_psi_eq_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, Chebyshev.psi t =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) := by
  have hpsi_eq : ∀ t ∈ Set.Icc (0 : ℝ) x,
      Chebyshev.psi t =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) := by
    intro t ht
    rw [Chebyshev.psi_eq_sum_Icc]
    have hIcc : ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
      have h0 : 0 ∈ Finset.Icc 0 ⌊t⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
      rw [← Finset.add_sum_erase _ _ h0, ArithmeticFunction.map_zero, zero_add]
      refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hIcc]
    have hsub : Finset.Icc 1 ⌊t⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := fun n hn ↦ by
      rw [Finset.mem_Icc] at hn ⊢; exact ⟨hn.1, hn.2.trans (Nat.floor_mono ht.2)⟩
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊t⌋₊,
        (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
        have hnt : ¬ ((n : ℝ) ≤ t) := fun hle ↦ hn.2 ⟨hn.1.1, Nat.le_floor hle⟩
        simp [hnt]
    have hmatch : ∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
        (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) =
        ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hnle : (n : ℝ) ≤ t := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2)
          (Nat.floor_le ht.1)
        simp [hnle]
    rw [hzero, zero_add, hmatch]
  have hcongr : ∫ t in (0 : ℝ)..x, Chebyshev.psi t =
      ∫ t in (0 : ℝ)..x, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) :=
    intervalIntegral.integral_congr fun t ht ↦ hpsi_eq t (Set.uIcc_of_le hx ▸ ht)
  rw [hcongr]
  have hint : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, IntervalIntegrable
      (fun t : ℝ ↦ if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) volume 0 x :=
    fun n _ ↦ Monotone.intervalIntegrable fun a b hab ↦ by
      by_cases ha : (n : ℝ) ≤ a
      · simp [ha, ha.trans hab]
      · by_cases hb : (n : ℝ) ≤ b
        · simp [ha, hb, ArithmeticFunction.vonMangoldt_nonneg]
        · simp [ha, hb]
  have hsum_int : ∀ s : Finset ℕ,
      (∀ n ∈ s, IntervalIntegrable
        (fun t : ℝ ↦ if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) volume 0 x) →
      IntervalIntegrable
        (fun t : ℝ ↦ ∑ n ∈ s, if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0)
        volume 0 x ∧
      ∫ t in (0 : ℝ)..x, ∑ n ∈ s,
          (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) =
        ∑ n ∈ s, ∫ t in (0 : ℝ)..x,
          (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      obtain ⟨hs_ii, hs_eq⟩ := ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn)
      have ha_ii := hs a (Finset.mem_insert_self _ _)
      refine ⟨?_, ?_⟩
      · simpa only [Finset.sum_insert has] using ha_ii.add hs_ii
      · simp only [Finset.sum_insert has]
        rw [intervalIntegral.integral_add ha_ii hs_ii, hs_eq]
  rw [(hsum_int _ hint).2]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnx : (n : ℝ) ≤ x :=
    le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (Nat.floor_le hx)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := (n : ℝ)) (c := x) (μ := volume)
    ((hint n hn).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hn0, hnx⟩))))
    ((hint n hn).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hn0, hnx⟩))))
  rw [← hadd]
  have hleft : ∫ t in (0 : ℝ)..(n : ℝ),
      (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hn0]
    have heq : EqOn (fun t : ℝ ↦ if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0)
        (fun _ ↦ (0 : ℝ)) (Set.Ioo 0 (n : ℝ)) := fun t ht ↦ by simp [not_le.mpr ht.2]
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq]
    simp
  have hright : ∫ t in (n : ℝ)..x,
      (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) =
      ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) := by
    have hcon : ∫ t in (n : ℝ)..x,
        (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) =
        ∫ _ in (n : ℝ)..x, ArithmeticFunction.vonMangoldt n := by
      rw [intervalIntegral.integral_of_le hnx, intervalIntegral.integral_of_le hnx]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [ht.1.le]
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hleft, zero_add, hright]

/-! ### 2. Perron–Riesz Integrand, Residues, and Right-Line Integrability -/

private noncomputable def psi1Integrand (x : ℝ) (s : ℂ) : ℂ :=
  (-logDeriv riemannZeta s) * ((x : ℂ) ^ (s + 1) / (s * (s + 1)))

private lemma LSeriesSummable_vonMangoldt_ofReal {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Λ n : ℂ)) s := by
  simpa only [LSeriesSummable, LSeries.term] using ArithmeticFunction.LSeriesSummable_vonMangoldt hs

private lemma LSeries_vonMangoldt_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_apply]; ring

private lemma psi1_eq_vertical_integral_two {x : ℝ} (hx : 0 < x) :
    ((∫ t in (0 : ℝ)..x, Chebyshev.psi t : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, psi1Integrand x ((2 : ℂ) + (t : ℂ) * I) := by
  have hinv := _root_.LSeries.perronRiesz_inversion (r := 1) le_rfl (c := 2) (by norm_num) hx
    (LSeriesSummable_vonMangoldt_ofReal (by norm_num))
  have hlhs_mul : (x : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (Λ n : ℂ) * (((1 - (n : ℝ) / x) ^ 1 : ℝ) : ℂ) =
      ((∫ t in (0 : ℝ)..x, Chebyshev.psi t : ℝ) : ℂ) := by
    rw [integral_psi_eq_sum_vonMangoldt hx.le, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
  rw [← hlhs_mul, hinv]
  have h1fac : (((1 : ℕ).factorial : ℂ) / (2 * Real.pi : ℝ)) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    simp
  rw [h1fac]
  have hmul : (x : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, LSeries (fun n ↦ (Λ n : ℂ)) (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * I) /
        _root_.LSeries.rieszDenom 1 (((2 : ℝ) : ℂ) + (t : ℂ) * I)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (x : ℂ) * (LSeries (fun n ↦ (Λ n : ℂ)) (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * I) /
          _root_.LSeries.rieszDenom 1 (((2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    rw [← mul_assoc, mul_comm (x : ℂ) _, mul_assoc, ← MeasureTheory.integral_const_mul]
  rw [hmul]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [psi1Integrand]
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpow : (x : ℂ) * (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) =
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) := by
    rw [Complex.cpow_add ((2 : ℂ) + (t : ℂ) * I) 1 hx_ne, Complex.cpow_one]; ring
  rw [show (((2 : ℝ) : ℂ) + (t : ℂ) * I) = (2 : ℂ) + (t : ℂ) * I by norm_num,
    LSeries_vonMangoldt_eq_neg_logDeriv (by simp), _root_.LSeries.rieszDenom_succ,
    _root_.LSeries.rieszDenom_zero]
  simp only [Nat.cast_one, zero_add]
  rw [← hpow]
  ring

private lemma integrable_psi1Integrand_two {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ psi1Integrand x ((2 : ℂ) + (t : ℂ) * I)) := by
  have hcont : Continuous (fun t : ℝ ↦ psi1Integrand x ((2 : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.mul ?_ ?_
    · refine Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ ?_)
      have hdiff : DifferentiableAt ℂ (logDeriv riemannZeta) ((2 : ℂ) + (t : ℂ) * I) :=
        (AnalyticAt.logDeriv (analyticOn_riemannZeta _ fun h ↦ by
          have := congrArg Complex.re h; simp at this)
          (riemannZeta_ne_zero_of_one_le_re (by simp))).differentiableAt
      exact hdiff.continuousAt.comp (f := fun s : ℝ ↦ (2 : ℂ) + (s : ℂ) * I) (by fun_prop)
    · refine Continuous.div
        ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.comp (by fun_prop))
        (by fun_prop) fun t ↦ mul_ne_zero
          (fun h ↦ by have := congrArg Complex.re h; simp at this)
          (fun h ↦ by have := congrArg Complex.re h; norm_num at this)
  set B : ℝ := (-logDeriv riemannZeta 2).re
  have hdom : Integrable (fun t : ℝ ↦ (B * x ^ (3 : ℝ)) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  have hld := Complex.norm_neg_logDeriv_riemannZeta_le_of_two_le_re
    (s := (2 : ℂ) + (t : ℂ) * I) (by simp)
  have hcpow : ‖(x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1)‖ = x ^ (3 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp; norm_num
  have hden1 : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hden2 : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * I + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hden : 1 + t ^ 2 ≤ ‖((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)‖ := by
    rw [norm_mul]
    calc 1 + t ^ 2 = Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) :=
        (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖(2 : ℂ) + (t : ℂ) * I‖ * ‖(2 : ℂ) + (t : ℂ) * I + 1‖ :=
        mul_le_mul (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hden1⟩)
          (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hden2⟩) (Real.sqrt_nonneg _) (norm_nonneg _)
  dsimp only [psi1Integrand]
  rw [norm_mul, norm_div, hcpow]
  have hB : 0 ≤ B := by
    have := norm_nonneg (-logDeriv riemannZeta (2 : ℂ))
    have := Complex.norm_neg_logDeriv_riemannZeta_le_of_two_le_re (s := (2 : ℂ)) (by simp)
    linarith
  calc ‖-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ *
        (x ^ (3 : ℝ) / ‖((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)‖)
      ≤ B * (x ^ (3 : ℝ) / (1 + t ^ 2)) := by
        gcongr
    _ = (B * x ^ (3 : ℝ)) * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring

private lemma meromorphicAt_psi1Integrand {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (psi1Integrand x) s := by
  have hld : MeromorphicAt (logDeriv riemannZeta) s := by
    rw [funext (logDeriv_apply riemannZeta)]
    exact (TauCeti.meromorphic_riemannZeta s).deriv.div (TauCeti.meromorphic_riemannZeta s)
  have hcpow : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z + 1)) s :=
    ((Differentiable.const_cpow (differentiable_id.add_const 1)
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s)
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ z * (z + 1)) s :=
    analyticAt_id.mul (analyticAt_id.add analyticAt_const)
  exact hld.neg.mul (hcpow.meromorphicAt.div hden.meromorphicAt)

private lemma residue_psi1Integrand_one {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (psi1Integrand x) 1 = (x : ℂ) ^ 2 / 2 := by
  have hh : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z + 1) / (z * (z + 1))) 1 :=
    ((Differentiable.const_cpow (differentiable_id.add_const 1)
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt 1).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (by norm_num)
  have heq : psi1Integrand x =
      fun z : ℂ ↦ ((x : ℂ) ^ (z + 1) / (z * (z + 1))) * (-logDeriv riemannZeta z) := by
    ext z; unfold psi1Integrand; ring
  rw [heq, residue_mul_neg_logDeriv (TauCeti.meromorphic_riemannZeta 1)
    meromorphicOrderAt_riemannZeta_at_one hh]
  simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul]; norm_num

private lemma residue_psi1Integrand_zero {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (psi1Integrand x) 0 = -((x : ℂ) * (Real.log (2 * Real.pi) : ℂ)) := by
  have hζ0_an : AnalyticAt ℂ riemannZeta 0 := analyticOn_riemannZeta 0 zero_ne_one
  have hζ0_ne : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hnum_an : AnalyticAt ℂ
      (fun z : ℂ ↦ -logDeriv riemannZeta z * ((x : ℂ) ^ (z + 1) / (z + 1))) 0 :=
    (AnalyticAt.logDeriv hζ0_an hζ0_ne).neg.mul
      (((Differentiable.const_cpow (differentiable_id.add_const 1)
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt 0).div
        (analyticAt_id.add analyticAt_const) (by norm_num))
  have hval : -logDeriv riemannZeta 0 * ((x : ℂ) ^ ((0 : ℂ) + 1) / ((0 : ℂ) + 1)) =
      -((x : ℂ) * (Real.log (2 * Real.pi) : ℂ)) := by
    rw [logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero, zero_add, Complex.cpow_one,
      div_one, show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    ring
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_psi1Integrand hx 0) ?_
  have hlim : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * ((x : ℂ) ^ (z + 1) / (z + 1)))
      (𝓝[≠] 0) (𝓝 (-((x : ℂ) * (Real.log (2 * Real.pi) : ℂ)))) := by
    simpa only [hval] using hnum_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hne1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ -1 :=
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ -1))
  filter_upwards [self_mem_nhdsWithin, hne1] with z (hz : z ≠ 0) hz_neg1
  have hz1 : z + 1 ≠ 0 := fun h ↦ hz_neg1 (by linear_combination h)
  dsimp only [psi1Integrand]; rw [sub_zero]; field_simp [hz, hz1]

private lemma residue_psi1Integrand_neg_one {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (psi1Integrand x) (-1) = logDeriv riemannZeta (-1) := by
  have hζ1_an : AnalyticAt ℂ riemannZeta (-1) := analyticOn_riemannZeta (-1) (by norm_num)
  have hζ1_ne : riemannZeta (-1) ≠ 0 :=
    zeta_ne_zero_of_neg_two_lt_re_le_zero (by norm_num) (by norm_num)
  have hnum_an : AnalyticAt ℂ
      (fun z : ℂ ↦ -logDeriv riemannZeta z * ((x : ℂ) ^ (z + 1) / z)) (-1) :=
    (AnalyticAt.logDeriv hζ1_an hζ1_ne).neg.mul
      (((Differentiable.const_cpow (differentiable_id.add_const 1)
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt (-1)).div
        analyticAt_id (by norm_num))
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_psi1Integrand hx (-1)) ?_
  have hval : -logDeriv riemannZeta (-1) * ((x : ℂ) ^ ((-1 : ℂ) + 1) / (-1 : ℂ)) =
      logDeriv riemannZeta (-1) := by
    rw [neg_add_cancel, Complex.cpow_zero]; ring
  have hlim : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * ((x : ℂ) ^ (z + 1) / z))
      (𝓝[≠] (-1)) (𝓝 (logDeriv riemannZeta (-1))) := by
    simpa only [hval] using hnum_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hne0 : ∀ᶠ z in 𝓝[≠] (-1 : ℂ), z ≠ 0 :=
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0))
  filter_upwards [self_mem_nhdsWithin, hne0] with z (hz : z ≠ -1) hz0
  have hz1 : z + 1 ≠ 0 := fun h ↦ hz (by linear_combination h)
  dsimp only [psi1Integrand]; rw [sub_neg_eq_add]; field_simp [hz0, hz1]

private lemma residue_psi1Integrand_nontrivial {x : ℝ} (hx : 0 < x)
    (ρ : Complex.ZetaZeroSupport) :
    TauCeti.Contour.residue (psi1Integrand x) (ρ : ℂ) =
      -(Complex.zetaZeroMult ρ : ℂ) *
        ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) := by
  let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  have hre0 : 0 < (ρ : ℂ).re := by
    simpa [Complex.zetaZeroVal_def] using (Complex.zetaZeroVal_mem_criticalStrip i₀).1
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ by simp [h] at hre0
  have hρ1 : (ρ : ℂ) + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hh : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z + 1) / (z * (z + 1))) (ρ : ℂ) :=
    ((Differentiable.const_cpow (differentiable_id.add_const 1)
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt (ρ : ℂ)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hρ0 hρ1)
  have heq : psi1Integrand x =
      fun z : ℂ ↦ ((x : ℂ) ^ (z + 1) / (z * (z + 1))) * (-logDeriv riemannZeta z) := by
    ext z; unfold psi1Integrand; ring
  rw [heq, residue_mul_neg_logDeriv (TauCeti.meromorphic_riemannZeta (ρ : ℂ))
    (meromorphicOrderAt_riemannZeta_zetaZeroSupport ρ) hh]
  simp

private lemma residue_psi1Integrand_trivial {x : ℝ} (hx : 0 < x) (k : ℕ) :
    TauCeti.Contour.residue (psi1Integrand x) (-(2 * ((k + 1 : ℕ) : ℂ))) =
      -((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
        (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ))) := by
  set s₀ : ℂ := -(2 * ((k + 1 : ℕ) : ℂ))
  have hs₀ : s₀ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [s₀, neg_re, mul_re] at this; norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs₁ : s₀ + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [s₀, add_re, neg_re, mul_re] at this; norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z + 1) / (z * (z + 1))) s₀ :=
    ((Differentiable.const_cpow (differentiable_id.add_const 1)
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s₀).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hs₀ hs₁)
  have heq : psi1Integrand x =
      fun z : ℂ ↦ ((x : ℂ) ^ (z + 1) / (z * (z + 1))) * (-logDeriv riemannZeta z) := by
    ext z; unfold psi1Integrand; ring
  rw [heq, residue_mul_neg_logDeriv (TauCeti.meromorphic_riemannZeta s₀)
    (meromorphicOrderAt_riemannZeta_neg_two_mul_nat_add_one k) hh]
  simp only [Int.cast_one, neg_mul, one_mul, s₀]
  congr 2
  · congr 1; push_cast; ring
  · push_cast; ring

/-! ### 3. Rectangular Contour Shift, Vertical Domination, and `T → ∞` Limit -/

private lemma card_filter_zetaZeroIdx_eq (T' : ℝ) (i₀ : Complex.ZetaZeroIdx)
    (hi₀ : (Complex.zetaZeroVal i₀).im ∈ Set.Icc (-T') T') :
    ((Complex.finite_zetaZeroIdx_im_mem_Icc (-T') T').toFinset.filter
      (fun i ↦ i.1 = i₀.1)).card = Complex.zetaZeroMult i₀.1 := by
  rw [← Fintype.card_fin (Complex.zetaZeroMult i₀.1)]
  refine Finset.card_bij
    (fun i hi ↦ Fin.cast (congrArg Complex.zetaZeroMult (Finset.mem_filter.mp hi).2) i.2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb hab
    have ha' : a1 = i₀.1 := (Finset.mem_filter.mp ha).2
    have hb' : b1 = i₀.1 := (Finset.mem_filter.mp hb).2
    subst ha' hb'
    exact congrArg (Sigma.mk _) (Fin.ext (by simpa using congrArg Fin.val hab))
  · intro k _
    refine ⟨⟨i₀.1, k⟩, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, rfl⟩,
      by cases k; rfl⟩
    simpa [Complex.zetaZeroVal_def] using hi₀

private lemma rect_contour_shift_psi1Integrand {x T' : ℝ} (hx : 1 < x) (hT' : 10 ≤ T')
    (hno_zero : ∀ i : Complex.ZetaZeroIdx, |(Complex.zetaZeroVal i).im| ≠ T')
    (M : ℕ) (hM : 1 ≤ M) :
    let a : ℝ := -(2 * (M : ℝ) + 1 / 2)
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t in (-T')..T', psi1Integrand x ((2 : ℂ) + (t : ℂ) * I)) =
      ((x : ℂ) ^ 2 / 2 - (x : ℂ) * (Real.log (2 * Real.pi) : ℂ) + logDeriv riemannZeta (-1) -
          ∑ k ∈ Finset.range M,
            ((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
              (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ))) -
          ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (-T') T').toFinset,
            ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T')..T', psi1Integrand x ((a : ℂ) + (t : ℂ) * I)) +
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ σ in a..2, psi1Integrand x ((σ : ℂ) + (T' : ℂ) * I)) -
           (∫ σ in a..2, psi1Integrand x ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I))) := by
  classical
  have hx_pos : 0 < x := by linarith
  set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  have ha_lt : a < -2 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    dsimp only [a]; linarith
  set z_bl : ℂ := (a : ℂ) - (T' : ℂ) * I
  set w_tr : ℂ := (2 : ℂ) + (T' : ℂ) * I
  obtain ⟨hz_re, hz_im, hw_re, hw_im⟩ :
      z_bl.re = a ∧ z_bl.im = -T' ∧ w_tr.re = 2 ∧ w_tr.im = T' := by simp [z_bl, w_tr]
  set U : Set ℂ := Set.Ioo (-(2 * (M : ℝ) + 1)) 3 ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    exact ⟨⟨by dsimp only [a] at hz_re; linarith [hs.1.1, hz_re],
      by linarith [hs.1.2, hw_re]⟩, ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_triv : Finset ℂ := (Finset.range M).image (fun k : ℕ ↦ -(2 * ((k + 1 : ℕ) : ℂ)))
  set S_fixed : Finset ℂ := insert 0 (insert 1 (insert (-1) S_triv))
  set F_U := (Complex.finite_zetaZeroIdx_im_mem_Icc (-(T' + 1)) (T' + 1)).toFinset
  set S_supp : Finset Complex.ZetaZeroSupport := F_U.image Sigma.fst
  set S_nontriv : Finset ℂ := S_supp.image Subtype.val
  set S_all : Finset ℂ := S_fixed ∪ S_nontriv
  have htriv_box : ∀ s ∈ S_triv, a < s.re ∧ s.re ≤ -2 ∧ s.im = 0 := fun s hs ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    have hkM : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    have hre : (-(2 * ((k + 1 : ℕ) : ℂ))).re = -(2 * ((k : ℝ) + 1)) := by
      rw [neg_re, mul_re]; norm_num
    have him : (-(2 * ((k + 1 : ℕ) : ℂ))).im = 0 := by rw [neg_im, mul_im]; norm_num
    exact ⟨by dsimp only [a]; linarith, by linarith [Nat.cast_nonneg (α := ℝ) k], him⟩
  have hnontriv_strip : ∀ s ∈ S_nontriv, 0 < s.re ∧ s.re < 1 := fun s hs ↦ by
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hs
    let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
    have hmem := Complex.zetaZeroVal_mem_criticalStrip i₀
    rw [Complex.zetaZeroVal_def] at hmem
    exact ⟨hmem.1, hmem.2.1⟩
  have hdisj : Disjoint S_fixed S_nontriv := Finset.disjoint_left.mpr fun s hs_fix hs_nt ↦ by
    obtain ⟨hgt0, hlt1⟩ := hnontriv_strip s hs_nt
    rcases Finset.mem_insert.mp hs_fix with rfl | hs1
    · rw [zero_re] at hgt0; linarith
    · rcases Finset.mem_insert.mp hs1 with rfl | hsm1
      · rw [one_re] at hlt1; linarith
      · rcases Finset.mem_insert.mp hsm1 with rfl | htriv
        · norm_num at hgt0
        · linarith [(htriv_box s htriv).2.1]
  have h0_not : (0 : ℂ) ∉ insert (1 : ℂ) (insert (-1) S_triv) := fun h0 ↦ by
    rcases Finset.mem_insert.mp h0 with h01 | h0m
    · exact zero_ne_one h01
    · rcases Finset.mem_insert.mp h0m with h0m1 | htr
      · norm_num at h0m1
      · have := (htriv_box 0 htr).2.1; rw [zero_re] at this; linarith
  have h1_not : (1 : ℂ) ∉ insert (-1 : ℂ) S_triv := fun h1 ↦ by
    rcases Finset.mem_insert.mp h1 with h1m | htr
    · norm_num at h1m
    · have := (htriv_box 1 htr).2.1; rw [one_re] at this; linarith
  have hm1_not : (-1 : ℂ) ∉ S_triv := fun hm1 ↦ by
    have := (htriv_box (-1) hm1).2.1; norm_num at this
  have hF_diff : DifferentiableOn ℂ (psi1Integrand x) (U \ (S_all : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs0 : s ≠ 0 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      by rw [h]; exact Finset.mem_insert_self _ _
    have hs1 : s ≠ 1 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hsm1 : s ≠ -1 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      by rw [h]
         exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hsS <| Finset.mem_coe.mpr <| by
      by_cases hre0 : s.re ≤ 0
      · obtain ⟨k, rfl⟩ := (zeta_eq_zero_iff_of_re_nonpos hre0).mp h0
        have hre_lo := hsU.1.1
        rw [neg_re, mul_re] at hre_lo; norm_num at hre_lo
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
            (Nat.cast_lt.mp (by linarith : (k : ℝ) < (M : ℝ))), rfl⟩))))
      · push Not at hre0
        have hs_lt1 : s.re < 1 := by
          by_contra h1; push Not at h1; exact riemannZeta_ne_zero_of_one_le_re h1 h0
        have hξ0 : TauCeti.LFunctions.zetaEntireCompletion s = 0 :=
          TauCeti.LFunctions.zetaEntireCompletion_eq_zero_iff.mpr ⟨h0, hre0⟩
        have hdiv_ne :
            MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ s ≠ 0 :=
          (Complex.divisor_zetaEntireCompletion_ne_zero_iff s).mpr hξ0
        let ρ : Complex.ZetaZeroSupport := ⟨s, hdiv_ne⟩
        let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
        have hi₀ : i₀ ∈ F_U := by
          rw [Finite.mem_toFinset]
          change (Complex.zetaZeroVal i₀).im ∈ Set.Icc (-(T' + 1)) (T' + 1)
          rw [Complex.zetaZeroVal_def]
          exact ⟨hsU.2.1.le, hsU.2.2.le⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨ρ, Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩, rfl⟩)
    have hld : DifferentiableAt ℂ (logDeriv riemannZeta) s :=
      (AnalyticAt.logDeriv (analyticOn_riemannZeta s hs1) hζs).differentiableAt
    have hcpow : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z + 1)) s :=
      ((Differentiable.const_cpow (differentiable_id.add_const 1)
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))) s)
    have hden : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.add_const 1)
    have hden_ne : s * (s + 1) ≠ 0 :=
      mul_ne_zero hs0 (fun h ↦ hsm1 (by linear_combination h))
    exact (hld.neg.mul (hcpow.div hden hden_ne)).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hs
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hmem) with hfix | hnt
    · rcases Finset.mem_insert.mp hfix with rfl | hfix1
      · rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp at * <;> linarith
      · rcases Finset.mem_insert.mp hfix1 with rfl | hfix2
        · rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp at * <;> linarith
        · rcases Finset.mem_insert.mp hfix2 with rfl | htriv
          · rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp at * <;> linarith
          · obtain ⟨_, _, _⟩ := htriv_box s htriv
            rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hnt
      obtain ⟨hgt0, hlt1⟩ := hnontriv_strip (ρ : ℂ) hnt
      let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
      have hne_T : |(ρ : ℂ).im| ≠ T' := by
        simpa [Complex.zetaZeroVal_def] using hno_zero i₀
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hne_T (by rw [him, abs_neg, abs_of_pos (by linarith)])
      · exact hne_T (by rw [him, abs_of_pos (by linarith)])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    hU hF_diff (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  set F_T' := (Complex.finite_zetaZeroIdx_im_mem_Icc (-T') T').toFinset
  set S_T'_supp : Finset Complex.ZetaZeroSupport := F_T'.image Sigma.fst
  set R_rhs : ℂ :=
      (x : ℂ) ^ 2 / 2 - (x : ℂ) * (Real.log (2 * Real.pi) : ℂ) + logDeriv riemannZeta (-1) -
        ∑ k ∈ Finset.range M,
          ((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
            (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ))) -
        ∑ i ∈ F_T',
          ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue (psi1Integrand x) s = R_rhs := by
    rw [Finset.sum_union hdisj, Finset.sum_insert h0_not, Finset.sum_insert h1_not,
      Finset.sum_insert hm1_not]
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨ha_lt.trans (by norm_num), by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩)
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 1 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨ha_lt.trans (by norm_num), by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩)
    have hwm1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (-1) = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨by norm_num; linarith, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩)
    rw [hw0, hw1, hwm1, one_mul, one_mul, one_mul, residue_psi1Integrand_zero hx_pos,
      residue_psi1Integrand_one hx_pos, residue_psi1Integrand_neg_one hx_pos]
    have htriv_sum : ∑ s ∈ S_triv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
          TauCeti.Contour.residue (psi1Integrand x) s =
        -(∑ k ∈ Finset.range M,
          ((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
            (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ)))) := by
      rw [Finset.sum_congr rfl fun s hs ↦ by
        obtain ⟨h1, _, h3⟩ := htriv_box s hs
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, h3]
          exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩⟩), one_mul]]
      rw [Finset.sum_image (fun a _ b _ hab ↦ by
        have := congrArg Complex.re hab
        rw [neg_re, mul_re, neg_re, mul_re] at this; norm_num at this; exact this)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [residue_psi1Integrand_trivial hx_pos k]
    have hsub_supp : S_T'_supp ⊆ S_supp := fun ρ hρ ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      rw [Finite.mem_toFinset] at hi ⊢
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hsum_nontriv : ∑ s ∈ S_nontriv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
          TauCeti.Contour.residue (psi1Integrand x) s =
        -(∑ i ∈ F_T',
          ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
      rw [← Finset.sum_subset hsub_supp]
      · have hfib : ∑ i ∈ F_T',
            ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)) =
            ∑ ρ ∈ S_T'_supp, (Complex.zetaZeroMult ρ : ℂ) *
              ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Complex.ZetaZeroIdx ↦ i.1)
            (fun i hi ↦ Finset.mem_image_of_mem _ hi)
            (fun i ↦ ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))]
          refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
          have hcongr : ∑ i ∈ F_T'.filter (fun i ↦ i.1 = ρ),
              ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
                (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)) =
              ∑ _ ∈ F_T'.filter (fun i ↦ i.1 = ρ),
                ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp only [Complex.zetaZeroVal_def, (Finset.mem_filter.mp hi).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          congr 1
          obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hρ
          rw [Finite.mem_toFinset] at hi₀
          exact congrArg Nat.cast (card_filter_zetaZeroIdx_eq T' i₀ hi₀)
        rw [hfib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hρ
        let i₀ : Complex.ZetaZeroIdx := ⟨j.1, ⟨0, Complex.zetaZeroMult_pos j.1⟩⟩
        have hmem := Complex.zetaZeroVal_mem_criticalStrip i₀
        rw [Complex.zetaZeroVal_def] at hmem
        rw [Finite.mem_toFinset] at hj
        change (Complex.zetaZeroVal j).im ∈ Set.Icc (-T') T' at hj
        rw [Complex.zetaZeroVal_def] at hj
        have hne_T : |(j.1 : ℂ).im| ≠ T' := by
          simpa [Complex.zetaZeroVal_def] using hno_zero j
        have him_lt : |(j.1 : ℂ).im| < T' := lt_of_le_of_ne (abs_le.mpr hj) hne_T
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith [hmem.1], by linarith [hmem.2.1]⟩, abs_lt.mp him_lt⟩),
          one_mul, residue_psi1Integrand_nontrivial hx_pos j.1, neg_mul]
      · intro ρ hρ hnot
        have hout : (ρ : ℂ) ∉ Complex.Rectangle z_bl w_tr := fun hmem ↦ by
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
          have hi₀ : i₀ ∈ F_T' := by
            rw [Finite.mem_toFinset]
            simpa [Complex.zetaZeroVal_def] using hmem.2
          exact hnot (Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hout, zero_mul]
    rw [htriv_sum, hsum_nontriv]; dsimp only [R_rhs]; ring
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int] at hres
  simp only [smul_eq_mul] at hres
  rw [hsum_res] at hres
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
  have hpi2 : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
  have hres' :
      (∫ σ in a..2, psi1Integrand x ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
      (∫ σ in a..2, psi1Integrand x ((σ : ℂ) + (T' : ℂ) * I)) +
      I * (∫ t in (-T')..T', psi1Integrand x ((2 : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T')..T', psi1Integrand x ((a : ℂ) + (t : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I * R_rhs := by
    simpa only [Complex.ofReal_ofNat] using hres
  have hIinv : (2 * (Real.pi : ℂ))⁻¹ = (2 * (Real.pi : ℂ) * I)⁻¹ * I := by
    field_simp [hpi_ne, Complex.I_ne_zero]
  have hmul : (2 * (Real.pi : ℂ) * I)⁻¹ * (2 * (Real.pi : ℂ) * I * R_rhs) = R_rhs := by
    rw [← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul]
  dsimp only
  rw [hpi2, hIinv, mul_assoc, mul_assoc, ← hmul, ← hres']
  ring

private lemma norm_psi1Integrand_left_le {x C₀ : ℝ} (hx : 1 < x) (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ z : ℂ, z.re ≤ -1 / 2 →
      (2 ≤ |z.im| ∨ ∃ M : ℕ, z.re = -(2 * (M : ℝ) + 1 / 2)) →
      ‖-logDeriv riemannZeta z‖ ≤ C₀ * Real.log (‖z‖ + 4))
    {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    let a : ℝ := -(2 * (M : ℝ) + 1 / 2)
    ‖psi1Integrand x ((a : ℂ) + (t : ℂ) * I)‖ ≤
      C₀ * (Real.log (2 * (M : ℝ) + 5) + 1) * x ^ (a + 1) *
        ((1 + Real.log (1 + |t|)) / (1 + t ^ 2)) := by
  set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  have ha_le : a ≤ -5 / 2 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    dsimp only [a]; linarith
  have hx_pos : 0 < x := by linarith
  have hz_cond : ‖-logDeriv riemannZeta ((a : ℂ) + (t : ℂ) * I)‖ ≤
      C₀ * Real.log (‖(a : ℂ) + (t : ℂ) * I‖ + 4) :=
    hC₀ _ (by simp; linarith) (Or.inr ⟨M, by simp [a]⟩)
  have hnorm_le : ‖(a : ℂ) + (t : ℂ) * I‖ + 4 ≤ (2 * (M : ℝ) + 5) * (1 + |t|) := by
    have h1 : ‖(a : ℂ) + (t : ℂ) * I‖ ≤ |a| + |t| :=
      (norm_add_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs])
    have ha_abs : |a| = 2 * (M : ℝ) + 1 / 2 := by
      rw [abs_of_neg (by linarith)]; dsimp only [a]; ring
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith [abs_nonneg t]
  have hlog_le : Real.log (‖(a : ℂ) + (t : ℂ) * I‖ + 4) ≤
      (Real.log (2 * (M : ℝ) + 5) + 1) * (1 + Real.log (1 + |t|)) := by
    have h1 := Real.log_le_log (by positivity) hnorm_le
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have hlogM : 0 ≤ Real.log (2 * (M : ℝ) + 5) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have hlogt : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    nlinarith
  have hden1 : 1 + t ^ 2 ≤ ‖(a : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hden2 : 1 + t ^ 2 ≤ ‖(a : ℂ) + (t : ℂ) * I + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hden : 1 + t ^ 2 ≤ ‖((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1)‖ := by
    rw [norm_mul]
    calc 1 + t ^ 2 = Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) :=
        (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖(a : ℂ) + (t : ℂ) * I‖ * ‖(a : ℂ) + (t : ℂ) * I + 1‖ :=
        mul_le_mul (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hden1⟩)
          (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hden2⟩) (Real.sqrt_nonneg _) (norm_nonneg _)
  have hcpow : ‖(x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I + 1)‖ = x ^ (a + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
  dsimp only [psi1Integrand]
  rw [norm_mul, norm_div, hcpow]
  have hnum_nn : 0 ≤ Real.log (2 * (M : ℝ) + 5) + 1 :=
    add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])) zero_le_one
  have hlog_1t : 0 ≤ 1 + Real.log (1 + |t|) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith [abs_nonneg t]))
  calc ‖-logDeriv riemannZeta ((a : ℂ) + (t : ℂ) * I)‖ *
        (x ^ (a + 1) / ‖((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1)‖)
      ≤ (C₀ * ((Real.log (2 * (M : ℝ) + 5) + 1) * (1 + Real.log (1 + |t|)))) *
          (x ^ (a + 1) / (1 + t ^ 2)) :=
        mul_le_mul (hz_cond.trans (mul_le_mul_of_nonneg_left hlog_le hC₀_pos.le))
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
          (by positivity) (mul_nonneg hC₀_pos.le (mul_nonneg hnum_nn hlog_1t))
    _ = C₀ * (Real.log (2 * (M : ℝ) + 5) + 1) * x ^ (a + 1) *
          ((1 + Real.log (1 + |t|)) / (1 + t ^ 2)) := by ring

private lemma integrable_psi1Integrand_left {x : ℝ} (hx : 1 < x) {M : ℕ} (hM : 1 ≤ M) :
    Integrable (fun t : ℝ ↦ psi1Integrand x ((-(2 * (M : ℝ) + 1 / 2) : ℝ) + (t : ℂ) * I)) := by
  set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  have ha_le : a ≤ -5 / 2 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    dsimp only [a]; linarith
  have hcont : Continuous (fun t : ℝ ↦ psi1Integrand x ((a : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.mul ?_ ?_
    · refine Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ ?_)
      have hne1 : (a : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hne_z : riemannZeta ((a : ℂ) + (t : ℂ) * I) ≠ 0 := fun h0 ↦ by
        obtain ⟨k, hk⟩ := (zeta_eq_zero_iff_of_re_nonpos (by simp; linarith)).mp h0
        have := congrArg Complex.re hk
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero, neg_re, re_ofNat, im_ofNat, natCast_re, natCast_im] at this
        push_cast at this
        dsimp only [a] at this
        have h2 : 4 * (M : ℤ) + 1 = 4 * ((k : ℤ) + 1) := by
          exact_mod_cast (by linarith : (4 * (M : ℝ) + 1 : ℝ) = 4 * ((k : ℝ) + 1))
        omega
      exact (AnalyticAt.logDeriv (analyticOn_riemannZeta _ hne1)
        hne_z).differentiableAt.continuousAt.comp
        (f := fun s : ℝ ↦ (a : ℂ) + (s : ℂ) * I) (by fun_prop)
    · refine Continuous.div
        ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr (by linarith : x ≠ 0)))).continuous.comp (by fun_prop))
        (by fun_prop) fun t ↦ mul_ne_zero
          (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
          (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_neg_logDeriv_left_le
  set K : ℝ := C₀ * (Real.log (2 * (M : ℝ) + 5) + 1) * x ^ (a + 1)
  have hdom : Integrable (fun t : ℝ ↦ K * ((1 + Real.log (1 + |t|)) / (1 + t ^ 2))) :=
    integrable_one_add_log_div_one_add_sq.const_mul K
  exact hdom.mono' hcont.aestronglyMeasurable
    (.of_forall fun t ↦ norm_psi1Integrand_left_le hx hC₀_pos hC₀ hM t)

private lemma summable_psi1_zeroTerm_aux {x : ℝ} (hx : 0 < x) :
    Summable (fun i : Complex.ZetaZeroIdx ↦
      ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) := by
  have hM : 0 ≤ max (x ^ 2) x := le_trans (by positivity) (le_max_left _ _)
  refine (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left (max (x ^ 2) x)).of_norm_bounded
    fun i ↦ ?_
  obtain ⟨hre0, hre1, _⟩ := Complex.zetaZeroVal_mem_criticalStrip i
  have hnorm_le : ‖Complex.zetaZeroVal i‖ ≤ ‖Complex.zetaZeroVal i + 1‖ := by
    have hsq : ‖Complex.zetaZeroVal i‖ ^ 2 ≤ ‖Complex.zetaZeroVal i + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero]
      nlinarith
    nlinarith [norm_nonneg (Complex.zetaZeroVal i), norm_nonneg (Complex.zetaZeroVal i + 1)]
  have hinv_le : (‖Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)‖)⁻¹ ≤
      (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
    have h0 : Complex.zetaZeroVal i ≠ 0 := Complex.zetaZeroVal_ne_zero i
    have hpos : 0 < ‖Complex.zetaZeroVal i‖ := norm_pos_iff.mpr h0
    rw [norm_mul, inv_le_inv₀ (mul_pos hpos (lt_of_lt_of_le hpos hnorm_le)) (sq_pos_of_pos hpos),
      sq]
    exact mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
  have hnum : ‖(x : ℂ) ^ (Complex.zetaZeroVal i + 1)‖ ≤ max (x ^ 2) x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re]
    rcases le_or_gt 1 x with hx1 | hx1
    · exact (Real.rpow_le_rpow_of_exponent_le hx1
          (by linarith : (Complex.zetaZeroVal i).re + 1 ≤ 2)).trans
        (by rw [Real.rpow_two]; exact le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le
          (by linarith : 1 ≤ (Complex.zetaZeroVal i).re + 1)).trans
        (by rw [Real.rpow_one]; exact le_max_right _ _)
  rw [norm_div, div_eq_mul_inv]
  exact mul_le_mul hnum hinv_le (inv_nonneg.mpr (norm_nonneg _)) hM

private lemma fixed_M_explicit_identity {x : ℝ} (hx : 1 < x) {M : ℕ} (hM : 1 ≤ M) :
    let a : ℝ := -(2 * (M : ℝ) + 1 / 2)
    ((∫ t in (0 : ℝ)..x, Chebyshev.psi t : ℝ) : ℂ) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, psi1Integrand x ((a : ℂ) + (t : ℂ) * I) =
      (x : ℂ) ^ 2 / 2 - (x : ℂ) * (Real.log (2 * Real.pi) : ℂ) + logDeriv riemannZeta (-1) -
        ∑ k ∈ Finset.range M,
          ((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
            (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ))) -
        ∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)) := by
  set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  have hx_pos : 0 < x := by linarith
  obtain ⟨C_hor, hC_hor_pos, hC_hor⟩ := Complex.exists_horizontal_neg_logDeriv_riemannZeta_bound
  obtain ⟨C_left, hC_left_pos, hC_left⟩ := exists_norm_neg_logDeriv_left_le
  have hgood : ∀ n : ℕ, ∃ T' ∈ Set.Icc ((n : ℝ) + 10) ((n : ℝ) + 11),
      (∀ i : Complex.ZetaZeroIdx, |(Complex.zetaZeroVal i).im| ≠ T') ∧
      ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        ‖-logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ C_hor * (Real.log T') ^ 2 ∧
        ‖-logDeriv riemannZeta ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)‖ ≤ C_hor * (Real.log T') ^ 2 := by
    intro n
    obtain ⟨T', hT'mem, hno, hbd⟩ :=
      hC_hor ((n : ℝ) + 10) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨T', ⟨hT'mem.1, by linarith [hT'mem.2]⟩, ?_, fun σ hσ ↦ ⟨hbd σ hσ, ?_⟩⟩
    · intro i heq
      rcases abs_cases (Complex.zetaZeroVal i).im with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hno i (h1 ▸ heq)
      · have heq' : (Complex.zetaZeroVal (Complex.zetaZeroConj i)).im = T' := by
          rw [Complex.zetaZeroVal_zetaZeroConj, Complex.conj_im]; linarith
        exact hno _ heq'
    · have hne1 : ((σ : ℂ) + (T' : ℂ) * I) ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp at this
        linarith [hT'mem.1, Nat.cast_nonneg (α := ℝ) n]
      have hconj : (σ : ℂ) + ((-T' : ℝ) : ℂ) * I =
          starRingEnd ℂ ((σ : ℂ) + (T' : ℂ) * I) := Complex.ext (by simp) (by simp)
      rw [hconj, norm_neg_logDeriv_riemannZeta_conj hne1]
      exact hbd σ hσ
  choose T_seq hT_mem hT_no hT_bd using hgood
  have hT_ge : ∀ n : ℕ, 10 ≤ T_seq n :=
    fun n ↦ by linarith [(hT_mem n).1, Nat.cast_nonneg (α := ℝ) n]
  have hT_tend : Tendsto T_seq atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hT_mem n).1)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hT_neg_tend : Tendsto (fun n ↦ -T_seq n) atTop atBot := tendsto_neg_atTop_atBot.comp hT_tend
  have hR_tend : Tendsto (fun n : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T_seq n)..(T_seq n), psi1Integrand x ((2 : ℂ) + (t : ℂ) * I))
      atTop (𝓝 ((∫ t in (0 : ℝ)..x, Chebyshev.psi t : ℝ) : ℂ)) := by
    rw [psi1_eq_vertical_integral_two hx_pos]
    exact tendsto_const_nhds.mul
      (MeasureTheory.intervalIntegral_tendsto_integral (integrable_psi1Integrand_two hx_pos)
        hT_neg_tend hT_tend)
  have hL_tend : Tendsto (fun n : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T_seq n)..(T_seq n), psi1Integrand x ((a : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, psi1Integrand x ((a : ℂ) + (t : ℂ) * I))) :=
    tendsto_const_nhds.mul
      (MeasureTheory.intervalIntegral_tendsto_integral (integrable_psi1Integrand_left hx hM)
        hT_neg_tend hT_tend)
  have hhor_bound : ∀ (n : ℕ) (s_sign : ℝ), |s_sign| = 1 →
      ‖∫ σ in a..2, psi1Integrand x ((σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I)‖ ≤
        (2 - a) * max (C_hor * (Real.log (T_seq n)) ^ 2)
          (C_left * Real.log (2 * (M : ℝ) + T_seq n + 6)) * (x ^ (3 : ℝ) / (T_seq n) ^ 2) := by
    intro n s_sign hs_abs
    have hTn : 10 ≤ T_seq n := hT_ge n
    have ha_le2 : a ≤ 2 := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      dsimp only [a]; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        max (C_hor * (Real.log (T_seq n)) ^ 2) (C_left * Real.log (2 * (M : ℝ) + T_seq n + 6)) *
          (x ^ (3 : ℝ) / (T_seq n) ^ 2)) fun σ hσ ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le ha_le2] at hσ
      have hσ_le2 : σ ≤ 2 := hσ.2
      have hσ_ge_a : a ≤ σ := hσ.1.le
      have hld_bd : ‖-logDeriv riemannZeta ((σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I)‖ ≤
          max (C_hor * (Real.log (T_seq n)) ^ 2)
            (C_left * Real.log (2 * (M : ℝ) + T_seq n + 6)) := by
        by_cases hσ_ge : -1 ≤ σ
        · refine le_trans ?_ (le_max_left _ _)
          rcases abs_eq zero_le_one |>.mp hs_abs with rfl | rfl
          · simpa using (hT_bd n σ ⟨hσ_ge, hσ_le2⟩).1
          · simpa using (hT_bd n σ ⟨hσ_ge, hσ_le2⟩).2
        · push Not at hσ_ge
          refine le_trans ?_ (le_max_right _ _)
          have h1 := hC_left ((σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I) (by simp; linarith)
            (Or.inl (by simp [abs_mul, hs_abs, abs_of_pos (by linarith : 0 < T_seq n)]; linarith))
          refine h1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_)
            hC_left_pos.le)
          have htri : ‖(σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I‖ ≤ |σ| + T_seq n :=
            (norm_add_le _ _).trans (by
              simp [Complex.norm_real, Real.norm_eq_abs, hs_abs,
                abs_of_pos (by linarith : 0 < T_seq n)])
          have hσ_abs : |σ| ≤ 2 * (M : ℝ) + 1 / 2 := by
            rw [abs_of_neg (by linarith)]; dsimp only [a] at hσ_ge_a; linarith
          linarith
      have hcpow : ‖(x : ℂ) ^ ((σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I + 1)‖ ≤ x ^ (3 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero, one_re]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      have hden1 : T_seq n ≤ ‖(σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I‖ := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I)
        simpa [hs_abs, abs_of_pos (by linarith : 0 < T_seq n)] using this
      have hden2 : T_seq n ≤ ‖(σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I + 1‖ := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I + 1)
        simpa [hs_abs, abs_of_pos (by linarith : 0 < T_seq n)] using this
      have hden : (T_seq n) ^ 2 ≤
          ‖((σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I) *
            ((σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I + 1)‖ := by
        rw [norm_mul, sq]; exact mul_le_mul hden1 hden2 (by linarith) (norm_nonneg _)
      dsimp only [psi1Integrand]; rw [norm_mul, norm_div]
      exact mul_le_mul hld_bd (div_le_div₀ (by positivity) hcpow (by positivity) hden)
        (by positivity) (by positivity)
    · rw [abs_of_nonneg (by linarith)]; ring
  have hhor_tend : ∀ s_sign : ℝ, |s_sign| = 1 →
      Tendsto (fun n : ℕ ↦
        ∫ σ in a..2, psi1Integrand x ((σ : ℂ) + ((s_sign * T_seq n : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun s_sign hs_abs ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom_tend : Tendsto (fun n : ℕ ↦
        (2 - a) * max (C_hor * (Real.log (T_seq n)) ^ 2)
          (C_left * Real.log (2 * (M : ℝ) + T_seq n + 6)) *
          (x ^ (3 : ℝ) / (T_seq n) ^ 2)) atTop (𝓝 0) := by
      have hsub_tend : Tendsto (fun T : ℝ ↦
          (2 - a) * max (C_hor * (Real.log T) ^ 2)
            (C_left * Real.log (2 * (M : ℝ) + T + 6)) * (x ^ (3 : ℝ) / T ^ 2))
          atTop (𝓝 0) := by
        have ha2_pos : 0 < 2 - a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) M]
        have hb : Tendsto (fun T : ℝ ↦
            (2 - a) * (16 * C_hor + 4 * C_left) * x ^ (3 : ℝ) * (T ^ (-(3 / 2 : ℝ))))
            atTop (𝓝 0) := by
          simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul
            ((2 - a) * (16 * C_hor + 4 * C_left) * x ^ (3 : ℝ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
        · filter_upwards [eventually_ge_atTop (max 10 (2 * (M : ℝ) + 6))] with T hT
          have hT1 : 1 ≤ T := by linarith [le_max_left 10 (2 * (M : ℝ) + 6)]
          have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
          have hlog2_nn : 0 ≤ Real.log (2 * (M : ℝ) + T + 6) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
          have hmax_nn : 0 ≤ max (C_hor * (Real.log T) ^ 2)
              (C_left * Real.log (2 * (M : ℝ) + T + 6)) :=
            le_trans (mul_nonneg hC_hor_pos.le (sq_nonneg _)) (le_max_left _ _)
          positivity
        · filter_upwards [eventually_ge_atTop (max 10 (2 * (M : ℝ) + 6))] with T hT
          have hT1 : 1 ≤ T := by linarith [le_max_left 10 (2 * (M : ℝ) + 6)]
          have hT0 : 0 < T := by linarith
          have hlog1 : Real.log T ≤ 4 * T ^ (1 / 4 : ℝ) :=
            (Real.log_le_rpow_div hT0.le (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq (by ring)
          have hlogT_sq : (Real.log T) ^ 2 ≤ 16 * T ^ (1 / 2 : ℝ) := by
            have h1 : (Real.log T) ^ 2 ≤ (4 * T ^ (1 / 4 : ℝ)) ^ 2 := by
              gcongr; exact Real.log_nonneg hT1
            calc (Real.log T) ^ 2 ≤ 16 * (T ^ (1 / 4 : ℝ)) ^ 2 := by linarith
              _ = 16 * T ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_natCast (T ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hT0.le]; norm_num
          have hlog2 : Real.log (2 * (M : ℝ) + T + 6) ≤ 4 * T ^ (1 / 2 : ℝ) := by
            have hle : 2 * (M : ℝ) + T + 6 ≤ 2 * T := by
              linarith [le_max_right 10 (2 * (M : ℝ) + 6)]
            have h2 : Real.log (2 * (M : ℝ) + T + 6) ≤ 2 * (2 * T) ^ (1 / 2 : ℝ) :=
              (Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) M]) hle).trans
                ((Real.log_le_rpow_div (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)).trans_eq
                  (by ring))
            have hrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (by norm_num)
            rw [Real.mul_rpow (by norm_num) hT0.le] at h2
            nlinarith [Real.rpow_nonneg hT0.le (1 / 2 : ℝ)]
          have hmax : max (C_hor * (Real.log T) ^ 2) (C_left * Real.log (2 * (M : ℝ) + T + 6)) ≤
              (16 * C_hor + 4 * C_left) * T ^ (1 / 2 : ℝ) := by
            refine max_le ?_ ?_
            · calc C_hor * (Real.log T) ^ 2 ≤ C_hor * (16 * T ^ (1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hlogT_sq hC_hor_pos.le
                _ ≤ (16 * C_hor + 4 * C_left) * T ^ (1 / 2 : ℝ) := by
                    nlinarith [Real.rpow_nonneg hT0.le (1 / 2 : ℝ)]
            · calc C_left * Real.log (2 * (M : ℝ) + T + 6) ≤ C_left * (4 * T ^ (1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hlog2 hC_left_pos.le
                _ ≤ (16 * C_hor + 4 * C_left) * T ^ (1 / 2 : ℝ) := by
                    nlinarith [Real.rpow_nonneg hT0.le (1 / 2 : ℝ)]
          have hpow_eq : T ^ (1 / 2 : ℝ) / T ^ 2 = T ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast T 2, ← Real.rpow_sub hT0]; norm_num
          calc (2 - a) * max (C_hor * (Real.log T) ^ 2)
                (C_left * Real.log (2 * (M : ℝ) + T + 6)) * (x ^ (3 : ℝ) / T ^ 2)
              ≤ (2 - a) * ((16 * C_hor + 4 * C_left) * T ^ (1 / 2 : ℝ)) *
                  (x ^ (3 : ℝ) / T ^ 2) := by gcongr
            _ = (2 - a) * (16 * C_hor + 4 * C_left) * x ^ (3 : ℝ) * (T ^ (1 / 2 : ℝ) / T ^ 2) := by
                ring
            _ = (2 - a) * (16 * C_hor + 4 * C_left) * x ^ (3 : ℝ) * T ^ (-(3 / 2 : ℝ)) := by
                rw [hpow_eq]
      exact hsub_tend.comp hT_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_tend
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ hhor_bound n s_sign hs_abs)
  have hzeros_tend : Tendsto (fun n : ℕ ↦
      ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (-T_seq n) (T_seq n)).toFinset,
        ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))
      atTop (𝓝 (∑' i : Complex.ZetaZeroIdx,
        ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))) := by
    have hfin_tend : Tendsto
        (fun n : ℕ ↦ (Complex.finite_zetaZeroIdx_im_mem_Icc (-T_seq n) (T_seq n)).toFinset)
        atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro s
      by_cases hs : s.Nonempty
      · set B : ℝ := s.sup' hs (fun i ↦ |(Complex.zetaZeroVal i).im|)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hT_tend B)
        refine ⟨N, fun n hn i hi ↦ ?_⟩
        rw [Finite.mem_toFinset]
        have him : |(Complex.zetaZeroVal i).im| ≤ B :=
          Finset.le_sup' (fun i ↦ |(Complex.zetaZeroVal i).im|) hi
        exact abs_le.mp (him.trans (hN n hn))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
    exact (summable_psi1_zeroTerm_aux hx_pos).hasSum.comp hfin_tend
  have hshift_eq : ∀ n : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T_seq n)..(T_seq n), psi1Integrand x ((2 : ℂ) + (t : ℂ) * I)) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T_seq n)..(T_seq n), psi1Integrand x ((a : ℂ) + (t : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ σ in a..2, psi1Integrand x ((σ : ℂ) + ((1 * T_seq n : ℝ) : ℂ) * I)) -
           (∫ σ in a..2, psi1Integrand x ((σ : ℂ) + (((-1 : ℝ) * T_seq n : ℝ) : ℂ) * I))) =
      (x : ℂ) ^ 2 / 2 - (x : ℂ) * (Real.log (2 * Real.pi) : ℂ) + logDeriv riemannZeta (-1) -
        ∑ k ∈ Finset.range M,
          ((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
            (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ))) -
        ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (-T_seq n) (T_seq n)).toFinset,
          ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)) := fun n ↦ by
    have h := rect_contour_shift_psi1Integrand hx (hT_ge n) (hT_no n) M hM
    simp only [one_mul, neg_mul]
    dsimp only at h
    dsimp only [a]
    exact (congrArg (fun z : ℂ ↦ z -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T_seq n)..(T_seq n),
            psi1Integrand x ((-(2 * (M : ℝ) + 1 / 2) : ℝ) + (t : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ σ in (-(2 * (M : ℝ) + 1 / 2))..2,
              psi1Integrand x ((σ : ℂ) + (T_seq n : ℂ) * I)) -
           (∫ σ in (-(2 * (M : ℝ) + 1 / 2))..2,
              psi1Integrand x ((σ : ℂ) + ((-T_seq n : ℝ) : ℂ) * I)))) h).trans
      (by ring)
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T_seq n)..(T_seq n), psi1Integrand x ((2 : ℂ) + (t : ℂ) * I)) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T_seq n)..(T_seq n), psi1Integrand x ((a : ℂ) + (t : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ σ in a..2, psi1Integrand x ((σ : ℂ) + ((1 * T_seq n : ℝ) : ℂ) * I)) -
           (∫ σ in a..2, psi1Integrand x ((σ : ℂ) + (((-1 : ℝ) * T_seq n : ℝ) : ℂ) * I))))
      atTop (𝓝 (((∫ t in (0 : ℝ)..x, Chebyshev.psi t : ℝ) : ℂ) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, psi1Integrand x ((a : ℂ) + (t : ℂ) * I))) := by
    have htop := hhor_tend 1 (by norm_num)
    have hbot := hhor_tend (-1) (by norm_num)
    have hdiff := (htop.sub hbot).const_mul (2 * (Real.pi : ℂ) * I)⁻¹
    have hsub := (hR_tend.sub hL_tend).sub hdiff
    simpa only [sub_zero, mul_zero] using hsub
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (x : ℂ) ^ 2 / 2 - (x : ℂ) * (Real.log (2 * Real.pi) : ℂ) + logDeriv riemannZeta (-1) -
        ∑ k ∈ Finset.range M,
          ((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
            (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ))) -
        ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (-T_seq n) (T_seq n)).toFinset,
          ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))
      atTop (𝓝 ((x : ℂ) ^ 2 / 2 - (x : ℂ) * (Real.log (2 * Real.pi) : ℂ) +
        logDeriv riemannZeta (-1) -
        ∑ k ∈ Finset.range M,
          ((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
            (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ))) -
        ∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))) :=
    tendsto_const_nhds.sub hzeros_tend
  exact tendsto_nhds_unique (hlim_lhs.congr hshift_eq) hlim_rhs

/-! ### 4. `M → ∞` Limits and Ingham's Integrated Explicit Formula -/

private lemma tendsto_left_vertical_integral_zero {x : ℝ} (hx : 1 < x) :
    Tendsto (fun M : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, psi1Integrand x ((-(2 * (M : ℝ) + 1 / 2) : ℝ) + (t : ℂ) * I))
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_neg_logDeriv_left_le
  set I₀ : ℝ := ∫ t : ℝ, (1 + Real.log (1 + |t|)) / (1 + t ^ 2)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun t ↦ div_nonneg
    (add_nonneg zero_le_one (Real.log_nonneg (by linarith [abs_nonneg t]))) (by positivity)
  have hx_pos : 0 < x := by linarith
  set r : ℝ := x ^ (-2 : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num)
  have hseq_tend : Tendsto (fun M : ℕ ↦
      ((2 * Real.pi)⁻¹ * (C₀ * I₀ * 8 * Real.sqrt x)) * ((M : ℝ) * r ^ M)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul
      ((2 * Real.pi)⁻¹ * (C₀ * I₀ * 8 * Real.sqrt x))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hseq_tend
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  have hpt : ∀ t : ℝ, ‖psi1Integrand x ((a : ℂ) + (t : ℂ) * I)‖ ≤
      C₀ * (Real.log (2 * (M : ℝ) + 5) + 1) * x ^ (a + 1) *
        ((1 + Real.log (1 + |t|)) / (1 + t ^ 2)) :=
    fun t ↦ norm_psi1Integrand_left_le hx hC₀_pos hC₀ hM t
  have hint_norm : ‖∫ t : ℝ, psi1Integrand x ((a : ℂ) + (t : ℂ) * I)‖ ≤
      C₀ * (Real.log (2 * (M : ℝ) + 5) + 1) * x ^ (a + 1) * I₀ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine (MeasureTheory.integral_mono (integrable_psi1Integrand_left hx hM).norm
      (integrable_one_add_log_div_one_add_sq.const_mul _) hpt).trans_eq ?_
    rw [MeasureTheory.integral_const_mul]
  have hlog_le : Real.log (2 * (M : ℝ) + 5) + 1 ≤ 8 * (M : ℝ) := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h1 : Real.log (2 * (M : ℝ) + 5) ≤ 2 * (M : ℝ) + 4 :=
      Real.log_le_sub_one_of_pos (by linarith) |>.trans (by linarith)
    linarith
  have hpow_eq : x ^ (a + 1) = Real.sqrt x * r ^ M := by
    have ha1 : a + 1 = 1 / 2 + (-2 : ℝ) * (M : ℝ) := by dsimp only [a]; ring
    rw [ha1, Real.rpow_add hx_pos, Real.sqrt_eq_rpow, Real.rpow_mul hx_pos.le,
      Real.rpow_natCast]
  have hpref : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hpref]
  have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ) + 5) + 1 := by
    have : 0 ≤ Real.log (2 * (M : ℝ) + 5) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
    linarith
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, psi1Integrand x ((a : ℂ) + (t : ℂ) * I)‖
      ≤ (2 * Real.pi)⁻¹ * (C₀ * (Real.log (2 * (M : ℝ) + 5) + 1) * x ^ (a + 1) * I₀) := by
        gcongr
    _ ≤ (2 * Real.pi)⁻¹ * (C₀ * (8 * (M : ℝ)) * (Real.sqrt x * r ^ M) * I₀) := by
        rw [← hpow_eq]; gcongr
    _ = ((2 * Real.pi)⁻¹ * (C₀ * I₀ * 8 * Real.sqrt x)) * ((M : ℝ) * r ^ M) := by ring

private lemma tendsto_trivial_zero_sum {x : ℝ} (hx : 1 < x) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M,
        ((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
          (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ))))
      atTop (𝓝 (((1 / 2 * Real.log ((x + 1) / (x - 1)) +
        x / 2 * Real.log (1 - x⁻¹ ^ 2) : ℝ) : ℂ))) := by
  have hx_pos : 0 < x := by linarith
  have hxinv_lt : |x⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hx_pos)]
    exact inv_lt_one_of_one_lt₀ hx
  have hneg_lt : |-x⁻¹| < 1 := by simpa [abs_neg] using hxinv_lt
  have hsq_lt : |x⁻¹ ^ 2| < 1 := by
    rw [abs_of_pos (sq_pos_of_pos (inv_pos.mpr hx_pos)), sq_lt_one_iff_abs_lt_one]
    exact hxinv_lt
  have hpos_sum := Real.hasSum_pow_div_log_of_abs_lt_one hxinv_lt
  have hneg_sum := Real.hasSum_pow_div_log_of_abs_lt_one hneg_lt
  have hodd_sum : Tendsto (fun M : ℕ ↦
      ∑ k ∈ Finset.range M, (x⁻¹) ^ (2 * k + 1) / ((2 * (k : ℝ)) + 1))
      atTop (𝓝 (1 / 2 * Real.log ((x + 1) / (x - 1)))) := by
    have hdiff := ((hpos_sum.sub hneg_sum).div_const 2).tendsto_sum_nat
    have hmul2 : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have hcomp := hdiff.comp hmul2
    have hlim_eq : (-Real.log (1 - x⁻¹) - -Real.log (1 - -x⁻¹)) / 2 =
        1 / 2 * Real.log ((x + 1) / (x - 1)) := by
      have h1 : 1 + x⁻¹ = (x + 1) / x := by field_simp [hx_pos.ne']
      have h2 : 1 - x⁻¹ = (x - 1) / x := by field_simp [hx_pos.ne']
      have hdiv : (1 + x⁻¹) / (1 - x⁻¹) = (x + 1) / (x - 1) := by
        rw [h1, h2]; field_simp [hx_pos.ne', (sub_pos.mpr hx).ne']
      have h1m : 0 < 1 - x⁻¹ :=
        sub_pos.mpr (by rw [abs_of_pos (inv_pos.mpr hx_pos)] at hxinv_lt; linarith)
      rw [sub_neg_eq_add, sub_neg_eq_add, add_comm (-Real.log (1 - x⁻¹)), ← sub_eq_add_neg,
        ← Real.log_div (by positivity) h1m.ne', hdiv]
      ring
    rw [hlim_eq] at hcomp
    refine hcomp.congr fun M ↦ ?_
    dsimp only [Function.comp_def]
    induction M with
    | zero => simp
    | @succ m ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      have heven : ((-x⁻¹) ^ (2 * m + 1 + 1)) = (x⁻¹) ^ (2 * m + 1 + 1) := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, neg_sq, ← pow_mul]
      have hodd : ((-x⁻¹) ^ (2 * m + 1)) = -((x⁻¹) ^ (2 * m + 1)) := by
        rw [Odd.neg_pow ⟨m, rfl⟩]
      rw [heven, hodd]
      push_cast; ring
  have heven_sum : Tendsto (fun M : ℕ ↦
      ∑ k ∈ Finset.range M, (x / 2) * ((x⁻¹ ^ 2) ^ (k + 1) / ((k : ℝ) + 1)))
      atTop (𝓝 (-(x / 2 * Real.log (1 - x⁻¹ ^ 2)))) := by
    have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one hsq_lt).tendsto_sum_nat.const_mul (x / 2)
    rw [show (x / 2) * (-Real.log (1 - x⁻¹ ^ 2)) = -(x / 2 * Real.log (1 - x⁻¹ ^ 2)) by ring]
      at h1
    refine h1.congr fun M ↦ ?_
    rw [Finset.mul_sum]
  have hreal_tend := hodd_sum.sub heven_sum
  have hreal_eq : 1 / 2 * Real.log ((x + 1) / (x - 1)) - -(x / 2 * Real.log (1 - x⁻¹ ^ 2)) =
      1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2) := by ring
  rw [hreal_eq] at hreal_tend
  have hcomplex := (Complex.continuous_ofReal.tendsto _).comp hreal_tend
  refine hcomplex.congr fun M ↦ ?_
  dsimp only [Function.comp_def]
  rw [← Finset.sum_sub_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : (2 * (k : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1).ne'
  have hk2 : (2 * (k : ℂ) + 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 2).ne'
  have hcpow_real : (x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) =
      (((x⁻¹) ^ (2 * k + 1) : ℝ) : ℂ) := by
    rw [Complex.cpow_neg, Complex.cpow_natCast, ← inv_pow, ← Complex.ofReal_inv,
      ← Complex.ofReal_pow]
  rw [hcpow_real]
  push_cast
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  set u : ℂ := (x : ℂ)⁻¹ ^ (2 * k + 1)
  have hu2 : ((x : ℂ)⁻¹ ^ 2) ^ (k + 1) = u * (x : ℂ)⁻¹ := by
    dsimp only [u]
    rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]
  have hcancel : (x : ℂ) / 2 * ((u * (x : ℂ)⁻¹) / ((k : ℂ) + 1)) =
      u / (2 * (k : ℂ) + 2) := by
    have hk_ne : (k : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
    field_simp [hx_ne, hk_ne]
  rw [hu2, hcancel]
  change u / (2 * (k : ℂ) + 1) - u / (2 * (k : ℂ) + 2) =
    u / ((2 * (k : ℂ) + 1) * (2 * (k : ℂ) + 2))
  field_simp [hk1, hk2]
  ring

/-- **Ingham's exact integrated explicit formula for `ψ₁(x) = ∫ t in 0..x, ψ(t)`**:
for every `x > 1`,
$$\int_0^x \psi(t)\,dt = \frac{x^2}{2} - \mathrm{Re}\sum_{\rho} \frac{x^{\rho + 1}}{\rho(\rho + 1)}
  - x \log(2\pi) + \mathrm{Re}\frac{\zeta'}{\zeta}(-1)
  - \left(\frac{1}{2}\log\frac{x + 1}{x - 1} + \frac{x}{2}\log(1 - x^{-2})\right).$$ -/
theorem integral_psi_eq_explicit_formula {x : ℝ} (hx : 1 < x) :
    ∫ t in (0 : ℝ)..x, Chebyshev.psi t =
      x ^ 2 / 2 -
        (∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
        x * Real.log (2 * Real.pi) +
        (logDeriv riemannZeta (-1)).re -
        (1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2)) := by
  have hlhs_tend : Tendsto (fun M : ℕ ↦
      ((∫ t in (0 : ℝ)..x, Chebyshev.psi t : ℝ) : ℂ) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, psi1Integrand x ((-(2 * (M : ℝ) + 1 / 2) : ℝ) + (t : ℂ) * I))
      atTop (𝓝 ((∫ t in (0 : ℝ)..x, Chebyshev.psi t : ℝ) : ℂ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_left_vertical_integral_zero hx)
  have hrhs_tend : Tendsto (fun M : ℕ ↦
      (x : ℂ) ^ 2 / 2 - (x : ℂ) * (Real.log (2 * Real.pi) : ℂ) + logDeriv riemannZeta (-1) -
        ∑ k ∈ Finset.range M,
          ((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
            (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ))) -
        ∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))
      atTop (𝓝 ((x : ℂ) ^ 2 / 2 - (x : ℂ) * (Real.log (2 * Real.pi) : ℂ) +
        logDeriv riemannZeta (-1) -
        (((1 / 2 * Real.log ((x + 1) / (x - 1)) +
          x / 2 * Real.log (1 - x⁻¹ ^ 2) : ℝ) : ℂ)) -
        ∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))) :=
    (tendsto_const_nhds.sub (tendsto_trivial_zero_sum hx)).sub tendsto_const_nhds
  have hev : ∀ᶠ M : ℕ in atTop,
      ((∫ t in (0 : ℝ)..x, Chebyshev.psi t : ℝ) : ℂ) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ, psi1Integrand x ((-(2 * (M : ℝ) + 1 / 2) : ℝ) + (t : ℂ) * I) =
        (x : ℂ) ^ 2 / 2 - (x : ℂ) * (Real.log (2 * Real.pi) : ℂ) + logDeriv riemannZeta (-1) -
          ∑ k ∈ Finset.range M,
            ((x : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) /
              (((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ))) -
          ∑' i : Complex.ZetaZeroIdx,
            ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact fixed_M_explicit_identity hx hM
  have hc_eq := tendsto_nhds_unique (hlhs_tend.congr' hev) hrhs_tend
  have hre := congrArg Complex.re hc_eq
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  linarith

end PaperLib.LSeries
