module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaPartialFraction

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PoissonStechkin
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroCountBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic

/-!
# Explicit Stechkin–`Rat2` Zero-Free Region for `riemannZeta`

This module establishes the explicit zero-free region
$$1 - \beta \ge \frac{1}{7.46 \log |\gamma| - 10}$$
for every nontrivial zero $\rho = \beta + i\gamma$ of `riemannZeta` with $|\gamma| \ge 2000$.

## Proof architecture

1. **Poisson–Stechkin kernel** (`PoissonStechkin`): `stechkin_g2_pair` bounds the symmetric
   critical-strip pair contribution of `g2` at `σ₁' = σ₁ + δ` by that at `σ = σ₀ + δ`.
2. **`Rat2` Dirichlet series & Hadamard identity**: for
   $G_\delta(s) = \mathrm{Re}\!\left(-\frac{\zeta'}{\zeta}(s)
     + \delta\left(\frac{\zeta'}{\zeta}\right)'(s)\right)$,
   termwise differentiation of `LSeries_vonMangoldt` produces nonnegative coefficients
   $\Lambda(n)(1 + \delta \log n)(n^{-\sigma} - \kappa n^{-\sigma_1'}) \ge 0$, while
   `ZetaPartialFraction` and the digamma shift $\psi(s/2)/2 + 1/s = \psi(s/2+1)/2$ give the
   exact zero sum in terms of `g2`.
3. **Trigonometric polynomial**: combining $G_\delta(\sigma + i k \gamma) - \kappa
   G_\delta(\sigma_1' + i k \gamma)$ for $k = 0, \dots, 4$ with
   $(1 + 1.58\cos\theta + 0.66\cos 2\theta)^2 \ge 0$ and $\varepsilon = 0.005\eta$,
   $\delta = 5.15\eta$ ($\eta = 1 - \beta < 0.025$) yields `zeroFreeRegion_rosserSchoenfeld`.
-/

@[expose] public section

open Complex Real Filter Metric Set Topology ComplexConjugate
open ArithmeticFunction (vonMangoldt)
open scoped BigOperators

namespace Nat.ExplicitPrimeAbundancy

/-! ### Part 1: `Rat2` Dirichlet Series, Hadamard Identity, and Digamma/Trigamma Estimates -/

/-- The derivative-augmented logarithmic derivative of `riemannZeta`:
$G_\delta(s) = \mathrm{Re}\!\left(-\frac{\zeta'}{\zeta}(s)
  + \delta\left(\frac{\zeta'}{\zeta}\right)'(s)\right)$. -/
noncomputable def rat2Zeta (δ : ℝ) (s : ℂ) : ℝ :=
  -(logDeriv riemannZeta s).re + δ * (deriv (logDeriv riemannZeta) s).re

private lemma abscissa_vonMangoldt_le_one :
    LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (vonMangoldt k : ℂ)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hx)

private lemma rat2Zeta_eq_tsum {σ t δ : ℝ} (hσ : 1 < σ) :
    rat2Zeta δ ((σ : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, if n = 0 then 0 else
        vonMangoldt n * (1 + δ * Real.log n) * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hsre : 1 < s.re := by simp [s, hσ]
  have habs : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (vonMangoldt k : ℂ)) < s.re :=
    abscissa_vonMangoldt_le_one.trans_lt (by exact_mod_cast hsre)
  have hL1 : -(logDeriv riemannZeta s) = LSeries (fun k ↦ (vonMangoldt k : ℂ)) s := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hsre,
      logDeriv_apply, neg_div]
  have hL2 : deriv (logDeriv riemannZeta) s =
      LSeries (LSeries.logMul (fun k ↦ (vonMangoldt k : ℂ))) s := by
    have hev : (fun z : ℂ ↦ -(logDeriv riemannZeta z)) =ᶠ[𝓝 s]
        LSeries (fun k ↦ (vonMangoldt k : ℂ)) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsre] with z hz
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz,
        logDeriv_apply, neg_div]
    have hd := hev.deriv_eq
    rw [deriv.fun_neg, LSeries_deriv habs] at hd
    exact neg_inj.mp hd
  have hsum1 : LSeriesSummable (fun k ↦ (vonMangoldt k : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hsre
  have hsum2 : LSeriesSummable (LSeries.logMul (fun k ↦ (vonMangoldt k : ℂ))) s :=
    LSeriesSummable_logMul_of_lt_re habs
  have hre1 : -(logDeriv riemannZeta s).re =
      ∑' n : ℕ, (LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) s n).re := by
    rw [← Complex.neg_re, hL1, LSeries]
    exact Complex.reCLM.map_tsum hsum1
  have hre2 : (deriv (logDeriv riemannZeta) s).re =
      ∑' n : ℕ, (LSeries.term (LSeries.logMul (fun k ↦ (vonMangoldt k : ℂ))) s n).re := by
    rw [hL2, LSeries]
    exact Complex.reCLM.map_tsum hsum2
  have hs1 : Summable (fun n ↦ (LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) s n).re) :=
    Complex.reCLM.summable hsum1
  have hs2 : Summable
      (fun n ↦ (LSeries.term (LSeries.logMul (fun k ↦ (vonMangoldt k : ℂ))) s n).re) :=
    Complex.reCLM.summable hsum2
  rw [rat2Zeta, hre1, hre2, ← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left δ)]
  congr 1; funext n
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · simp only [hn, ↓reduceIte]
    rw [re_term_vonMangoldt_eq hn]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hterm2 : (LSeries.term (LSeries.logMul (fun k ↦ (vonMangoldt k : ℂ))) s n).re =
        Real.log n * (LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) s n).re := by
      have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hnpos.le]
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, LSeries.logMul,
        mul_div_assoc, Complex.mul_re, hlog, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hterm2, re_term_vonMangoldt_eq hn]
    ring

private lemma summable_rat2_dirichlet {σ δ : ℝ} (hσ : 1 < σ) (hδ : 0 ≤ δ) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else
      vonMangoldt n * (1 + δ * Real.log n) * (n : ℝ) ^ (-σ)) := by
  have hsre : 1 < ((σ : ℂ)).re := by simpa using hσ
  have habs : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (vonMangoldt k : ℂ)) < ((σ : ℂ)).re :=
    abscissa_vonMangoldt_le_one.trans_lt (by exact_mod_cast hsre)
  have h1 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hsre).norm
  have h2 := (LSeriesSummable_logMul_of_lt_re habs).norm.mul_left δ
  refine (h1.add h2).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · split_ifs
    · exact le_rfl
    · have : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (by positivity)
  · split_ifs with hn
    · exact _root_.add_nonneg (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hre1 : ‖LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) (σ : ℂ) n‖ =
          vonMangoldt n * (n : ℝ) ^ (-σ) := by
        rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos hnpos]
        simp [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]
      have hre2 : ‖LSeries.term (LSeries.logMul (fun k ↦ (vonMangoldt k : ℂ))) (σ : ℂ) n‖ =
          Real.log n * (vonMangoldt n * (n : ℝ) ^ (-σ)) := by
        have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
        have hre1' : ‖(vonMangoldt n : ℂ) / (n : ℂ) ^ (σ : ℂ)‖ =
            vonMangoldt n * (n : ℝ) ^ (-σ) := by
          rwa [LSeries.term_of_ne_zero hn] at hre1
        rw [LSeries.term_of_ne_zero hn, LSeries.logMul, mul_div_assoc, norm_mul, hlog,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n), hre1']
      rw [hre1, hre2]; ring_nf; exact le_rfl

private noncomputable abbrev zetaZeroMult (ρ : ℂ) : ℕ :=
  (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat

private lemma deriv_logDeriv_riemannZeta_eq {s : ℂ} (hs : 1 < s.re) :
    deriv (logDeriv riemannZeta) s =
      ((s - 1) ^ 2)⁻¹ - deriv Complex.digamma (s / 2 + 1) / 4 -
        ∑' ρ : zetaZeroSupport, (zetaZeroMult (ρ : ℂ) : ℂ) / (s - (ρ : ℂ)) ^ 2 := by
  have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; simp at hs
  have hxi : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
    TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re hs.le
  have hev : logDeriv riemannZeta =ᶠ[𝓝 s] fun z : ℂ ↦
      -((z - 1)⁻¹) - Complex.digamma (z / 2 + 1) / 2 + (Real.log Real.pi : ℂ) / 2 +
        logDeriv TauCeti.LFunctions.zetaEntireCompletion z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have hz0 : 0 < z.re := by linarith
    have hz1 : z ≠ 1 := fun h ↦ by rw [h] at hz; simp at hz
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re hz.le
    have hξz : TauCeti.LFunctions.zetaEntireCompletion z ≠ 0 :=
      TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re hz.le
    rw [logDeriv_riemannZeta_eq_of_re_pos hz0 hz1 hζ, ← logDeriv_zetaEntireCompletion_eq hξz]
    have hshift : Complex.digamma (z / 2 + 1) = Complex.digamma (z / 2) + (z / 2)⁻¹ := by
      rw [Complex.digamma_apply_add_one]
      intro m hm
      have := congrArg Complex.re hm; simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hshift, inv_div]
    ring
  rw [hev.deriv_eq]
  have hd1 : HasDerivAt (fun z : ℂ ↦ -((z - 1)⁻¹)) (((s - 1) ^ 2)⁻¹) s := by
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    exact (((hasDerivAt_id' s).sub_const 1).inv hsub).neg.congr_deriv (by ring)
  have hd_dig_at : DifferentiableAt ℂ Complex.digamma (s / 2 + 1) :=
    (Complex.analyticOnNhd_digamma_re_pos _ (by simp; linarith)).differentiableAt
  have hd2 : HasDerivAt (fun z : ℂ ↦ Complex.digamma (z / 2 + 1) / 2)
      (deriv Complex.digamma (s / 2 + 1) / 4) s := by
    have hlin : HasDerivAt (fun z : ℂ ↦ z / 2 + 1) (1 / 2 : ℂ) s := by
      simpa using ((hasDerivAt_id' s).div_const (2 : ℂ)).add_const (1 : ℂ)
    exact ((hd_dig_at.hasDerivAt.comp s hlin).div_const (2 : ℂ)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun z : ℂ ↦ logDeriv TauCeti.LFunctions.zetaEntireCompletion z)
      (deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) s) s := by
    have hana := TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt s
    exact (hana.deriv.div hana hxi).differentiableAt.hasDerivAt
  have hd_all : HasDerivAt (fun z : ℂ ↦
        -((z - 1)⁻¹) - Complex.digamma (z / 2 + 1) / 2 + (Real.log Real.pi : ℂ) / 2 +
          logDeriv TauCeti.LFunctions.zetaEntireCompletion z)
      (((s - 1) ^ 2)⁻¹ - deriv Complex.digamma (s / 2 + 1) / 4 +
        deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) s) s :=
    (((hd1.sub hd2).add_const ((Real.log Real.pi : ℂ) / 2)).add hd3).congr_deriv (by ring)
  rw [hd_all.deriv, deriv_logDeriv_zetaEntireCompletion_eq hxi]
  ring

private lemma summable_zetaZeroMult_mul_g2 {σ t δ : ℝ} (hσ : 1 < σ) :
    Summable (fun ρ : zetaZeroSupport ↦
      (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hsre : 1 < s.re := by simp [s, hσ]
  have h1 := summable_zetaZeroMult_mul_re_inv_sub hsre
  have h2 := (Complex.reCLM.summable (summable_zetaZeroMult_div_sub_sq (w := s))).mul_left δ
  refine (h1.add h2).congr fun ρ ↦ ?_
  have hρ := Set.mem_Ioo.mp
    (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
      (mem_zetaZeroSupport_iff.mp ρ.property))
  have ha : 0 < σ - (ρ : ℂ).re := by linarith
  have hsρ : s - (ρ : ℂ) = ((σ - (ρ : ℂ).re : ℝ) : ℂ) + ((t - (ρ : ℂ).im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [s]
  have hg := re_inv_add_delta_inv_sq_eq_g2 (u := t - (ρ : ℂ).im) (δ := δ) ha
  rw [← hsρ] at hg
  simp only [Complex.reCLM_apply, div_eq_mul_inv, add_re, mul_re, natCast_re, natCast_im,
    zero_mul, sub_zero, ofReal_re, ofReal_im] at hg ⊢
  rw [← hg]
  ring

private lemma rat2Zeta_hadamard {σ t δ : ℝ} (hσ : 1 < σ) :
    rat2Zeta δ ((σ : ℂ) + (t : ℂ) * I) =
      g2 (σ - 1) t δ +
        ((Complex.digamma (((σ : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 2 - Real.log Real.pi / 2 -
          δ * (deriv Complex.digamma (((σ : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 4) -
        ∑' ρ : zetaZeroSupport,
          (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hsre : 1 < s.re := by simp [s, hσ]
  have h1 := neg_re_logDeriv_riemannZeta_eq hsre
  have hshift : (Complex.digamma (s / 2 + 1)).re / 2 =
      (Complex.digamma (s / 2)).re / 2 + (s⁻¹).re := by
    have h := Complex.digamma_apply_add_one (s / 2) fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2s : ((s / 2)⁻¹).re = 2 * (s⁻¹).re := by rw [inv_div, div_eq_mul_inv]; simp
    rw [h, add_re, h2s]
    ring
  have h2 := congrArg Complex.re (deriv_logDeriv_riemannZeta_eq hsre)
  simp only [sub_re, div_ofNat_re] at h2
  have hmap2 := Complex.reCLM.map_tsum (summable_zetaZeroMult_div_sub_sq (w := s))
  simp only [Complex.reCLM_apply] at hmap2
  rw [hmap2] at h2
  have hpole : (((s - 1)⁻¹).re + δ * (((s - 1) ^ 2)⁻¹).re) = g2 (σ - 1) t δ := by
    have hs1 : s - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I := by apply Complex.ext <;> simp [s]
    have hg := re_inv_add_delta_inv_sq_eq_g2 (a := σ - 1) (u := t) (δ := δ) (by linarith)
    rw [← hs1] at hg
    simpa [add_re, mul_re] using hg
  have hsum_eq : (∑' ρ : zetaZeroSupport, (zetaZeroMult (ρ : ℂ) : ℝ) * ((s - (ρ : ℂ))⁻¹).re) +
      δ * ∑' ρ : zetaZeroSupport, ((zetaZeroMult (ρ : ℂ) : ℂ) / (s - (ρ : ℂ)) ^ 2).re =
      ∑' ρ : zetaZeroSupport,
        (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ := by
    have hs2 : Summable
        (fun ρ : zetaZeroSupport ↦ ((zetaZeroMult (ρ : ℂ) : ℂ) / (s - (ρ : ℂ)) ^ 2).re) :=
      Complex.reCLM.summable (summable_zetaZeroMult_div_sub_sq (w := s))
    rw [← tsum_mul_left, ← (summable_zetaZeroMult_mul_re_inv_sub hsre).tsum_add (hs2.mul_left δ)]
    congr 1; funext ρ
    have hρ := Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
    have hsρ : s - (ρ : ℂ) = ((σ - (ρ : ℂ).re : ℝ) : ℂ) + ((t - (ρ : ℂ).im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s]
    have hg := re_inv_add_delta_inv_sq_eq_g2 (a := σ - (ρ : ℂ).re) (u := t - (ρ : ℂ).im)
      (δ := δ) (by linarith)
    rw [← hsρ] at hg
    simp only [div_eq_mul_inv, add_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
      ofReal_re, ofReal_im] at hg ⊢
    rw [← hg]; ring
  rw [rat2Zeta, h1, h2]
  linarith

private noncomputable def critReflEquiv : zetaZeroSupport ≃ zetaZeroSupport where
  toFun ρ := ⟨1 - conj (ρ : ℂ), by
    rw [mem_zetaZeroSupport_iff, TauCeti.LFunctions.zetaEntireCompletion_one_sub,
      TauCeti.LFunctions.zetaEntireCompletion_conj, mem_zetaZeroSupport_iff.mp ρ.property,
      _root_.map_zero]⟩
  invFun ρ := ⟨1 - conj (ρ : ℂ), by
    rw [mem_zetaZeroSupport_iff, TauCeti.LFunctions.zetaEntireCompletion_one_sub,
      TauCeti.LFunctions.zetaEntireCompletion_conj, mem_zetaZeroSupport_iff.mp ρ.property,
      _root_.map_zero]⟩
  left_inv ρ := Subtype.ext (by simp)
  right_inv ρ := Subtype.ext (by simp)

private lemma zetaZeroMult_critRefl (ρ : zetaZeroSupport) :
    zetaZeroMult (critReflEquiv ρ) = zetaZeroMult (ρ : ℂ) := by
  have h1 :=
    TauCeti.LFunctions.riemannZetaData_hasFunctionalEquation.divisor_entireCompletion_one_sub
      TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation (conj (ρ : ℂ))
  have h2 :=
    TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation.divisor_dual_entireCompletion_conj
      (ρ : ℂ)
  rw [TauCeti.LFunctions.riemannZetaData_dual,
    TauCeti.LFunctions.riemannZetaData_entireCompletion] at h1 h2
  exact congrArg Int.toNat (h1.trans h2)

private lemma rat2_zeroSum_stechkin_nonneg {σ₀ δ t : ℝ} (hσ₀ : 1 < σ₀) (hδ : 0 < δ) :
    let σ := σ₀ + δ
    let σ₁' := (1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ
    let κ := 1 / Real.sqrt 5
    0 ≤ (∑' ρ : zetaZeroSupport,
          (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ) -
        κ * ∑' ρ : zetaZeroSupport,
          (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ₁' - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ := by
  intro σ σ₁' κ
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hσ₁' : 1 < σ₁' := by
    dsimp [σ₁']
    have : 1 < Real.sqrt (1 + 4 * σ₀ ^ 2) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  let F : zetaZeroSupport → ℝ := fun ρ ↦
    (zetaZeroMult (ρ : ℂ) : ℝ) * (g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ -
      κ * g2 (σ₁' - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ)
  have hsumF : Summable F := by
    have h1 := summable_zetaZeroMult_mul_g2 (t := t) (δ := δ) hσ
    have h2 := (summable_zetaZeroMult_mul_g2 (t := t) (δ := δ) hσ₁').mul_left κ
    exact (h1.sub h2).congr fun ρ ↦ by dsimp [F]; ring
  have hF_eq : (∑' ρ : zetaZeroSupport,
        (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ) -
      κ * ∑' ρ : zetaZeroSupport,
        (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ₁' - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ =
      (1 / 2 : ℝ) * ∑' ρ : zetaZeroSupport, (F ρ + F (critReflEquiv ρ)) := by
    have h1 := summable_zetaZeroMult_mul_g2 (t := t) (δ := δ) hσ
    have h2 := (summable_zetaZeroMult_mul_g2 (t := t) (δ := δ) hσ₁').mul_left κ
    rw [← tsum_mul_left, ← h1.tsum_sub h2]
    have hcongr : ∑' ρ : zetaZeroSupport,
          ((zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ -
            κ * ((zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ₁' - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ)) =
        ∑' ρ : zetaZeroSupport, F ρ := by
      congr 1; funext ρ; dsimp [F]; ring
    rw [hcongr]
    have hsum_ref : Summable (fun ρ : zetaZeroSupport ↦ F (critReflEquiv ρ)) :=
      hsumF.comp_injective critReflEquiv.injective
    rw [hsumF.tsum_add hsum_ref, critReflEquiv.tsum_eq F]
    ring
  rw [hF_eq]
  refine mul_nonneg (by norm_num) (tsum_nonneg fun ρ ↦ ?_)
  have hρ := Set.mem_Ioo.mp
    (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
      (mem_zetaZeroSupport_iff.mp ρ.property))
  have hpair := stechkin_g2_pair (u := t - (ρ : ℂ).im) hσ₀ hδ hρ.1 hρ.2
  have hre_ref : (critReflEquiv ρ : ℂ).re = 1 - (ρ : ℂ).re := by simp [critReflEquiv]
  have him_ref : (critReflEquiv ρ : ℂ).im = (ρ : ℂ).im := by simp [critReflEquiv]
  dsimp [F]
  rw [zetaZeroMult_critRefl, hre_ref, him_ref]
  have hrew1 : σ - (1 - (ρ : ℂ).re) = σ₀ + δ - 1 + (ρ : ℂ).re := by dsimp [σ]; ring
  have hrew2 : σ₁' - (1 - (ρ : ℂ).re) =
      (1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ - 1 + (ρ : ℂ).re := by dsimp [σ₁']; ring
  rw [hrew1, hrew2]
  have hdiff : (zetaZeroMult (ρ : ℂ) : ℝ) *
        (g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ - κ * g2 (σ₁' - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ) +
      (zetaZeroMult (ρ : ℂ) : ℝ) *
        (g2 (σ₀ + δ - 1 + (ρ : ℂ).re) (t - (ρ : ℂ).im) δ -
          κ * g2 ((1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ - 1 + (ρ : ℂ).re)
            (t - (ρ : ℂ).im) δ) =
      (zetaZeroMult (ρ : ℂ) : ℝ) *
        ((g2 (σ₀ + δ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ +
            g2 (σ₀ + δ - 1 + (ρ : ℂ).re) (t - (ρ : ℂ).im) δ) -
          κ * (g2 ((1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ +
            g2 ((1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ - 1 + (ρ : ℂ).re)
              (t - (ρ : ℂ).im) δ)) := by
    dsimp [σ, σ₁']; ring
  rw [hdiff]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpair)

private lemma rat2_zeroSum_stechkin_ge_single {σ₀ δ : ℝ} (hσ₀ : 1 < σ₀) (hδ : 0 < δ)
    (ρ₀ : zetaZeroSupport) (hβ_half : (1 / 2 : ℝ) < (ρ₀ : ℂ).re) :
    let σ := σ₀ + δ
    let σ₁' := (1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ
    let κ := 1 / Real.sqrt 5
    g2 (σ - (ρ₀ : ℂ).re) 0 δ + g2 (σ - 1 + (ρ₀ : ℂ).re) 0 δ -
        κ * (g2 (σ₁' - (ρ₀ : ℂ).re) 0 δ + g2 (σ₁' - 1 + (ρ₀ : ℂ).re) 0 δ) ≤
      (∑' ρ : zetaZeroSupport,
          (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ - (ρ : ℂ).re) ((ρ₀ : ℂ).im - (ρ : ℂ).im) δ) -
        κ * ∑' ρ : zetaZeroSupport,
          (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ₁' - (ρ : ℂ).re) ((ρ₀ : ℂ).im - (ρ : ℂ).im) δ := by
  classical
  intro σ σ₁' κ
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hσ₁' : 1 < σ₁' := by
    dsimp [σ₁']
    have : 1 < Real.sqrt (1 + 4 * σ₀ ^ 2) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  set t : ℝ := (ρ₀ : ℂ).im
  let F : zetaZeroSupport → ℝ := fun ρ ↦
    (zetaZeroMult (ρ : ℂ) : ℝ) * (g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ -
      κ * g2 (σ₁' - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ)
  have hsumF : Summable F := by
    have h1 := summable_zetaZeroMult_mul_g2 (t := t) (δ := δ) hσ
    have h2 := (summable_zetaZeroMult_mul_g2 (t := t) (δ := δ) hσ₁').mul_left κ
    exact (h1.sub h2).congr fun ρ ↦ by dsimp [F]; ring
  have hsum_ref : Summable (fun ρ : zetaZeroSupport ↦ F (critReflEquiv ρ)) :=
    hsumF.comp_injective critReflEquiv.injective
  have hpair_nonneg : ∀ ρ : zetaZeroSupport, 0 ≤ F ρ + F (critReflEquiv ρ) := by
    intro ρ
    have hρ := Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
    have hpair := stechkin_g2_pair (u := t - (ρ : ℂ).im) hσ₀ hδ hρ.1 hρ.2
    have hre_ref : (critReflEquiv ρ : ℂ).re = 1 - (ρ : ℂ).re := by simp [critReflEquiv]
    have him_ref : (critReflEquiv ρ : ℂ).im = (ρ : ℂ).im := by simp [critReflEquiv]
    dsimp [F]
    rw [zetaZeroMult_critRefl, hre_ref, him_ref]
    have hdiff : (zetaZeroMult (ρ : ℂ) : ℝ) *
          (g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ -
            κ * g2 (σ₁' - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ) +
        (zetaZeroMult (ρ : ℂ) : ℝ) *
          (g2 (σ - (1 - (ρ : ℂ).re)) (t - (ρ : ℂ).im) δ -
            κ * g2 (σ₁' - (1 - (ρ : ℂ).re)) (t - (ρ : ℂ).im) δ) =
        (zetaZeroMult (ρ : ℂ) : ℝ) *
          ((g2 (σ₀ + δ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ +
              g2 (σ₀ + δ - 1 + (ρ : ℂ).re) (t - (ρ : ℂ).im) δ) -
            κ * (g2 ((1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ +
              g2 ((1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ - 1 + (ρ : ℂ).re)
                (t - (ρ : ℂ).im) δ)) := by
      have h1 : σ - (1 - (ρ : ℂ).re) = σ₀ + δ - 1 + (ρ : ℂ).re := by dsimp [σ]; ring
      have h2 : σ₁' - (1 - (ρ : ℂ).re) =
          (1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ - 1 + (ρ : ℂ).re := by dsimp [σ₁']; ring
      rw [h1, h2]; dsimp [σ, σ₁']; ring
    rw [hdiff]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpair)
  have hne : ρ₀ ≠ critReflEquiv ρ₀ := by
    intro h
    have hre := congrArg (fun ρ : zetaZeroSupport ↦ (ρ : ℂ).re) h
    simp only [critReflEquiv, Equiv.coe_fn_mk, sub_re, one_re, conj_re] at hre
    linarith
  have hsub := (hsumF.add hsum_ref).sum_le_tsum ({ρ₀, critReflEquiv ρ₀} : Finset zetaZeroSupport)
    fun ρ _ ↦ hpair_nonneg ρ
  have hinv : critReflEquiv (critReflEquiv ρ₀) = ρ₀ := critReflEquiv.left_inv ρ₀
  rw [Finset.sum_pair hne, hinv] at hsub
  have hF_eq : (∑' ρ : zetaZeroSupport,
        (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ) -
      κ * ∑' ρ : zetaZeroSupport,
        (zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ₁' - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ =
      (1 / 2 : ℝ) * ∑' ρ : zetaZeroSupport, (F ρ + F (critReflEquiv ρ)) := by
    have h1 := summable_zetaZeroMult_mul_g2 (t := t) (δ := δ) hσ
    have h2 := (summable_zetaZeroMult_mul_g2 (t := t) (δ := δ) hσ₁').mul_left κ
    rw [← tsum_mul_left, ← h1.tsum_sub h2]
    have hcongr : ∑' ρ : zetaZeroSupport,
          ((zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ -
            κ * ((zetaZeroMult (ρ : ℂ) : ℝ) * g2 (σ₁' - (ρ : ℂ).re) (t - (ρ : ℂ).im) δ)) =
        ∑' ρ : zetaZeroSupport, F ρ := by
      congr 1; funext ρ; dsimp [F]; ring
    rw [hcongr, hsumF.tsum_add hsum_ref, critReflEquiv.tsum_eq F]
    ring
  rw [hF_eq]
  have hmult : (1 : ℝ) ≤ (zetaZeroMult (ρ₀ : ℂ) : ℝ) := by
    have hnn : 0 ≤ MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ
        (ρ₀ : ℂ) :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z) (ρ₀ : ℂ)
    have hne : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ
        (ρ₀ : ℂ) ≠ 0 :=
      Function.mem_support.mp ρ₀.property
    have hpos : 0 < zetaZeroMult (ρ₀ : ℂ) := by
      dsimp [zetaZeroMult]
      omega
    exact_mod_cast hpos
  have hval : F ρ₀ + F (critReflEquiv ρ₀) = (zetaZeroMult (ρ₀ : ℂ) : ℝ) *
      (g2 (σ - (ρ₀ : ℂ).re) 0 δ + g2 (σ - 1 + (ρ₀ : ℂ).re) 0 δ -
        κ * (g2 (σ₁' - (ρ₀ : ℂ).re) 0 δ + g2 (σ₁' - 1 + (ρ₀ : ℂ).re) 0 δ)) := by
    have hre_ref : (critReflEquiv ρ₀ : ℂ).re = 1 - (ρ₀ : ℂ).re := by simp [critReflEquiv]
    have him_ref : (critReflEquiv ρ₀ : ℂ).im = t := by simp [critReflEquiv, t]
    dsimp [F]
    rw [zetaZeroMult_critRefl, hre_ref, him_ref, sub_self]
    have h1 : σ - (1 - (ρ₀ : ℂ).re) = σ - 1 + (ρ₀ : ℂ).re := by ring
    have h2 : σ₁' - (1 - (ρ₀ : ℂ).re) = σ₁' - 1 + (ρ₀ : ℂ).re := by ring
    rw [h1, h2]; ring
  have hnn : 0 ≤ g2 (σ - (ρ₀ : ℂ).re) 0 δ + g2 (σ - 1 + (ρ₀ : ℂ).re) 0 δ -
      κ * (g2 (σ₁' - (ρ₀ : ℂ).re) 0 δ + g2 (σ₁' - 1 + (ρ₀ : ℂ).re) 0 δ) := by
    have hρ₀ := Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ₀.property))
    have hst := stechkin_g2_pair (u := 0) hσ₀ hδ hρ₀.1 hρ₀.2
    have h1 : σ - (ρ₀ : ℂ).re = σ₀ + δ - (ρ₀ : ℂ).re := rfl
    have h2 : σ - 1 + (ρ₀ : ℂ).re = σ₀ + δ - 1 + (ρ₀ : ℂ).re := rfl
    have h3 : σ₁' - (ρ₀ : ℂ).re = (1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ - (ρ₀ : ℂ).re := rfl
    have h4 : σ₁' - 1 + (ρ₀ : ℂ).re =
        (1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2 + δ - 1 + (ρ₀ : ℂ).re := rfl
    rw [h1, h2, h3, h4]; linarith
  have hge1 : g2 (σ - (ρ₀ : ℂ).re) 0 δ + g2 (σ - 1 + (ρ₀ : ℂ).re) 0 δ -
      κ * (g2 (σ₁' - (ρ₀ : ℂ).re) 0 δ + g2 (σ₁' - 1 + (ρ₀ : ℂ).re) 0 δ) ≤
      F ρ₀ + F (critReflEquiv ρ₀) := by
    rw [hval]
    exact le_mul_of_one_le_left hnn hmult
  linarith

/-! ### Part 3: Digamma and Trigamma Bounds -/

private lemma norm_deriv_digamma_sub_asymp_le {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    ‖deriv Complex.digamma z - z⁻¹ - (2 * z ^ 2)⁻¹ - (6 * z ^ 3)⁻¹‖ ≤
      1 / (25 * (‖z‖ - 1) ^ 3) := by
  let f : ℂ → ℂ := fun w ↦ Complex.digamma w - Complex.log w + (2 * w)⁻¹ + (12 * w ^ 2)⁻¹
  have hdiff_on : DifferentiableOn ℂ f (closure (Metric.ball z 1)) := by
    rw [closure_ball z one_ne_zero]
    intro w hw
    have hw_dist : ‖w - z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hw_re : 1 / 2 ≤ w.re := by
      have := (Complex.abs_re_le_norm (w - z)).trans hw_dist
      rw [sub_re, abs_le] at this
      linarith
    have hw_pos : 0 < w.re := by linarith
    have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw_pos; simp at hw_pos
    have hdig : DifferentiableAt ℂ Complex.digamma w :=
      (Complex.analyticOnNhd_digamma_re_pos _ hw_pos).differentiableAt
    have hlog : DifferentiableAt ℂ Complex.log w :=
      Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hw_pos))
    have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ (2 * x)⁻¹) w :=
      (differentiableAt_id.const_mul 2).inv (mul_ne_zero two_ne_zero hw0)
    have h2 : DifferentiableAt ℂ (fun x : ℂ ↦ (12 * x ^ 2)⁻¹) w :=
      ((differentiableAt_id.pow 2).const_mul 12).inv
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw0))
    exact (((hdig.sub hlog).add h1).add h2).differentiableWithinAt
  have hznorm : 3 / 2 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hznorm_sub : 0 < ‖z‖ - 1 := by linarith
  have hbd_sph : ∀ w ∈ Metric.sphere z 1, ‖f w‖ ≤ 1 / (25 * (‖z‖ - 1) ^ 3) := by
    intro w hw
    have hw_dist : ‖w - z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hw_re : 0 < w.re := by
      have := (Complex.abs_re_le_norm (w - z)).trans hw_dist.le
      rw [sub_re, abs_le] at this
      linarith
    have hw_norm : ‖z‖ - 1 ≤ ‖w‖ := by
      have h := norm_sub_norm_le z w
      rw [norm_sub_rev] at h
      linarith
    have hst := norm_digamma_sub_asymp_le_of_re_pos hw_re
    refine hst.trans ?_
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hznorm_sub.le hw_norm 3) (by norm_num))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := z) (R := 1) (C := 1 / (25 * (‖z‖ - 1) ^ 3)) one_pos hdiff_on.diffContOnCl hbd_sph
  simp only [div_one] at hcauchy
  have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz; norm_num at hz
  have hzpos : 0 < z.re := by linarith
  have hdig : DifferentiableAt ℂ Complex.digamma z :=
    (Complex.analyticOnNhd_digamma_re_pos _ hzpos).differentiableAt
  have hd_log : HasDerivAt Complex.log z⁻¹ z :=
    Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hzpos))
  have hd_1 : HasDerivAt (fun x : ℂ ↦ (2 * x)⁻¹) (-(2 * z ^ 2)⁻¹) z := by
    refine (((hasDerivAt_id' z).const_mul (2 : ℂ)).inv (mul_ne_zero two_ne_zero hz0)).congr_deriv ?_
    field_simp [hz0]
  have hd_2 : HasDerivAt (fun x : ℂ ↦ (12 * x ^ 2)⁻¹) (-(6 * z ^ 3)⁻¹) z := by
    refine (((hasDerivAt_pow 2 z).const_mul (12 : ℂ)).inv
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0))).congr_deriv ?_
    field_simp [hz0]; ring
  have hdf : deriv f z = deriv Complex.digamma z - z⁻¹ - (2 * z ^ 2)⁻¹ - (6 * z ^ 3)⁻¹ := by
    have hf : HasDerivAt f
        (deriv Complex.digamma z - z⁻¹ + -(2 * z ^ 2)⁻¹ + -(6 * z ^ 3)⁻¹) z :=
      ((hdig.hasDerivAt.sub hd_log).add hd_1).add hd_2
    rw [hf.deriv]; ring
  rwa [hdf] at hcauchy

private lemma re_deriv_digamma_real_bounds {x : ℝ} (hx : 3 / 2 ≤ x) :
    0 ≤ (deriv Complex.digamma (x : ℂ)).re ∧ (deriv Complex.digamma (x : ℂ)).re ≤ 1 := by
  have hshift : deriv Complex.digamma (x : ℂ) =
      deriv Complex.digamma ((x + 1 : ℝ) : ℂ) + ((x : ℂ) ^ 2)⁻¹ := by
    have hev : Complex.digamma =ᶠ[𝓝 (x : ℂ)] fun w : ℂ ↦ Complex.digamma (w + 1) - w⁻¹ := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by simp; linarith : (0 : ℝ) < (x : ℂ).re)] with w hw
      have h := Complex.digamma_apply_add_one w fun n hn ↦ by
        have := congrArg Complex.re hn; simp at this
        change 0 < w.re at hw; linarith [Nat.cast_nonneg (α := ℝ) n]
      linear_combination -h
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ ↦ Complex.digamma (w + 1))
        (deriv Complex.digamma ((x + 1 : ℝ) : ℂ)) (x : ℂ) := by
      have hdig : DifferentiableAt ℂ Complex.digamma ((x : ℂ) + 1) :=
        (Complex.analyticOnNhd_digamma_re_pos _ (by simp; linarith)).differentiableAt
      have hcast : ((x : ℂ) + 1) = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
      have hc := hdig.hasDerivAt.comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).add_const 1)
      rw [mul_one, hcast] at hc
      exact hc
    have hd2 : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-((x : ℂ) ^ 2)⁻¹) (x : ℂ) :=
      (hasDerivAt_inv (Complex.ofReal_ne_zero.mpr (by linarith))).congr_deriv (by ring)
    have hd12 : HasDerivAt (fun w : ℂ ↦ Complex.digamma (w + 1) - w⁻¹)
        (deriv Complex.digamma ((x + 1 : ℝ) : ℂ) - -((x : ℂ) ^ 2)⁻¹) (x : ℂ) := hd1.sub hd2
    rw [hd12.deriv]
    ring
  set y : ℝ := x + 1
  have hy : 5 / 2 ≤ y := by dsimp [y]; linarith
  have hy_norm : ‖(y : ℂ)‖ = y := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hbd := norm_deriv_digamma_sub_asymp_le (z := (y : ℂ)) (by simp; linarith)
  rw [hy_norm] at hbd
  have hre_abs : |(deriv Complex.digamma (y : ℂ)).re - y⁻¹ - (2 * y ^ 2)⁻¹ - (6 * y ^ 3)⁻¹| ≤
      1 / (25 * (y - 1) ^ 3) := by
    have h := (Complex.abs_re_le_norm _).trans hbd
    have hre_eq : (deriv Complex.digamma (y : ℂ) - (y : ℂ)⁻¹ - (2 * (y : ℂ) ^ 2)⁻¹ -
        (6 * (y : ℂ) ^ 3)⁻¹).re =
        (deriv Complex.digamma (y : ℂ)).re - y⁻¹ - (2 * y ^ 2)⁻¹ - (6 * y ^ 3)⁻¹ := by
      have h1 : ((y : ℂ)⁻¹).re = y⁻¹ := by rw [← Complex.ofReal_inv, ofReal_re]
      have h2 : ((2 * (y : ℂ) ^ 2)⁻¹).re = (2 * y ^ 2)⁻¹ := by
        rw [show (2 * (y : ℂ) ^ 2)⁻¹ = (((2 * y ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
      have h3 : ((6 * (y : ℂ) ^ 3)⁻¹).re = (6 * y ^ 3)⁻¹ := by
        rw [show (6 * (y : ℂ) ^ 3)⁻¹ = (((6 * y ^ 3)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
      simp only [sub_re, h1, h2, h3]
    rwa [hre_eq] at h
  have hshift_re : (deriv Complex.digamma (x : ℂ)).re =
      (deriv Complex.digamma (y : ℂ)).re + (x ^ 2)⁻¹ := by
    rw [hshift, add_re,
      show ((x : ℂ) ^ 2)⁻¹ = (((x ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  have hy1 : 3 / 2 ≤ y - 1 := by linarith
  have herr_le : 1 / (25 * (y - 1) ^ 3) ≤ 1 / (25 * (3 / 2) ^ 3) :=
    one_div_le_one_div_of_le (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hy1 3) (by norm_num))
  have hinv_x2 : (x ^ 2)⁻¹ ≤ ((3 / 2 : ℝ) ^ 2)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  have hinv_y : y⁻¹ ≤ (5 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hy
  have hinv_y2 : (2 * y ^ 2)⁻¹ ≤ (2 * (5 / 2 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by norm_num) (by nlinarith)
  have hinv_y3 : (6 * y ^ 3)⁻¹ ≤ (6 * (5 / 2 : ℝ) ^ 3)⁻¹ :=
    inv_anti₀ (by norm_num) (by nlinarith [pow_le_pow_left₀ (by norm_num) hy 3])
  rw [abs_le] at hre_abs
  rw [hshift_re]
  constructor
  · have hx2_pos : 0 < (x ^ 2)⁻¹ := by positivity
    have hinv_ge : 1 / (25 * (y - 1) ^ 3) ≤ y⁻¹ := by
      rw [one_div, inv_le_inv₀ (by positivity) (by linarith)]
      nlinarith [sq_nonneg (y - 1)]
    linarith [hre_abs.1, show (0 : ℝ) ≤ (2 * y ^ 2)⁻¹ by positivity,
      show (0 : ℝ) ≤ (6 * y ^ 3)⁻¹ by positivity]
  · linarith [hre_abs.2]

private lemma norm_deriv_digamma_high_im_le {z : ℂ} (hre : 3 / 2 ≤ z.re) (him : 1000 ≤ |z.im|) :
    ‖deriv Complex.digamma z‖ ≤ 2 / 1000 := by
  have hnorm : 1000 ≤ ‖z‖ := him.trans (Complex.abs_im_le_norm z)
  have hbd := norm_deriv_digamma_sub_asymp_le hre
  have htri : ‖deriv Complex.digamma z‖ ≤
      ‖deriv Complex.digamma z - (z⁻¹ + (2 * z ^ 2)⁻¹ + (6 * z ^ 3)⁻¹)‖ +
        ‖z⁻¹ + (2 * z ^ 2)⁻¹ + (6 * z ^ 3)⁻¹‖ := by
    have h := norm_add_le
      (deriv Complex.digamma z - (z⁻¹ + (2 * z ^ 2)⁻¹ + (6 * z ^ 3)⁻¹))
      (z⁻¹ + (2 * z ^ 2)⁻¹ + (6 * z ^ 3)⁻¹)
    rwa [sub_add_cancel] at h
  have hsub : deriv Complex.digamma z - (z⁻¹ + (2 * z ^ 2)⁻¹ + (6 * z ^ 3)⁻¹) =
      deriv Complex.digamma z - z⁻¹ - (2 * z ^ 2)⁻¹ - (6 * z ^ 3)⁻¹ := by ring
  rw [hsub] at htri
  have h1 : ‖z⁻¹‖ ≤ 1 / 1000 := by
    rw [norm_inv, one_div]; exact inv_anti₀ (by norm_num) hnorm
  have h2 : ‖(2 * z ^ 2)⁻¹‖ ≤ 1 / (2 * 1000 ^ 2) := by
    rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have h3 : ‖(6 * z ^ 3)⁻¹‖ ≤ 1 / (6 * 1000 ^ 3) := by
    rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith [pow_le_pow_left₀ (by norm_num) hnorm 3])
  have h4 : 1 / (25 * (‖z‖ - 1) ^ 3) ≤ 1 / (25 * 999 ^ 3) :=
    one_div_le_one_div_of_le (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) 3) (by norm_num))
  have hmain : ‖z⁻¹ + (2 * z ^ 2)⁻¹ + (6 * z ^ 3)⁻¹‖ ≤
      ‖z⁻¹‖ + ‖(2 * z ^ 2)⁻¹‖ + ‖(6 * z ^ 3)⁻¹‖ :=
    (norm_add_le _ _).trans (_root_.add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma log_pi_gt : 1.056 < Real.log Real.pi := by
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have h2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hhalf : 1.57 < Real.pi / 2 := by linarith
  have hlog_half : 1 - (1.57 : ℝ)⁻¹ ≤ Real.log (Real.pi / 2) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1.57)
    exact h1.trans (Real.log_le_log (by norm_num) hhalf.le)
  have hsplit : Real.log Real.pi = Real.log 2 + Real.log (Real.pi / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  rw [hsplit]
  norm_num at hlog_half
  linarith

private lemma rat2_high_t_diff_le {σ σ₁' δ t : ℝ} (hσ1 : 1 ≤ σ) (hσ_le : σ ≤ 1.13)
    (hσ1p_ge : 1.618 ≤ σ₁') (hσ1p_le : σ₁' ≤ 1.75) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 0.13)
    (ht : 2000 ≤ |t|) :
    let κ := 1 / Real.sqrt 5
    (g2 (σ - 1) t δ +
        ((Complex.digamma (((σ : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 2 - Real.log Real.pi / 2 -
          δ * (deriv Complex.digamma (((σ : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 4)) -
      κ * (g2 (σ₁' - 1) t δ +
        ((Complex.digamma (((σ₁' : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 2 - Real.log Real.pi / 2 -
          δ * (deriv Complex.digamma (((σ₁' : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 4)) ≤
      ((1 - κ) / 2) * Real.log (|t| / (2 * Real.pi)) + 0.002 := by
  intro κ
  set z : ℂ := ((σ : ℂ) + (t : ℂ) * I) / 2 + 1
  set z₁ : ℂ := ((σ₁' : ℂ) + (t : ℂ) * I) / 2 + 1
  have hz_re : 3 / 2 ≤ z.re := by simp [z]; linarith
  have hz₁_re : 3 / 2 ≤ z₁.re := by simp [z₁]; linarith
  have hz_im : 1000 ≤ |z.im| := by
    have : z.im = t / 2 := by simp [z]
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hz₁_im : 1000 ≤ |z₁.im| := by
    have : z₁.im = t / 2 := by simp [z₁]
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hz_norm_ge : |t| / 2 ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    have him : z.im = t / 2 := by simp [z]
    rw [him, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  have hz₁_norm_ge : |t| / 2 ≤ ‖z₁‖ := by
    have h := Complex.abs_im_le_norm z₁
    have him : z₁.im = t / 2 := by simp [z₁]
    rw [him, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  have hdig_ub : (Complex.digamma z).re ≤ Real.log (|t| / 2) + 0.001 := by
    have h1 := re_digamma_le_log_norm_of_half_le_re (s := z) (by linarith) (by linarith)
    have hnorm_le : ‖z‖ ≤ (|t| / 2) * (1 + 0.001) := by
      have hre_val : z.re = σ / 2 + 1 := by simp [z]
      have him_val : z.im = t / 2 := by simp [z]
      have hsq : ‖z‖ ^ 2 = (σ / 2 + 1) ^ 2 + (t / 2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre_val, him_val]; ring
      have ht_sq : (|t| / 2) ^ 2 = (t / 2) ^ 2 := by rw [div_pow, sq_abs, div_pow]
      have hsq_le : ‖z‖ ^ 2 ≤ ((|t| / 2) * (1 + 0.001)) ^ 2 := by
        rw [hsq, mul_pow, ht_sq]
        have : 1000 ≤ |t| / 2 := by linarith
        nlinarith [sq_abs t]
      nlinarith [norm_nonneg z]
    have hlog_le : Real.log ‖z‖ ≤ Real.log ((|t| / 2) * (1 + 0.001)) :=
      Real.log_le_log (by linarith) hnorm_le
    rw [Real.log_mul (by linarith) (by norm_num)] at hlog_le
    have hlog_sm : Real.log (1 + 0.001 : ℝ) ≤ 0.001 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 0.001)]
    linarith
  have hdig₁_lb : Real.log (|t| / 2) - 0.001 ≤ (Complex.digamma z₁).re := by
    have hst := norm_digamma_sub_asymp_le_of_re_pos (by linarith : 0 < z₁.re)
    have hre_sub := (Complex.abs_re_le_norm _).trans hst
    have hlog_re : (Complex.log z₁).re = Real.log ‖z₁‖ := Complex.log_re z₁
    have hre1 : |((2 * z₁)⁻¹).re| ≤ 1 / (2 * 1000) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_inv, norm_mul, Complex.norm_ofNat, one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    have hre2 : |((12 * z₁ ^ 2)⁻¹).re| ≤ 1 / (12 * 1000 ^ 2) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat, one_div]
      exact inv_anti₀ (by norm_num) (by nlinarith)
    have hre3 : 1 / (25 * ‖z₁‖ ^ 3) ≤ 1 / (25 * 1000 ^ 3) :=
      one_div_le_one_div_of_le (by norm_num)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) 3) (by norm_num))
    have hlog_ge : Real.log (|t| / 2) ≤ Real.log ‖z₁‖ :=
      Real.log_le_log (by linarith) hz₁_norm_ge
    simp only [add_re, sub_re, hlog_re] at hre_sub
    rw [abs_le] at hre_sub hre1 hre2
    linarith
  have htrig1 : |(deriv Complex.digamma z).re| ≤ 2 / 1000 :=
    (Complex.abs_re_le_norm _).trans (norm_deriv_digamma_high_im_le hz_re hz_im)
  have htrig2 : |(deriv Complex.digamma z₁).re| ≤ 2 / 1000 :=
    (Complex.abs_re_le_norm _).trans (norm_deriv_digamma_high_im_le hz₁_re hz₁_im)
  have hg2_bd : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → |g2 a t δ| ≤ 0.0006 := by
    intro a ha0 ha1
    rw [g2_def]
    have ht2 : 2000 ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t]
    have hden : 2000 ^ 2 ≤ a ^ 2 + t ^ 2 := by nlinarith [sq_nonneg a]
    have hden_pos : 0 < a ^ 2 + t ^ 2 := by linarith
    have hden2_pos : 0 < (a ^ 2 + t ^ 2) ^ 2 := sq_pos_of_pos hden_pos
    have h1 : |a / (a ^ 2 + t ^ 2)| ≤ 1 / 2000 ^ 2 := by
      rw [abs_of_nonneg (_root_.div_nonneg ha0 hden_pos.le)]
      exact div_le_div₀ (by norm_num) ha1 (by norm_num) hden
    have h2 : |δ * (a ^ 2 - t ^ 2) / (a ^ 2 + t ^ 2) ^ 2| ≤ 0.13 / 2000 ^ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hδ0, abs_of_pos hden2_pos]
      have hnum : |a ^ 2 - t ^ 2| ≤ a ^ 2 + t ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg a, sq_nonneg t]
      calc δ * |a ^ 2 - t ^ 2| / (a ^ 2 + t ^ 2) ^ 2
          ≤ δ * (a ^ 2 + t ^ 2) / (a ^ 2 + t ^ 2) ^ 2 := by gcongr
        _ = δ / (a ^ 2 + t ^ 2) := by
            have : a ^ 2 + t ^ 2 ≠ 0 := hden_pos.ne'
            field_simp [this]
        _ ≤ 0.13 / 2000 ^ 2 := div_le_div₀ (by norm_num) hδ_le (by norm_num) hden
    exact (abs_add_le _ _).trans (by linarith)
  have hp1 := hg2_bd (σ - 1) (by linarith) (by linarith)
  have hp2 := hg2_bd (σ₁' - 1) (by linarith) (by linarith)
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hκ_lt : κ < 0.45 := by
    dsimp [κ]
    rw [one_div, inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlog_div : Real.log (|t| / 2) - Real.log Real.pi = Real.log (|t| / (2 * Real.pi)) := by
    rw [← Real.log_div (by linarith) Real.pi_pos.ne', div_div]
  rw [abs_le] at htrig1 htrig2 hp1 hp2
  have htr1 : -δ * (deriv Complex.digamma z).re / 4 ≤ 0.13 * (2 / 1000) / 4 := by
    have h1 : -δ * (deriv Complex.digamma z).re ≤ δ * (2 / 1000) := by
      have := mul_le_mul_of_nonneg_left htrig1.1 hδ0; linarith
    have h2 : δ * (2 / 1000) ≤ 0.13 * (2 / 1000) := by linarith
    linarith
  have htr2 : κ * (δ * (deriv Complex.digamma z₁).re / 4) ≤ 0.45 * (0.13 * (2 / 1000) / 4) := by
    have h1 : δ * (deriv Complex.digamma z₁).re ≤ 0.13 * (2 / 1000) := by
      have ha : δ * (deriv Complex.digamma z₁).re ≤ δ * (2 / 1000) :=
        mul_le_mul_of_nonneg_left htrig2.2 hδ0
      linarith
    have h2 : κ * (δ * (deriv Complex.digamma z₁).re / 4) ≤ κ * (0.13 * (2 / 1000) / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ_pos.le
    linarith
  have hkp2 : -κ * g2 (σ₁' - 1) t δ ≤ 0.45 * 0.0006 := by
    have h1 : κ * (-g2 (σ₁' - 1) t δ) ≤ κ * 0.0006 :=
      mul_le_mul_of_nonneg_left (by linarith) hκ_pos.le
    linarith
  have hmain_log : ((Complex.digamma z).re / 2 - Real.log Real.pi / 2) -
      κ * ((Complex.digamma z₁).re / 2 - Real.log Real.pi / 2) ≤
      ((1 - κ) / 2) * Real.log (|t| / (2 * Real.pi)) + (1 + κ) * 0.0005 := by
    rw [← hlog_div]
    have h1 : κ * ((Real.log (|t| / 2) - 0.001) / 2 - Real.log Real.pi / 2) ≤
        κ * ((Complex.digamma z₁).re / 2 - Real.log Real.pi / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ_pos.le
    linarith
  linarith

private lemma rat2_zero_t_diff_le {σ σ₁' δ : ℝ} (hσ1 : 1 < σ) (hσ_le : σ ≤ 1.13)
    (hσ1p_ge : 1.618 ≤ σ₁') (hσ1p_le : σ₁' ≤ 1.748) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 0.13) :
    let κ := 1 / Real.sqrt 5
    ((Complex.digamma ((σ / 2 + 1 : ℝ) : ℂ)).re / 2 - Real.log Real.pi / 2 -
        δ * (deriv Complex.digamma ((σ / 2 + 1 : ℝ) : ℂ)).re / 4) -
      κ * (g2 (σ₁' - 1) 0 δ +
        ((Complex.digamma ((σ₁' / 2 + 1 : ℝ) : ℂ)).re / 2 - Real.log Real.pi / 2 -
          δ * (deriv Complex.digamma ((σ₁' / 2 + 1 : ℝ) : ℂ)).re / 4)) ≤ -0.7 := by
  intro κ
  set x : ℝ := σ / 2 + 1
  set y : ℝ := σ₁' / 2 + 1
  have hx_ge : 3 / 2 ≤ x := by dsimp [x]; linarith
  have hx_le : x ≤ 1.565 := by dsimp [x]; linarith
  have hy_ge : 1.809 ≤ y := by dsimp [y]; linarith
  have hdig_x : (Complex.digamma (x : ℂ)).re ≤ 0.26 := by
    have hst := norm_digamma_sub_asymp_le_of_re_pos (s := (x : ℂ)) (by simp; linarith)
    have hre := (Complex.re_le_norm _).trans hst
    have hnorm : ‖(x : ℂ)‖ = x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hnorm] at hre
    have hre_eq : (Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹ +
        (12 * (x : ℂ) ^ 2)⁻¹).re =
        (Complex.digamma (x : ℂ)).re - Real.log x + (2 * x)⁻¹ + (12 * x ^ 2)⁻¹ := by
      have hl : (Complex.log (x : ℂ)).re = Real.log x := by rw [Complex.log_re, hnorm]
      have h1 : ((2 * (x : ℂ))⁻¹).re = (2 * x)⁻¹ := by
        rw [show (2 * (x : ℂ))⁻¹ = (((2 * x)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
      have h2 : ((12 * (x : ℂ) ^ 2)⁻¹).re = (12 * x ^ 2)⁻¹ := by
        rw [show (12 * (x : ℂ) ^ 2)⁻¹ = (((12 * x ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
      simp only [add_re, sub_re, hl, h1, h2]
    rw [hre_eq] at hre
    have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hinv : (2 * 1.565 : ℝ)⁻¹ ≤ (2 * x)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have htail : 1 / (25 * x ^ 3) ≤ (12 * x ^ 2)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hdig_y : 0 ≤ (Complex.digamma (y : ℂ)).re := by
    have hst := norm_digamma_sub_asymp_le_of_re_pos (s := (y : ℂ)) (by simp; linarith)
    have hre := (Complex.abs_re_le_norm _).trans hst
    have hnorm : ‖(y : ℂ)‖ = y := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hnorm] at hre
    have hre_eq : (Complex.digamma (y : ℂ) - Complex.log (y : ℂ) + (2 * (y : ℂ))⁻¹ +
        (12 * (y : ℂ) ^ 2)⁻¹).re =
        (Complex.digamma (y : ℂ)).re - Real.log y + (2 * y)⁻¹ + (12 * y ^ 2)⁻¹ := by
      have hl : (Complex.log (y : ℂ)).re = Real.log y := by rw [Complex.log_re, hnorm]
      have h1 : ((2 * (y : ℂ))⁻¹).re = (2 * y)⁻¹ := by
        rw [show (2 * (y : ℂ))⁻¹ = (((2 * y)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
      have h2 : ((12 * (y : ℂ) ^ 2)⁻¹).re = (12 * y ^ 2)⁻¹ := by
        rw [show (12 * (y : ℂ) ^ 2)⁻¹ = (((12 * y ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
      simp only [add_re, sub_re, hl, h1, h2]
    rw [hre_eq, abs_le] at hre
    have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < y)
    have h1 : y⁻¹ ≤ (1.809 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hy_ge
    have h2 : (2 * y)⁻¹ ≤ (2 * 1.809 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have h3 : (12 * y ^ 2)⁻¹ ≤ (12 * 1.809 ^ 2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by nlinarith)
    have h4 : 1 / (25 * y ^ 3) ≤ 1 / (25 * 1.809 ^ 3) :=
      one_div_le_one_div_of_le (by norm_num)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hy_ge 3) (by norm_num))
    linarith [hre.1]
  have htrig_x := (re_deriv_digamma_real_bounds hx_ge).1
  have htrig_y := (re_deriv_digamma_real_bounds (by linarith : 3 / 2 ≤ y)).2
  have hg2_y : 1 / 0.748 ≤ g2 (σ₁' - 1) 0 δ := by
    rw [g2_zero_eq (by linarith)]
    have h2 : 0 ≤ δ / (σ₁' - 1) ^ 2 := _root_.div_nonneg hδ0 (sq_nonneg _)
    have h3 : 1 / (0.748 : ℝ) ≤ 1 / (σ₁' - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hκ_lo : 0.447 < κ := by
    dsimp [κ]
    rw [one_div, lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hκ_hi : κ < 0.4473 := by
    dsimp [κ]
    rw [one_div, inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi := log_pi_gt
  have hdx : 0 ≤ δ * (deriv Complex.digamma (x : ℂ)).re / 4 := by
    exact _root_.div_nonneg (mul_nonneg hδ0 htrig_x) (by norm_num)
  have hdy : δ * (deriv Complex.digamma (y : ℂ)).re / 4 ≤ 0.13 / 4 := by
    have : δ * (deriv Complex.digamma (y : ℂ)).re ≤ 0.13 * 1 :=
      mul_le_mul hδ_le htrig_y (re_deriv_digamma_real_bounds (by linarith : 3 / 2 ≤ y)).1
        (by norm_num)
    linarith
  have hkdy : κ * (δ * (deriv Complex.digamma (y : ℂ)).re / 4) ≤ 0.4473 * (0.13 / 4) := by
    have h0 : 0 ≤ δ * (deriv Complex.digamma (y : ℂ)).re / 4 :=
      _root_.div_nonneg (mul_nonneg hδ0 (re_deriv_digamma_real_bounds (by linarith : 3 / 2 ≤ y)).1)
        (by norm_num)
    exact mul_le_mul hκ_hi.le hdy h0 (by norm_num)
  have hky : 0 ≤ κ * ((Complex.digamma (y : ℂ)).re / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hkg : 0.447 * (1 / 0.748) ≤ κ * g2 (σ₁' - 1) 0 δ :=
    mul_le_mul hκ_lo.le hg2_y (by norm_num) (by linarith)
  have hkpi : (1 - 0.4473) * (1.056 / 2) ≤ (1 - κ) * (Real.log Real.pi / 2) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith

/-! ### Part 4: Trigonometric Polynomial and Explicit Zero-Free Region -/

private lemma trig_poly_nonneg (θ : ℝ) :
    0 ≤ 2.466 + 4.2028 * Real.cos θ + 2.5682 * Real.cos (2 * θ) +
      1.0428 * Real.cos (3 * θ) + 0.2178 * Real.cos (4 * θ) := by
  have hsq : 0 ≤ (1 + 1.58 * Real.cos θ + 0.66 * Real.cos (2 * θ)) ^ 2 := sq_nonneg _
  have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    rw [show (3 : ℝ) * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    linear_combination -2 * Real.cos θ * hs
  have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  rw [hc4, hc3, hc2]
  rw [hc2] at hsq
  linarith

private lemma rat2_trig_diff_nonneg {σ σ₁' δ γ : ℝ} (hσ : 1 < σ) (hσ_le : σ ≤ σ₁') (hδ : 0 ≤ δ) :
    let κ := 1 / Real.sqrt 5
    let F : ℕ → ℝ := fun k ↦
      rat2Zeta δ ((σ : ℂ) + ((k : ℝ) * γ : ℂ) * I) -
        κ * rat2Zeta δ ((σ₁' : ℂ) + ((k : ℝ) * γ : ℂ) * I)
    0 ≤ 2.466 * F 0 + 4.2028 * F 1 + 2.5682 * F 2 + 1.0428 * F 3 + 0.2178 * F 4 := by
  intro κ F
  have hσ₁' : 1 < σ₁' := lt_of_lt_of_le hσ hσ_le
  have hsum_term : ∀ (r : ℝ) (k : ℕ), 1 < r →
      Summable (fun n : ℕ ↦ if n = 0 then 0 else
        vonMangoldt n * (1 + δ * Real.log n) * (n : ℝ) ^ (-r) *
          Real.cos (((k : ℝ) * γ) * Real.log n)) := by
    intro r k hr
    refine (summable_rat2_dirichlet hr hδ).of_norm_bounded fun n ↦ ?_
    split_ifs with hn
    · simp
    · have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      have hc : 0 ≤ vonMangoldt n * (1 + δ * Real.log n) * (n : ℝ) ^ (-r) :=
        mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
          (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (Real.abs_cos_le_one _)
  have hF_tsum : ∀ k : ℕ, F k = ∑' n : ℕ, if n = 0 then 0 else
      vonMangoldt n * (1 + δ * Real.log n) * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁')) *
        Real.cos ((k : ℝ) * (γ * Real.log n)) := by
    intro k
    dsimp [F]
    have heq1 : (k : ℂ) * (γ : ℂ) = (((k : ℝ) * γ : ℝ) : ℂ) := by push_cast; ring
    rw [heq1, rat2Zeta_eq_tsum hσ, rat2Zeta_eq_tsum hσ₁', ← tsum_mul_left,
      ← (hsum_term σ k hσ).tsum_sub ((hsum_term σ₁' k hσ₁').mul_left κ)]
    congr 1; funext n
    split_ifs with hn
    · simp
    · rw [mul_assoc (k : ℝ) γ (Real.log n)]
      ring
  have hsumF : ∀ k : ℕ, Summable (fun n : ℕ ↦ if n = 0 then 0 else
      vonMangoldt n * (1 + δ * Real.log n) * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁')) *
        Real.cos ((k : ℝ) * (γ * Real.log n))) := by
    intro k
    refine ((hsum_term σ k hσ).sub ((hsum_term σ₁' k hσ₁').mul_left κ)).congr fun n ↦ ?_
    split_ifs with hn
    · simp
    · rw [mul_assoc (k : ℝ) γ (Real.log n)]; ring
  rw [hF_tsum 0, hF_tsum 1, hF_tsum 2, hF_tsum 3, hF_tsum 4]
  simp only [← tsum_mul_left]
  rw [← ((hsumF 0).mul_left _).tsum_add ((hsumF 1).mul_left _),
    ← (((hsumF 0).mul_left _).add ((hsumF 1).mul_left _)).tsum_add ((hsumF 2).mul_left _),
    ← ((((hsumF 0).mul_left _).add ((hsumF 1).mul_left _)).add ((hsumF 2).mul_left _)).tsum_add
      ((hsumF 3).mul_left _),
    ← (((((hsumF 0).mul_left _).add ((hsumF 1).mul_left _)).add ((hsumF 2).mul_left _)).add
      ((hsumF 3).mul_left _)).tsum_add ((hsumF 4).mul_left _)]
  refine tsum_nonneg fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one,
      one_mul, Nat.cast_ofNat]
    have hcoeff : 0 ≤ vonMangoldt n * (1 + δ * Real.log n) *
        ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁')) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      have hκ_le : κ ≤ 1 := by
        dsimp [κ]; rw [one_div]; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
      have hpow : (n : ℝ) ^ (-σ₁') ≤ (n : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hsub : 0 ≤ (n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁') := by
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-σ₁')]
      exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) hsub
    have htrig := trig_poly_nonneg (γ * Real.log n)
    have hfac : 2.466 * (vonMangoldt n * (1 + δ * Real.log n) *
            ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁'))) +
          4.2028 * (vonMangoldt n * (1 + δ * Real.log n) *
            ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁')) * Real.cos (γ * Real.log n)) +
          2.5682 * (vonMangoldt n * (1 + δ * Real.log n) *
            ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁')) * Real.cos (2 * (γ * Real.log n))) +
          1.0428 * (vonMangoldt n * (1 + δ * Real.log n) *
            ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁')) * Real.cos (3 * (γ * Real.log n))) +
          0.2178 * (vonMangoldt n * (1 + δ * Real.log n) *
            ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁')) * Real.cos (4 * (γ * Real.log n))) =
        (vonMangoldt n * (1 + δ * Real.log n) * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁'))) *
          (2.466 + 4.2028 * Real.cos (γ * Real.log n) +
            2.5682 * Real.cos (2 * (γ * Real.log n)) +
            1.0428 * Real.cos (3 * (γ * Real.log n)) +
            0.2178 * Real.cos (4 * (γ * Real.log n))) := by ring
    rw [hfac]
    exact mul_nonneg hcoeff htrig

private lemma log_k_div_two_pi_bounds :
    Real.log (1 / (2 * Real.pi)) ≤ -1.749 ∧
    Real.log (2 / (2 * Real.pi)) ≤ -1.056 ∧
    Real.log (3 / (2 * Real.pi)) ≤ -0.556 ∧
    Real.log (4 / (2 * Real.pi)) ≤ -0.362 := by
  have hlog2_lo : 0.6931 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have hlogpi_lo : 1.056 < Real.log Real.pi := log_pi_gt
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.log_div one_ne_zero h2pi_ne, Real.log_one, zero_sub,
      Real.log_mul (by norm_num) Real.pi_pos.ne']
    linarith
  · rw [show (2 : ℝ) / (2 * Real.pi) = Real.pi⁻¹ by field_simp [Real.pi_pos.ne'], Real.log_inv]
    linarith
  · rw [Real.log_div (by norm_num) h2pi_ne, Real.log_mul (by norm_num) Real.pi_pos.ne']
    have hlog3 : Real.log (3 : ℝ) ≤ Real.log 2 + 0.5 := by
      rw [show (3 : ℝ) = 2 * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith
  · rw [show (4 : ℝ) / (2 * Real.pi) = 2 / Real.pi by field_simp [Real.pi_pos.ne']; norm_num,
      Real.log_div (by norm_num) Real.pi_pos.ne']
    linarith

private lemma rat2_combine_final {F0 F1 F2 F3 F4 g1 gβ c η Lγ L1 L2 L3 L4 : ℝ}
    (hη_pos : 0 < η) (hLγ_gt : 7.6 < Lγ)
    (hc_lo : 0.27635 ≤ c) (hc_hi : c ≤ 0.2765)
    (hnonneg : 0 ≤ 2.466 * F0 + 4.2028 * F1 + 2.5682 * F2 + 1.0428 * F3 + 0.2178 * F4)
    (hF0 : F0 ≤ g1 - 0.7)
    (hF1 : F1 ≤ c * (Lγ + L1) + 0.002 - gβ + 0.28)
    (hF2 : F2 ≤ c * (Lγ + L2) + 0.002)
    (hF3 : F3 ≤ c * (Lγ + L3) + 0.002)
    (hF4 : F4 ≤ c * (Lγ + L4) + 0.002)
    (hsing : 0.2978 / η ≤ 4.2028 * gβ - 2.466 * g1)
    (hl1 : L1 ≤ -1.749) (hl2 : L2 ≤ -1.056) (hl3 : L3 ≤ -0.556) (hl4 : L4 ≤ -0.362) :
    1 / (7.46 * Lγ - 10) ≤ η := by
  have hden_pos : 0 < 7.46 * Lγ - 10 := by linarith
  have hc_pos : 0 ≤ c := by linarith
  have hLγ : c * Lγ ≤ 0.2765 * Lγ := mul_le_mul_of_nonneg_right hc_hi (by linarith)
  have hC1 : c * L1 ≤ 0.27635 * (-1.749) := by
    have := mul_le_mul_of_nonneg_left hl1 hc_pos; linarith
  have hC2 : c * L2 ≤ 0.27635 * (-1.056) := by
    have := mul_le_mul_of_nonneg_left hl2 hc_pos; linarith
  have hC3 : c * L3 ≤ 0.27635 * (-0.556) := by
    have := mul_le_mul_of_nonneg_left hl3 hc_pos; linarith
  have hC4 : c * L4 ≤ 0.27635 * (-0.362) := by
    have := mul_le_mul_of_nonneg_left hl4 hc_pos; linarith
  have h_final : 0.2978 / η ≤ 2.221 * Lγ - 3.0 := by linarith
  rw [one_div, inv_le_comm₀ hden_pos hη_pos]
  have h_mul : 0.2978 ≤ η * (2.221 * Lγ - 3.0) := by
    have := (div_le_iff₀ hη_pos).mp h_final; linarith
  have h_scale : 2.221 * Lγ - 3.0 ≤ 0.2978 * (7.46 * Lγ - 10) := by linarith
  have h_inv : 1 / η ≤ 7.46 * Lγ - 10 := by
    rw [one_div, inv_le_iff_one_le_mul₀' hη_pos]
    have := mul_le_mul_of_nonneg_left h_scale hη_pos.le
    linarith
  rwa [one_div] at h_inv

private lemma rat2_partner_sing_bounds {η σ₁' : ℝ} (hη_pos : 0 < η) (hη_lt : η < 0.025)
    (hσ1p_ge : 1.618 ≤ σ₁') :
    let β := 1 - η
    let δ := 5.15 * η
    let σ := 1 + 0.005 * η + δ
    let κ := 1 / Real.sqrt 5
    (-0.28 ≤ g2 (σ - 1 + β) 0 δ - κ * (g2 (σ₁' - β) 0 δ + g2 (σ₁' - 1 + β) 0 δ)) ∧
    (0.2978 / η ≤ 4.2028 * g2 (σ - β) 0 δ - 2.466 * g2 (σ - 1) 0 δ) := by
  intro β δ σ κ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ 0.13 := by dsimp [δ]; linarith
  have hκ_hi : κ < 0.4473 := by
    dsimp [κ]
    rw [one_div, inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hg2_0 : ∀ a : ℝ, 0 < a → g2 a 0 δ = 1 / a + δ / a ^ 2 := fun _ ha ↦ g2_zero_eq ha
  constructor
  · have ha1 : 0 < σ - 1 + β := by dsimp [σ, δ, β]; linarith
    have ha2 : 0 < σ₁' - β := by dsimp [β]; linarith
    have ha3 : 0 < σ₁' - 1 + β := by dsimp [β]; linarith
    rw [hg2_0 _ ha1, hg2_0 _ ha2, hg2_0 _ ha3]
    have hb1 : 1 / (1.104 : ℝ) ≤ 1 / (σ - 1 + β) :=
      one_div_le_one_div_of_le ha1 (by dsimp [σ, δ, β]; linarith)
    have hb2 : 1 / (σ₁' - β) + δ / (σ₁' - β) ^ 2 ≤ 1 / 0.618 + 0.13 / 0.618 ^ 2 := by
      have hlo : (0.618 : ℝ) ≤ σ₁' - β := by dsimp [β]; linarith
      exact _root_.add_le_add (one_div_le_one_div_of_le (by norm_num) hlo)
        (div_le_div₀ (by norm_num) hδ_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hlo 2))
    have hb3 : 1 / (σ₁' - 1 + β) + δ / (σ₁' - 1 + β) ^ 2 ≤ 1 / 1.593 + 0.13 / 1.593 ^ 2 := by
      have hlo : (1.593 : ℝ) ≤ σ₁' - 1 + β := by dsimp [β]; linarith
      exact _root_.add_le_add (one_div_le_one_div_of_le (by norm_num) hlo)
        (div_le_div₀ (by norm_num) hδ_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hlo 2))
    have hpos_d : 0 ≤ δ / (σ - 1 + β) ^ 2 := _root_.div_nonneg hδ_pos.le (sq_nonneg _)
    have hsum_nonneg : 0 ≤ (1 / (σ₁' - β) + δ / (σ₁' - β) ^ 2) +
        (1 / (σ₁' - 1 + β) + δ / (σ₁' - 1 + β) ^ 2) :=
      _root_.add_nonneg
        (_root_.add_nonneg (_root_.div_nonneg zero_le_one ha2.le)
          (_root_.div_nonneg hδ_pos.le (sq_nonneg _)))
        (_root_.add_nonneg (_root_.div_nonneg zero_le_one ha3.le)
          (_root_.div_nonneg hδ_pos.le (sq_nonneg _)))
    have hκ_prod : κ * ((1 / (σ₁' - β) + δ / (σ₁' - β) ^ 2) +
        (1 / (σ₁' - 1 + β) + δ / (σ₁' - 1 + β) ^ 2)) ≤
        0.4473 * ((1 / 0.618 + 0.13 / 0.618 ^ 2) + (1 / 1.593 + 0.13 / 1.593 ^ 2)) :=
      mul_le_mul hκ_hi.le (_root_.add_le_add hb2 hb3) hsum_nonneg (by norm_num)
    linarith
  · have h1 : σ - β = 6.155 * η := by dsimp [σ, δ, β]; ring
    have h2 : σ - 1 = 5.155 * η := by dsimp [σ, δ]; ring
    rw [h1, h2, hg2_0 _ (by linarith), hg2_0 _ (by linarith)]
    have hfac : 4.2028 * (1 / (6.155 * η) + 5.15 * η / (6.155 * η) ^ 2) -
        2.466 * (1 / (5.155 * η) + 5.15 * η / (5.155 * η) ^ 2) =
        (4.2028 * (1 / 6.155 + 5.15 / 6.155 ^ 2) -
          2.466 * (1 / 5.155 + 5.15 / 5.155 ^ 2)) / η := by
      field_simp [hη_pos.ne']
    dsimp [δ]
    rw [hfac]
    exact div_le_div_of_nonneg_right (by norm_num) hη_pos.le

/-- **Explicit Stechkin–`Rat2` zero-free region for `riemannZeta`**: every nontrivial zero
`ρ : zetaZeroSupport` with `2000 ≤ |(ρ : ℂ).im|` satisfies
$$1 - \mathrm{Re}\,\rho \ge \frac{1}{7.46 \log |\mathrm{Im}\,\rho| - 10}.$$ -/
theorem zeroFreeRegion_rosserSchoenfeld (ρ : zetaZeroSupport) (hγ : 2000 ≤ |(ρ : ℂ).im|) :
    1 / (7.46 * Real.log |(ρ : ℂ).im| - 10) ≤ 1 - (ρ : ℂ).re := by
  set β : ℝ := (ρ : ℂ).re
  set γ : ℝ := (ρ : ℂ).im
  set η : ℝ := 1 - β
  have hρ_strip :=
    Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
  have hη_pos : 0 < η := by dsimp [η, β]; linarith [hρ_strip.2]
  have hlogγ_gt : 7.6 < Real.log |γ| := by
    have h2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have hpow : (2 : ℝ) ^ (11 : ℕ) = 2048 := by norm_num
    have hlog2000 : Real.log (2048 / 1.024 : ℝ) = Real.log 2048 - Real.log 1.024 :=
      Real.log_div (by norm_num) (by norm_num)
    have hle : Real.log 2000 ≤ Real.log |γ| := Real.log_le_log (by norm_num) hγ
    have h2048 : Real.log (2048 : ℝ) = 11 * Real.log 2 := by
      rw [← hpow, Real.log_pow]; norm_num
    have h1024 : Real.log (1.024 : ℝ) ≤ 0.024 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.024)]
    have h2000_eq : (2000 : ℝ) = 2048 / 1.024 := by norm_num
    rw [h2000_eq, hlog2000, h2048] at hle
    linarith
  have hden_pos : 0 < 7.46 * Real.log |γ| - 10 := by linarith
  by_cases hη_big : 0.025 ≤ η
  · have hbd : 1 / (7.46 * Real.log |γ| - 10) ≤ 1 / (7.46 * 7.6 - 10) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · push Not at hη_big
    have hβ_half : 1 / 2 < β := by dsimp [η, β] at hη_big ⊢; linarith
    set ε : ℝ := 0.005 * η
    set σ₀ : ℝ := 1 + ε
    set δ : ℝ := 5.15 * η
    set σ : ℝ := σ₀ + δ
    set σ₁ : ℝ := (1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2
    set σ₁' : ℝ := σ₁ + δ
    set κ : ℝ := 1 / Real.sqrt 5
    have hσ₀ : 1 < σ₀ := by dsimp [σ₀, ε]; linarith
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_le_tight : δ ≤ 0.12875 := by dsimp [δ]; linarith
    have hδ_le : δ ≤ 0.13 := by linarith
    have hσ1 : 1 < σ := by dsimp [σ, σ₀, ε, δ]; linarith
    have hσ_le : σ ≤ 1.13 := by dsimp [σ, σ₀, ε, δ]; linarith
    have hσ₁_lo : 1.618 ≤ σ₁ := by
      dsimp [σ₁]
      have h : 2.236 ≤ Real.sqrt (1 + 4 * σ₀ ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
      linarith
    have hσ₁_hi : σ₁ ≤ 1.6185 := by
      dsimp [σ₁]
      have hσ₀_le : σ₀ ≤ 1.000125 := by dsimp [σ₀, ε]; linarith
      have h : Real.sqrt (1 + 4 * σ₀ ^ 2) ≤ 2.237 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith
      linarith
    have hσ1p_ge : 1.618 ≤ σ₁' := by dsimp [σ₁']; linarith
    have hσ1p_le : σ₁' ≤ 1.748 := by dsimp [σ₁']; linarith
    have hσ_le_σ₁' : σ ≤ σ₁' := by linarith
    have hκ_lo : 0.447 < κ := by
      dsimp [κ]
      rw [one_div, lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hκ_hi : κ < 0.4473 := by
      dsimp [κ]
      rw [one_div, inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    let F : ℕ → ℝ := fun k ↦
      rat2Zeta δ ((σ : ℂ) + ((k : ℝ) * γ : ℂ) * I) -
        κ * rat2Zeta δ ((σ₁' : ℂ) + ((k : ℝ) * γ : ℂ) * I)
    have hnonneg : 0 ≤ 2.466 * F 0 + 4.2028 * F 1 + 2.5682 * F 2 +
        1.0428 * F 3 + 0.2178 * F 4 :=
      rat2_trig_diff_nonneg hσ1 hσ_le_σ₁' hδ_pos.le
    have hF0 : F 0 ≤ g2 (σ - 1) 0 δ - 0.7 := by
      dsimp [F]
      have hhad1 := rat2Zeta_hadamard (t := 0) (δ := δ) hσ1
      have hhad2 := rat2Zeta_hadamard (t := 0) (δ := δ) (by linarith : 1 < σ₁')
      have hzsum := rat2_zeroSum_stechkin_nonneg (t := 0) hσ₀ hδ_pos
      have hdig0 := rat2_zero_t_diff_le hσ1 hσ_le hσ1p_ge hσ1p_le hδ_pos.le hδ_le
      have hcast1 : ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) / 2 + 1 = ((σ / 2 + 1 : ℝ) : ℂ) := by
        push_cast; ring
      have hcast2 : ((σ₁' : ℂ) + ((0 : ℝ) : ℂ) * I) / 2 + 1 = ((σ₁' / 2 + 1 : ℝ) : ℂ) := by
        push_cast; ring
      simp only [Nat.cast_zero, Complex.ofReal_zero, zero_mul, add_zero]
        at hhad1 hhad2 hcast1 hcast2 ⊢
      rw [hhad1, hhad2, hcast1, hcast2]
      dsimp [κ, σ, σ₁', σ₁] at hzsum hdig0 ⊢
      linarith
    have hFk : ∀ k : ℕ, 1 ≤ k →
        F k ≤ ((1 - κ) / 2) * Real.log ((k : ℝ) * |γ| / (2 * Real.pi)) + 0.002 -
          ((∑' ρ' : zetaZeroSupport,
              (zetaZeroMult (ρ' : ℂ) : ℝ) *
                g2 (σ - (ρ' : ℂ).re) ((k : ℝ) * γ - (ρ' : ℂ).im) δ) -
            κ * ∑' ρ' : zetaZeroSupport,
              (zetaZeroMult (ρ' : ℂ) : ℝ) *
                g2 (σ₁' - (ρ' : ℂ).re) ((k : ℝ) * γ - (ρ' : ℂ).im) δ) := by
      intro k hk
      dsimp [F]
      have hcast : (k : ℂ) * (γ : ℂ) = (((k : ℝ) * γ : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, rat2Zeta_hadamard hσ1, rat2Zeta_hadamard (by linarith : 1 < σ₁')]
      have htk : 2000 ≤ |(k : ℝ) * γ| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hdiff := rat2_high_t_diff_le hσ1.le hσ_le hσ1p_ge (by linarith : σ₁' ≤ 1.75)
        hδ_pos.le hδ_le htk
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hdiff
      dsimp [κ] at hdiff ⊢
      linarith
    have hF2 : F 2 ≤ ((1 - κ) / 2) * Real.log (2 * |γ| / (2 * Real.pi)) + 0.002 := by
      have h := hFk 2 (by norm_num)
      have hz := rat2_zeroSum_stechkin_nonneg (t := (2 : ℕ) * γ) hσ₀ hδ_pos
      dsimp only [σ, σ₁', σ₁, κ] at hz h ⊢
      simp only [Nat.cast_ofNat] at h hz
      linarith
    have hF3 : F 3 ≤ ((1 - κ) / 2) * Real.log (3 * |γ| / (2 * Real.pi)) + 0.002 := by
      have h := hFk 3 (by norm_num)
      have hz := rat2_zeroSum_stechkin_nonneg (t := (3 : ℕ) * γ) hσ₀ hδ_pos
      dsimp only [σ, σ₁', σ₁, κ] at hz h ⊢
      simp only [Nat.cast_ofNat] at h hz
      linarith
    have hF4 : F 4 ≤ ((1 - κ) / 2) * Real.log (4 * |γ| / (2 * Real.pi)) + 0.002 := by
      have h := hFk 4 (by norm_num)
      have hz := rat2_zeroSum_stechkin_nonneg (t := (4 : ℕ) * γ) hσ₀ hδ_pos
      dsimp only [σ, σ₁', σ₁, κ] at hz h ⊢
      simp only [Nat.cast_ofNat] at h hz
      linarith
    have hps := rat2_partner_sing_bounds hη_pos hη_big hσ1p_ge
    have hβ_eq : 1 - η = β := by dsimp [η]; ring
    have hpartner_ge : -0.28 ≤ g2 (σ - 1 + β) 0 δ -
        κ * (g2 (σ₁' - β) 0 δ + g2 (σ₁' - 1 + β) 0 δ) := by
      have h := hps.1
      rw [hβ_eq] at h
      exact h
    have hsing : 0.2978 / η ≤ 4.2028 * g2 (σ - β) 0 δ - 2.466 * g2 (σ - 1) 0 δ := by
      have h := hps.2
      rw [hβ_eq] at h
      exact h
    have hF1 : F 1 ≤ ((1 - κ) / 2) * Real.log (|γ| / (2 * Real.pi)) + 0.002 -
        g2 (σ - β) 0 δ + 0.28 := by
      have h := hFk 1 le_rfl
      have hz := rat2_zeroSum_stechkin_ge_single hσ₀ hδ_pos ρ hβ_half
      simp only [Nat.cast_one, one_mul] at h
      dsimp [σ, σ₁', σ₁, κ, β, γ] at hz hpartner_ge h ⊢
      linarith
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    have hlog_split : ∀ c : ℝ, 0 < c →
        Real.log (c * |γ| / (2 * Real.pi)) = Real.log |γ| + Real.log (c / (2 * Real.pi)) := by
      intro c hc
      rw [show c * |γ| / (2 * Real.pi) = |γ| * (c / (2 * Real.pi)) by ring,
        Real.log_mul (by linarith) (_root_.div_pos hc h2pi_pos).ne']
    have ⟨hl1, hl2, hl3, hl4⟩ := log_k_div_two_pi_bounds
    have hsplit1 : Real.log (|γ| / (2 * Real.pi)) =
        Real.log |γ| + Real.log (1 / (2 * Real.pi)) := by
      have := hlog_split 1 one_pos; rwa [one_mul] at this
    rw [hsplit1] at hF1
    rw [hlog_split 2 (by norm_num)] at hF2
    rw [hlog_split 3 (by norm_num)] at hF3
    rw [hlog_split 4 (by norm_num)] at hF4
    exact rat2_combine_final hη_pos hlogγ_gt (by linarith) (by linarith)
      hnonneg hF0 hF1 hF2 hF3 hF4 hsing hl1 hl2 hl3 hl4

/-- Direct formulation of the explicit zero-free region in terms of `riemannZeta s = 0`:
if `riemannZeta s = 0`, `0 < s.re`, and `2000 ≤ |s.im|`, then
$$1 - \mathrm{Re}\,s \ge \frac{1}{7.46 \log |\mathrm{Im}\,s| - 10}.$$ -/
theorem re_le_of_riemannZeta_eq_zero {s : ℂ} (hζ : riemannZeta s = 0) (hs : 0 < s.re)
    (hγ : 2000 ≤ |s.im|) :
    1 / (7.46 * Real.log |s.im| - 10) ≤ 1 - s.re := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; simp at hs
  have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hγ; simp at hγ; norm_num at hγ
  have hξ : TauCeti.LFunctions.zetaEntireCompletion s = 0 := by
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1]
    have hΓ : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
    have hcomp : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hζ
      exact hζ.resolve_right hΓ
    simp [hcomp]
  exact zeroFreeRegion_rosserSchoenfeld ⟨s, mem_zetaZeroSupport_iff.mpr hξ⟩ hγ

end Nat.ExplicitPrimeAbundancy
