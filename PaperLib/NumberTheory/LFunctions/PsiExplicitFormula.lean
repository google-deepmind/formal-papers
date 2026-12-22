module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.LFunctions.DirichletPerron
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Continuous-Parameter Truncated Explicit Formula for Chebyshev's `ψ`

This module defines the real-valued half-jump normalized Chebyshev function `RiemannZeta.psiZero`
by specializing `DirichletCharacter.psiZero` to the trivial character modulo `1`, and proves the
classical continuous-parameter truncated explicit formula for `ψ₀(x)` and `Chebyshev.psi x` at all
real `x ≥ 2` and `T` (`2 ≤ T ≤ x` and `1 ≤ T ≤ x`) under standard Lean axioms (Iwaniec–Kowalski,
*Analytic Number Theory*, Section 5.5; Montgomery–Vaughan, *Multiplicative Number Theory I*,
Chapter 12; Titchmarsh, *The Theory of the Riemann Zeta-Function*, Chapter XII).

## Main declarations

* `RiemannZeta.psiZero`, `RiemannZeta.psiZero_def`, `RiemannZeta.ofReal_psiZero`: real-valued
  half-jump normalized Chebyshev function `ψ₀(x)` and its coercion to `ℂ`.
* `RiemannZeta.abs_psi_sub_psiZero_le_log`, `RiemannZeta.psiZero_two`,
  `RiemannZeta.psiZero_five_halves`: jump bound `|ψ(x) - ψ₀(x)| ≤ log x` and concrete evaluations
  at `x = 2` and `x = 5 / 2`.
* `RiemannZeta.exists_psiZero_truncated_explicit_formula_real`: refined continuous-parameter
  truncated explicit formula for `ψ₀(x)` with nearest-prime-power jump saving for all `2 ≤ T ≤ x`.
* `RiemannZeta.exists_psi_truncated_explicit_formula_real`: continuous-parameter truncated explicit
  formula for `Chebyshev.psi x` with remainder `O(x * (log x) ^ 2 / T)` for all `2 ≤ T ≤ x`.
* `RiemannZeta.exists_psi_truncated_explicit_formula_log_mul`: continuous-parameter truncated
  explicit formula for `Chebyshev.psi x` extended to `1 ≤ T ≤ x` with remainder
  `O((x / T) * (log (x * T)) ^ 2)`.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace RiemannZeta

/-! ### Section 1: Half-jump normalized Chebyshev function `psiZero` -/

/-- The real-valued half-jump normalized Chebyshev function $\psi_0(x)$, defined as the real part
of `DirichletCharacter.psiZero x (1 : DirichletCharacter ℂ 1)`. It equals
$\psi(x) - \frac{1}{2}\Lambda(x)$ when $x$ is a positive integer and $\psi(x)$ otherwise. -/
noncomputable def psiZero (x : ℝ) : ℝ :=
  (DirichletCharacter.psiZero x (1 : DirichletCharacter ℂ 1)).re

/-- Definitional expansion of `RiemannZeta.psiZero`. -/
theorem psiZero_def (x : ℝ) :
    psiZero x = (DirichletCharacter.psiZero x (1 : DirichletCharacter ℂ 1)).re :=
  rfl

/-- Explicit piecewise formula for `RiemannZeta.psiZero` in terms of `Chebyshev.psi` and `Λ`. -/
private lemma psiZero_eq_ite (x : ℝ) :
    psiZero x =
      if (⌊x⌋₊ : ℝ) = x ∧ 1 ≤ ⌊x⌋₊ then
        Chebyshev.psi x - Λ ⌊x⌋₊ / 2
      else Chebyshev.psi x := by
  rw [psiZero_def, DirichletCharacter.psiZero_def, Chebyshev.psiTwist_modOne]
  split_ifs
  · have hu : IsUnit ((⌊x⌋₊ : ℕ) : ZMod 1) := isUnit_of_subsingleton _
    rw [MulChar.one_apply hu, mul_one]
    have hcast : (Chebyshev.psi x : ℂ) - (1 / 2 : ℂ) * (Λ ⌊x⌋₊ : ℂ) =
        ((Chebyshev.psi x - Λ ⌊x⌋₊ / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  · rw [Complex.ofReal_re]

/-- Coercing `RiemannZeta.psiZero x` to `ℂ` recovers the level-`1` twisted half-jump Chebyshev
function `DirichletCharacter.psiZero x 1`. -/
theorem ofReal_psiZero (x : ℝ) :
    (psiZero x : ℂ) = DirichletCharacter.psiZero x (1 : DirichletCharacter ℂ 1) := by
  rw [psiZero_eq_ite, DirichletCharacter.psiZero_def, Chebyshev.psiTwist_modOne]
  split_ifs
  · have hu : IsUnit ((⌊x⌋₊ : ℕ) : ZMod 1) := isUnit_of_subsingleton _
    rw [MulChar.one_apply hu, mul_one]
    push_cast; ring
  · rfl

/-- For every real `x ≥ 2`, `Chebyshev.psi x` and `RiemannZeta.psiZero x` differ by at most
`Real.log x`, proved under standard Lean axioms. -/
theorem abs_psi_sub_psiZero_le_log {x : ℝ} (hx : 2 ≤ x) :
    |Chebyshev.psi x - psiZero x| ≤ Real.log x := by
  have h := DirichletCharacter.norm_psiTwist_sub_psiZero_le (by linarith : (1 : ℝ) ≤ x)
    (1 : DirichletCharacter ℂ 1)
  rw [Chebyshev.psiTwist_modOne, ← ofReal_psiZero, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]

/-- Benchmark evaluation at the prime `2`: `psiZero 2 = Real.log 2 / 2`. -/
theorem psiZero_two : psiZero 2 = Real.log 2 / 2 := by
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hpsi : Chebyshev.psi 2 = Real.log 2 := by
    rw [Chebyshev.psi_eq_sum_Icc, hfl]
    have hIcc : Finset.Icc 0 2 = {0, 1, 2} := by decide
    rw [hIcc]
    simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  rw [psiZero_eq_ite, hfl, hpsi, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  split_ifs with h
  · ring
  · exfalso; exact h ⟨by norm_num, by norm_num⟩

/-- Benchmark evaluation off the integers at `5 / 2`: `psiZero (5 / 2) = Real.log 2`. -/
theorem psiZero_five_halves : psiZero (5 / 2) = Real.log 2 := by
  have hfl : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hpsi : Chebyshev.psi (5 / 2) = Real.log 2 := by
    rw [Chebyshev.psi_eq_sum_Icc, hfl]
    have hIcc : Finset.Icc 0 2 = {0, 1, 2} := by decide
    rw [hIcc]
    simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  rw [psiZero_eq_ite, hfl, hpsi]
  split_ifs with h
  · norm_num at h
  · rfl

/-! ### Section 2: Meromorphy, residues, and rectangular contour shift -/

/-- `riemannZeta` is meromorphic at every complex point. -/
private lemma meromorphicAt_riemannZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  have hm : MeromorphicAt (fun z : ℂ ↦ (z - 1)⁻¹ * riemannZeta₁ z) s :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
      (analyticAt_riemannZeta₁ s).meromorphicAt
  exact hm.congr hgerm.symm

/-- The explicit-formula integrand `-logDeriv riemannZeta z * x ^ z / z` is meromorphic
everywhere for `x > 0`. -/
private lemma meromorphicAt_explicitIntegrand {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) s := by
  have hmζ := meromorphicAt_riemannZeta s
  have hlog : MeromorphicAt (logDeriv riemannZeta) s := by
    rw [show logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z from
      funext fun z ↦ logDeriv_apply riemannZeta z]
    exact hmζ.deriv.div hmζ
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s
  exact (hlog.neg.mul hpow.meromorphicAt).div analyticAt_id.meromorphicAt

/-- Residue of `-logDeriv riemannZeta z * (x : ℂ) ^ z / z` at `z = 0`. -/
private lemma residue_explicitIntegrand_zero {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 0 =
      -logDeriv riemannZeta 0 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hx 0) ?_
  have hcont : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) 0 := by
    have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
    have hlog := AnalyticAt.logDeriv
      (analyticOn_riemannZeta 0 zero_ne_one) hζ0
    have hpow := (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt 0
    exact (hlog.neg.mul hpow).continuousAt
  have hlim : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) (𝓝[≠] 0)
      (𝓝 (-logDeriv riemannZeta 0)) := by
    simpa only [Complex.cpow_zero, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [sub_zero]; field_simp [hz]

/-- Residue of `-logDeriv riemannZeta z * (x : ℂ) ^ z / z` at `z = 1` equals `(x : ℂ)`. -/
private lemma residue_explicitIntegrand_one {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 1 =
      (x : ℂ) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hx 1) ?_
  have hlog1 : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 :=
    AnalyticAt.logDeriv (analyticAt_riemannZeta₁ 1)
      (by rw [riemannZeta₁_one]; exact one_ne_zero)
  have hcont : ContinuousAt
      (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * ((x : ℂ) ^ z / z)) 1 :=
    (continuousAt_const.sub
      ((continuousAt_id.sub continuousAt_const).mul hlog1.continuousAt)).mul
      (((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div
        continuousAt_id one_ne_zero)
  have hlim : Tendsto
      (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * ((x : ℂ) ^ z / z))
      (𝓝[≠] 1) (𝓝 (x : ℂ)) := by
    simpa only [sub_self, zero_mul, sub_zero, one_mul, Complex.cpow_one, div_one] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    riemannZeta₁_ne_zero_of_near_one.filter_mono nhdsWithin_le_nhds] with z (hz1 : z ≠ 1) hζ₁
  have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hlog_eq : logDeriv riemannZeta z = -(z - 1)⁻¹ + logDeriv riemannZeta₁ z := by
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1,
      riemannZeta_eq_inv_sub_mul hz1]
    field_simp [hsub1, hζ₁]
  rw [hlog_eq]; field_simp [hsub1]; ring

/-- Residue of `-logDeriv riemannZeta z * (x : ℂ) ^ z / z` at any `ρ ∉ {0, 1}`. -/
private lemma residue_explicitIntegrand_zero_point {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) ρ =
      -(zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hx ρ) ?_
  have hord : meromorphicOrderAt riemannZeta ρ = ((zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hgerm : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
    rw [meromorphicOrderAt_congr hgerm,
      meromorphicOrderAt_mul hinv_an.meromorphicAt (analyticAt_riemannZeta₁ ρ).meromorphicAt]
    have hinv0 : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) ρ = 0 := by
      rw [hinv_an.meromorphicOrderAt_eq,
        hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1))]
      rfl
    rw [hinv0, zero_add, meromorphicOrderAt_riemannZeta₁_eq]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta ρ) hord
  have hlogg := AnalyticAt.logDeriv hg_an hg_ne
  have hcont : ContinuousAt
      (fun z : ℂ ↦ (-((zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) * ((x : ℂ) ^ z / z)) ρ :=
    ((continuousAt_const.add
      ((continuousAt_id.sub continuousAt_const).mul hlogg.continuousAt)).neg).mul
      (((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div continuousAt_id hρ0)
  have hlim : Tendsto
      (fun z : ℂ ↦ (-((zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) * ((x : ℂ) ^ z / z))
      (𝓝[≠] ρ) (𝓝 (-(zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ)) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ} : Set ℂ)ᶜ))
    rwa [show (-((zetaZeroOrder ρ : ℂ) + (ρ - ρ) * logDeriv g ρ)) * ((x : ℂ) ^ ρ / ρ) =
      -(zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ by ring] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  have hsubρ : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hgz' : logDeriv riemannZeta z = (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z := by
    simpa only [Int.cast_natCast] using hgz
  rw [hgz']; field_simp [hsubρ]

/-- Sum of `windingNumber * residue` for `-logDeriv riemannZeta s * x ^ s / s` inside the
rectangle `[-1/2, c] × [-T', T']`. -/
private lemma sum_windingNumber_residue_explicitIntegrand {x c T' : ℝ} (hx : 0 < x) (hc : 1 < c)
    (hT' : 0 < T') (hno_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') :
    let F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
    let z_bl : ℂ := (-1 / 2 : ℂ) - (T' : ℂ) * I
    let w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
    ∑ s ∈ insert (0 : ℂ) (insert 1 (zetaZerosInBox (-1) (T' + 1))),
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s =
      -logDeriv riemannZeta 0 + (x : ℂ) -
        ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
  intro F z_bl w_tr
  have hz_re : z_bl.re = -1 / 2 := by simp [z_bl]
  have hz_im : z_bl.im = -T' := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = T' := by simp [w_tr]
  have h0_not : (0 : ℂ) ∉ insert (1 : ℂ) (zetaZerosInBox (-1) (T' + 1)) := by
    simp only [Finset.mem_insert, zero_ne_one, false_or, mem_zetaZerosInBox]
    rintro ⟨hζ, _⟩; rw [riemannZeta_zero] at hζ; norm_num at hζ
  have h1_not : (1 : ℂ) ∉ zetaZerosInBox (-1) (T' + 1) := by
    simp only [mem_zetaZerosInBox]
    rintro ⟨hζ, _⟩; exact riemannZeta_ne_zero_of_one_le_re (by norm_num) hζ
  rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not]
  have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
      rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
      simp only [zero_re, zero_im, Set.mem_Ioo]
      exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 1 = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
      rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
      simp only [one_re, one_im, Set.mem_Ioo]
      exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  rw [hw0, hw1, one_mul, one_mul, residue_explicitIntegrand_zero hx,
    residue_explicitIntegrand_one hx]
  have hsub_box : zetaZerosInBox 0 T' ⊆ zetaZerosInBox (-1) (T' + 1) := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
    exact mem_zetaZerosInBox.mpr ⟨hζ, by linarith, hhi, by linarith⟩
  have hsum_zeros : ∑ ρ ∈ zetaZerosInBox (-1) (T' + 1),
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
        TauCeti.Contour.residue F ρ =
      -(∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
    rw [← Finset.sum_subset hsub_box, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      obtain ⟨hζ, _, _, him⟩ := mem_zetaZerosInBox.mp hρ
      obtain ⟨hgt0, hlt1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
      have hwρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp (lt_of_le_of_ne him (hno_zero ρ hζ))⟩)
      have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hgt0; linarith
      have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
      rw [hwρ, one_mul, residue_explicitIntegrand_zero_point hx hρ0 hρ1]; ring
    · intro ρ hρ hnot
      obtain ⟨hζ, hlo, hhi, _⟩ := mem_zetaZerosInBox.mp hρ
      have hgt0 : 0 < ρ.re := by
        by_contra h; push Not at h
        exact riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
      have him_gt : T' < |ρ.im| := by
        by_contra hle; push Not at hle
        exact hnot (mem_zetaZerosInBox.mpr ⟨hζ, hgt0.le, hhi, hle⟩)
      have hnotRect : ρ ∉ Complex.Rectangle z_bl w_tr := fun hmem ↦ by
        rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
          Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
        linarith [abs_le.mpr hmem.2]
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
  rw [hsum_zeros]; ring

/-- Rectangular contour-shift identity on `[-1/2, c] × [-T', T']` for `x > 0`, `c > 1`, and a
zero-free height `T' > 0`. -/
private lemma rect_contour_shift_explicitIntegrand {x c T' : ℝ} (hx : 0 < x) (hc : 1 < c)
    (hT' : 0 < T') (hno_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') :
    let F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
    ((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ t in (-T')..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        TauCeti.perronIntegrand x c t) =
      (-logDeriv riemannZeta 0 + (x : ℂ) -
        ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)) -
          (∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
          I * ∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  set z_bl : ℂ := (-1 / 2 : ℂ) - (T' : ℂ) * I
  set w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
  have hz_re : z_bl.re = -1 / 2 := by simp [z_bl]
  have hz_im : z_bl.im = -T' := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = T' := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (-1 : ℝ) (c + 1) ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro s hs
    rw [Complex.Rectangle, Complex.mem_reProdIm,
      Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hs.1.1, hz_re], by linarith [hs.1.2, hw_re]⟩,
      ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_all : Finset ℂ := insert 0 (insert 1 (zetaZerosInBox (-1) (T' + 1)))
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := by
    intro s ⟨hsU, hsS⟩
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs0 : s ≠ 0 := fun h ↦ hsS (Finset.mem_coe.mpr
      (by rw [h]; exact Finset.mem_insert_self _ _))
    have hs1 : s ≠ 1 := fun h ↦ hsS (Finset.mem_coe.mpr
      (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hsS <| Finset.mem_coe.mpr <|
      Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <| mem_zetaZerosInBox.mpr
        ⟨h0, hsU.1.1.le, by
          by_contra hgt; push Not at hgt
          exact riemannZeta_ne_zero_of_one_le_re hgt.le h0,
          abs_le.mpr ⟨hsU.2.1.le, hsU.2.2.le⟩⟩
    have hlog := AnalyticAt.logDeriv
      (analyticOn_riemannZeta s hs1) hζs
    have hpow := (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))) s
    exact ((hlog.differentiableAt.neg.mul hpow).div differentiableAt_id hs0).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, mem_zetaZerosInBox] at hmem
    rcases hmem with rfl | rfl | ⟨hζ, hlo, _, _⟩
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, zero_re, zero_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, one_re, one_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · have hgt0 : 0 < s.re := by
        by_contra h; push Not at h
        exact riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
      have hlt1 : s.re < 1 := by
        by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζ
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hno_zero s hζ (by rw [him, abs_neg, abs_of_pos hT'])
      · exact hno_zero s hζ (by rw [him, abs_of_pos hT'])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s =
      -logDeriv riemannZeta 0 + (x : ℂ) -
        ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ :=
    sum_windingNumber_residue_explicitIntegrand hx hc hT' hno_zero
  have hF_cont_front : ContinuousOn F (frontier (Complex.Rectangle z_bl w_tr)) :=
    hF_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩
  have hrect_int := Complex.integral_rectBoundary hF_cont_front
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  simp only [smul_eq_mul] at hres hrect_int
  rw [hrect_int, hsum_res] at hres
  have hright_eq : (∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)) =
      ∫ t in (-T')..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        TauCeti.perronIntegrand x c t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      simp only [F, TauCeti.perronIntegrand_def, mul_div_assoc]
  rw [← hright_eq]
  set I_bot : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)
  set I_left : ℂ := ∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
  set I_right : ℂ := ∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hI_right : I * I_right =
      2 * (π : ℂ) * I * (-logDeriv riemannZeta 0 + (x : ℂ) -
        ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
      (I_top - I_bot + I * I_left) := by
    have hres' : I_bot - I_top + I * I_right - I * I_left =
        2 * (π : ℂ) * I * (-logDeriv riemannZeta 0 + (x : ℂ) -
          ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
      simpa only [I_bot, I_top, I_left, I_right, smul_eq_mul, ofReal_neg, ofReal_div,
        ofReal_one, ofReal_ofNat] using hres
    linear_combination hres'
  have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hI_right
  have hlhs : (2 * (π : ℂ) * I)⁻¹ * (I * I_right) = ((2 * π : ℝ) : ℂ)⁻¹ * I_right := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
  exact hmul

/-! ### Section 3: Contour edge bounds and height-shift estimate -/

/-- Horizontal edge bound on `[-1/2, c] + y * I` for `2 ≤ T ≤ x` and `|y| ≥ T`. -/
private lemma norm_horizontal_explicitIntegrand_le {x T y C_hor : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hTx : T ≤ x) (hyT : T ≤ |y|) (hC_hor : 0 < C_hor)
    (hlog_bd : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * (Real.log T) ^ 2) :
    let c : ℝ := 1 + 1 / Real.log x
    ‖∫ σ in (-1 / 2 : ℝ)..c,
        -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hlogT_le : Real.log T ≤ Real.log x := Real.log_le_log (by linarith) hTx
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hc_le3 : c ≤ 3 := by
    have hinv : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2]; linarith
    linarith
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hbd_pt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c,
      ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
        (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    have hlog := hlog_bd σ hσ.1.le (hσ.2.trans hc_le3)
    have hpow_bd : ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ x * Real.exp 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      rw [← hxc]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
    have hden_ge : T ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := by
      have him : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp
      calc T ≤ |y| := hyT
        _ = |((σ : ℂ) + (y : ℂ) * I).im| := by rw [him]
        _ ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := Complex.abs_im_le_norm _
    rw [norm_div, norm_mul, norm_neg]
    have h1 := div_le_div₀ (by positivity)
      (mul_le_mul hlog hpow_bd (norm_nonneg _) (by positivity)) (by linarith) hden_ge
    have h2 : (Real.log T) ^ 2 ≤ (Real.log x) ^ 2 := by
      gcongr; exact Real.log_nonneg (by linarith)
    calc ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ *
          ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ / ‖(σ : ℂ) + (y : ℂ) * I‖
        ≤ (C_hor * (Real.log T) ^ 2) * (x * Real.exp 1) / T := h1
      _ ≤ (C_hor * (Real.log x) ^ 2) * (x * Real.exp 1) / T := by gcongr
      _ = C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
  have hlen : |c - (-1 / 2 : ℝ)| ≤ 2 + 1 / Real.log 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  calc ‖∫ σ in (-1 / 2 : ℝ)..c,
        -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖
      ≤ C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) * |c - (-1 / 2 : ℝ)| := hnorm
    _ ≤ C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) * (2 + 1 / Real.log 2) := by gcongr
    _ = C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by ring

/-- Left vertical edge bound on `-1/2 + [-T', T'] * I` for all `2 ≤ T ≤ x` and
`T ≤ T' ≤ T + 1`. -/
private lemma norm_left_explicitIntegrand_le {x T T' C_left : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hTx : T ≤ x) (hT'lo : T ≤ T') (hT'hi : T' ≤ T + 1)
    (hC_left : 0 < C_left)
    (hleft : ∀ y : ℝ,
      ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ C_left * Real.log (|y| + 2)) :
    ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      48 * C_left * (x * (Real.log x) ^ 2 / T) := by
  have hx_pos : 0 < x := by linarith
  have hT'_pos : 0 < T' := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hle_int : ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y in (-T')..T', (6 * C_left * Real.log x * x ^ (-1 / 2 : ℝ)) * (2 / (1 + |y|)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
    · filter_upwards with y hy
      have hy_abs : |y| ≤ T' := abs_le.mpr ⟨hy.1.le, hy.2⟩
      have hlog_y : Real.log (|y| + 2) ≤ 3 * Real.log x := by
        have hsq : 4 ≤ x ^ 2 := by nlinarith
        have h1 : |y| + 2 ≤ x ^ 3 := by nlinarith
        calc Real.log (|y| + 2) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) h1
          _ = 3 * Real.log x := by rw [Real.log_pow]; ring
      have hld : ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          3 * C_left * Real.log x := by
        have hcast : ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by push_cast; ring
        rw [hcast]
        calc ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖
            ≤ C_left * Real.log (|y| + 2) := hleft y
          _ ≤ C_left * (3 * Real.log x) := by gcongr
          _ = 3 * C_left * Real.log x := by ring
      have hpow : ‖(x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ = x ^ (-1 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
      have hden : (1 + |y|) / 4 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        have h1 : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
          have h := Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
          have hre : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re = -1 / 2 := by simp
          rw [hre, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num] at h
          exact h
        have h2 : |y| ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
          have h := Complex.abs_im_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
          simpa using h
        linarith
      rw [norm_div, norm_mul, norm_neg, hpow]
      calc ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
            x ^ (-1 / 2 : ℝ) / ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖
          ≤ (3 * C_left * Real.log x) * x ^ (-1 / 2 : ℝ) / ((1 + |y|) / 4) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = (6 * C_left * Real.log x * x ^ (-1 / 2 : ℝ)) * (2 / (1 + |y|)) := by
            field_simp; ring
    · exact (continuous_const.mul (continuous_const.div
        (continuous_const.add continuous_abs)
        (fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne'))).intervalIntegrable _ _
  have hint_abs : ∫ y in (-T')..T', (2 : ℝ) / (1 + |y|) = 4 * Real.log (1 + T') := by
    have hcont_f : Continuous fun y : ℝ ↦ (2 : ℝ) / (1 + |y|) :=
      continuous_const.div (continuous_const.add continuous_abs)
        (fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne')
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (-T') 0) (hcont_f.intervalIntegrable 0 T')]
    have hpos_int : ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) = 2 * Real.log (1 + T') := by
      have hcongr : ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) =
          ∫ y in (0 : ℝ)..T', (2 : ℝ) * (1 + y)⁻¹ :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hT'_pos.le] at hy
          rw [abs_of_nonneg hy.1, div_eq_mul_inv]
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hftc : ∫ y in (0 : ℝ)..T', (1 + y)⁻¹ = Real.log (1 + T') := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y ↦ Real.log (1 + y)) (f' := fun y ↦ (1 + y)⁻¹)
          (fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy
            have hd : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 y := (hasDerivAt_id y).const_add 1
            simpa using hd.log (by linarith [hy.1]))
          ((continuousOn_const.add continuousOn_id).inv₀ (fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy
            change (1 : ℝ) + y ≠ 0; linarith [hy.1])).intervalIntegrable
        simpa only [add_zero, Real.log_one, sub_zero] using h
      rw [hftc]
    have hneg_int : ∫ y in (-T')..(0 : ℝ), (2 : ℝ) / (1 + |y|) =
        ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) := by
      simpa only [neg_zero, abs_neg] using
        (intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ (2 : ℝ) / (1 + |y|))
          (a := 0) (b := T')).symm
    rw [hneg_int, hpos_int]; ring
  rw [intervalIntegral.integral_const_mul, hint_abs] at hle_int
  have hlog1T : Real.log (1 + T') ≤ 2 * Real.log x := by
    have h1 : 1 + T' ≤ x ^ 2 := by nlinarith
    calc Real.log (1 + T') ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log x := by rw [Real.log_pow]; ring
  have hlog1T_nn : 0 ≤ Real.log (1 + T') := Real.log_nonneg (by linarith)
  have hxm : x ^ (-1 / 2 : ℝ) ≤ x / T :=
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)).trans
      ((one_le_div (by linarith)).mpr hTx)
  calc ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖
      ≤ (6 * C_left * Real.log x * x ^ (-1 / 2 : ℝ)) * (4 * Real.log (1 + T')) := hle_int
    _ ≤ (6 * C_left * Real.log x * (x / T)) * (4 * (2 * Real.log x)) := by gcongr
    _ = 48 * C_left * (x * (Real.log x) ^ 2 / T) := by ring

/-- Shifting the truncated zero sum from height `T' ∈ [T, T + 1]` down to `T` incurs error
`O(x * (log x) ^ 2 / T)` for all `2 ≤ T ≤ x`. -/
private lemma norm_zero_sum_sdiff_le {x T T' C_cnt : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hTx : T ≤ x) (hT'hi : T' ≤ T + 1) (hC_cnt : 0 < C_cnt)
    (hcnt : ((zetaZeroCount 0 (T + 1) - zetaZeroCount 0 T : ℕ) : ℝ) ≤
      C_cnt * Real.log (T + 2)) :
    ‖∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      (2 * C_cnt / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hsub_T1 : zetaZerosInBox 0 T ⊆ zetaZerosInBox 0 (T + 1) := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
    exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
  have hsub_sdiff : zetaZerosInBox 0 T' \ zetaZerosInBox 0 T ⊆
      zetaZerosInBox 0 (T + 1) \ zetaZerosInBox 0 T := fun ρ hρ ↦ by
    obtain ⟨hT', hnot⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hT'
    exact Finset.mem_sdiff.mpr ⟨mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hT'hi⟩, hnot⟩
  have hnat_cnt : ∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T, zetaZeroOrder ρ ≤
      zetaZeroCount 0 (T + 1) - zetaZeroCount 0 T := by
    have hsplit : ∑ ρ ∈ zetaZerosInBox 0 (T + 1) \ zetaZerosInBox 0 T, zetaZeroOrder ρ +
        zetaZeroCount 0 T = zetaZeroCount 0 (T + 1) :=
      Finset.sum_sdiff hsub_T1
    have hle := Finset.sum_le_sum_of_subset (f := zetaZeroOrder) hsub_sdiff
    omega
  have hlog_T2 : Real.log (T + 2) ≤ 2 * Real.log x := by
    have h1 : T + 2 ≤ x ^ 2 := by nlinarith
    calc Real.log (T + 2) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log x := by rw [Real.log_pow]; ring
  have hrat : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
  calc ‖∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
      ≤ ∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℝ) * (x / T) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ by
          obtain ⟨hT', hnot⟩ := Finset.mem_sdiff.mp hρ
          obtain ⟨hζ, hlo, hhi, _⟩ := mem_zetaZerosInBox.mp hT'
          have him_gt : T < |ρ.im| := by
            by_contra hle; push Not at hle
            exact hnot (mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
          have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
            exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hhi).trans_eq (Real.rpow_one x)
          rw [mul_div_assoc, norm_mul, norm_div, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ hx_pos.le hpow (by linarith) (him_gt.le.trans (Complex.abs_im_le_norm ρ)))
            (Nat.cast_nonneg _))
    _ = ((∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T, zetaZeroOrder ρ : ℕ) : ℝ) * (x / T) := by
          rw [← Finset.sum_mul]; push_cast; rfl
    _ ≤ ((zetaZeroCount 0 (T + 1) - zetaZeroCount 0 T : ℕ) : ℝ) * (x / T) := by gcongr
    _ ≤ (C_cnt * Real.log (T + 2)) * (x / T) := by gcongr
    _ ≤ (C_cnt * (2 * Real.log x)) * (x / T) * 1 := by rw [mul_one]; gcongr
    _ ≤ (C_cnt * (2 * Real.log x)) * (x / T) * (Real.log x / Real.log 2) := by gcongr
    _ = (2 * C_cnt / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by ring

/-! ### Section 4: Continuous-parameter truncated explicit formulas -/

/-- **Continuous-parameter truncated explicit formula for `RiemannZeta.psiZero`**: there exists an
absolute constant `C > 0` such that for all real `x ≥ 2` and `2 ≤ T ≤ x`,
`‖(psiZero x : ℂ) - x + ∑_{|Im ρ| ≤ T} m_ρ * x ^ ρ / ρ‖ ≤
  C * (log x * min 1 (x / (T * Real.distOtherPrimePow x)) + x * (log x) ^ 2 / T)`,
proved under standard Lean axioms. -/
theorem exists_psiZero_truncated_explicit_formula_real :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → T ≤ x →
      ‖(psiZero x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        C * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) +
          x * (Real.log x) ^ 2 / T) := by
  obtain ⟨C_per, hC_per, hper⟩ :=
    DirichletCharacter.exists_perron_twist_vonMangoldt_error_le_distOtherPrimePow
  obtain ⟨C_hor, hC_hor, hhor⟩ := exists_good_height_and_logDeriv_bound
  obtain ⟨C_left, hC_left, hleft⟩ := exists_norm_logDeriv_riemannZeta_neg_half_le
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := exists_zetaZeroCount_unit_strip_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_res0 : ℝ := ‖logDeriv riemannZeta 0‖ / (Real.log 2) ^ 2
  set C_h : ℝ := (2 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2)) / (2 * π)
  set C_l : ℝ := (48 * C_left) / (2 * π)
  set C_sh : ℝ := 2 * C_cnt / Real.log 2
  set C_tot : ℝ := C_per + C_res0 + C_h + C_l + C_sh
  refine ⟨C_tot, by positivity, fun x T hx2 hT hTx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor T hT
  have hT'_pos : 0 < T' := by linarith
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  set I_top : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)
  set I_bot : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  set I_left : ℂ := ∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
  set I_per : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T')..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
      TauCeti.perronIntegrand x c t
  have hper_T : ‖I_per - (psiZero x : ℂ)‖ ≤
      C_per * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) +
        x * (Real.log x) ^ 2 / T) := by
    have h1 := hper (1 : DirichletCharacter ℂ 1) x T' hx2 (by linarith)
    rw [DirichletCharacter.LFunction_modOne_eq, ← ofReal_psiZero] at h1
    have hdist_pos : 0 < Real.distOtherPrimePow x := Real.distOtherPrimePow_pos x
    have hmin_le : min 1 (x / (T' * Real.distOtherPrimePow x)) ≤
        min 1 (x / (T * Real.distOtherPrimePow x)) :=
      min_le_min_left 1 (div_le_div_of_nonneg_left hx_pos.le (by positivity) (by gcongr))
    exact h1.trans (by gcongr)
  have hdiv_res := rect_contour_shift_explicitIntegrand hx_pos hc_gt1 hT'_pos hno_zero
  have hI_top :
      ‖I_top‖ ≤ C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) :=
    norm_horizontal_explicitIntegrand_le hx2 hT hTx (by rwa [abs_of_pos hT'_pos]) hC_hor
      (fun σ h1 h2 ↦ (hhor_bd σ h1 h2).1)
  have hI_bot :
      ‖I_bot‖ ≤ C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) :=
    norm_horizontal_explicitIntegrand_le hx2 hT hTx (by rwa [abs_neg, abs_of_pos hT'_pos]) hC_hor
      (fun σ h1 h2 ↦ by
        rw [show (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = (σ : ℂ) - (T' : ℂ) * I by push_cast; ring]
        exact (hhor_bd σ h1 h2).2)
  have hI_left : ‖I_left‖ ≤ 48 * C_left * (x * (Real.log x) ^ 2 / T) :=
    norm_left_explicitIntegrand_le hx2 hT hTx hT'lo hT'hi hC_left hleft
  have hsh := norm_zero_sum_sdiff_le hx2 hT hTx hT'hi hC_cnt (hcnt T (by linarith))
  have hsub_T : zetaZerosInBox 0 T ⊆ zetaZerosInBox 0 T' := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
    exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hT'lo⟩
  have hsplit_Z :
      ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
      (∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
      (∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) :=
    (Finset.sum_sdiff hsub_T).symm.trans (add_comm _ _)
  have hdiff_id : (psiZero x : ℂ) - (x : ℂ) +
      ∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
      -(I_per - (psiZero x : ℂ)) + (-logDeriv riemannZeta 0) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) -
      ∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
    linear_combination hdiv_res - hsplit_Z
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hres0_bd : ‖logDeriv riemannZeta 0‖ ≤ C_res0 * (x * (Real.log x) ^ 2 / T) := by
    have h1_le : (1 : ℝ) ≤ x * (Real.log x) ^ 2 / (T * (Real.log 2) ^ 2) := by
      have hxT : (1 : ℝ) ≤ x / T := (one_le_div (by linarith)).mpr hTx
      have hsq : (1 : ℝ) ≤ (Real.log x) ^ 2 / (Real.log 2) ^ 2 :=
        (one_le_div (by positivity)).mpr (by gcongr)
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (x / T) * ((Real.log x) ^ 2 / (Real.log 2) ^ 2) :=
              mul_le_mul hxT hsq zero_le_one (by positivity)
        _ = x * (Real.log x) ^ 2 / (T * (Real.log 2) ^ 2) := by ring
    calc ‖logDeriv riemannZeta 0‖ = ‖logDeriv riemannZeta 0‖ * 1 := (mul_one _).symm
      _ ≤ ‖logDeriv riemannZeta 0‖ * (x * (Real.log x) ^ 2 / (T * (Real.log 2) ^ 2)) := by gcongr
      _ = C_res0 * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_res0]; ring
  have hedges : (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ ≤
      (C_h + C_l) * (x * (Real.log x) ^ 2 / T) := by
    have h1 : ‖I_top - I_bot + I * I_left‖ ≤ ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ :=
      (norm_add_le _ _).trans <| by
        rw [norm_mul, Complex.norm_I, one_mul]; gcongr; exact norm_sub_le I_top I_bot
    calc (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖
        ≤ (2 * π)⁻¹ * ((2 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2) + 48 * C_left) *
            (x * (Real.log x) ^ 2 / T)) := by gcongr; linarith
      _ = (C_h + C_l) * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_h, C_l]; ring
  rw [hdiff_id]
  have htri : ‖-(I_per - (psiZero x : ℂ)) + (-logDeriv riemannZeta 0) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) -
      ∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      ‖I_per - (psiZero x : ℂ)‖ + ‖logDeriv riemannZeta 0‖ +
      (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ +
      ‖∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := by
    refine (norm_sub_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hnorm_2piI]
    gcongr
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg, norm_neg])
  have hjump_nn : 0 ≤ Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) :=
    mul_nonneg hlogx_pos.le
      (le_min zero_le_one (div_nonneg hx_pos.le
        (mul_nonneg (by linarith) (Real.distOtherPrimePow_pos x).le)))
  have hrem_nn : 0 ≤ (C_res0 + C_h + C_l + C_sh) *
      (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x))) :=
    mul_nonneg (by positivity) hjump_nn
  dsimp only [C_tot]; linarith

/-- **Continuous-parameter truncated explicit formula for `Chebyshev.psi`**: there exists an
absolute constant `C > 0` such that for all real `x ≥ 2` and `2 ≤ T ≤ x`,
`‖(Chebyshev.psi x : ℂ) - x + ∑_{|Im ρ| ≤ T} m_ρ * x ^ ρ / ρ‖ ≤ C * (x * (log x) ^ 2 / T)`,
proved under standard Lean axioms. -/
theorem exists_psi_truncated_explicit_formula_real :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → T ≤ x →
      ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        C * (x * (Real.log x) ^ 2 / T) := by
  obtain ⟨C₀, hC₀, hzero⟩ := exists_psiZero_truncated_explicit_formula_real
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ + (C₀ + 1) / Real.log 2, by positivity, fun x T hx2 hT hTx ↦ ?_⟩
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hlog_le : Real.log x ≤ (1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by
    have hxT : (1 : ℝ) ≤ x / T := (one_le_div (by linarith)).mpr hTx
    have hrat : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
    calc Real.log x = Real.log x * 1 * 1 := by ring
      _ ≤ Real.log x * (Real.log x / Real.log 2) * (x / T) := by gcongr
      _ = (1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by ring
  have hjump : Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) ≤
      (1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) :=
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) hlogx_pos.le).trans_eq (mul_one _)).trans hlog_le
  have h1 := hzero x T hx2 hT hTx
  have h2 : ‖(Chebyshev.psi x : ℂ) - (psiZero x : ℂ)‖ ≤ Real.log x := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_psi_sub_psiZero_le_log hx2
  have htri : ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
      ∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      ‖(Chebyshev.psi x : ℂ) - (psiZero x : ℂ)‖ +
      ‖(psiZero x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := by
    have h := norm_add_le ((Chebyshev.psi x : ℂ) - (psiZero x : ℂ))
      ((psiZero x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ)
    rwa [← add_assoc, sub_add_sub_cancel] at h
  calc ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
      ≤ Real.log x + C₀ * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) +
          x * (Real.log x) ^ 2 / T) := by linarith
    _ ≤ (1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) +
          C₀ * ((1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) +
            x * (Real.log x) ^ 2 / T) := by gcongr
    _ = (C₀ + (C₀ + 1) / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by ring

/-- **Continuous-parameter truncated explicit formula for `Chebyshev.psi` down to `T = 1`**:
there exists an absolute constant `C > 0` such that for all real `x ≥ 2` and `1 ≤ T ≤ x`,
`‖(Chebyshev.psi x : ℂ) - x + ∑_{|Im ρ| ≤ T} m_ρ * x ^ ρ / ρ‖ ≤
  C * (x / T * (log (x * T)) ^ 2)`, proved under standard Lean axioms. -/
theorem exists_psi_truncated_explicit_formula_log_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 1 ≤ T → T ≤ x →
      ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        C * (x / T * (Real.log (x * T)) ^ 2) := by
  obtain ⟨C₀, hC₀, hreal⟩ := exists_psi_truncated_explicit_formula_real
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set M₂ : ℝ := ∑ ρ ∈ zetaZerosInBox 0 2, (zetaZeroOrder ρ : ℝ) / ‖ρ‖
  have hM₂_nn : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C₀ + 2 * M₂ / (Real.log 2) ^ 2, by positivity, fun x T hx2 hT1 hTx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_le : Real.log x ≤ Real.log (x * T) :=
    Real.log_le_log hx_pos (le_mul_of_one_le_right hx_pos.le hT1)
  have hlog_sq_le : (Real.log x) ^ 2 ≤ (Real.log (x * T)) ^ 2 := by
    gcongr; exact Real.log_nonneg (by linarith)
  rcases le_or_gt 2 T with hT2 | hTlt2
  · have h1 := hreal x T hx2 hT2 hTx
    have h2 : x * (Real.log x) ^ 2 / T ≤ x / T * (Real.log (x * T)) ^ 2 := by
      rw [show x * (Real.log x) ^ 2 / T = x / T * (Real.log x) ^ 2 by ring]; gcongr
    have hC_le : C₀ ≤ C₀ + 2 * M₂ / (Real.log 2) ^ 2 := le_add_of_nonneg_right (by positivity)
    exact h1.trans (mul_le_mul hC_le h2 (by positivity) (by positivity))
  · have h1 := hreal x 2 hx2 le_rfl hx2
    have hmain : x * (Real.log x) ^ 2 / 2 ≤ x / T * (Real.log (x * T)) ^ 2 := by
      rw [show x * (Real.log x) ^ 2 / 2 = x / 2 * (Real.log x) ^ 2 by ring]
      exact mul_le_mul (div_le_div_of_nonneg_left hx_pos.le hT_pos hTlt2.le) hlog_sq_le
        (sq_nonneg _) (by positivity)
    have hsub : zetaZerosInBox 0 T ⊆ zetaZerosInBox 0 2 := fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
      exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hTlt2.le⟩
    have hsplit : ∑ ρ ∈ zetaZerosInBox 0 2, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
        (∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
        (∑ ρ ∈ zetaZerosInBox 0 2 \ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) :=
      (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
    have hid : (Chebyshev.psi x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
        ((Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ zetaZerosInBox 0 2, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
        ∑ ρ ∈ zetaZerosInBox 0 2 \ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
      linear_combination -hsplit
    have htail : ‖∑ ρ ∈ zetaZerosInBox 0 2 \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤ x * M₂ := by
      calc ‖∑ ρ ∈ zetaZerosInBox 0 2 \ zetaZerosInBox 0 T,
              (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
          ≤ ∑ ρ ∈ zetaZerosInBox 0 2 \ zetaZerosInBox 0 T,
              x * ((zetaZeroOrder ρ : ℝ) / ‖ρ‖) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ by
              have hρ2 : ρ ∈ zetaZerosInBox 0 2 := (Finset.mem_sdiff.mp hρ).1
              have hhi : ρ.re ≤ 1 := (mem_zetaZerosInBox.mp hρ2).2.2.1
              have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
                exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hhi).trans_eq
                  (Real.rpow_one x)
              rw [norm_div, norm_mul, Complex.norm_natCast]
              calc (zetaZeroOrder ρ : ℝ) * ‖(x : ℂ) ^ ρ‖ / ‖ρ‖
                  ≤ (zetaZeroOrder ρ : ℝ) * x / ‖ρ‖ := by gcongr
                _ = x * ((zetaZeroOrder ρ : ℝ) / ‖ρ‖) := by ring)
        _ = x * ∑ ρ ∈ zetaZerosInBox 0 2 \ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℝ) / ‖ρ‖ :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ x * M₂ := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                fun _ _ _ ↦ by positivity) hx_pos.le
    have hx_le : x ≤ 2 * (x / T) :=
      calc x = T * (x / T) := (mul_div_cancel₀ x hT_pos.ne').symm
        _ ≤ 2 * (x / T) := mul_le_mul_of_nonneg_right hTlt2.le (by positivity)
    have hlog_one : (1 : ℝ) ≤ (Real.log (x * T)) ^ 2 / (Real.log 2) ^ 2 :=
      (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hlog2.le (hlogx_ge.trans hlogx_le) 2)
    have htail_bd : x * M₂ ≤ (2 * M₂ / (Real.log 2) ^ 2) * (x / T * (Real.log (x * T)) ^ 2) := by
      calc x * M₂ = x * M₂ * 1 := (mul_one _).symm
        _ ≤ (2 * (x / T)) * M₂ * ((Real.log (x * T)) ^ 2 / (Real.log 2) ^ 2) := by gcongr
        _ = (2 * M₂ / (Real.log 2) ^ 2) * (x / T * (Real.log (x * T)) ^ 2) := by ring
    rw [hid]
    calc ‖((Chebyshev.psi x : ℂ) - (x : ℂ) +
            ∑ ρ ∈ zetaZerosInBox 0 2, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
          ∑ ρ ∈ zetaZerosInBox 0 2 \ zetaZerosInBox 0 T,
            (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
        ≤ ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
            ∑ ρ ∈ zetaZerosInBox 0 2, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ +
          ‖∑ ρ ∈ zetaZerosInBox 0 2 \ zetaZerosInBox 0 T,
            (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := norm_sub_le _ _
      _ ≤ C₀ * (x * (Real.log x) ^ 2 / 2) + x * M₂ := add_le_add h1 htail
      _ ≤ C₀ * (x / T * (Real.log (x * T)) ^ 2) +
            (2 * M₂ / (Real.log 2) ^ 2) * (x / T * (Real.log (x * T)) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hmain hC₀.le) htail_bd
      _ = (C₀ + 2 * M₂ / (Real.log 2) ^ 2) * (x / T * (Real.log (x * T)) ^ 2) := by ring

end RiemannZeta
