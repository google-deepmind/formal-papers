module

public import PaperLib.NumberTheory.BhargavaFactorial.PolyaFactorial
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
public import TauCeti.NumberTheory.NumberField.DedekindZeta

import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi

/-!
# Euler–Kronecker Constants and Pólya–Ostrowski Norm Recurrence Dirichlet Series

This module defines the Euler--Kronecker constant $\gamma_K$ of a number field $K$ as the
constant term in the Laurent expansion of $\zeta_K'(s) / \zeta_K(s)$ at $s = 1$, proves
$\gamma_{\mathbb{Q}} = \gamma$, establishes the two-term Laurent expansion
\[
  \zeta(s)\left(-\frac{\zeta_K'(s)}{\zeta_K(s)}\right)
  = \frac{1}{(s - 1)^2} + \frac{\gamma - \gamma_K}{s - 1} + O(1)
\]
near $s = 1$, defines the Pólya--Ostrowski logarithmic norm recurrence
$b_K(n) = \log \mathrm{Nm}_{K/\mathbb{Q}}([n]!_{\mathcal{O}_K}[n-1]!_{\mathcal{O}_K}^{-1})$,
identifies $b_K = 1 \star \Lambda_K$ as the Dirichlet divisor sum of the ideal von Mangoldt
coefficients, and proves $\sum_{n \ge 1} b_K(n) n^{-s} = \zeta(s)(-\zeta_K'(s)/\zeta_K(s))$ for
$\mathrm{Re}(s) > 1$.

## Main declarations

- `NumberField.eulerKroneckerConstant`, `NumberField.eulerKroneckerConstant_def`,
  `NumberField.tendsto_neg_logDeriv_dedekindZeta_sub`,
  `NumberField.eulerKroneckerConstant_rat`,
  `NumberField.isBigO_riemannZeta_mul_neg_logDeriv_dedekindZeta_sub`: the Euler--Kronecker
  constant $\gamma_K$, its evaluation $\gamma_{\mathbb{Q}} = \gamma$, and the Laurent expansion of
  $\zeta(s)(-\zeta_K'(s)/\zeta_K(s))$ at $s = 1$.
- `NumberField.polyaLogRecurrence`, `NumberField.polyaLogRecurrence_def`,
  `NumberField.polyaLogRecurrence_zero`, `NumberField.polyaLogRecurrence_nonneg`,
  `NumberField.polyaLogRecurrence_eq_sum_primeVonMangoldtCoeff`,
  `NumberField.sum_Icc_polyaLogRecurrence_eq_log_absNorm`,
  `NumberField.sum_Icc_polyaLogRecurrence_eq_sum_primePsi`,
  `NumberField.LSeriesHasSum_polyaLogRecurrence`,
  `NumberField.LSeries_polyaLogRecurrence_eq`: the Pólya--Ostrowski norm recurrence $b_K(n)$,
  divisor-sum and Chebyshev-$\psi_K$ partial-sum identities, and Dirichlet series identity on
  $\mathrm{Re}(s) > 1$.

## References

* Brian Diaz, *Bhargava Gamma functions for determinant-admissible sets*, arXiv:2607.26321
  (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain NumberField TauCeti
open scoped BigOperators nonZeroDivisors NumberField Topology

namespace NumberField

section EulerKroneckerConstant

/-- The Euler--Kronecker constant $\gamma_K$ of a number field $K$, defined as the constant term
in the Laurent expansion $\frac{\zeta_K'(s)}{\zeta_K(s)} = \frac{-1}{s - 1} + \gamma_K + O(s - 1)$
at $s = 1$. -/
def eulerKroneckerConstant (K : Type*) [Field K] [NumberField K] : ℝ :=
  limUnder (𝓝[>] (1 : ℝ)) fun σ : ℝ ↦
    (deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ) +
      1 / ((σ : ℂ) - 1)).re

/-- Definitional unfolding of `NumberField.eulerKroneckerConstant`. -/
theorem eulerKroneckerConstant_def (K : Type*) [Field K] [NumberField K] :
    eulerKroneckerConstant K =
      limUnder (𝓝[>] (1 : ℝ)) fun σ : ℝ ↦
        (deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ) +
          1 / ((σ : ℂ) - 1)).re := by
  rfl

private lemma exists_differentiableAt_one_eq_neg_logDeriv_dedekindZeta_sub
    (K : Type*) [Field K] [NumberField K] :
    ∃ F : ℂ → ℂ, DifferentiableAt ℂ F 1 ∧
      ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1,
        F s = -deriv (dedekindZeta K) s / dedekindZeta K s - 1 / (s - 1) := by
  obtain ⟨G, hG, hGζ⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K
  set U : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU1 : U ∈ 𝓝 (1 : ℂ) := hU.mem_nhds
    (TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by simp))
  set ρ : ℂ := (dedekindZeta_residue K : ℂ)
  set H : ℂ → ℂ := fun s ↦ (s - 1) * G s + ρ
  have hH : DifferentiableOn ℂ H U := ((differentiableOn_id.sub_const 1).mul hG).add_const ρ
  have hH1 : DifferentiableAt ℂ H 1 := hH.differentiableAt hU1
  have hH1_ne : H 1 ≠ 0 := by simpa [H, ρ] using dedekindZeta_residue_ne_zero K
  have hH_deriv_at : DifferentiableAt ℂ (deriv H) 1 := (hH.deriv hU).differentiableAt hU1
  refine ⟨fun s ↦ -(deriv H s / H s), (hH_deriv_at.div hH1 hH1_ne).neg, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hU1] with s hsU hs_re
  have hs_ne : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs_re
  have hHζ_nhds : ∀ᶠ z in 𝓝 s, H z = (z - 1) * dedekindZeta K z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_re] with z hz
    have hz_ne : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
    simp only [H, hGζ z hz]
    field_simp [hz_ne]
    ring
  have hH_ne : H s ≠ 0 := by
    rw [EventuallyEq.eq_of_nhds hHζ_nhds]
    exact mul_ne_zero hs_ne (dedekindZeta_ne_zero_of_one_lt_re hs_re)
  have hL : logDeriv (dedekindZeta K) s = logDeriv (H / fun z ↦ z - 1) s :=
    (logDeriv_congr_nhds <| hHζ_nhds.mono fun z hz ↦ by
      have hz_ne : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        rw [h] at hz; simp [H, ρ, dedekindZeta_residue_ne_zero K] at hz
      simp only [Pi.div_apply, hz, mul_div_cancel_left₀ _ hz_ne]).eq_of_nhds
  rw [neg_div,
    show deriv (dedekindZeta K) s / dedekindZeta K s = logDeriv (dedekindZeta K) s from rfl,
    hL, logDeriv_div (g := fun z ↦ z - 1) s hH_ne hs_ne
      (hH.differentiableAt (hU.mem_nhds hsU)) (differentiableAt_id.sub_const 1),
    logDeriv_apply H, logDeriv_apply (· - 1), deriv_sub_const, deriv_id'', div_eq_mul_inv]
  ring

private lemma real_dedekindZeta_of_real {K : Type*} [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) :
    (dedekindZeta K (σ : ℂ)).im = 0 := by
  have hsum : Summable (LSeries.term (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) (σ : ℂ)) :=
    (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by simpa using hσ)
  rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K (σ : ℂ), LSeries,
    Complex.im_tsum hsum, ← tsum_zero]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · rw [LSeries.term_of_ne_zero hn]
    have hcast : (TauCeti.dedekindZetaCoeff K n : ℂ) / (n : ℂ) ^ (σ : ℂ) =
        (((TauCeti.dedekindZetaCoeff K n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [hcast, Complex.ofReal_im]

private lemma real_deriv_dedekindZeta_of_real {K : Type*} [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) :
    (deriv (dedekindZeta K) (σ : ℂ)).im = 0 := by
  obtain ⟨G, hG, hGζ⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K
  have hU : IsOpen {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableAt ℂ (dedekindZeta K) (σ : ℂ) := by
    have hG_at : DifferentiableAt ℂ G (σ : ℂ) := hG.differentiableAt <| hU.mem_nhds
      (TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by simpa using hσ.le))
    have hsub_ne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ.ne')
    have hnhds : (fun s : ℂ ↦ G s + (dedekindZeta_residue K : ℂ) / (s - 1)) =ᶠ[𝓝 (σ : ℂ)]
        dedekindZeta K := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simpa using hσ)] with z hz
      simp [hGζ z hz]
    exact ((hG_at.add (differentiableAt_const _ |>.div (differentiableAt_id.sub_const 1)
      hsub_ne)).congr_of_eventuallyEq hnhds.symm)
  have hd : HasDerivAt (fun t : ℝ ↦ dedekindZeta K (t : ℂ))
      (deriv (dedekindZeta K) (σ : ℂ)) σ :=
    hdiff.hasDerivAt.comp_ofReal
  have him : HasDerivAt (⇑Complex.imCLM ∘ fun t : ℝ ↦ dedekindZeta K (t : ℂ))
      (deriv (dedekindZeta K) (σ : ℂ)).im σ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ hd
  have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 σ := hasDerivAt_const σ 0
  have heq : (fun t : ℝ ↦ (dedekindZeta K (t : ℂ)).im) =ᶠ[𝓝 σ] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_Ioi (a := (1 : ℝ))).mem_nhds hσ] with t ht
    exact real_dedekindZeta_of_real ht
  exact (him.congr_of_eventuallyEq heq.symm).unique hzero

/-- As `s → 1` from the half-plane `{s : ℂ | 1 < s.re}`,
`-ζ_K'(s) / ζ_K(s) - 1 / (s - 1) → -γ_K`. -/
theorem tendsto_neg_logDeriv_dedekindZeta_sub (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun s : ℂ ↦ -deriv (dedekindZeta K) s / dedekindZeta K s - 1 / (s - 1))
      (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (-(eulerKroneckerConstant K : ℂ))) := by
  obtain ⟨F, hF_diff, hF_eq⟩ := exists_differentiableAt_one_eq_neg_logDeriv_dedekindZeta_sub K
  have hF_lim : Tendsto F (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (F 1)) :=
    hF_diff.continuousAt.continuousWithinAt
  have hlim_c : Tendsto
      (fun s : ℂ ↦ -deriv (dedekindZeta K) s / dedekindZeta K s - 1 / (s - 1))
      (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (F 1)) :=
    hF_lim.congr' (hF_eq.mono fun _ h ↦ h)
  have hreal_maps : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[{s : ℂ | 1 < s.re}] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Complex.continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    simpa using hσ
  have hlim_real : Tendsto
      (fun σ : ℝ ↦
        (deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ) +
          1 / ((σ : ℂ) - 1)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 (-(F 1).re)) := by
    have h1 := (Complex.continuous_re.tendsto (F 1)).comp (hlim_c.comp hreal_maps)
    refine h1.neg.congr fun σ ↦ ?_
    simp only [Function.comp_apply, Complex.sub_re, Complex.add_re, neg_div, Complex.neg_re]
    ring
  have hγ_eq : eulerKroneckerConstant K = -(F 1).re := by
    rw [eulerKroneckerConstant_def, hlim_real.limUnder_eq]
  have hF1_im : (F 1).im = 0 := by
    have h1 := (Complex.continuous_im.tendsto (F 1)).comp (hlim_c.comp hreal_maps)
    have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] (1 : ℝ)) (𝓝 0) := tendsto_const_nhds
    refine tendsto_nhds_unique (h1.congr' ?_) h0
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have h1im := real_dedekindZeta_of_real (K := K) hσ
    have h2im := real_deriv_dedekindZeta_of_real (K := K) hσ
    have h3im : (((σ : ℂ) - 1)).im = 0 := by simp
    simp only [Function.comp_apply, Complex.sub_im, Complex.neg_im, Complex.div_im,
      h1im, h2im, h3im, Complex.one_im]
    ring
  have hF1_eq : F 1 = -(eulerKroneckerConstant K : ℂ) := by
    apply Complex.ext
    · simp [hγ_eq]
    · simp [hF1_im]
  rwa [hF1_eq] at hlim_c

private lemma tendsto_one_add_nat_inv :
    Tendsto (fun n : ℕ ↦ (1 : ℂ) + ((n + 1 : ℂ))⁻¹) atTop (𝓝[{s : ℂ | 1 < s.re}] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
  · have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1
    have hcast : (fun n : ℕ ↦ (1 : ℂ) + ((n + 1 : ℂ))⁻¹) =
        fun n : ℕ ↦ (((1 : ℝ) + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
      ext n; push_cast; rfl
    rw [hcast]
    exact (Complex.continuous_ofReal.tendsto 1).comp hreal
  · simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.one_re, Complex.inv_re,
      Complex.natCast_re]
    have hpos : (0 : ℝ) < ((n + 1 : ℂ)).normSq :=
      Complex.normSq_pos.mpr (by exact_mod_cast Nat.succ_ne_zero n)
    exact lt_add_of_pos_right 1 (by positivity)

/-- Over `ℚ`, the Euler--Kronecker constant equals Euler's constant `γ`:
`NumberField.eulerKroneckerConstant ℚ = Real.eulerMascheroniConstant`. -/
@[simp]
theorem eulerKroneckerConstant_rat :
    eulerKroneckerConstant ℚ = Real.eulerMascheroniConstant := by
  have hlim_rat := tendsto_neg_logDeriv_dedekindZeta_sub ℚ
  have hdiff_all : Differentiable ℂ riemannZeta₁ := differentiable_riemannZeta₁
  have hdiff1 : DifferentiableAt ℂ riemannZeta₁ 1 := hdiff_all.differentiableAt
  have hzeta_lim : Tendsto
      (fun s : ℂ ↦ -deriv riemannZeta s / riemannZeta s - 1 / (s - 1))
      (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have hcont : Tendsto (fun s : ℂ ↦ -(deriv riemannZeta₁ s / riemannZeta₁ s))
        (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
      have h0 : ContinuousAt (fun s : ℂ ↦ deriv riemannZeta₁ s / riemannZeta₁ s) 1 :=
        (hdiff_all.deriv.continuous.continuousAt (x := 1)).div hdiff1.continuousAt (by simp)
      have h1 : Tendsto (fun s : ℂ ↦ -(deriv riemannZeta₁ s / riemannZeta₁ s))
          (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (-(deriv riemannZeta₁ 1 / riemannZeta₁ 1))) :=
        h0.neg.continuousWithinAt
      simpa using h1
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s.re)
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hζ1_ne : riemannZeta₁ s ≠ 0 := by
      intro h0
      have hzero := riemannZeta_eq_inv_sub_mul hs1
      rw [h0, mul_zero] at hzero
      exact riemannZeta_ne_zero_of_one_lt_re hs hzero
    rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1]
    field_simp [hsub, hζ1_ne]
    ring
  have hlim_rat' : Tendsto
      (fun s : ℂ ↦ -deriv riemannZeta s / riemannZeta s - 1 / (s - 1))
      (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (-(eulerKroneckerConstant ℚ : ℂ))) := by
    refine hlim_rat.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s.re)
    have hnhds : dedekindZeta ℚ =ᶠ[𝓝 s] riemannZeta := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
      rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff, ← LSeries_one_eq_riemannZeta hz]
      exact (LSeries_congr fun {n} _ ↦ by
        simp [TauCeti.dedekindZetaCoeff_rat]) z
    rw [hnhds.deriv_eq, hnhds.eq_of_nhds]
  have : (𝓝[{s : ℂ | 1 < s.re}] 1).NeBot := tendsto_one_add_nat_inv.neBot
  have heq := tendsto_nhds_unique hlim_rat' hzeta_lim
  exact Complex.ofReal_inj.mp (neg_inj.mp heq)

/-- **Laurent expansion of `ζ(s) (-ζ_K'(s) / ζ_K(s))` at `s = 1`**:
as `s → 1` with `1 < s.re`,
`ζ(s) (-ζ_K'(s) / ζ_K(s)) - ((s - 1)⁻¹ ^ 2 + (γ - γ_K) * (s - 1)⁻¹) = O(1)`. -/
theorem isBigO_riemannZeta_mul_neg_logDeriv_dedekindZeta_sub
    (K : Type*) [Field K] [NumberField K] :
    (fun s : ℂ ↦
        riemannZeta s * (-deriv (dedekindZeta K) s / dedekindZeta K s) -
          ((s - 1)⁻¹ ^ 2 + ((Real.eulerMascheroniConstant - eulerKroneckerConstant K : ℝ) : ℂ) *
            (s - 1)⁻¹)) =O[𝓝[{s : ℂ | 1 < s.re}] 1] fun _ : ℂ ↦ (1 : ℝ) := by
  obtain ⟨F, hF_diff, hF_eq⟩ := exists_differentiableAt_one_eq_neg_logDeriv_dedekindZeta_sub K
  have hF1 : F 1 = -(eulerKroneckerConstant K : ℂ) := by
    have h1 := (tendsto_neg_logDeriv_dedekindZeta_sub K).comp tendsto_one_add_nat_inv
    have h2 := (hF_diff.continuousAt.continuousWithinAt.congr'
      (hF_eq.mono fun _ h ↦ h)).comp tendsto_one_add_nat_inv
    exact tendsto_nhds_unique h2 h1
  have hF_O : (fun s : ℂ ↦ F s - F 1) =O[𝓝 1] fun s : ℂ ↦ s - 1 :=
    hF_diff.isBigO_sub
  have hζ₀_O : (fun s : ℂ ↦ riemannZeta₀ s - riemannZeta₀ 1) =O[𝓝 1] fun s : ℂ ↦ s - 1 :=
    differentiable_riemannZeta₀.differentiableAt.isBigO_sub
  have hF_bdd : IsBigO (𝓝 1) F (fun _ : ℂ ↦ (1 : ℝ)) :=
    hF_diff.continuousAt.isBigO_one ℝ
  have hζ₀_bdd : IsBigO (𝓝 1) riemannZeta₀ (fun _ : ℂ ↦ (1 : ℝ)) :=
    differentiable_riemannZeta₀.continuous.continuousAt.isBigO_one ℝ
  have hunit_bdd : (fun s : ℂ ↦ (s - 1)⁻¹ * (s - 1)) =O[𝓝[{s : ℂ | 1 < s.re}] 1]
      fun _ : ℂ ↦ (1 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s.re)
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
    simp [inv_mul_cancel₀ hsub]
  have hF_sub_bdd : (fun s : ℂ ↦ (s - 1)⁻¹ * (F s - F 1)) =O[𝓝[{s : ℂ | 1 < s.re}] 1]
      fun _ : ℂ ↦ (1 : ℝ) :=
    ((isBigO_refl (fun s : ℂ ↦ (s - 1)⁻¹) (𝓝[{s : ℂ | 1 < s.re}] 1)).mul
      (hF_O.mono nhdsWithin_le_nhds)).trans hunit_bdd
  have hζ₀_sub_bdd : (fun s : ℂ ↦ (s - 1)⁻¹ * (riemannZeta₀ s - riemannZeta₀ 1)) =O[
      𝓝[{s : ℂ | 1 < s.re}] 1] fun _ : ℂ ↦ (1 : ℝ) :=
    ((isBigO_refl (fun s : ℂ ↦ (s - 1)⁻¹) (𝓝[{s : ℂ | 1 < s.re}] 1)).mul
      (hζ₀_O.mono nhdsWithin_le_nhds)).trans hunit_bdd
  have hprod_bdd : (fun s : ℂ ↦ riemannZeta₀ s * F s) =O[𝓝[{s : ℂ | 1 < s.re}] 1]
      fun _ : ℂ ↦ (1 : ℝ) := by
    simpa using (hζ₀_bdd.mono nhdsWithin_le_nhds).mul (hF_bdd.mono nhdsWithin_le_nhds)
  have hsum_bdd := (hF_sub_bdd.add hζ₀_sub_bdd).add hprod_bdd
  refine hsum_bdd.congr' ?_ EventuallyEq.rfl
  filter_upwards [hF_eq, self_mem_nhdsWithin] with s hFs (hs : 1 < s.re)
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [riemannZeta_eq_inv_sub_add hs1, show -deriv (dedekindZeta K) s /
      dedekindZeta K s = (s - 1)⁻¹ + F s by rw [hFs, one_div]; ring,
    hF1, riemannZeta₀_one]
  push_cast
  ring

end EulerKroneckerConstant

section PolyaNormRecurrence

/-- The Pólya--Ostrowski logarithmic norm recurrence
$b_K(n) = \log \mathrm{Nm}_{K/\mathbb{Q}}([n]!_{\mathcal{O}_K}[n-1]!_{\mathcal{O}_K}^{-1})$
for $n \ge 1$, and $b_K(0) = 0$. -/
def polyaLogRecurrence (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    Real.log (Ideal.absNorm (IsDedekindDomain.bhargavaRecurrenceIdeal (𝓞 K) Set.univ n) : ℝ)

/-- Definitional unfolding of `NumberField.polyaLogRecurrence`. -/
theorem polyaLogRecurrence_def (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    polyaLogRecurrence K n =
      if n = 0 then 0 else
        Real.log
          (Ideal.absNorm (IsDedekindDomain.bhargavaRecurrenceIdeal (𝓞 K) Set.univ n) : ℝ) := by
  unfold polyaLogRecurrence; rfl

/-- At `n = 0`, `polyaLogRecurrence K 0 = 0`. -/
@[simp, grind =]
theorem polyaLogRecurrence_zero (K : Type*) [Field K] [NumberField K] :
    polyaLogRecurrence K 0 = 0 := by
  simp [polyaLogRecurrence_def]

/-- Nonnegativity of `polyaLogRecurrence K n`. -/
theorem polyaLogRecurrence_nonneg (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    0 ≤ polyaLogRecurrence K n := by
  rw [polyaLogRecurrence_def]
  split_ifs with hn
  · exact le_rfl
  · refine Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr ?_))
    exact Ideal.absNorm_ne_zero_of_nonZeroDivisors
      ⟨_, mem_nonZeroDivisors_of_ne_zero
        (IsDedekindDomain.bhargavaRecurrenceIdeal_ne_bot (𝓞 K) Set.univ n)⟩

private lemma absNorm_bhargavaRecurrenceIdeal_univ (K : Type*) [Field K] [NumberField K]
    (n : ℕ) :
    Ideal.absNorm (IsDedekindDomain.bhargavaRecurrenceIdeal (𝓞 K) Set.univ n) =
      ∏ᶠ p : HeightOneSpectrum (𝓞 K),
        Ideal.absNorm p.asIdeal ^ IsDedekindDomain.bhargavaCocycle p Set.univ n := by
  rw [IsDedekindDomain.bhargavaRecurrenceIdeal_def]
  have hsupp : Function.HasFiniteMulSupport fun p : HeightOneSpectrum (𝓞 K) ↦
      p.asIdeal ^ IsDedekindDomain.bhargavaCocycle p Set.univ n := by
    refine (IsDedekindDomain.hasFiniteMulSupport_bhargavaVal (𝓞 K) Set.univ n).subset
      fun p hp ↦ ?_
    simp only [Function.mem_mulSupport, ne_eq, Ideal.one_eq_top] at hp ⊢
    intro hv0
    apply hp
    have hv_zero : IsDedekindDomain.bhargavaVal p Set.univ n = 0 := by
      by_contra hne
      exact p.isPrime.ne_top (Ideal.isUnit_iff.mp
        ((isUnit_pow_iff hne).mp (Ideal.isUnit_iff.mpr hv0)))
    have hc0 : IsDedekindDomain.bhargavaCocycle p Set.univ n = 0 :=
      Nat.eq_zero_of_le_zero
        (hv_zero ▸ IsDedekindDomain.bhargavaCocycle_le_bhargavaVal p Set.univ n)
    simp [hc0]
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s := hsupp.toFinset)
      (fun _ hp ↦ Finset.mem_coe.mpr (hsupp.mem_toFinset.mpr hp)),
    map_prod, finprod_eq_finsetProd_of_mulSupport_subset _ (s := hsupp.toFinset)
      (fun p hp ↦ by
        simp only [Function.mem_mulSupport, ne_eq] at hp
        refine Finset.mem_coe.mpr (hsupp.mem_toFinset.mpr ?_)
        simp only [Function.mem_mulSupport, ne_eq, Ideal.one_eq_top]
        intro htop
        apply hp
        rw [← map_pow, htop, Ideal.absNorm_top])]
  exact Finset.prod_congr rfl fun p _ ↦ map_pow _ _ _

/-- **Telescoping partial-sum identity**:
$\sum_{m=1}^{n} b_K(m) = \log \mathrm{Nm}_{K/\mathbb{Q}}([n]!_{\mathcal{O}_K})$. -/
theorem sum_Icc_polyaLogRecurrence_eq_log_absNorm (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, polyaLogRecurrence K m =
      Real.log (Ideal.absNorm (IsDedekindDomain.bhargavaFactorial (𝓞 K) Set.univ n) : ℝ) := by
  induction n with
  | zero => simp [IsDedekindDomain.bhargavaFactorial_zero]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih,
      polyaLogRecurrence_def, ite_eq_right (Nat.succ_ne_zero m),
      IsDedekindDomain.bhargavaFactorial_succ, map_mul, Nat.cast_mul,
      Real.log_mul
        (Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
          ⟨_, mem_nonZeroDivisors_of_ne_zero
            (IsDedekindDomain.bhargavaFactorial_ne_bot (𝓞 K) Set.univ m)⟩))
        (Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
          ⟨_, mem_nonZeroDivisors_of_ne_zero
            (IsDedekindDomain.bhargavaRecurrenceIdeal_ne_bot (𝓞 K) Set.univ (m + 1))⟩))]

/-- **Chebyshev-`ψ_K` divisor-sum identity**:
$\sum_{m=1}^{n} b_K(m) = \sum_{k=1}^{n} \psi_K(n / k)$. -/
theorem sum_Icc_polyaLogRecurrence_eq_sum_primePsi (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, polyaLogRecurrence K m =
      ∑ k ∈ Finset.Icc 1 n, TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hsupp :
      (Function.mulSupport fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
        p.asIdeal ^ Nat.legendreWeight (Nat.card (𝓞 K ⧸ p.asIdeal)) n).Finite := by
    refine (Ring.HasFiniteQuotients.finite_cardQuot_heightOneSpectrum_le (S := 𝓞 K) n).subset
      fun p hp ↦ ?_
    simp only [Function.mem_mulSupport, ne_eq, Ideal.one_eq_top] at hp
    by_contra hnot
    simp only [Set.mem_ofPred_eq, Submodule.cardQuot_apply, not_le] at hnot
    exact hp (by rw [Nat.legendreWeight_eq_zero_of_lt hnot, pow_zero, Ideal.one_eq_top])
  have hsub_fin :
      hsupp.toFinset ⊆ (TauCeti.primePowersLE K (n : ℝ)).image TauCeti.primePowerBase := by
    intro p hp
    rw [hsupp.mem_toFinset, Function.mem_mulSupport, ne_eq, Ideal.one_eq_top] at hp
    have hle : Ideal.absNorm p.asIdeal ≤ n := by
      rw [Ideal.absNorm_eq_natCard]
      by_contra hgt
      exact hp (by
        rw [Nat.legendreWeight_eq_zero_of_lt (not_le.mp hgt), pow_zero, Ideal.one_eq_top])
    refine Finset.mem_image.mpr ⟨p.idealPrimePowerOf 0, ?_, p.primePowerBase_idealPrimePowerOf 0⟩
    rw [TauCeti.mem_primePowersLE_iff, p.primePowerBase_idealPrimePowerOf,
      p.primePowerExponent_idealPrimePowerOf, zero_add, pow_one]
    exact_mod_cast hle
  have habsNorm_fac :
      Ideal.absNorm (IsDedekindDomain.bhargavaFactorial (𝓞 K) Set.univ n) =
        ∏ p ∈ (TauCeti.primePowersLE K (n : ℝ)).image TauCeti.primePowerBase,
          Ideal.absNorm p.asIdeal ^ Nat.legendreWeight (Ideal.absNorm p.asIdeal) n := by
    rw [IsDedekindDomain.bhargavaFactorial_univ_eq_finprod_legendreWeight,
      finprod_eq_finsetProd_of_mulSupport_subset _
        (s := (TauCeti.primePowersLE K (n : ℝ)).image TauCeti.primePowerBase)
        (fun p hp ↦ Finset.mem_coe.mpr (hsub_fin (hsupp.mem_toFinset.mpr hp))),
      map_prod Ideal.absNorm]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [map_pow, Ideal.absNorm_eq_natCard]
  rw [sum_Icc_polyaLogRecurrence_eq_log_absNorm, habsNorm_fac, Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  rw [Real.log_prod fun p _ ↦ pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
      ⟨p.asIdeal, mem_nonZeroDivisors_of_ne_zero p.ne_bot⟩))]
  simp_rw [Real.log_pow, Nat.legendreWeight_def, Nat.cast_sum, Finset.sum_mul]
  have hfiber_eq :
      (∑ p ∈ (TauCeti.primePowersLE K (n : ℝ)).image TauCeti.primePowerBase,
        ∑ j ∈ Finset.Icc 1 n,
          ((n / Ideal.absNorm p.asIdeal ^ j : ℕ) : ℝ) *
            Real.log (Ideal.absNorm p.asIdeal : ℝ)) =
      ∑ A ∈ TauCeti.primePowersLE K (n : ℝ),
        ((n / Ideal.absNorm (A : Ideal (𝓞 K)) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℝ) := by
    conv_rhs =>
      rw [← Finset.sum_fiberwise_of_maps_to (g := TauCeti.primePowerBase)
        (t := (TauCeti.primePowersLE K (n : ℝ)).image TauCeti.primePowerBase)
        (fun _ hA ↦ Finset.mem_image_of_mem _ hA)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub_j :
        (Finset.Icc 1 n).filter (fun j ↦ Ideal.absNorm p.asIdeal ^ j ≤ n) ⊆ Finset.Icc 1 n :=
      Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub_j fun j _ hnot ↦ by
      have hgt : n < Ideal.absNorm p.asIdeal ^ j := by
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hnot
        exact hnot (Finset.mem_Icc.mp ‹_›)
      simp [Nat.div_eq_of_lt hgt]]
    refine Finset.sum_bij (fun j _ ↦ p.idealPrimePowerOf (j - 1)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hj1 : 1 ≤ j := hj.1.1
      rw [Finset.mem_filter, TauCeti.mem_primePowersLE_iff,
        p.primePowerBase_idealPrimePowerOf, p.primePowerExponent_idealPrimePowerOf,
        Nat.sub_add_cancel hj1]
      exact ⟨by exact_mod_cast hj.2, rfl⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : 1 ≤ j₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1).1
      have h2 : 1 ≤ j₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1).1
      have hexp := congrArg TauCeti.primePowerExponent heq
      simp only [HeightOneSpectrum.primePowerExponent_idealPrimePowerOf] at hexp
      omega
    · intro A hA
      rw [Finset.mem_filter, TauCeti.mem_primePowersLE_iff] at hA
      obtain ⟨hle, hbase⟩ := hA
      set j := TauCeti.primePowerExponent A
      have hj1 : 1 ≤ j := TauCeti.primePowerExponent_pos A
      have hA_eq : (A : Ideal (𝓞 K)) = p.asIdeal ^ j := by
        rw [← hbase]; exact (TauCeti.primePowerBase_pow_primePowerExponent A).symm
      have hnorm_eq : Ideal.absNorm (A : Ideal (𝓞 K)) = Ideal.absNorm p.asIdeal ^ j := by
        rw [hA_eq, map_pow]
      have hpow_le : Ideal.absNorm p.asIdeal ^ j ≤ n := by
        have hle' : ((Ideal.absNorm p.asIdeal : ℝ)) ^ j ≤ (n : ℝ) := by
          rw [← hbase]; exact hle
        exact_mod_cast hle'
      have hjn : j ≤ n := by
        have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
          rw [Ideal.absNorm_eq_natCard]
          let _ := Ideal.Quotient.field p.asIdeal
          exact Finite.one_lt_card
        have hj_lt : j < Ideal.absNorm p.asIdeal ^ j := Nat.lt_pow_self (by omega)
        omega
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjn⟩, hpow_le⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change ((p.idealPrimePowerOf (j - 1) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = (A : Ideal (𝓞 K))
      rw [p.coe_idealPrimePowerOf, Nat.sub_add_cancel hj1, hA_eq]
    · intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have hnorm_eq : Ideal.absNorm (p.idealPrimePowerOf (j - 1) : Ideal (𝓞 K)) =
          Ideal.absNorm p.asIdeal ^ j := by
        rw [p.coe_idealPrimePowerOf, map_pow, Nat.sub_add_cancel hj1]
      rw [hnorm_eq, p.primePowerBase_idealPrimePowerOf]
  rw [hfiber_eq]
  have hdiv_sum : ∀ A ∈ TauCeti.primePowersLE K (n : ℝ),
      ((n / Ideal.absNorm (A : Ideal (𝓞 K)) : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, if A ∈ TauCeti.primePowersLE K ((n : ℝ) / (k : ℝ)) then 1 else 0 := by
    intro A _
    set m : ℕ := Ideal.absNorm (A : Ideal (𝓞 K))
    have hm_pos : 0 < m := Ideal.absNorm_pos_of_nonZeroDivisors A.val
    have hA_norm : (m : ℝ) =
        (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℝ) ^ TauCeti.primePowerExponent A := by
      have hA_eq : (A : Ideal (𝓞 K)) =
          (TauCeti.primePowerBase A).asIdeal ^ TauCeti.primePowerExponent A :=
        (TauCeti.primePowerBase_pow_primePowerExponent A).symm
      rw [show m = Ideal.absNorm (A : Ideal (𝓞 K)) from rfl, hA_eq, map_pow, Nat.cast_pow]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hfilt :
        (Finset.Icc 1 n).filter (fun k : ℕ ↦ A ∈ TauCeti.primePowersLE K ((n : ℝ) / (k : ℝ))) =
          Finset.Icc 1 (n / m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, TauCeti.mem_primePowersLE_iff, ← hA_norm]
      constructor
      · rintro ⟨⟨hk1, _⟩, hle⟩
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h2 : m * k ≤ n := by exact_mod_cast (le_div_iff₀ hk_pos).mp hle
        exact ⟨hk1, (Nat.le_div_iff_mul_le hm_pos).mpr (by linarith)⟩
      · rintro ⟨hk1, hkm⟩
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : k * m ≤ n := (Nat.le_div_iff_mul_le hm_pos).mp hkm
        have h2 : (m : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
          (le_div_iff₀ hk_pos).mpr (by exact_mod_cast (by linarith : m * k ≤ n))
        exact ⟨⟨hk1, hkm.trans (Nat.div_le_self n m)⟩, h2⟩
    rw [hfilt]
    simp
  rw [Finset.sum_congr rfl fun A hA ↦ by rw [hdiv_sum A hA]]
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [TauCeti.primePsi_apply,
    ← Finset.sum_subset (TauCeti.primePowersLE_mono K
      (div_le_self (Nat.cast_nonneg n) (Nat.one_le_cast.mpr hk1))) fun A _ hnot ↦ by
      simp [hnot]]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [ite_eq_left hA, Set.indicator_of_mem (show A ∈ {A | TauCeti.primePowerBase A ∈ Set.univ}
    from Set.mem_univ _), TauCeti.primePowerWeight_eq_vonMangoldt_re,
    TauCeti.IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow
      (TauCeti.prime_primePowerBase A) (TauCeti.primePowerExponent_pos A)
      (TauCeti.primePowerBase_pow_primePowerExponent A), Complex.ofReal_re]

/-- **Ideal divisor-sum identity**:
$b_K(n) = \sum_{d \mid n} \Lambda_K(d)$ for all $n \ge 1$, where
$\Lambda_K = \mathrm{TauCeti.primeVonMangoldtCoeff}\ K\ \mathrm{Set.univ}$. -/
theorem polyaLogRecurrence_eq_sum_primeVonMangoldtCoeff (K : Type*) [Field K] [NumberField K]
    (n : ℕ) :
    polyaLogRecurrence K n =
      ∑ d ∈ n.divisors, TauCeti.primeVonMangoldtCoeff K Set.univ d := by
  cases n with
  | zero => simp
  | succ m =>
    have hpsi_sum (N : ℕ) :
        ∑ k ∈ Finset.Icc 1 N, TauCeti.primePsi K Set.univ ((N : ℝ) / (k : ℝ)) =
          ∑ d ∈ Finset.Icc 1 N,
            ((N / d : ℕ) : ℝ) * TauCeti.primeVonMangoldtCoeff K Set.univ d := by
      have h0_not_mem (M : ℕ) : (0 : ℕ) ∉ Finset.Icc (0 + 1) M := by simp
      simp_rw [TauCeti.primePsi_eq_sum_range, Nat.range_succ_eq_Icc_zero,
        ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
        Finset.sum_insert (h0_not_mem _), ArithmeticFunction.map_zero, zero_add]
      have hsub_k : ∀ k ∈ Finset.Icc 1 N,
          ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) / (k : ℝ)⌋₊, TauCeti.primeVonMangoldtCoeff K Set.univ d =
            ∑ d ∈ Finset.Icc 1 N,
              if d ≤ ⌊(N : ℝ) / (k : ℝ)⌋₊ then
                TauCeti.primeVonMangoldtCoeff K Set.univ d else 0 := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hfl_le : ⌊(N : ℝ) / (k : ℝ)⌋₊ ≤ N := Nat.cast_le.mp <|
          (Nat.floor_le (by positivity)).trans
            (div_le_self (Nat.cast_nonneg N) (Nat.one_le_cast.mpr hk1))
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le) fun d hd hnot ↦ by
          simp only [Finset.mem_Icc, not_and, not_le] at hd hnot
          rw [ite_eq_right (not_le.mpr (hnot hd.1))]]
        exact Finset.sum_congr rfl fun d hd ↦ by rw [ite_eq_left (Finset.mem_Icc.mp hd).2]
      rw [Finset.sum_congr rfl hsub_k, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      have hfilt : (Finset.Icc 1 N).filter (fun k : ℕ ↦ d ≤ ⌊(N : ℝ) / (k : ℝ)⌋₊) =
          Finset.Icc 1 (N / d) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hk1, _⟩, hdk⟩
          have h1 : (d : ℝ) ≤ (N : ℝ) / (k : ℝ) := (Nat.le_floor_iff (by positivity)).mp hdk
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2 : d * k ≤ N := by exact_mod_cast (le_div_iff₀ hk_pos).mp h1
          exact ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
        · rintro ⟨hk1, hkd⟩
          have h1 : k * d ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hkd
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2 : (d : ℝ) ≤ (N : ℝ) / (k : ℝ) :=
            (le_div_iff₀ hk_pos).mpr (by exact_mod_cast (by linarith : d * k ≤ N))
          exact ⟨⟨hk1, hkd.trans (Nat.div_le_self N d)⟩, (Nat.le_floor_iff (by positivity)).mpr h2⟩
      rw [hfilt]; simp
    have hdiff : polyaLogRecurrence K (m + 1) =
        (∑ k ∈ Finset.Icc 1 (m + 1), polyaLogRecurrence K k) -
          ∑ k ∈ Finset.Icc 1 m, polyaLogRecurrence K k := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), add_sub_cancel_left]
    rw [hdiff, sum_Icc_polyaLogRecurrence_eq_sum_primePsi,
      sum_Icc_polyaLogRecurrence_eq_sum_primePsi,
      hpsi_sum (m + 1), hpsi_sum m, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
      Nat.div_self (Nat.succ_pos m), Nat.cast_one, one_mul, add_sub_right_comm,
      ← Finset.sum_sub_distrib]
    have hstep : ∀ d ∈ Finset.Icc 1 m,
        (((m + 1) / d : ℕ) : ℝ) * TauCeti.primeVonMangoldtCoeff K Set.univ d -
          ((m / d : ℕ) : ℝ) * TauCeti.primeVonMangoldtCoeff K Set.univ d =
          if d ∣ m + 1 then TauCeti.primeVonMangoldtCoeff K Set.univ d else 0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [← sub_mul]
      have hnat : (m + 1) / d - m / d = if d ∣ m + 1 then 1 else 0 := by
        rw [Nat.succ_div]
        split_ifs <;> omega
      have hle_div : m / d ≤ (m + 1) / d := Nat.div_le_div_right (Nat.le_succ m)
      have hcast : (((m + 1) / d : ℕ) : ℝ) - ((m / d : ℕ) : ℝ) =
          if d ∣ m + 1 then 1 else 0 := by
        exact_mod_cast hnat
      rw [hcast]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter,
      show (m + 1).divisors = insert (m + 1) ((Finset.Icc 1 m).filter (fun d ↦ d ∣ m + 1)) by
        ext d
        simp only [Nat.mem_divisors, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, and_true, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro hdvd
          have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos m)
          have hdle : d ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hdvd
          rcases eq_or_lt_of_le hdle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨hdpos, by omega⟩, hdvd⟩
        · rintro (rfl | ⟨_, hdvd⟩)
          · exact dvd_refl _
          · exact hdvd,
      Finset.sum_insert (by simp)]
    ring

/-- **Dirichlet series of `b_K(n)`**: for `1 < s.re`,
$\sum_{n \ge 1} b_K(n) n^{-s} = \zeta(s)\left(-\frac{\zeta_K'(s)}{\zeta_K(s)}\right)$. -/
theorem LSeriesHasSum_polyaLogRecurrence (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ (polyaLogRecurrence K n : ℂ)) s
      (riemannZeta s * (-deriv (dedekindZeta K) s / dedekindZeta K s)) := by
  have hconv : (fun n : ℕ ↦ (polyaLogRecurrence K n : ℂ)) =
      LSeries.convolution (fun _ ↦ (1 : ℂ))
        (fun n ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ n : ℂ)) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.convolution_def]
      simp only [one_mul]
      rw [Nat.sum_divisorsAntidiagonal'
          (f := fun _ y ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ y : ℂ)),
        polyaLogRecurrence_eq_sum_primeVonMangoldtCoeff, Complex.ofReal_sum]
  rw [hconv]
  have h1 : LSeriesHasSum (fun _ ↦ (1 : ℂ)) s (riemannZeta s) := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact (LSeriesSummable_one_iff.mpr hs).LSeriesHasSum
  exact h1.convolution (TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ hs)

/-- On `1 < s.re`, `LSeries (fun n ↦ (polyaLogRecurrence K n : ℂ)) s = ζ(s) (-ζ_K'(s) / ζ_K(s))`. -/
theorem LSeries_polyaLogRecurrence_eq (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (polyaLogRecurrence K n : ℂ)) s =
      riemannZeta s * (-deriv (dedekindZeta K) s / dedekindZeta K s) :=
  (LSeriesHasSum_polyaLogRecurrence K hs).LSeries_eq

end PolyaNormRecurrence

end NumberField
