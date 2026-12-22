module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ZetaMoments.PerronLogShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Basic

/-!
# Hadamard Partial Fraction and Smoothed Perron Integration

Establishes the real-variable Taylor inequality `exp(-λ) - λ - λ^2 / 2 ≤ 0` for `λ ≥ 0.492`
and the combined `[σ₀, 2]` smoothed Perron + `[1 / 2, σ₀]` Hadamard-digamma upper bound for
`Real.log ‖riemannZeta (1 / 2 + t * I)‖` in terms of the smoothed von Mangoldt prime-power sum.

## Main declarations

- `RiemannZeta.exp_neg_sub_sub_half_sq_nonpos`: Taylor comparison `exp(-λ) - λ - λ^2 / 2 ≤ 0` for
  `492 / 1000 ≤ λ`.
- `RiemannZeta.log_norm_riemannZeta_le_vonMangoldt_sum_of_rh`: conditional upper bound on
  `Real.log ‖riemannZeta (1 / 2 + t * I)‖` via the smoothed von Mangoldt sum up to `x`.

## References

* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace RiemannZeta

/-! ### Real-Variable Taylor, Derivative, and Harmonic Helpers -/

section RealHelpers

/-- For `lam ≥ 492 / 1000`, `Real.exp (-lam) - lam - lam ^ 2 / 2 ≤ 0`. -/
theorem exp_neg_sub_sub_half_sq_nonpos {lam : ℝ} (hlam : 492 / 1000 ≤ lam) :
    Real.exp (-lam) - lam - lam ^ 2 / 2 ≤ 0 := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-u) - u - u ^ 2 / 2
  have hderiv : ∀ u : ℝ, HasDerivAt f (-Real.exp (-u) - 1 - u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      simpa [mul_comm] using (hasDerivAt_pow 2 u).div_const 2
    exact (h1.sub (hasDerivAt_id u)).sub h2
  have hanti : AntitoneOn f (Set.Ici (492 / 1000 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hderiv u).deriv]
    have hu0 : 0 ≤ u := le_trans (by norm_num) (interior_subset hu)
    linarith [Real.exp_pos (-u)]
  have hexp_ge :
      ∑ k ∈ Finset.range 4, (492 / 1000 : ℝ) ^ k / (k.factorial : ℝ) ≤
        Real.exp (492 / 1000) := Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hsum_val :
      ∑ k ∈ Finset.range 4, (492 / 1000 : ℝ) ^ k / (k.factorial : ℝ) =
        1 + 492 / 1000 + (492 / 1000 : ℝ) ^ 2 / 2 + (492 / 1000 : ℝ) ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hprod_ge : 1 ≤ (492 / 1000 + (492 / 1000 : ℝ) ^ 2 / 2) * Real.exp (492 / 1000) := by
    rw [hsum_val] at hexp_ge
    exact (by norm_num : (1 : ℝ) ≤ (492 / 1000 + (492 / 1000 : ℝ) ^ 2 / 2) *
      (1 + 492 / 1000 + (492 / 1000 : ℝ) ^ 2 / 2 + (492 / 1000 : ℝ) ^ 3 / 6)).trans
      (mul_le_mul_of_nonneg_left hexp_ge (by norm_num))
  have hf0 : f (492 / 1000) ≤ 0 := by
    have hinv : Real.exp (-(492 / 1000 : ℝ)) ≤ 492 / 1000 + (492 / 1000 : ℝ) ^ 2 / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; exact hprod_ge
    dsimp [f]; linarith
  exact (hanti (by norm_num) hlam hlam).trans hf0

private lemma div_log_nonneg_and_le_one {x u : ℝ} (hx : 1 < x) (hu1 : 1 ≤ u) (hux : u ≤ x) :
    0 ≤ Real.log (x / u) / Real.log x ∧ Real.log (x / u) / Real.log x ≤ 1 := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  refine ⟨div_nonneg (Real.log_nonneg ((one_le_div hu0).mpr hux)) hlogx.le, ?_⟩
  rw [div_le_one hlogx, Real.log_div (by linarith) hu0.ne']
  linarith [Real.log_nonneg hu1]

private lemma hasDerivAt_re_comp_add_mul_I {f : ℂ → ℂ} {σ t : ℝ}
    (hf : DifferentiableAt ℂ f ((σ : ℂ) + (t : ℂ) * Complex.I)) :
    HasDerivAt (fun x : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * Complex.I)).re)
      (deriv f ((σ : ℂ) + (t : ℂ) * Complex.I)).re σ := by
  have hshift : HasDerivAt (fun z : ℂ ↦ f (z + (t : ℂ) * Complex.I))
      (deriv f ((σ : ℂ) + (t : ℂ) * Complex.I)) (σ : ℂ) := by
    simpa only [Function.comp_def, id_eq, mul_one] using hf.hasDerivAt.comp (σ : ℂ)
      ((hasDerivAt_id (σ : ℂ)).add_const ((t : ℂ) * Complex.I))
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hshift.comp_ofReal

private lemma hasDerivAt_log_norm_add_mul_I {f : ℂ → ℂ} {σ t : ℝ}
    (hf : DifferentiableAt ℂ f ((σ : ℂ) + (t : ℂ) * Complex.I))
    (hf0 : f ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖f ((x : ℂ) + (t : ℂ) * Complex.I)‖)
      (logDeriv f ((σ : ℂ) + (t : ℂ) * Complex.I)).re σ := by
  let g : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (t : ℂ) * Complex.I)
  have hg_shift : HasDerivAt (fun z : ℂ ↦ f (z + (t : ℂ) * Complex.I))
      (deriv f ((σ : ℂ) + (t : ℂ) * Complex.I)) (σ : ℂ) := by
    simpa only [Function.comp_def, id_eq, mul_one] using hf.hasDerivAt.comp (σ : ℂ)
      ((hasDerivAt_id (σ : ℂ)).add_const ((t : ℂ) * Complex.I))
  have hg : HasDerivAt g (deriv f ((σ : ℂ) + (t : ℂ) * Complex.I)) σ := hg_shift.comp_ofReal
  have hu := Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hg
  have hv := Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ hg
  have hr : HasDerivAt (fun x ↦ (g x).re ^ 2 + (g x).im ^ 2)
      (2 * (g σ).re * (deriv f ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
        2 * (g σ).im * (deriv f ((σ : ℂ) + (t : ℂ) * Complex.I)).im) σ := by
    refine ((hu.pow 2).add (hv.pow 2)).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply]
    ring
  have hr_pos : 0 < (g σ).re ^ 2 + (g σ).im ^ 2 := by
    have hns : Complex.normSq (g σ) = (g σ).re ^ 2 + (g σ).im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [← hns]; exact Complex.normSq_pos.mpr hf0
  have hfun : (fun x : ℝ ↦ Real.log ‖g x‖) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((g x).re ^ 2 + (g x).im ^ 2) := by
    ext x
    have hsq : ‖g x‖ ^ 2 = (g x).re ^ 2 + (g x).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [← hsq, Real.log_pow, Nat.cast_ofNat]; ring
  rw [show (fun x : ℝ ↦ Real.log ‖f ((x : ℂ) + (t : ℂ) * Complex.I)‖) =
      fun x : ℝ ↦ Real.log ‖g x‖ from rfl, hfun]
  refine ((hr.log hr_pos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
  dsimp [g]
  rw [logDeriv_apply, Complex.div_re, Complex.normSq_apply, ← sq, ← sq]
  field_simp [hr_pos.ne']

private lemma sum_Icc_two_inv_sq_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  have hle : ∀ n ∈ Finset.Icc 2 N,
      (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := fun n hn ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [div_sub_div _ _ (by linarith) (by linarith),
      div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))]
    nlinarith
  refine (Finset.sum_le_sum hle).trans ?_
  by_cases hN : 2 ≤ N
  · have htele : ∀ M : ℕ, 2 ≤ M →
        ∑ n ∈ Finset.Icc 2 M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 - 1 / (M : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [show Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih]
        push_cast; ring
    rw [htele N hN]; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  · have hmt : Finset.Icc 2 N = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hmt, Finset.sum_empty]; norm_num

end RealHelpers

/-! ### Multiplicity Bridge and RH Hadamard Partial Fraction -/

section HadamardRH

private lemma not_trivial_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ¬∃ n : ℕ, s = -2 * (n + 1) := by
  rintro ⟨n, rfl⟩; simp at hs; linarith

private lemma re_eq_half_of_mem_zetaZerosInBox_of_rh (hRH : RiemannHypothesis) {H : ℝ}
    {ρ : ℂ} (hρ : ρ ∈ zetaZerosInBox 0 H) : ρ.re = 1 / 2 := by
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
  exact hRH ρ (mem_zetaZerosInBox.mp hρ).1 (not_trivial_zero_of_re_pos h0)
    fun h ↦ by rw [h, one_re] at h1; linarith

private lemma analyticOrderNatAt_zetaEntireCompletion_eq_zetaZeroOrder {ρ : ℂ}
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ = zetaZeroOrder ρ := by
  have hρ_ne1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hρ1; linarith
  rw [zetaZeroOrder, analyticOrderNatAt, analyticOrderNatAt,
    TauCeti.LFunctions.analyticOrderAt_zetaEntireCompletion_eq_riemannZeta hρ0]
  congr 1
  have hev : riemannZeta₁ =ᶠ[𝓝 ρ] fun z : ℂ ↦ (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds hρ_ne1] with z hz
    rw [riemannZeta_eq_inv_sub_mul hz, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz)]
  have hsub_an : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) ρ := analyticAt_id.sub analyticAt_const
  rw [analyticOrderAt_congr hev, analyticOrderAt_fun_mul hsub_an (analyticOn_riemannZeta ρ hρ_ne1),
    hsub_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ_ne1), zero_add]

open TauCeti.LFunctions in
private lemma isBounded_re_divisor_support_zetaEntireCompletion :
    Bornology.IsBounded (Complex.re ''
      (MeromorphicOn.divisor riemannZetaData.entireCompletion Set.univ).support) :=
  riemannZetaData_hasFunctionalEquation.isBounded_re_divisor_support_entireCompletion
    riemannZetaData_hasMeromorphicContinuation (B := 1) fun ρ hρ ↦ by
      rw [riemannZetaData_entireCompletion] at hρ
      exact (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ).2.le

open TauCeti.LFunctions in
private lemma re_eq_half_of_analyticOrderNatAt_ne_zero (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : analyticOrderNatAt zetaEntireCompletion ρ ≠ 0) : ρ.re = 1 / 2 := by
  have hord_ne : analyticOrderAt zetaEntireCompletion ρ ≠ 0 := by
    intro h0; exact hρ (by simp [analyticOrderNatAt, h0])
  have hξ0 : zetaEntireCompletion ρ = 0 :=
    ((differentiable_zetaEntireCompletion.analyticAt ρ).analyticOrderAt_ne_zero).mp hord_ne
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaEntireCompletion_eq_zero hξ0
  exact hRH ρ (zetaEntireCompletion_eq_zero_iff.mp hξ0).1
    (not_trivial_zero_of_re_pos h0) fun h ↦ by rw [h, one_re] at h1; linarith

open TauCeti.LFunctions
  TauCeti.LFunctions.AnalyticLFunctionData.HasMeromorphicContinuation in
private lemma summable_zetaZeroMult_div_sq (hRH : RiemannHypothesis)
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Summable (fun ρ : ℂ ↦
      (analyticOrderNatAt zetaEntireCompletion ρ : ℝ) /
        (a ^ 2 + (t - ρ.im) ^ 2)) := by
  let z : ℂ := ((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs :=
    summable_analyticOrderNatAt_entireCompletion_mul_re_one_div_sub
      riemannZetaData_hasMeromorphicContinuation
      (by rw [riemannZetaData_entireCompletion]; exact orderLE_zetaEntireCompletion)
      one_lt_two isBounded_re_divisor_support_zetaEntireCompletion z
  rw [riemannZetaData_entireCompletion] at hs
  refine (hs.mul_left a⁻¹).congr fun ρ ↦ ?_
  by_cases hρ : analyticOrderNatAt zetaEntireCompletion ρ = 0
  · simp [hρ]
  · have hre := re_eq_half_of_analyticOrderNatAt_ne_zero hRH hρ
    rw [one_div, Complex.inv_re, Complex.normSq_apply, sub_re, sub_im,
      show z.re = 1 / 2 + a by simp [z], show z.im = t by simp [z], hre,
      show (1 / 2 + a) - 1 / 2 = a by ring, ← sq, ← sq]
    field_simp [ha.ne']

private lemma neg_re_logDeriv_riemannZeta_eq_of_rh (hRH : RiemannHypothesis)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    -(logDeriv riemannZeta s).re =
      ((s - 1)⁻¹).re + (s⁻¹).re + (Complex.digamma (s / 2)).re / 2 - Real.log Real.pi / 2 -
        ∑' ρ : ℂ, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          ((s.re - 1 / 2) / ((s.re - 1 / 2) ^ 2 + (s.im - ρ.im) ^ 2)) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; linarith
  have hζ : riemannZeta s ≠ 0 := fun h0 ↦ by
    linarith [hRH s h0 (not_trivial_zero_of_re_pos (by linarith)) hs1]
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hξ_ne : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := fun h0 ↦
    hζ (TauCeti.LFunctions.zetaEntireCompletion_eq_zero_iff.mp h0).1
  have hξ_ev : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 s]
      fun z ↦ (z * (z - 1)) * (Complex.Gammaℝ z * riemannZeta z) := by
    have hopen : {z : ℂ | 0 < z.re ∧ z ≠ 1} ∈ 𝓝 s :=
      ((isOpen_lt continuous_const continuous_re).inter isOpen_ne).mem_nhds
        ⟨show 0 < s.re by linarith, hs1⟩
    filter_upwards [hopen] with z ⟨hzre, hz1⟩
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hzre; linarith
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1,
      riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hzre)]
  have hld_ξ : logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      s⁻¹ + (s - 1)⁻¹ + logDeriv Complex.Gammaℝ s + logDeriv riemannZeta s := by
    have h1 := logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1))
      (g := fun z : ℂ ↦ Complex.Gammaℝ z * riemannZeta z) s
      (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hΓ hζ) (by fun_prop)
      ((Complex.differentiableAt_Gammaℝ hΓ).fun_mul (differentiableAt_riemannZeta hs1))
    have h2 := logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) s
      hs0 (sub_ne_zero.mpr hs1) (by fun_prop) (by fun_prop)
    have h3 := logDeriv_fun_mul (f := Complex.Gammaℝ) (g := riemannZeta) s
      hΓ hζ (Complex.differentiableAt_Gammaℝ hΓ) (differentiableAt_riemannZeta hs1)
    have hsub : logDeriv (fun z : ℂ ↦ z - 1) s = (s - 1)⁻¹ := by
      rw [logDeriv_apply, ((hasDerivAt_id' s).sub_const 1).deriv, one_div]
    rw [logDeriv_apply, hξ_ev.deriv_eq, hξ_ev.eq_of_nhds, ← logDeriv_apply, h1, h2, h3,
      logDeriv_id' s, hsub]
    ring
  have hld_Γ : logDeriv Complex.Gammaℝ s =
      Complex.digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2 :=
    Complex.logDeriv_Gammaℝ fun n hn ↦ by
      have hre := congrArg Complex.re hn
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have htsum_eq : (logDeriv TauCeti.LFunctions.zetaEntireCompletion s).re =
      ∑' ρ : ℂ, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
        ((s.re - 1 / 2) / ((s.re - 1 / 2) ^ 2 + (s.im - ρ.im) ^ 2)) := by
    have hhad :=
      TauCeti.LFunctions.riemannZetaData_hasFunctionalEquation.re_logDeriv_entireCompletion
        TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
        (by rw [TauCeti.LFunctions.riemannZetaData_entireCompletion]
            exact TauCeti.LFunctions.orderLE_zetaEntireCompletion)
        (by rw [TauCeti.LFunctions.riemannZetaData_entireCompletion,
              TauCeti.LFunctions.zetaEntireCompletion_zero]
            exact one_ne_zero)
        isBounded_re_divisor_support_zetaEntireCompletion
        (by rw [TauCeti.LFunctions.riemannZetaData_entireCompletion]; exact hξ_ne)
    rw [TauCeti.LFunctions.riemannZetaData_entireCompletion] at hhad
    rw [hhad]
    refine tsum_congr fun ρ ↦ ?_
    by_cases hρ : analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ = 0
    · simp [hρ]
    · have hre := re_eq_half_of_analyticOrderNatAt_ne_zero hRH hρ
      rw [one_div, Complex.inv_re, Complex.normSq_apply, sub_re, sub_im, hre, ← sq, ← sq]
  have hre := congrArg Complex.re hld_ξ
  rw [hld_Γ, htsum_eq] at hre
  simp only [add_re, sub_re, div_ofNat_re, ofReal_re] at hre
  linarith

private lemma digamma_archimedean_re_le {T : ℝ} (hT : 10 ≤ T) {s : ℂ}
    (hs_lo : 1 / 2 ≤ s.re) (hs_hi : s.re ≤ 2) (him_lo : T ≤ s.im) (him_hi : s.im ≤ 2 * T) :
    ((s - 1)⁻¹).re + (s⁻¹).re + (Complex.digamma (s / 2)).re / 2 - Real.log Real.pi / 2 ≤
      (1 / 2 : ℝ) * Real.log T + 2 := by
  have him_ge : 10 ≤ |s.im| := by rw [abs_of_nonneg (by linarith)]; linarith
  have hs1_re : ((s - 1)⁻¹).re ≤ 1 / 10 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_inv, ← one_div, one_div_le (norm_pos_iff.mpr fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith) (by norm_num)]
    have h1 := Complex.abs_im_le_norm (s - 1); rw [show (s - 1).im = s.im by simp] at h1; linarith
  have hs_re : (s⁻¹).re ≤ 1 / 10 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_inv, ← one_div, one_div_le (norm_pos_iff.mpr fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith) (by norm_num)]
    exact le_trans (by linarith) (Complex.abs_im_le_norm s)
  have hlogpi : 0 ≤ Real.log Real.pi / 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three])) zero_le_two
  have hdig : (Complex.digamma (s / 2)).re ≤ Real.log T + Real.log 2 + 1 := by
    have harg : |(s / 2).arg| ≤ Real.pi - Real.pi / 2 := by
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.abs_arg_le_pi_div_two_iff,
        div_ofNat_re]; linarith
    have hsec := Complex.norm_digamma_sub_log_le_of_abs_arg_le (s := s / 2)
      (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg
    rw [Real.cos_pi_div_two] at hsec
    have hs2_lo : 5 ≤ ‖s / 2‖ := by
      have h1 := Complex.abs_im_le_norm (s / 2)
      rw [div_ofNat_im, abs_div, show |(2 : ℝ)| = 2 by norm_num] at h1; linarith
    have hsec' : ‖Complex.digamma (s / 2) - Complex.log (s / 2)‖ ≤ 1 := by
      refine hsec.trans ?_
      rw [show (1 + 4 / (1 - (0 : ℝ)) ^ 2) / ‖s / 2‖ = 5 / ‖s / 2‖ by norm_num,
        div_le_one (by linarith)]
      exact hs2_lo
    have hs2_hi : ‖s / 2‖ ≤ 2 * T := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (s / 2)
      rw [div_ofNat_re, div_ofNat_im, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)] at h1; linarith
    have hlog_re : (Complex.log (s / 2)).re ≤ Real.log T + Real.log 2 := by
      rw [Complex.log_re, show Real.log T + Real.log 2 = Real.log (2 * T) by
        rw [mul_comm, Real.log_mul (by linarith) two_ne_zero]]
      exact Real.log_le_log (by linarith) hs2_hi
    have hdiff_re := Complex.re_le_norm (Complex.digamma (s / 2) - Complex.log (s / 2))
    rw [sub_re] at hdiff_re; linarith
  linarith [show Real.log 2 < 1 by
    rw [Real.log_lt_iff_lt_exp two_pos]; linarith [Real.exp_one_gt_d9]]

end HadamardRH

/-! ### Integration Over `[σ₀, 2]` and `[1/2, σ₀]` -/

section ContourIntegration

private lemma zero_sum_le_tsum_zetaZeroMult (hRH : RiemannHypothesis) {H σ₀ t : ℝ}
    (hσ₀ : 1 / 2 < σ₀) :
    ∑ ρ ∈ zetaZerosInBox 0 H,
        (zetaZeroOrder ρ : ℝ) / ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) ≤
      ∑' ρ : ℂ,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
          ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
  have hsum_eq :
      ∑ ρ ∈ zetaZerosInBox 0 H,
          (zetaZeroOrder ρ : ℝ) / ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) =
        ∑ ρ ∈ zetaZerosInBox 0 H,
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
            ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    obtain ⟨h0, h1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
    rw [analyticOrderNatAt_zetaEntireCompletion_eq_zetaZeroOrder h0 h1]
  rw [hsum_eq]
  exact (summable_zetaZeroMult_div_sq hRH (sub_pos.mpr hσ₀) t).sum_le_tsum _
    fun _ _ ↦ by positivity

private lemma integral_vonMangoldt_kernel_eq_and_bound {x σ₀ t : ℝ} (hx2 : 2 ≤ x) :
    let s : ℝ → ℂ := fun σ ↦ (σ : ℂ) + (t : ℂ) * Complex.I
    let S_vm : ℝ → ℂ := fun σ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s σ * (Real.log (x / (n : ℝ)) : ℂ)
    Continuous (fun σ : ℝ ↦ (S_vm σ).re) ∧
      (∫ σ in σ₀..2, (S_vm σ).re) ≤
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ s σ₀ * (Real.log (n : ℝ) : ℂ)) *
            (Real.log (x / (n : ℝ)) : ℂ)).re + Real.log x := by
  intro s S_vm
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hvm_cont : Continuous (fun σ : ℝ ↦ (S_vm σ).re) := by
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun n hn ↦ ?_)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    have hpow_cont : Continuous (fun σ : ℝ ↦ (n : ℂ) ^ (-s σ)) :=
      (differentiable_id.neg.const_cpow (Or.inl hn_ne)).continuous.comp
        (Complex.continuous_ofReal.add continuous_const)
    simpa only [div_eq_mul_inv, ← Complex.cpow_neg] using
      (continuous_const.fun_mul hpow_cont).fun_mul continuous_const
  refine ⟨hvm_cont, ?_⟩
  have hvm_deriv : ∀ σ ∈ Set.uIcc σ₀ 2,
      HasDerivAt (fun u : ℝ ↦ -(∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ s u * (Real.log (n : ℝ) : ℂ)) * (Real.log (x / (n : ℝ)) : ℂ)).re)
        (S_vm σ).re σ := fun σ _ ↦ by
    have hterm : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
        HasDerivAt (fun u : ℝ ↦ -((ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ s u * (Real.log (n : ℝ) : ℂ)) * (Real.log (x / (n : ℝ)) : ℂ)).re)
          ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s σ *
            (Real.log (x / (n : ℝ)) : ℂ)).re σ := fun n hn ↦ by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlogn_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hline : HasDerivAt (fun z : ℂ ↦ -(z + (t : ℂ) * Complex.I) *
          (Real.log (n : ℝ) : ℂ)) (-(Real.log (n : ℝ) : ℂ)) (σ : ℂ) := by
        simpa using ((hasDerivAt_id (σ : ℂ)).add_const ((t : ℂ) * Complex.I)).neg.mul_const
          (Real.log (n : ℝ) : ℂ)
      have hpow_c : HasDerivAt (fun z : ℂ ↦ (n : ℂ) ^ (-(z + (t : ℂ) * Complex.I)))
          (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s σ)) (σ : ℂ) := by
        have heq : (fun z : ℂ ↦ (n : ℂ) ^ (-(z + (t : ℂ) * Complex.I))) =
            fun z : ℂ ↦ Complex.exp (-(z + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) := by
          ext z; rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
            Complex.ofReal_log hn_pos.le, mul_comm]
        rw [heq]; refine hline.cexp.congr_deriv ?_
        rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
          Complex.ofReal_log hn_pos.le, mul_comm (Complex.exp _) _]
        congr 2; simp only [s]; ring
      have hfull : HasDerivAt
          (fun u : ℝ ↦ -(ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ) *
            (Real.log (x / (n : ℝ)) : ℂ) * (n : ℂ) ^ (-s u))
          ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s σ *
            (Real.log (x / (n : ℝ)) : ℂ)) σ := by
        have h1 := hpow_c.comp_ofReal.const_mul
          (-(ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ) *
            (Real.log (x / (n : ℝ)) : ℂ))
        refine h1.congr_deriv ?_
        rw [Complex.cpow_neg _ (s σ)]
        field_simp [hlogn_ne, Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)]
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hfull
      have hfun_eq : (fun u : ℝ ↦ -((ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ s u * (Real.log (n : ℝ) : ℂ)) * (Real.log (x / (n : ℝ)) : ℂ)).re) =
          (Complex.reCLM ∘ fun u : ℝ ↦ -(ArithmeticFunction.vonMangoldt n : ℂ) /
            (Real.log (n : ℝ) : ℂ) * (Real.log (x / (n : ℝ)) : ℂ) * (n : ℂ) ^ (-s u)) := by
        ext u; simp only [Function.comp_apply, Complex.reCLM_apply, Complex.cpow_neg]
        rw [← Complex.neg_re]; congr 1; ring
      rw [hfun_eq]; exact hre
    convert HasDerivAt.fun_sum hterm using 1
    · ext u; simp [Finset.sum_neg_distrib]
    · simp only [S_vm, ← Complex.reCLM_apply]
      rw [map_sum Complex.reCLM]
      rw [← Finset.insert_Icc_succ_left_eq_Icc (Nat.le_floor (by exact_mod_cast
        (by linarith : (1 : ℝ) ≤ x))), Finset.sum_insert (by simp)]
      simp [Complex.reCLM_apply, ArithmeticFunction.vonMangoldt_apply_one]
  have hvm_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt hvm_deriv
    (hvm_cont.intervalIntegrable σ₀ 2)
  have hvm2_le :
      -(∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) /
          ((n : ℂ) ^ s 2 * (Real.log (n : ℝ) : ℂ)) * (Real.log (x / (n : ℝ)) : ℂ)).re ≤
        Real.log x := by
    have h1 : -(∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) /
          ((n : ℂ) ^ s 2 * (Real.log (n : ℝ) : ℂ)) * (Real.log (x / (n : ℝ)) : ℂ)).re ≤
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ s 2 * (Real.log (n : ℝ) : ℂ)) * (Real.log (x / (n : ℝ)) : ℂ)‖ :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _))
    have h2 : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) /
          ((n : ℂ) ^ s 2 * (Real.log (n : ℝ) : ℂ)) * (Real.log (x / (n : ℝ)) : ℂ)‖ ≤
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (1 / (n : ℝ) ^ 2) * Real.log x := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogxn_nn : 0 ≤ Real.log (x / (n : ℝ)) :=
        Real.log_nonneg ((one_le_div hn_pos).mpr hn_le)
      have hlogxn_le : Real.log (x / (n : ℝ)) ≤ Real.log x := by
        rw [Real.log_div (by linarith) hn_pos.ne']
        linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)]
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hlogn_pos,
        abs_of_nonneg hlogxn_nn, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n),
        show (s 2).re = ((2 : ℕ) : ℝ) by simp [s], Real.rpow_natCast]
      have hdiv : ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
          1 / (n : ℝ) ^ 2 := by
        calc ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ 2 * Real.log (n : ℝ))
            ≤ Real.log (n : ℝ) / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
              gcongr; exact ArithmeticFunction.vonMangoldt_le_log
          _ = 1 / (n : ℝ) ^ 2 := by field_simp [hlogn_pos.ne']
      exact mul_le_mul hdiv hlogxn_le hlogxn_nn (by positivity)
    rw [← Finset.sum_mul] at h2
    exact h1.trans (h2.trans (mul_le_of_le_one_left hlogx_pos.le (sum_Icc_two_inv_sq_le_one _)))
  linarith

private lemma integral_perron_zero_sum_le (hRH : RiemannHypothesis) {x lam t H : ℝ}
    (hx2 : 2 ≤ x) (hlam : 0 < lam) (hσ₀_le : 1 / 2 + lam / Real.log x ≤ 2) :
    let σ₀ := 1 / 2 + lam / Real.log x
    let s : ℝ → ℂ := fun σ ↦ (σ : ℂ) + (t : ℂ) * Complex.I
    let S_zero : ℝ → ℂ := fun σ ↦ ∑ ρ ∈ zetaZerosInBox 0 H,
      (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s σ) / (ρ - s σ) ^ 2
    ContinuousOn (fun σ : ℝ ↦ (S_zero σ).re) (Set.Icc σ₀ 2) ∧
      (∫ σ in σ₀..2, (S_zero σ).re) ≤
        Real.exp (-lam) / Real.log x *
          ∑' ρ : ℂ,
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
              ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
  intro σ₀ s S_zero
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hσ₀_gt : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith [div_pos hlam hlogx_pos]
  have hzero_cont : ContinuousOn (fun σ : ℝ ↦ (S_zero σ).re) (Set.Icc σ₀ 2) := by
    refine Complex.continuous_re.continuousOn.comp
      (continuousOn_finsetSum _ fun ρ hρ ↦ ?_) (Set.mapsTo_univ _ _)
    have hs_cont : Continuous s := Complex.continuous_ofReal.add continuous_const
    have hnum : ContinuousOn (fun σ : ℝ ↦ (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s σ))
        (Set.Icc σ₀ 2) :=
      (continuous_const.mul ((differentiable_const ρ |>.sub differentiable_id).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne')) |>.continuous.comp hs_cont)).continuousOn
    refine hnum.div ((continuous_const.sub hs_cont).pow 2).continuousOn fun σ hσ h0 ↦ ?_
    have hρ_re := re_eq_half_of_mem_zetaZerosInBox_of_rh hRH hρ
    have hre := congrArg Complex.re (sq_eq_zero_iff.mp h0)
    simp only [sub_re, zero_re, s, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      hρ_re] at hre
    linarith [hσ.1]
  refine ⟨hzero_cont, ?_⟩
  let Z₀ : ℝ := ∑ ρ ∈ zetaZerosInBox 0 H,
    (zetaZeroOrder ρ : ℝ) / ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)
  have hpt_z : ∀ σ ∈ Set.Icc σ₀ 2, (S_zero σ).re ≤ x ^ (1 / 2 - σ) * Z₀ := fun σ hσ ↦ by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have hρ_re := re_eq_half_of_mem_zetaZerosInBox_of_rh hRH hρ
    rw [norm_div, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_pow, Complex.sq_norm,
      Complex.normSq_apply, show (ρ - s σ).re = 1 / 2 - σ by simp [s, hρ_re],
      show (ρ - s σ).im = ρ.im - t by simp [s], ← sq, ← sq,
      mul_comm (zetaZeroOrder ρ : ℝ) _, mul_div_assoc]
    have hden_ge : (σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2 ≤ (1 / 2 - σ) ^ 2 + (ρ.im - t) ^ 2 := by
      have h1 : (σ₀ - 1 / 2) ^ 2 ≤ (1 / 2 - σ) ^ 2 := by
        rw [show (1 / 2 - σ) ^ 2 = (σ - 1 / 2) ^ 2 by ring]; nlinarith [hσ.1]
      linarith [show (t - ρ.im) ^ 2 = (ρ.im - t) ^ 2 by ring]
    have hdiv_le : (zetaZeroOrder ρ : ℝ) / ((1 / 2 - σ) ^ 2 + (ρ.im - t) ^ 2) ≤
        (zetaZeroOrder ρ : ℝ) / ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
      gcongr
    exact mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg hx_pos.le (1 / 2 - σ))
  have hmaj_cont : Continuous (fun σ : ℝ ↦ x ^ (1 / 2 - σ) * Z₀) :=
    ((Real.continuous_const_rpow hx_pos.ne').comp
      (continuous_const.sub continuous_id)).mul continuous_const
  have hint1 := intervalIntegral.integral_mono_on hσ₀_le
    (hzero_cont.intervalIntegrable_of_Icc hσ₀_le)
    (hmaj_cont.intervalIntegrable (μ := volume) σ₀ 2) hpt_z
  have hpow_eval : ∫ σ in σ₀..2, x ^ (1 / 2 - σ) ≤ Real.exp (-lam) / Real.log x := by
    have hderiv : ∀ σ ∈ Set.uIcc σ₀ 2,
        HasDerivAt (fun u : ℝ ↦ -Real.exp ((1 / 2 - u) * Real.log x) / Real.log x)
          (x ^ (1 / 2 - σ)) σ := fun σ _ ↦ by
      have h1 := ((hasDerivAt_const σ (1 / 2 : ℝ)).sub (hasDerivAt_id σ)).mul_const (Real.log x)
      refine ((h1.exp.neg).div_const (Real.log x)).congr_deriv ?_
      rw [Real.rpow_def_of_pos hx_pos]
      simp only [Pi.sub_apply, id_eq]
      rw [mul_comm (Real.log x) (1 / 2 - σ)]
      field_simp [hlogx_pos.ne']; ring
    have hcont_p : Continuous (fun σ : ℝ ↦ x ^ (1 / 2 - σ)) :=
      (Real.continuous_const_rpow hx_pos.ne').comp (continuous_const.sub continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_p.intervalIntegrable σ₀ 2),
      show (1 / 2 - σ₀) * Real.log x = -lam by dsimp [σ₀]; field_simp [hlogx_pos.ne']; ring,
      neg_div, neg_div, sub_neg_eq_add]
    linarith [show 0 ≤ Real.exp ((1 / 2 - 2) * Real.log x) / Real.log x by positivity]
  rw [intervalIntegral.integral_mul_const] at hint1
  exact (hint1.trans (mul_le_mul_of_nonneg_right hpow_eval
    (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans
    (mul_le_mul_of_nonneg_left (zero_sum_le_tsum_zetaZeroMult hRH (H := H) hσ₀_gt)
      (by positivity))

private lemma log_norm_riemannZeta_sigma0_le_of_rh (hRH : RiemannHypothesis) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (T x lam t : ℝ),
      10 ≤ T → x ∈ Set.Icc (2 : ℝ) (T ^ 2) → 0 < lam →
      1 / 2 + lam / Real.log x ≤ 2 → t ∈ Set.Icc T (2 * T) →
        let σ₀ := 1 / 2 + lam / Real.log x
        Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℂ) /
              ((n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) *
              (Real.log (x / (n : ℝ)) : ℂ) / (Real.log x : ℂ)).re +
            (1 / 2 : ℝ) * (Real.log T / Real.log x) +
            (Real.exp (-lam) - lam) / Real.log x ^ 2 *
              (∑' ρ : ℂ,
                (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
                  ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) + C₁ := by
  obtain ⟨C_p, hC_p, hperron⟩ := exists_smoothed_perron_logDeriv_formula
  set C_two : ℝ := (-logDeriv riemannZeta 2).re
  set C₁ : ℝ := 2 / Real.log 2 + (2 * C_p + C_two) / Real.log 2 + Real.log 2 + 1
  have hC_two_nn : 0 ≤ C_two := by
    have h := TauCeti.norm_logDeriv_riemannZeta_le_of_le_re (s := 2) (σ := 2) one_lt_two (by simp)
    simpa [C_two] using (norm_nonneg _).trans h
  refine ⟨C₁, by positivity, fun T x lam t hT ⟨hx2, hxT2⟩ hlam hσ₀_le ⟨ht_lo, ht_hi⟩ ↦ ?_⟩
  intro σ₀
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.log_pos one_lt_two) hlogx
  have hσ₀_gt : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith [div_pos hlam hlogx_pos]
  obtain ⟨H, _, _, hperr⟩ := hperron T hT x ⟨hx2, hxT2⟩
  let s : ℝ → ℂ := fun σ ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  let S_vm : ℝ → ℂ := fun σ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s σ * (Real.log (x / (n : ℝ)) : ℂ)
  let S_zero : ℝ → ℂ := fun σ ↦ ∑ ρ ∈ zetaZerosInBox 0 H,
    (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s σ) / (ρ - s σ) ^ 2
  have hs_ne1 : ∀ σ : ℝ, s σ ≠ 1 := fun σ h ↦ by
    have him := congrArg Complex.im h; simp [s] at him; linarith
  have hs_nz : ∀ σ : ℝ, 1 / 2 < σ → riemannZeta (s σ) ≠ 0 := fun σ hσ h0 ↦ by
    have hre := hRH (s σ) h0 (not_trivial_zero_of_re_pos (by simp [s]; linarith)) (hs_ne1 σ)
    simp [s] at hre; linarith
  have hpt : ∀ σ ∈ Set.Icc σ₀ 2,
      (-logDeriv riemannZeta (s σ)).re * Real.log x + (deriv (-logDeriv riemannZeta) (s σ)).re ≤
        (S_vm σ).re + (S_zero σ).re + C_p := fun σ hσ ↦ by
    have hbd := hperr (s σ) (by simp [s]; linarith [hσ.1]) (by simpa [s] using hσ.2)
      (by simp [s]; linarith) (by simp [s]; linarith) (hs_nz σ (by linarith [hσ.1]))
    have hre_eq : ((-logDeriv riemannZeta (s σ)) * (Real.log x : ℂ) +
          deriv (-logDeriv riemannZeta) (s σ) - S_vm σ - S_zero σ).re =
        ((-logDeriv riemannZeta (s σ)).re * Real.log x +
          (deriv (-logDeriv riemannZeta) (s σ)).re) - (S_vm σ).re - (S_zero σ).re := by
      simp [S_vm, S_zero, mul_re, sub_re, add_re, ofReal_re, ofReal_im]
    linarith [(Complex.re_le_norm _).trans hbd]
  have hσ₀_gt' : 1 / 2 < 1 / 2 + lam / Real.log x := hσ₀_gt
  have hleft_deriv : ∀ σ ∈ Set.uIcc σ₀ 2,
      HasDerivAt (fun u : ℝ ↦ -Real.log ‖riemannZeta (s u)‖ * Real.log x +
          (-logDeriv riemannZeta (s u)).re)
        ((-logDeriv riemannZeta (s σ)).re * Real.log x +
          (deriv (-logDeriv riemannZeta) (s σ)).re) σ := fun σ hσ ↦ by
    rw [Set.uIcc_of_le hσ₀_le] at hσ
    have hζ_an := analyticOn_riemannZeta (s σ) (hs_ne1 σ)
    have hld_diff : DifferentiableAt ℂ (-logDeriv riemannZeta) (s σ) := by
      rw [show (-logDeriv riemannZeta) = fun z ↦ -(deriv riemannZeta z / riemannZeta z) from
        funext fun z ↦ by simp [logDeriv_apply]]
      exact (hζ_an.deriv.differentiableAt.div (differentiableAt_riemannZeta (hs_ne1 σ))
        (hs_nz σ (by linarith [hσ.1, hσ₀_gt']))).neg
    have h1 := ((hasDerivAt_log_norm_add_mul_I (differentiableAt_riemannZeta (hs_ne1 σ))
      (hs_nz σ (by linarith [hσ.1, hσ₀_gt']))).fun_neg.mul_const (Real.log x))
    convert h1.fun_add (hasDerivAt_re_comp_add_mul_I hld_diff) using 1
  have hleft_cont : ContinuousOn (fun σ : ℝ ↦ (-logDeriv riemannZeta (s σ)).re * Real.log x +
      (deriv (-logDeriv riemannZeta) (s σ)).re) (Set.Icc σ₀ 2) := fun σ hσ ↦ by
    have han : AnalyticOnNhd ℂ (-logDeriv riemannZeta) {z : ℂ | 1 / 2 < z.re ∧ z ≠ 1} := by
      intro z hz
      have hζz := analyticOn_riemannZeta z hz.2
      rw [show (-logDeriv riemannZeta) = fun w ↦ -(deriv riemannZeta w / riemannZeta w) from
        funext fun w ↦ by simp [logDeriv_apply]]
      exact (hζz.deriv.div hζz fun h0 ↦ by
        linarith [hRH z h0 (not_trivial_zero_of_re_pos (by linarith [hz.1])) hz.2, hz.1]).neg
    have hmem : s σ ∈ {z : ℂ | 1 / 2 < z.re ∧ z ≠ 1} :=
      ⟨by simp [s]; linarith [hσ.1, hσ₀_gt'], hs_ne1 σ⟩
    have hc1 := Complex.continuous_re.continuousAt.comp ((han (s σ) hmem).continuousAt.comp
      (Complex.continuous_ofReal.add continuous_const).continuousAt)
    have hc2 := Complex.continuous_re.continuousAt.comp
      ((han.deriv (s σ) hmem).continuousAt.comp
        (Complex.continuous_ofReal.add continuous_const).continuousAt)
    exact ((hc1.mul continuousAt_const).add hc2).continuousWithinAt
  obtain ⟨hvm_cont, hvm_bd⟩ := integral_vonMangoldt_kernel_eq_and_bound (t := t) (σ₀ := σ₀) hx2
  obtain ⟨hzero_cont, hzero_bd⟩ :=
    integral_perron_zero_sum_le hRH (t := t) (H := H) hx2 hlam hσ₀_le
  have hRHS_cont : ContinuousOn (fun σ : ℝ ↦ (S_vm σ).re + (S_zero σ).re + C_p) (Set.Icc σ₀ 2) :=
    (hvm_cont.continuousOn.add hzero_cont).add continuousOn_const
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hσ₀_le
    (hleft_cont.intervalIntegrable_of_Icc hσ₀_le)
    (hRHS_cont.intervalIntegrable_of_Icc hσ₀_le) hpt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hleft_deriv
      (hleft_cont.intervalIntegrable_of_Icc hσ₀_le)] at hint_mono
  have hRHS_split : ∫ σ in σ₀..2, ((S_vm σ).re + (S_zero σ).re + C_p) =
      (∫ σ in σ₀..2, (S_vm σ).re) + (∫ σ in σ₀..2, (S_zero σ).re) + (2 - σ₀) * C_p := by
    have hvm_int : IntervalIntegrable (fun σ ↦ (S_vm σ).re) volume σ₀ 2 :=
      hvm_cont.intervalIntegrable (μ := volume) σ₀ 2
    have hzero_int : IntervalIntegrable (fun σ ↦ (S_zero σ).re) volume σ₀ 2 :=
      hzero_cont.intervalIntegrable_of_Icc hσ₀_le
    rw [intervalIntegral.integral_add (hvm_int.add hzero_int)
        (intervalIntegrable_const (μ := volume) (a := σ₀) (b := 2) (c := C_p)),
      intervalIntegral.integral_add hvm_int hzero_int, intervalIntegral.integral_const,
      smul_eq_mul]
  have hlog2_zeta : Real.log ‖riemannZeta (s 2)‖ ≤ Real.log 2 := by
    have h1 := norm_riemannZeta_le_one_add_inv (s := s 2) (by simp [s])
    have h2 := one_fourth_le_norm_riemannZeta_of_two_le_re (s := s 2) (by simp [s])
    rw [show (s 2).re = 2 by simp [s]] at h1
    exact Real.log_le_log (by linarith) (by linarith)
  have hF2_le : -(-logDeriv riemannZeta (s 2)).re ≤ C_two := by
    have h1 := TauCeti.norm_logDeriv_riemannZeta_le_of_le_re (s := s 2) (σ := 2) one_lt_two
      (by simp [s])
    have h3 := Complex.re_le_norm (logDeriv riemannZeta (s 2))
    rw [Complex.neg_re, neg_neg]
    simpa [C_two] using h3.trans h1
  have hFσ₀_le : (-logDeriv riemannZeta (s σ₀)).re ≤ (1 / 2 : ℝ) * Real.log T + 2 -
      (lam / Real.log x) *
        ∑' ρ : ℂ,
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
            ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
    have hhad := neg_re_logDeriv_riemannZeta_eq_of_rh hRH (s := s σ₀) (by simp [s]; linarith)
      (hs_ne1 σ₀)
    have hσ₀_le' : σ₀ ≤ 2 := hσ₀_le
    have hdig := digamma_archimedean_re_le hT (s := s σ₀) (by simp [s]; linarith)
      (by simp [s]; linarith) (by simpa [s] using ht_lo) (by simpa [s] using ht_hi)
    rw [Complex.neg_re, hhad, show (s σ₀).re - 1 / 2 = lam / Real.log x by simp [s, σ₀],
      show (s σ₀).im = t by simp [s],
      show (lam / Real.log x) ^ 2 = (σ₀ - 1 / 2) ^ 2 by simp [σ₀], ← tsum_mul_left,
      show (∑' ρ : ℂ,
          (lam / Real.log x) *
            ((analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
              ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) =
        ∑' ρ : ℂ,
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            ((lam / Real.log x) / ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) from
      tsum_congr fun _ ↦ by ring]
    linarith
  have hcomb_mul :
      Real.log ‖riemannZeta (s σ₀)‖ * Real.log x ≤
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ s σ₀ * (Real.log (n : ℝ) : ℂ)) * (Real.log (x / (n : ℝ)) : ℂ)).re +
          (Real.exp (-lam) - lam) / Real.log x *
            (∑' ρ : ℂ,
              (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
                ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) +
          (1 / 2 : ℝ) * Real.log T +
          (2 + 2 * C_p + C_two + Real.log 2 * Real.log x + Real.log x) := by
    rw [hRHS_split] at hint_mono
    have hvm_bd' : ∫ σ in σ₀..2, (S_vm σ).re ≤
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ s σ₀ * (Real.log (n : ℝ) : ℂ)) *
            (Real.log (x / (n : ℝ)) : ℂ)).re + Real.log x := hvm_bd
    have hzero_bd' : ∫ σ in σ₀..2, (S_zero σ).re ≤
        Real.exp (-lam) / Real.log x *
          ∑' ρ : ℂ,
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
              ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := hzero_bd
    have hZ_comb :
        Real.exp (-lam) / Real.log x *
            (∑' ρ : ℂ,
              (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
                ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) -
          (lam / Real.log x) *
            (∑' ρ : ℂ,
              (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
                ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) =
          (Real.exp (-lam) - lam) / Real.log x *
            (∑' ρ : ℂ,
              (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
                ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by ring
    have hCp_le : (2 - σ₀) * C_p ≤ 2 * C_p := by nlinarith [hC_p, hσ₀_gt]
    have hlog2_mul := mul_le_mul_of_nonneg_right hlog2_zeta hlogx_pos.le
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb_mul hlogx_pos.le
  rw [mul_div_cancel_right₀ _ hlogx_pos.ne'] at hdiv
  have hsum_div :
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) /
          ((n : ℂ) ^ s σ₀ * (Real.log (n : ℝ) : ℂ)) *
          (Real.log (x / (n : ℝ)) : ℂ)).re / Real.log x =
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) /
          ((n : ℂ) ^ s σ₀ * (Real.log (n : ℝ) : ℂ)) *
          (Real.log (x / (n : ℝ)) : ℂ) / (Real.log x : ℂ)).re := by
    rw [← Finset.sum_div]; simp only [Complex.div_ofReal_re]
  have hC₁_bd : (2 + 2 * C_p + C_two + Real.log 2 * Real.log x + Real.log x) / Real.log x ≤ C₁ := by
    rw [show (2 + 2 * C_p + C_two + Real.log 2 * Real.log x + Real.log x) / Real.log x =
        2 / Real.log x + (2 * C_p + C_two) / Real.log x + Real.log 2 + 1 by
      field_simp [hlogx_pos.ne']; ring]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hlog2_pos hlogx
    have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * C_p + C_two) hlog2_pos hlogx
    dsimp [C₁]; linarith
  have hring :
      (((∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ s σ₀ * (Real.log (n : ℝ) : ℂ)) * (Real.log (x / (n : ℝ)) : ℂ)).re +
        (Real.exp (-lam) - lam) / Real.log x *
          (∑' ρ : ℂ,
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
              ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) +
        (1 / 2 : ℝ) * Real.log T +
        (2 + 2 * C_p + C_two + Real.log 2 * Real.log x + Real.log x)) / Real.log x =
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) /
          ((n : ℂ) ^ s σ₀ * (Real.log (n : ℝ) : ℂ)) *
          (Real.log (x / (n : ℝ)) : ℂ)).re / Real.log x +
        (1 / 2 : ℝ) * (Real.log T / Real.log x) +
        (Real.exp (-lam) - lam) / Real.log x ^ 2 *
          (∑' ρ : ℂ,
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
              ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) +
        (2 + 2 * C_p + C_two + Real.log 2 * Real.log x + Real.log x) / Real.log x := by
    simp only [add_div]
    have hZ_eq : (Real.exp (-lam) - lam) / Real.log x *
          (∑' ρ : ℂ,
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
              ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) / Real.log x =
        (Real.exp (-lam) - lam) / Real.log x ^ 2 *
          (∑' ρ : ℂ,
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
              ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
      rw [mul_div_right_comm, div_div, ← sq]
    rw [hZ_eq, show (1 / 2 : ℝ) * Real.log T / Real.log x = (1 / 2 : ℝ) * (Real.log T / Real.log x)
      by ring]
    ring
  refine hdiv.trans (le_trans (le_of_eq hring) ?_)
  rw [hsum_div]
  dsimp only [s]
  linarith

private lemma log_norm_riemannZeta_half_sub_sigma0_le_of_rh (hRH : RiemannHypothesis)
    {T x lam t : ℝ} (hT : 10 ≤ T) (hx2 : 2 ≤ x) (hlam : 0 < lam)
    (hσ₀_le : 1 / 2 + lam / Real.log x ≤ 2) (ht_lo : T ≤ t) (ht_hi : t ≤ 2 * T)
    (hζ_half : riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    let σ₀ := 1 / 2 + lam / Real.log x
    Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
        Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (lam / 2) * (Real.log T / Real.log x) + 2 * (lam / Real.log x) -
        (lam ^ 2 / (2 * Real.log x ^ 2)) *
          ∑' ρ : ℂ,
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
              ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
  intro σ₀
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hσ₀_gt : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith [div_pos hlam hlogx_pos]
  let s : ℝ → ℂ := fun σ ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_ne1 : ∀ σ : ℝ, s σ ≠ 1 := fun σ h ↦ by
    have him := congrArg Complex.im h; simp [s] at him; linarith
  have hs_nz_ge : ∀ σ : ℝ, 1 / 2 ≤ σ → riemannZeta (s σ) ≠ 0 := fun σ hσ ↦ by
    rcases eq_or_lt_of_le hσ with rfl | hlt
    · simpa [s] using hζ_half
    · intro h0
      have hre := hRH (s σ) h0 (not_trivial_zero_of_re_pos (by simp [s]; linarith)) (hs_ne1 σ)
      simp [s] at hre; linarith
  have hstep_fin : ∀ F : Finset ℂ,
      ∀ δ : ℝ, 0 < δ → δ < σ₀ - 1 / 2 →
      Real.log ‖riemannZeta (s (1 / 2 + δ))‖ - Real.log ‖riemannZeta (s σ₀)‖ ≤
        ((1 / 2 : ℝ) * Real.log T + 2) * (σ₀ - (1 / 2 + δ)) -
          (((σ₀ - 1 / 2) ^ 2 - δ ^ 2) / 2) *
            ∑ ρ ∈ F, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
              ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
    intro F δ hδ_pos hδ_lt
    have hδ_le : 1 / 2 + δ ≤ σ₀ := by linarith
    let Z_F : ℝ := ∑ ρ ∈ F, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
      ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)
    have hpt : ∀ σ ∈ Set.Icc (1 / 2 + δ) σ₀,
        (-logDeriv riemannZeta (s σ)).re ≤
          ((1 / 2 : ℝ) * Real.log T + 2) - (σ - 1 / 2) * Z_F := fun σ hσ ↦ by
      have hhad := neg_re_logDeriv_riemannZeta_eq_of_rh hRH (s := s σ)
        (by simp [s]; linarith [hσ.1]) (hs_ne1 σ)
      have hσ₀_le' : σ₀ ≤ 2 := hσ₀_le
      have hdig := digamma_archimedean_re_le hT (s := s σ) (by simp [s]; linarith [hσ.1])
        (by simp [s]; linarith [hσ.2, hσ₀_le'])
        (by simpa [s] using ht_lo) (by simpa [s] using ht_hi)
      have hsumm : Summable fun ρ : ℂ ↦
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            (((s σ).re - 1 / 2) / (((s σ).re - 1 / 2) ^ 2 + ((s σ).im - ρ.im) ^ 2)) :=
        ((summable_zetaZeroMult_div_sq hRH (a := σ - 1 / 2) (by linarith [hσ.1, hδ_pos]) t).mul_left
          (σ - 1 / 2)).congr fun ρ ↦ by simp [s]; ring
      have htsum_ge : (σ - 1 / 2) * Z_F ≤
          ∑' ρ : ℂ,
            (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
              (((s σ).re - 1 / 2) / (((s σ).re - 1 / 2) ^ 2 + ((s σ).im - ρ.im) ^ 2)) := by
        rw [show (σ - 1 / 2) * Z_F =
            ∑ ρ ∈ F, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
              ((σ - 1 / 2) / ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) by
          dsimp [Z_F]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring]
        have hσ_pos : 0 < σ - 1 / 2 := by linarith [hσ.1]
        have hsσ_nn : 0 ≤ (s σ).re - 1 / 2 := by simp [s]; linarith [hσ.1]
        refine (Finset.sum_le_sum fun ρ _ ↦ ?_).trans
          (hsumm.sum_le_tsum F fun _ _ ↦ by positivity)
        rw [show (s σ).re = σ by simp [s], show (s σ).im = t by simp [s]]
        have hsq_le : (σ - 1 / 2) ^ 2 ≤ (σ₀ - 1 / 2) ^ 2 := by nlinarith [hσ.1, hσ.2]
        have hpos_d : 0 < (σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2 := by positivity
        gcongr
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, zero_add] at hhad hdig htsum_ge
      rw [Complex.neg_re, show s σ = ↑σ + ↑t * I from rfl]
      linarith
    have hleft_deriv : ∀ σ ∈ Set.uIcc (1 / 2 + δ) σ₀,
        HasDerivAt (fun u : ℝ ↦ -Real.log ‖riemannZeta (s u)‖)
          (-logDeriv riemannZeta (s σ)).re σ := fun σ hσ ↦ by
      rw [Set.uIcc_of_le hδ_le] at hσ
      simpa only [neg_re] using (hasDerivAt_log_norm_add_mul_I
        (differentiableAt_riemannZeta (hs_ne1 σ)) (hs_nz_ge σ (by linarith [hσ.1]))).fun_neg
    have hleft_cont : ContinuousOn (fun σ : ℝ ↦ (-logDeriv riemannZeta (s σ)).re)
        (Set.Icc (1 / 2 + δ) σ₀) := fun σ hσ ↦ by
      have hζ_an := analyticOn_riemannZeta (s σ) (hs_ne1 σ)
      have hev : ContinuousAt (fun z : ℂ ↦ -(deriv riemannZeta z / riemannZeta z)) (s σ) :=
        (hζ_an.deriv.continuousAt.div hζ_an.continuousAt
          (hs_nz_ge σ (by linarith [hσ.1]))).neg
      rw [show (fun u ↦ (-logDeriv riemannZeta (s u)).re) =
          fun u ↦ (-(deriv riemannZeta (s u) / riemannZeta (s u))).re from
        funext fun u ↦ by simp [logDeriv_apply]]
      exact (Complex.continuous_re.continuousAt.comp
        (hev.comp (Complex.continuous_ofReal.add continuous_const).continuousAt)).continuousWithinAt
    have hRHS_deriv : ∀ σ ∈ Set.uIcc (1 / 2 + δ) σ₀,
        HasDerivAt (fun u : ℝ ↦ ((1 / 2 : ℝ) * Real.log T + 2) * u - (u - 1 / 2) ^ 2 / 2 * Z_F)
          (((1 / 2 : ℝ) * Real.log T + 2) - (σ - 1 / 2) * Z_F) σ := fun σ _ ↦ by
      have h1 := (hasDerivAt_id σ).const_mul ((1 / 2 : ℝ) * Real.log T + 2)
      have h2 := (((hasDerivAt_id σ).sub_const (1 / 2 : ℝ)).pow 2).div_const 2 |>.mul_const Z_F
      refine (h1.sub h2).congr_deriv ?_; simp only [id]; ring
    have hRHS_cont : Continuous (fun σ : ℝ ↦ ((1 / 2 : ℝ) * Real.log T + 2) - (σ - 1 / 2) * Z_F) :=
      continuous_const.sub ((continuous_id.sub continuous_const).mul continuous_const)
    have hint := intervalIntegral.integral_mono_on (μ := volume) hδ_le
      (hleft_cont.intervalIntegrable_of_Icc hδ_le)
      (hRHS_cont.intervalIntegrable (μ := volume) (1 / 2 + δ) σ₀) hpt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hleft_deriv
        (hleft_cont.intervalIntegrable_of_Icc hδ_le),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hRHS_deriv
        (hRHS_cont.intervalIntegrable (μ := volume) (1 / 2 + δ) σ₀)] at hint
    have hrhs_eq :
        (((1 / 2 : ℝ) * Real.log T + 2) * σ₀ - (σ₀ - 1 / 2) ^ 2 / 2 * Z_F) -
          (((1 / 2 : ℝ) * Real.log T + 2) * (1 / 2 + δ) -
            (1 / 2 + δ - 1 / 2) ^ 2 / 2 * Z_F) =
        ((1 / 2 : ℝ) * Real.log T + 2) * (σ₀ - (1 / 2 + δ)) -
          (((σ₀ - 1 / 2) ^ 2 - δ ^ 2) / 2) * Z_F := by ring
    linarith
  have hstep_lim : ∀ F : Finset ℂ,
      Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
          Real.log ‖riemannZeta (s σ₀)‖ ≤
        (lam / 2) * (Real.log T / Real.log x) + 2 * (lam / Real.log x) -
          (lam ^ 2 / (2 * Real.log x ^ 2)) *
            ∑ ρ ∈ F, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
              ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := fun F ↦ by
    have hlhs_tend : Tendsto (fun δ : ℝ ↦ Real.log ‖riemannZeta (s (1 / 2 + δ))‖ -
        Real.log ‖riemannZeta (s σ₀)‖) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
          Real.log ‖riemannZeta (s σ₀)‖)) := by
      have hcont_zeta : ContinuousAt (fun u : ℝ ↦ Real.log ‖riemannZeta (s u)‖) (1 / 2) :=
        ((differentiableAt_riemannZeta (hs_ne1 (1 / 2))).continuousAt.comp
          (Complex.continuous_ofReal.add continuous_const).continuousAt).norm.log
          (norm_ne_zero_iff.mpr (hs_nz_ge (1 / 2) le_rfl))
      have hadd : Tendsto (fun δ : ℝ ↦ (1 / 2 : ℝ) + δ) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
        have hc : Continuous (fun δ : ℝ ↦ (1 / 2 : ℝ) + δ) := continuous_const.add continuous_id
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [s] using (hcont_zeta.tendsto.comp hadd).sub_const (Real.log ‖riemannZeta (s σ₀)‖)
    let Z_F : ℝ := ∑ ρ ∈ F, (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
      ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)
    have hrhs_tend : Tendsto (fun δ : ℝ ↦ ((1 / 2 : ℝ) * Real.log T + 2) * (σ₀ - (1 / 2 + δ)) -
          (((σ₀ - 1 / 2) ^ 2 - δ ^ 2) / 2) * Z_F) (𝓝[>] (0 : ℝ))
        (𝓝 ((lam / 2) * (Real.log T / Real.log x) + 2 * (lam / Real.log x) -
          (lam ^ 2 / (2 * Real.log x ^ 2)) * Z_F)) := by
      have hcont : Continuous (fun δ : ℝ ↦ ((1 / 2 : ℝ) * Real.log T + 2) * (σ₀ - (1 / 2 + δ)) -
          (((σ₀ - 1 / 2) ^ 2 - δ ^ 2) / 2) * Z_F) := by fun_prop
      have heq_val :
          ((1 / 2 : ℝ) * Real.log T + 2) * (σ₀ - (1 / 2 + 0)) -
            (((σ₀ - 1 / 2) ^ 2 - (0 : ℝ) ^ 2) / 2) * Z_F =
          (lam / 2) * (Real.log T / Real.log x) + 2 * (lam / Real.log x) -
            (lam ^ 2 / (2 * Real.log x ^ 2)) * Z_F := by dsimp [σ₀]; ring
      rw [← heq_val]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < σ₀ - 1 / 2)] with δ hδ
    exact hstep_fin F δ hδ.1 hδ.2
  let f : ℂ → ℝ := fun ρ ↦
    (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
      ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)
  have hsumm : Summable f := summable_zetaZeroMult_div_sq hRH (sub_pos.mpr hσ₀_gt) t
  have htend :
      Tendsto (fun F : Finset ℂ ↦
          (lam / 2) * (Real.log T / Real.log x) + 2 * (lam / Real.log x) -
            (lam ^ 2 / (2 * Real.log x ^ 2)) * ∑ ρ ∈ F, f ρ)
        atTop
        (𝓝 ((lam / 2) * (Real.log T / Real.log x) + 2 * (lam / Real.log x) -
          (lam ^ 2 / (2 * Real.log x ^ 2)) * ∑' ρ, f ρ)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hsumm.hasSum)
  dsimp only [f] at htend
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hstep_lim)

/-- Conditional upper bound on `Real.log ‖riemannZeta (1 / 2 + t * I)‖` in terms of the smoothed
von Mangoldt prime-power sum up to `x` for `T ≥ 10`, `x ∈ [2, T ^ 2]`, `lam ≥ 0.492`
with `1 / 2 + lam / Real.log x ≤ 2`, and `t ∈ [T, 2 * T]`. -/
theorem log_norm_riemannZeta_le_vonMangoldt_sum_of_rh (hRH : RiemannHypothesis) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (T x lam t : ℝ),
      10 ≤ T → x ∈ Set.Icc (2 : ℝ) (T ^ 2) → (492 / 1000 : ℝ) ≤ lam →
      1 / 2 + lam / Real.log x ≤ 2 → t ∈ Set.Icc T (2 * T) →
      riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 →
        let σ₀ := 1 / 2 + lam / Real.log x
        Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℂ) /
              ((n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) *
              (Real.log (x / (n : ℝ)) : ℂ) / (Real.log x : ℂ)).re +
            ((1 + lam) / 2) * (Real.log T / Real.log x) + C₂ := by
  obtain ⟨C₁, hC₁, hσ₀⟩ := log_norm_riemannZeta_sigma0_le_of_rh hRH
  refine ⟨C₁ + 3, by positivity, fun T x lam t hT hx hlam hσ₀_le ht hζ_half ↦ ?_⟩
  intro σ₀
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) hlam
  have h1 := hσ₀ T x lam t hT hx hlam_pos hσ₀_le ht
  have h2 := log_norm_riemannZeta_half_sub_sigma0_le_of_rh hRH hT hx.1 hlam_pos hσ₀_le
    ht.1 ht.2 hζ_half
  let Z : ℝ := ∑' ρ : ℂ,
    (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) /
      ((σ₀ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)
  have hzero_le :
      (Real.exp (-lam) - lam) / Real.log x ^ 2 * Z - (lam ^ 2 / (2 * Real.log x ^ 2)) * Z ≤ 0 := by
    rw [show (Real.exp (-lam) - lam) / Real.log x ^ 2 * Z - (lam ^ 2 / (2 * Real.log x ^ 2)) * Z =
        ((Real.exp (-lam) - lam - lam ^ 2 / 2) / Real.log x ^ 2) * Z by ring]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (exp_neg_sub_sub_half_sq_nonpos hlam) (sq_nonneg _))
      (tsum_nonneg fun _ ↦ by positivity)
  have hlam_div : 2 * (lam / Real.log x) ≤ 3 := by linarith
  have hcomb := add_le_add h1 h2
  linarith

end ContourIntegration

end RiemannZeta
