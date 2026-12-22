/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.Hadamard
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StripBounds

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.Analysis.Calculus.IteratedDeriv.PartialFractions
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Rat
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Cancellation

/-!
# Higher Derivatives of Hecke Logarithmic Derivatives and Local Zero Counts

This module provides the analytic derivative and local zero-count machinery for Deuring–Heilbronn:
1. **Cauchy-integral termwise differentiation** (`iteratedDeriv_div_factorial_tsum_eq`).
2. **Dirichlet & Hadamard `k`-th derivatives** (`iteratedDeriv_neg_logDeriv_LSeries_eq_tsum_dh`,
   `iteratedDeriv_logDeriv_entireCompletion_eq_tsum`) on `Re s > 1`.
3. **Combined Hecke `k`-th derivative decomposition** (`entireCompletion_properties_of_spec`,
   `hecke_kth_deriv_decomposition`) with explicit Cauchy-bounded Gamma and Euler-correction error.
4. **Local zero-sum, disk-count, and outer-tail bounds** (`hecke_local_zero_sum_and_counts`)
   uniform in `log (|d_K| * N(𝔪_f) * n^n * T^n)`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Metric Set Topology TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate NumberField Real

attribute [local instance] Classical.propDecidable

namespace TauCeti.LFunctions

open PaperLib.LSeries

private abbrev HeckeTateSpecHD (K : Type) [Field K] [NumberField K]
    (χ : PrimitiveRayClassCharacter K) (d : AnalyticLFunctionData) : Prop :=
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
  (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)

/-! ### 1. Cauchy Integral Bounds and Term-by-Term Higher Differentiation -/

private lemma iteratedDeriv_div_factorial_eq_circleIntegral {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (k : ℕ) (hf : DifferentiableOn ℂ f (closedBall c R)) :
    iteratedDeriv k f c / (k.factorial : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), (1 / (z - c) ^ (k + 1)) * f z := by
  have hc := hf.circleIntegral_one_div_sub_center_pow_smul hR k
  simp only [smul_eq_mul] at hc
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hc]; field_simp [h2pi, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma norm_iteratedDeriv_div_factorial_le {f : ℂ → ℂ} {c : ℂ} {R B : ℝ}
    (hR : 0 < R) (k : ℕ) (hf : DifferentiableOn ℂ f (closedBall c R))
    (hbd : ∀ z ∈ sphere c R, ‖f z‖ ≤ B) :
    ‖iteratedDeriv k f c / (k.factorial : ℂ)‖ ≤ B / R ^ k := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
    ⟨hf.mono ball_subset_closedBall, hf.continuousOn.mono closure_ball_subset_closedBall⟩ hbd
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq
    (by rw [mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))])

private lemma iteratedDeriv_div_factorial_tsum_countable {ι : Type*} [Countable ι]
    {f : ℂ → ℂ} {g : ι → ℂ → ℂ} {M : ι → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (hf : DifferentiableOn ℂ f (closedBall c R))
    (hg : ∀ i, DifferentiableOn ℂ (g i) (closedBall c R))
    (hM_sum : Summable M) (hM_bd : ∀ i, ∀ z ∈ sphere c R, ‖g i z‖ ≤ M i)
    (hfeq : ∀ z ∈ sphere c R, f z = ∑' i, g i z) :
    iteratedDeriv k f c / (k.factorial : ℂ) =
      ∑' i, iteratedDeriv k (g i) c / (k.factorial : ℂ) := by
  let F : ι → ℝ → ℂ := fun i θ ↦
    deriv (circleMap c R) θ * ((1 / (circleMap c R θ - c) ^ (k + 1)) * g i (circleMap c R θ))
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hmem_sp (θ : ℝ) : circleMap c R θ ∈ sphere c R := circleMap_mem_sphere c hR.le θ
  have hF_bd (i : ι) (θ : ℝ) : ‖F i θ‖ ≤ M i / R ^ k := by
    have hsub : ‖circleMap c R θ - c‖ = R := by
      simpa [dist_eq_norm] using mem_sphere.mp (hmem_sp θ)
    have hder : ‖deriv (circleMap c R) θ‖ = R := by
      rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hR]
    calc ‖F i θ‖ = ‖deriv (circleMap c R) θ‖ *
            ((1 / ‖circleMap c R θ - c‖ ^ (k + 1)) * ‖g i (circleMap c R θ)‖) := by
          simp [F, norm_pow]
      _ ≤ R * ((1 / R ^ (k + 1)) * M i) := by
          rw [hder, hsub]; gcongr; exact hM_bd i _ (hmem_sp θ)
      _ = M i / R ^ k := by rw [pow_succ]; field_simp [hR.ne']
  have hF_cont (i : ι) : Continuous (F i) := by
    have hcg : Continuous fun θ : ℝ ↦ g i (circleMap c R θ) :=
      ((hg i).continuousOn.mono sphere_subset_closedBall).comp_continuous
        (continuous_circleMap c R) hmem_sp
    have hcd : Continuous fun θ : ℝ ↦ deriv (circleMap c R) θ := by
      simp_rw [deriv_circleMap]; fun_prop
    have hcp : Continuous fun θ : ℝ ↦ 1 / (circleMap c R θ - c) ^ (k + 1) := by
      refine continuous_const.div
        (Continuous.pow ((continuous_circleMap c R).sub continuous_const) _) fun θ ↦
        pow_ne_zero _ ?_
      rw [← norm_ne_zero_iff]
      have hsp := mem_sphere.mp (hmem_sp θ)
      rw [dist_eq_norm] at hsp; rw [hsp]; exact hR.ne'
    exact hcd.mul (hcp.mul hcg)
  have hF_int (i : ι) : Integrable (F i) μ :=
    (hF_cont i).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_sum : Summable fun i : ι ↦ ∫ θ, ‖F i θ‖ ∂μ := by
    have hmaj : Summable fun i : ι ↦ (2 * Real.pi) * (M i / R ^ k) :=
      (hM_sum.div_const (R ^ k)).mul_left (2 * Real.pi)
    refine hmaj.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun i ↦ ?_
    calc ∫ θ, ‖F i θ‖ ∂μ ≤ ∫ _θ, (M i / R ^ k) ∂μ :=
          integral_mono (hF_int i).norm (integrable_const _) (hF_bd i)
      _ = (2 * Real.pi) * (M i / R ^ k) := by
          rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
            Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hswap := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hci_eq (h : ℂ → ℂ) : (∮ z in C(c, R), (1 / (z - c) ^ (k + 1)) * h z) =
      ∫ θ, deriv (circleMap c R) θ *
        ((1 / (circleMap c R θ - c) ^ (k + 1)) * h (circleMap c R θ)) ∂μ := by
    rw [circleIntegral, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    simp only [smul_eq_mul, μ]
  have htsum_pt (θ : ℝ) :
      deriv (circleMap c R) θ * ((1 / (circleMap c R θ - c) ^ (k + 1)) * f (circleMap c R θ)) =
      ∑' i : ι, F i θ := by
    rw [hfeq _ (hmem_sp θ), ← tsum_mul_left, ← tsum_mul_left]
  rw [iteratedDeriv_div_factorial_eq_circleIntegral hR k hf, hci_eq,
    show (∫ θ, deriv (circleMap c R) θ *
        ((1 / (circleMap c R θ - c) ^ (k + 1)) * f (circleMap c R θ)) ∂μ) =
      ∫ θ, (∑' i : ι, F i θ) ∂μ from integral_congr_ae (Filter.Eventually.of_forall htsum_pt),
    ← hswap.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [iteratedDeriv_div_factorial_eq_circleIntegral hR k (hg i), hci_eq]

/-- **Term-by-term `k`-th differentiation of a normally convergent `tsum`** via Cauchy's integral
formula on `sphere c R`, valid for an arbitrary (possibly uncountable) index type `ι`. -/
theorem iteratedDeriv_div_factorial_tsum_eq {ι : Type*} {f : ℂ → ℂ} {g : ι → ℂ → ℂ}
    {M : ι → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (hf : DifferentiableOn ℂ f (closedBall c R))
    (hg : ∀ i, DifferentiableOn ℂ (g i) (closedBall c R))
    (hM_sum : Summable M)
    (hM_bd : ∀ i, ∀ z ∈ sphere c R, ‖g i z‖ ≤ M i)
    (hfeq : ∀ z ∈ sphere c R, f z = ∑' i, g i z) :
    Summable (fun i ↦ ‖iteratedDeriv k (g i) c / (k.factorial : ℂ)‖) ∧
      iteratedDeriv k f c / (k.factorial : ℂ) =
        ∑' i, iteratedDeriv k (g i) c / (k.factorial : ℂ) := by
  have hterm_bd (i : ι) : ‖iteratedDeriv k (g i) c / (k.factorial : ℂ)‖ ≤ M i / R ^ k :=
    norm_iteratedDeriv_div_factorial_le hR k (hg i) (hM_bd i)
  have hsum_deriv : Summable (fun i ↦ ‖iteratedDeriv k (g i) c / (k.factorial : ℂ)‖) :=
    (hM_sum.div_const (R ^ k)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
  refine ⟨hsum_deriv, ?_⟩
  let S : Set ι := Function.support M
  have hS_cnt : S.Countable := hM_sum.countable_support
  have hd_zero {i : ι} (hi : i ∉ S) : iteratedDeriv k (g i) c / (k.factorial : ℂ) = 0 := by
    have h0 : M i = 0 := by simpa [S, Function.mem_support] using hi
    exact norm_le_zero_iff.mp ((hterm_bd i).trans_eq (by rw [h0, zero_div]))
  have hfeqS (z : ℂ) (hz : z ∈ sphere c R) : f z = ∑' i : S, g i.val z := by
    rw [hfeq z hz, ← tsum_subtype_eq_of_support_subset (s := S) fun i hi ↦ by
      by_contra hnot
      have h0 : M i = 0 := by simpa [S, Function.mem_support] using hnot
      exact hi (norm_le_zero_iff.mp ((hM_bd i z hz).trans_eq h0))]
  have hres := @iteratedDeriv_div_factorial_tsum_countable S hS_cnt.to_subtype f
    (fun i : S ↦ g i.val) (fun i : S ↦ M i.val) c R hR k hf (fun i ↦ hg i.val)
    (hM_sum.comp_injective Subtype.val_injective) (fun i ↦ hM_bd i.val) hfeqS
  exact hres.trans (tsum_subtype_eq_of_support_subset (s := S) (fun i hi ↦ by
    by_contra hnot; exact hi (hd_zero hnot)))

/-! ### 2. Higher Derivatives of Hecke Dirichlet Series and Completed `L`-Functions -/

private lemma summable_prime_pow_norm_of_one_lt_re {K : Type} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ‖w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (σ : ℂ)‖ ^ (pe.2 + 1) := by
  obtain ⟨σ₀, h1σ, hσs⟩ := exists_between hσ
  have hsum0 : Summable (TauCeti.idealTerm K w.val.toIdealArithmeticFunction (σ₀ : ℂ)) := by
    rw [← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w (by simpa)
  exact w.val.summable_log_absNorm_mul_norm_prime_pow (s := (σ₀ : ℂ)) (s' := (σ : ℂ))
    (by simpa using hσs) hsum0

private lemma neg_logDeriv_LSeries_eq_tsum_hd {K : Type} [Field K] [NumberField K]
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

private lemma LSeries_unitary_ne_zero {K : Type} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s ≠ 0 := by
  have hsum : Summable (TauCeti.idealTerm K w.val.toIdealArithmeticFunction s) := by
    rw [← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w hs
  rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  exact w.val.LSeries_ne_zero_of_summable_idealTerm hsum

private lemma differentiableOn_neg_logDeriv_LSeries {K : Type} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) {c : ℂ} {R : ℝ} (hR : 1 < c.re - R) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ -logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) z)
      (closedBall c R) := by
  intro z hz
  have hzre : 1 < z.re := by
    have hd : ‖z - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
    have h1 := Complex.abs_re_le_norm (z - c); rw [sub_re] at h1
    linarith [neg_le_abs (z.re - c.re)]
  have hana := TauCeti.analyticOnNhd_LSeries_of_unitary w z hzre
  have hld : AnalyticAt ℂ
      (fun s ↦ -logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s) z := by
    rw [show (fun s ↦ -logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s) =
        fun s ↦ -(deriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s /
          LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s) from
        funext fun _ ↦ by rw [logDeriv_apply]]
    exact (hana.deriv.fun_div hana (LSeries_unitary_ne_zero w hzre)).neg
  exact hld.differentiableAt.differentiableWithinAt

/-- **Exact `k`-th derivative prime-power expansion of `-L'/L(s, w)`** on `Re s > 1`. -/
theorem iteratedDeriv_neg_logDeriv_LSeries_eq_tsum_dh {K : Type} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) {s₀ : ℂ} (hs₀ : 1 < s₀.re) (k : ℕ) :
    Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      ‖(w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1) *
        (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
        (((pe.2 + 1 : ℕ) : ℂ) * (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ)) ^ k /
        (k.factorial : ℂ)‖) ∧
    (-1 : ℂ) ^ k * iteratedDeriv k
        (fun z ↦ -logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) z) s₀ /
        (k.factorial : ℂ) =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1) *
          (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
          (((pe.2 + 1 : ℕ) : ℂ) * (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ)) ^ k /
          (k.factorial : ℂ) := by
  let R : ℝ := (s₀.re - 1) / 2
  have hR : 0 < R := by dsimp only [R]; linarith
  let σ : ℝ := 1 + R
  have hσ_eq : s₀.re - R = σ := by dsimp only [R, σ]; ring
  let g : HeightOneSpectrum (𝓞 K) × ℕ → ℂ → ℂ := fun pe z ↦
    Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
      (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ z) ^ (pe.2 + 1)
  have hlog_eq (𝔭 : HeightOneSpectrum (𝓞 K)) : Complex.log (Ideal.absNorm 𝔭.asIdeal : ℂ) =
      (Real.log (Ideal.absNorm 𝔭.asIdeal) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
  have hcp_exp (pe : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) :
      ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ z)⁻¹ ^ (pe.2 + 1) = Complex.exp
        ((-(((pe.2 + 1 : ℕ) : ℂ) * (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ))) * z) := by
    have hNne : (Ideal.absNorm pe.1.asIdeal : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp pe.1.ne_bot)
    rw [Complex.cpow_def_of_ne_zero hNne, ← Complex.exp_neg, ← exp_natCast_mul, hlog_eq]
    congr 1; ring
  have hg_exp (pe : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) :
      g pe z = Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) * w.val pe.1.asIdeal ^ (pe.2 + 1) *
        Complex.exp ((-(((pe.2 + 1 : ℕ) : ℂ) *
          (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ))) * z) := by
    dsimp only [g]; rw [div_eq_mul_inv, mul_pow, hcp_exp]; ring
  have hg_diff (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      DifferentiableOn ℂ (g pe) (closedBall s₀ R) := by
    rw [show g pe = fun z ↦ Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        w.val pe.1.asIdeal ^ (pe.2 + 1) * Complex.exp ((-(((pe.2 + 1 : ℕ) : ℂ) *
          (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ))) * z) from funext (hg_exp pe)]
    exact ((differentiable_id.const_mul _).cexp.const_mul _).differentiableOn
  let M : HeightOneSpectrum (𝓞 K) × ℕ → ℝ := fun pe ↦
    Real.log (Ideal.absNorm pe.1.asIdeal) *
      ‖w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (σ : ℂ)‖ ^ (pe.2 + 1)
  have hsp_re (z : ℂ) (hz : z ∈ sphere s₀ R) : σ ≤ z.re := by
    have hd : ‖z - s₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
    have h1 := Complex.abs_re_le_norm (z - s₀)
    rw [sub_re, hd] at h1; linarith [neg_le_abs (z.re - s₀.re), hσ_eq]
  have hM_bd (pe : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) (hz : z ∈ sphere s₀ R) :
      ‖g pe z‖ ≤ M pe := by
    have hN2 := TauCeti.two_le_absNorm_asIdeal_real pe.1
    have hNpos : 0 < Ideal.absNorm pe.1.asIdeal :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp pe.1.ne_bot)
    dsimp only [g, M]
    rw [norm_mul, hlog_eq, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith)), norm_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      (Real.log_nonneg (by linarith))
    rw [norm_div, norm_div, Complex.norm_natCast_cpow_of_pos hNpos,
      Complex.norm_natCast_cpow_of_pos hNpos, Complex.ofReal_re]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (hsp_re z hz))
  obtain ⟨hsum_d, htsum_d⟩ := iteratedDeriv_div_factorial_tsum_eq hR k
    (differentiableOn_neg_logDeriv_LSeries w (by dsimp only [R]; linarith)) hg_diff
    (summable_prime_pow_norm_of_one_lt_re w (by dsimp only [σ, R]; linarith)) hM_bd
    (fun z hz ↦ neg_logDeriv_LSeries_eq_tsum_hd w (by linarith [hsp_re z hz]))
  have hterm_eq (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      (-1 : ℂ) ^ k * (iteratedDeriv k (g pe) s₀ / (k.factorial : ℂ)) =
      (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1) *
        (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
        (((pe.2 + 1 : ℕ) : ℂ) * (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ)) ^ k /
        (k.factorial : ℂ) := by
    rw [show g pe = fun z ↦ (Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
          w.val pe.1.asIdeal ^ (pe.2 + 1)) * Complex.exp ((-(((pe.2 + 1 : ℕ) : ℂ) *
            (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ))) * z) from funext (hg_exp pe),
      iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_cexp_const_mul k _) s₀, neg_pow,
      ← hcp_exp, hlog_eq, div_eq_mul_inv, mul_pow]
    have hm1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    linear_combination (w.val pe.1.asIdeal ^ (pe.2 + 1) *
      ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀)⁻¹ ^ (pe.2 + 1) *
      (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
      (((pe.2 + 1 : ℕ) : ℂ) * (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ)) ^ k) * hm1
  refine ⟨hsum_d.congr fun pe ↦ by rw [← hterm_eq pe]; simp, ?_⟩
  rw [mul_div_assoc, htsum_d, ← tsum_mul_left]; exact tsum_congr hterm_eq

/-- **Exact `k`-th derivative Hadamard expansion for `logDeriv d.entireCompletion`** on
`Re s > 1` (`k ≥ 1`). -/
theorem iteratedDeriv_logDeriv_entireCompletion_eq_tsum {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (ho : TauCeti.OrderLE d.entireCompletion 1)
    (h0 : d.entireCompletion 0 ≠ 0)
    (hstrip : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 < ρ.re ∧ ρ.re < 1)
    {s₀ : ℂ} (hs₀ : 1 < s₀.re) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun ρ : ℂ ↦ ‖(analyticOrderNatAt d.entireCompletion ρ : ℂ) *
        (s₀ - ρ)⁻¹ ^ (k + 1)‖) ∧
    (-1 : ℂ) ^ k * iteratedDeriv k (logDeriv d.entireCompletion) s₀ / (k.factorial : ℂ) =
      ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℂ) * (s₀ - ρ)⁻¹ ^ (k + 1) := by
  have hf := hM.differentiable_entireCompletion
  have hs₀_ne : d.entireCompletion s₀ ≠ 0 := fun h ↦ by linarith [(hstrip s₀ h).2]
  have hhas := (ho.hasSum_iteratedDeriv_logDeriv hf h0 hk hs₀_ne).mul_left
    ((-1 : ℂ) ^ k / (k.factorial : ℂ))
  have hdiv (ρ : ℂ) :
      (MeromorphicOn.divisor d.entireCompletion Set.univ ρ).toNat =
        analyticOrderNatAt d.entireCompletion ρ := by
    rw [hf.divisor_univ_eq_analyticOrderNatAt ρ, Int.toNat_natCast]
  have hterm (ρ : (MeromorphicOn.divisor d.entireCompletion Set.univ).support) :
      (-1 : ℂ) ^ k / (k.factorial : ℂ) *
        (((MeromorphicOn.divisor d.entireCompletion Set.univ ρ).toNat : ℂ) *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s₀ - ρ) ^ (k + 1))) =
      (analyticOrderNatAt d.entireCompletion ρ : ℂ) * (s₀ - ρ)⁻¹ ^ (k + 1) := by
    have hm1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hfac : (k.factorial : ℂ)⁻¹ * (k.factorial : ℂ) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    rw [hdiv ρ, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
      show ((-1 : ℂ) ^ k * (k.factorial : ℂ)⁻¹) *
          ((analyticOrderNatAt d.entireCompletion ρ : ℂ) *
            ((-1 : ℂ) ^ k * (k.factorial : ℂ) * ((s₀ - ρ) ^ (k + 1))⁻¹)) =
        (analyticOrderNatAt d.entireCompletion ρ : ℂ) * ((s₀ - ρ) ^ (k + 1))⁻¹ *
          (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((k.factorial : ℂ)⁻¹ * (k.factorial : ℂ))) by ring,
      hm1, hfac, mul_one, mul_one]
  have hhas_sub :
      HasSum (fun ρ : (MeromorphicOn.divisor d.entireCompletion Set.univ).support ↦
          (analyticOrderNatAt d.entireCompletion ρ : ℂ) * (s₀ - ρ)⁻¹ ^ (k + 1))
        ((-1 : ℂ) ^ k / (k.factorial : ℂ) * iteratedDeriv k (logDeriv d.entireCompletion) s₀) :=
    hhas.congr_fun fun ρ ↦ (hterm ρ).symm
  have hsupp : Function.support (fun ρ : ℂ ↦
      (analyticOrderNatAt d.entireCompletion ρ : ℂ) * (s₀ - ρ)⁻¹ ^ (k + 1)) ⊆
      (MeromorphicOn.divisor d.entireCompletion Set.univ).support := by
    intro ρ hρ
    rw [Function.mem_support, hf.divisor_univ_eq_analyticOrderNatAt ρ, Nat.cast_ne_zero]
    exact Nat.cast_ne_zero.mp (left_ne_zero_of_mul hρ)
  have hhas_all := (hasSum_subtype_iff_of_support_subset hsupp).mp hhas_sub
  refine ⟨summable_norm_iff.mpr hhas_all.summable, ?_⟩
  rw [hhas_all.tsum_eq]; ring

/-! ### 3. Cauchy Bounds for Euler Correction and Hecke Spec Helpers -/

private lemma prod_absNorm_support_le_finitePart {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    ∏ v ∈ 𝔪.support, Ideal.absNorm v.asIdeal ≤ Ideal.absNorm 𝔪.finitePart := by
  have hfin : 𝔪.finitePart = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal ^ multiplicity v.asIdeal 𝔪.finitePart :=
    (Ideal.finprod_heightOneSpectrum_pow_multiplicity 𝔪.finitePart_ne_bot).symm
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦
      v.asIdeal ^ multiplicity v.asIdeal 𝔪.finitePart) ⊆ (𝔪.support : Set _) := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    rw [Finset.mem_coe, GlobalNumberFields.Modulus.mem_support_iff_exponent_ne_zero,
      GlobalNumberFields.Modulus.exponent_eq_multiplicity]
    exact fun h0 ↦ hv (by rw [h0, pow_zero])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hfin
  have hnorm : Ideal.absNorm 𝔪.finitePart =
      ∏ v ∈ 𝔪.support, Ideal.absNorm v.asIdeal ^ 𝔪.exponent v := by
    rw [hfin, map_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by
      rw [map_pow, GlobalNumberFields.Modulus.exponent_eq_multiplicity]
  rw [hnorm]
  gcongr with v hv
  exact le_self_pow₀ (Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot))
    (Nat.pos_iff_ne_zero.mp (GlobalNumberFields.Modulus.exponent_pos_of_mem_support hv))

private lemma norm_logDeriv_eulerCorrection_le_of_half_le_re {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖logDeriv ((PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪) s‖ ≤
      3 * Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) := by
  set ψ := PrimitiveRayClassCharacter.of χ
  let f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ := fun 𝔭 z ↦
    1 - ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal *
      (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-z)
  have hpow_le (𝔭 : HeightOneSpectrum (𝓞 K)) : ‖(Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
    have hN2 := TauCeti.two_le_absNorm_asIdeal_real 𝔭
    have hNpos : 0 < Ideal.absNorm 𝔭.asIdeal :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔭.ne_bot)
    rw [Complex.cpow_neg, norm_inv, Complex.norm_natCast_cpow_of_pos hNpos]
    have h2half : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : (4 / 3 : ℝ) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul zero_le_two]; norm_num
      nlinarith [Real.rpow_nonneg zero_le_two (1 / 2 : ℝ)]
    have hge : (4 / 3 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ s.re :=
      h2half.trans <| (Real.rpow_le_rpow zero_le_two hN2 (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hs)
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hge
  have hw1 (𝔭 : HeightOneSpectrum (𝓞 K)) :
      ‖ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal‖ ≤ 1 := by
    simpa using ψ.character.toUnitaryIdealWeight.norm_le_one 𝔭.asIdeal
  have hfac_ne (𝔭 : HeightOneSpectrum (𝓞 K)) : f 𝔭 s ≠ 0 := fun h0 ↦ by
    have hprod : ‖ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal *
        (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
      rw [norm_mul]
      exact (mul_le_mul (hw1 𝔭) (hpow_le 𝔭) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [← show 1 = ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal *
        (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s) from sub_eq_zero.mp h0, norm_one] at hprod
    norm_num at hprod
  have hfac_deriv (𝔭 : HeightOneSpectrum (𝓞 K)) :
      HasDerivAt (f 𝔭) (ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal *
        Complex.log (Ideal.absNorm 𝔭.asIdeal : ℂ) * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) s := by
    have hpow := (hasDerivAt_neg s).const_cpow (c := (Ideal.absNorm 𝔭.asIdeal : ℂ))
      (Or.inl (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔭.ne_bot)))
    convert (hasDerivAt_const s (1 : ℂ)).sub
      (hpow.const_mul (ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal)) using 1; ring
  have hprod_eq : logDeriv (ψ.character.eulerCorrection 𝔪) s =
      ∑ 𝔭 ∈ 𝔪.support, logDeriv (f 𝔭) s := by
    rw [show ψ.character.eulerCorrection 𝔪 = ∏ 𝔭 ∈ 𝔪.support, f 𝔭 from
      funext fun z ↦ by rw [ψ.character.eulerCorrection_eq_prod_support 𝔪 z, Finset.prod_apply]]
    exact logDeriv_prod (s := 𝔪.support) (f := f) (x := s)
      (fun 𝔭 _ ↦ hfac_ne 𝔭) (fun 𝔭 _ ↦ (hfac_deriv 𝔭).differentiableAt)
  rw [hprod_eq]
  calc ‖∑ 𝔭 ∈ 𝔪.support, logDeriv (f 𝔭) s‖
      ≤ ∑ 𝔭 ∈ 𝔪.support, ‖logDeriv (f 𝔭) s‖ := norm_sum_le _ _
    _ ≤ ∑ 𝔭 ∈ 𝔪.support, 3 * Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
        refine Finset.sum_le_sum fun 𝔭 _ ↦ ?_
        rw [logDeriv_apply, (hfac_deriv 𝔭).deriv, norm_div]
        have hN2 := TauCeti.two_le_absNorm_asIdeal_real 𝔭
        have hlog_nn : 0 ≤ Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) := Real.log_nonneg (by linarith)
        have hnum : ‖ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal *
            Complex.log (Ideal.absNorm 𝔭.asIdeal : ℂ) *
            (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)‖ ≤
            Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) * (3 / 4) := by
          rw [norm_mul, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by linarith),
            Complex.norm_real, Real.norm_of_nonneg hlog_nn]
          simpa [one_mul] using mul_le_mul (mul_le_mul_of_nonneg_right (hw1 𝔭) hlog_nn)
            (hpow_le 𝔭) (norm_nonneg _) (by positivity)
        have hden : (1 / 4 : ℝ) ≤ ‖f 𝔭 s‖ := by
          have htri := norm_sub_norm_le (1 : ℂ)
            (ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal *
              (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s))
          rw [norm_one, norm_mul] at htri
          have hm := (mul_le_mul (hw1 𝔭) (hpow_le 𝔭) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
          linarith
        exact (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq (by ring)
    _ = 3 * ∑ 𝔭 ∈ 𝔪.support, Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 3 * Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← Real.log_prod fun 𝔭 _ ↦ by linarith [TauCeti.two_le_absNorm_asIdeal_real 𝔭],
          ← Nat.cast_prod]
        exact Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos fun 𝔭 _ ↦
          Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)))
          (by exact_mod_cast prod_absNorm_support_le_finitePart 𝔪)

private lemma polarOrder_eq_zero_hd {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpecHD K ψ d)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) : d.polarOrder s = 0 := by
  by_cases h1 : ψ.character = 1
  · rw [h.2.2.2.2.2.2.1 h1, add_apply, Finsupp.single_eq_of_ne hs0,
      Finsupp.single_eq_of_ne hs1, add_zero]
  · rw [h.2.2.2.2.2.1 h1]; simp

private lemma lFunction_eq_LSeries_nhds_hd {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpecHD K ψ d)
    {s : ℂ} (hs : 1 < s.re) :
    lFunction d =ᶠ[𝓝 s] LSeries (TauCeti.normCoeff K
      ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
  have hpw := polarOrder_eq_zero_hd h (s := w) (fun h0 ↦ by subst h0; norm_num at hw)
    (fun h1 ↦ by subst h1; norm_num at hw)
  rw [HasDirichletAgreement.lFunction_eq_LSeries h.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.1 hw hpw
      (gammaFactor_ne_zero_of_re_pos h.2.2.2.1 h.2.2.2.2.1 (by linarith)), h.2.2.1]

private lemma hecke_entireCompletion_properties {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpecHD K ψ d) :
    TauCeti.OrderLE d.entireCompletion 1 ∧
    d.entireCompletion 0 ≠ 0 ∧
    (∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 < ρ.re ∧ ρ.re < 1) := by
  have hspec := h
  obtain ⟨_, _, hcoeff, hR, hC, hP0, hP1, hD, hM, hFE, hFO, hL0, hL1⟩ := h
  have hL_bdd : ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖LSeries d.coeff s‖ ≤ M := by
    rw [hcoeff]
    have hsum1 : LSeriesSummable (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) 2 :=
      (TauCeti.LSeriesSummable_normCoeff_one_iff K (s := (2 : ℂ))).mpr (by norm_num)
    refine ⟨∑' n : ℕ, ‖LSeries.term (TauCeti.normCoeff K 1) 2 n‖, fun s hs ↦ ?_⟩
    have hterm (n : ℕ) : ‖LSeries.term (TauCeti.normCoeff K
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s n‖ ≤
        ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) 2 n‖ := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
        simpa using div_le_div₀ (norm_nonneg _)
          (TauCeti.UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K _ n)
          (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le h1 hs)
    have hsw := hsum1.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    exact (norm_tsum_le_tsum_norm hsw).trans (hsw.tsum_le_tsum hterm hsum1.norm)
  have hord : TauCeti.OrderLE d.entireCompletion 1 :=
    orderLE_entireCompletion_one hR hC hD hM hFE hFO
      (fun z hz ↦ polarOrder_eq_zero_hd hspec (s := z) (fun h0 ↦ by subst h0; norm_num at hz)
        (fun h1 ↦ by subst h1; norm_num at hz)) hL_bdd
  have hne_ge1 : ∀ s : ℂ, 1 ≤ s.re → d.entireCompletion s ≠ 0 := fun s hs ↦ by
    have hγ : d.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC (by linarith)
    have hL_dir (z : ℂ) (hz : 1 < z.re) : lFunction d z = LSeries d.coeff z :=
      HasDirichletAgreement.lFunction_eq_LSeries hD hM hz
        (polarOrder_eq_zero_hd hspec (s := z) (fun h0 ↦ by subst h0; norm_num at hz)
          (fun h1 ↦ by subst h1; norm_num at hz))
        (gammaFactor_ne_zero_of_re_pos hR hC (by linarith))
    have hfin (hps : d.polarOrder s = 0) (hLs : lFunction d s ≠ 0) : d.entireCompletion s ≠ 0 := by
      rw [hM.entireCompletion_eq hps,
        HasMeromorphicContinuation.completed_eq_mul_lFunction hM hps hγ]
      have hpoly : d.polarPolynomial.eval s ≠ 0 := by
        rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not]
      have hN0 : ((d.conductor : ℕ) : ℂ) ^ (s / 2) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))
      exact mul_ne_zero hpoly (mul_ne_zero (mul_ne_zero hN0 hγ) hLs)
    by_cases h1 : ψ.character = 1
    · rcases eq_or_ne s 1 with rfl | hs1
      · exact hM.entireCompletion_ne_zero_of_pole (by rw [hP1 h1]; simp)
      · refine hfin (polarOrder_eq_zero_hd hspec (s := s)
          (fun h0 ↦ by subst h0; norm_num at hs) hs1) ?_
        have hψ1 : ψ = 1 := PrimitiveRayClassCharacter.eq_of_induced_eq
          (GlobalNumberFields.Modulus.dvd_refl ψ.conductor)
          (GlobalNumberFields.Modulus.one_dvd ψ.conductor)
          (by rw [h1, PrimitiveRayClassCharacter.character_one, map_one, map_one])
        have hdir_zeta (z : ℂ) (hz : 1 < z.re) :
            lFunction d z = NumberField.dedekindZeta K z := by
          rw [hL_dir z hz, hcoeff, hψ1, PrimitiveRayClassCharacter.character_one,
            GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
            TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
            TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
        rcases hs.eq_or_lt with hre1 | hre_gt
        · exact TauCeti.ne_zero_of_eqOn_dedekindZeta hre1.symm hs1 (hL1 h1 s hs1).differentiableAt
            (fun z hz ↦ hdir_zeta z hz)
        · rw [hL_dir s hre_gt, hcoeff]
          exact LSeries_unitary_ne_zero ψ.character.toUnitaryIdealWeight hre_gt
    · refine hfin (by rw [hP0 h1]; simp) ?_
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
        rw [hL_dir z hz, hcoeff, TauCeti.continuedLFunctionOfWeight_eq_LSeries _ hz]
      have heqU := ha1.eqOn_of_preconnected_of_eventuallyEq ha2
        (convex_halfSpace_re_gt (1 - 1 / (Module.finrank ℚ K : ℝ))).isPreconnected
        ((TauCeti.cancellationExponent_lt_one (K := K)).trans (by norm_num)) hev2
      rw [heqU ((TauCeti.cancellationExponent_lt_one (K := K)).trans_le hs)]
      exact ClassFieldTheory.continuedLFunctionOfWeight_rayClassCharacter_ne_zero h1 hs
  exact ⟨hord, hFE.entireCompletion_ne_zero_of_re_nonpos hM hne_ge1 (by simp),
    fun ρ hρ ↦ hFE.re_mem_Ioo_of_entireCompletion_eq_zero hM hne_ge1 hρ⟩

/-! ### 4. Complete Hecke `k`-th Derivative Decomposition and Local Zero Counts -/

/-- **Public properties of `d.entireCompletion`** for a Hecke–Tate `L`-function record:
order at most `1`, nonvanishing at `0`, all zeros strictly in `0 < Re ρ < 1`, and exact agreement
of zeros and zero multiplicities with `heckeLFunctionC` inside `0 < Re ρ < 1`. -/
theorem entireCompletion_properties_of_spec {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {d : AnalyticLFunctionData}
    (h : d.degree = Module.finrank ℚ K ∧
      (d.conductor : ℕ) = (NumberField.discr K).natAbs *
        Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart ∧
      d.coeff = TauCeti.normCoeff K
        (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
      (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧
      (∀ ν ∈ d.gammaC, ν = 0) ∧
      ((PrimitiveRayClassCharacter.of χ).character ≠ 1 → d.polarOrder = 0) ∧
      ((PrimitiveRayClassCharacter.of χ).character = 1 →
        d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
      d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
      d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
      ((PrimitiveRayClassCharacter.of χ).character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
      ((PrimitiveRayClassCharacter.of χ).character = 1 →
        ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) :
    TauCeti.OrderLE d.entireCompletion 1 ∧
    d.entireCompletion 0 ≠ 0 ∧
    (∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 < ρ.re ∧ ρ.re < 1) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      (d.entireCompletion ρ = 0 ↔
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character ρ = 0) ∧
      analyticOrderNatAt d.entireCompletion ρ =
        analyticOrderNatAt (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) ρ) := by
  have hspec : HeckeTateSpecHD K (PrimitiveRayClassCharacter.of χ) d := h
  obtain ⟨hord, h0, hstrip⟩ := hecke_entireCompletion_properties hspec
  refine ⟨hord, h0, hstrip, fun ρ hρ0 hρ1 ↦ ?_⟩
  set ψ := PrimitiveRayClassCharacter.of χ
  obtain ⟨_, _, hcoeff, hR, hC, _, _, hD, hM, _, _, _, _⟩ := h
  have hL_eq : lFunction d = heckeLFunctionC ψ.character := by
    rw [heckeLFunctionC_def, ← hcoeff]
    exact HasDirichletAgreement.lFunction_eq_meromorphicContinuation hD hM
      (fun s hs ↦ polarOrder_eq_zero_hd hspec (s := s)
        (fun h0s ↦ by subst h0s; norm_num at hs) (fun h1s ↦ by subst h1s; norm_num at hs))
      (fun s hs ↦ gammaFactor_ne_zero_of_re_pos hR hC (by linarith))
  rw [← hL_eq]
  have hρp : d.polarOrder ρ = 0 := polarOrder_eq_zero_hd hspec (s := ρ)
    (fun h0r ↦ by subst h0r; norm_num at hρ0) (fun h1r ↦ by subst h1r; norm_num at hρ1)
  have hγ : d.gammaFactor ρ ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC hρ0
  have hN0 : ((d.conductor : ℕ) : ℂ) ^ (ρ / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))
  have hpoly_ne : d.polarPolynomial.eval ρ ≠ 0 := by
    rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not]
  have hev_p : ∀ᶠ z in 𝓝 ρ, d.polarOrder z = 0 := by
    filter_upwards [(d.polarOrder.support.finite_toSet.isClosed.isOpen_compl).mem_nhds
      (show ρ ∈ (d.polarOrder.support : Set ℂ)ᶜ by simp [hρp])] with z hz; simpa using hz
  let u : ℂ → ℂ := fun z ↦
    d.polarPolynomial.eval z * (((d.conductor : ℕ) : ℂ) ^ (z / 2) * d.gammaFactor z)
  have hev_eq : d.entireCompletion =ᶠ[𝓝 ρ] fun z ↦ u z * lFunction d z := by
    filter_upwards [hev_p, (d.analyticAt_gammaFactor hγ).continuousAt.eventually_ne hγ]
      with z hpz hγz
    rw [hM.entireCompletion_eq hpz,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hpz hγz]
    dsimp only [u]; ring
  have hu_an : AnalyticAt ℂ u ρ :=
    (AnalyticOnNhd.eval_polynomial d.polarPolynomial ρ trivial).mul
      ((((differentiable_id.div_const 2).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))).analyticAt ρ).mul
        (d.analyticAt_gammaFactor hγ))
  have hu_ne : u ρ ≠ 0 := mul_ne_zero hpoly_ne (mul_ne_zero hN0 hγ)
  have hE_ord : analyticOrderAt d.entireCompletion ρ = analyticOrderAt (lFunction d) ρ := by
    rw [analyticOrderAt_congr hev_eq, show (fun z ↦ u z * lFunction d z) = u * lFunction d from rfl,
      analyticOrderAt_mul hu_an
        (HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hρp),
      hu_an.analyticOrderAt_eq_zero.mpr hu_ne, zero_add]
  exact ⟨by rw [hev_eq.eq_of_nhds, mul_eq_zero, or_iff_right hu_ne],
    by simp only [analyticOrderNatAt, hE_ord]⟩

/-- **Combined `k`-th derivative decomposition for `-L'/L(s, χ)`** at `s₀` with
`1 < s₀.re ≤ 5 / 4`, `|s₀.im| ≤ T`, `k ≥ 1`. -/
theorem hecke_kth_deriv_decomposition {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {d : AnalyticLFunctionData}
    (h : d.degree = Module.finrank ℚ K ∧
      (d.conductor : ℕ) = (NumberField.discr K).natAbs *
        Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart ∧
      d.coeff = TauCeti.normCoeff K
        (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
      (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧
      (∀ ν ∈ d.gammaC, ν = 0) ∧
      ((PrimitiveRayClassCharacter.of χ).character ≠ 1 → d.polarOrder = 0) ∧
      ((PrimitiveRayClassCharacter.of χ).character = 1 →
        d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
      d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
      d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
      ((PrimitiveRayClassCharacter.of χ).character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
      ((PrimitiveRayClassCharacter.of χ).character = 1 →
        ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s))
    {Cγ : ℝ} (hCγ_nn : 0 ≤ Cγ)
    (hγ_bound : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv d.gammaFactor s‖ ≤ Cγ * (d.degree : ℝ) * Real.log (|s.im| + 3))
    {s₀ : ℂ} (hs₀_lo : 1 < s₀.re) (hs₀_hi : s₀.re ≤ 5 / 4)
    {T : ℝ} (hs₀_im : |s₀.im| ≤ T) {k : ℕ} (hk : 1 ≤ k) :
    let P_pole : ℂ := if χ = 1 then (s₀ - 1)⁻¹ ^ (k + 1) else 0
    ∃ err : ℂ,
      ‖err‖ ≤ (4 : ℝ) ^ k * (Cγ * (Module.finrank ℚ K : ℝ) * Real.log (T + 4) +
        3 * Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) + 1) ∧
      (-1 : ℂ) ^ k * iteratedDeriv k (fun z ↦
          -logDeriv (LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction))
            z) s₀ / (k.factorial : ℂ) =
        P_pole - (∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
          (s₀ - ρ)⁻¹ ^ (k + 1)) + err := by
  intro P_pole
  set ψ := PrimitiveRayClassCharacter.of χ
  have hspec : HeckeTateSpecHD K ψ d := h
  obtain ⟨hdeg, _, _, hR, hC, hP0, hP1, _, hM, _, _, _, _⟩ := h
  obtain ⟨hord, h0, hstrip⟩ := hecke_entireCompletion_properties hspec
  have hχ1_iff : ψ.character = 1 ↔ χ = 1 :=
    ⟨fun h1 ↦ by rw [← PrimitiveRayClassCharacter.induced_character_of χ, h1, map_one],
     fun h1 ↦ by subst h1; simp [ψ]⟩
  have hrel_nhds : (fun z : ℂ ↦ -logDeriv (LSeries (TauCeti.normCoeff K
        χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) z) =ᶠ[𝓝 s₀]
      fun z : ℂ ↦ (if χ = 1 then (z - 1)⁻¹ + z⁻¹ else 0) - logDeriv d.entireCompletion z +
        ((Real.log (d.conductor : ℕ) : ℂ) / 2 + logDeriv d.gammaFactor z -
          logDeriv (ψ.character.eulerCorrection 𝔪) z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_lo] with z hz
    have hγ : d.gammaFactor z ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC (by linarith)
    have hpz := polarOrder_eq_zero_hd hspec (s := z) (fun h0z ↦ by subst h0z; norm_num at hz)
      (fun h1z ↦ by subst h1z; norm_num at hz)
    have hL_eq := lFunction_eq_LSeries_nhds_hd hspec hz
    have hL_ne := LSeries_unitary_ne_zero ψ.character.toUnitaryIdealWeight hz
    have hL_diff := (TauCeti.analyticOnNhd_LSeries_of_unitary
      ψ.character.toUnitaryIdealWeight z hz).differentiableAt
    have hld_ind : logDeriv (LSeries (TauCeti.normCoeff K
          χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) z =
        logDeriv (lFunction d) z + logDeriv (ψ.character.eulerCorrection 𝔪) z := by
      have hev : LSeries (TauCeti.normCoeff K
            χ.toUnitaryIdealWeight.toIdealArithmeticFunction) =ᶠ[𝓝 z]
          fun w ↦ LSeries (TauCeti.normCoeff K
            ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) w *
            ψ.character.eulerCorrection 𝔪 w := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
        simpa [ψ, PrimitiveRayClassCharacter.induced_character_of] using
          ψ.character.LSeries_induced (PrimitiveRayClassCharacter.conductor_of_dvd χ) hw
      rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply,
        logDeriv_fun_mul z hL_ne (ψ.character.eulerCorrection_ne_zero 𝔪 (by linarith))
          hL_diff (ψ.character.differentiable_eulerCorrection 𝔪 z)]
      congr 1; rw [logDeriv_apply, logDeriv_apply, hL_eq.deriv_eq, hL_eq.eq_of_nhds]
    have hdec := logDeriv_entireCompletion_eq_add_logDeriv_lFunction hM hpz hγ
      (hL_eq.eq_of_nhds.symm ▸ hL_ne)
    have hpol_sum : (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (z - p)) =
        if χ = 1 then (z - 1)⁻¹ + z⁻¹ else 0 := by
      by_cases hχ1 : χ = 1
      · rw [ite_eq_left hχ1, hP1 (hχ1_iff.mpr hχ1)]
        have hsup : (Finsupp.single (0 : ℂ) (1 : ℕ) + Finsupp.single (1 : ℂ) (1 : ℕ)).support =
            {(0 : ℂ), (1 : ℂ)} := by
          ext p; by_cases hp0 : p = 0 <;> by_cases hp1 : p = 1 <;>
            simp [Finsupp.mem_support_iff, hp0, hp1]
        rw [hsup, Finset.sum_pair (by norm_num : (0 : ℂ) ≠ 1)]
        simp [div_eq_mul_inv, add_comm]
      · rw [ite_eq_right hχ1, hP0 (mt hχ1_iff.mp hχ1)]; simp
    rw [hpol_sum] at hdec; linear_combination hdec - hld_ind
  have hball_re (z : ℂ) (hz : z ∈ closedBall s₀ (1 / 4 : ℝ)) : 3 / 4 ≤ z.re ∧ z.re ≤ 3 / 2 := by
    have hd : ‖z - s₀‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have h1 := Complex.abs_re_le_norm (z - s₀); rw [sub_re] at h1
    exact ⟨by linarith [neg_le_abs (z.re - s₀.re)], by linarith [le_abs_self (z.re - s₀.re)]⟩
  have hball_im (z : ℂ) (hz : z ∈ closedBall s₀ (1 / 4 : ℝ)) : |z.im| ≤ T + 1 := by
    have hd : ‖z - s₀‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have h1 := Complex.abs_im_le_norm (z - s₀); rw [sub_im] at h1
    linarith [abs_sub_abs_le_abs_sub z.im s₀.im]
  have hld_an {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z) (hne : f z ≠ 0) :
      AnalyticAt ℂ (logDeriv f) z := by
    rw [show logDeriv f = fun w ↦ deriv f w / f w from funext fun _ ↦ logDeriv_apply _ _]
    exact ha.deriv.fun_div ha hne
  have hγ_diff : DifferentiableOn ℂ (logDeriv d.gammaFactor) (closedBall s₀ (1 / 4 : ℝ)) :=
    fun z hz ↦ by
      have hγne : d.gammaFactor z ≠ 0 :=
        gammaFactor_ne_zero_of_re_pos hR hC (s := z) (by linarith [(hball_re z hz).1])
      exact (hld_an (d.analyticAt_gammaFactor hγne) hγne).differentiableAt.differentiableWithinAt
  have heu_diff : DifferentiableOn ℂ (logDeriv (ψ.character.eulerCorrection 𝔪))
      (closedBall s₀ (1 / 4 : ℝ)) := fun z hz ↦
    (hld_an ((ψ.character.differentiable_eulerCorrection 𝔪).analyticAt z)
      (ψ.character.eulerCorrection_ne_zero 𝔪 (s := z)
        (by linarith [(hball_re z hz).1]))).differentiableAt.differentiableWithinAt
  have hγ_bd : ‖iteratedDeriv k (logDeriv d.gammaFactor) s₀ / (k.factorial : ℂ)‖ ≤
      (4 : ℝ) ^ k * (Cγ * (Module.finrank ℚ K : ℝ) * Real.log (T + 4)) := by
    have hce := norm_iteratedDeriv_div_factorial_le (by norm_num : (0 : ℝ) < 1 / 4)
      k hγ_diff (B := Cγ * (Module.finrank ℚ K : ℝ) * Real.log (T + 4)) fun z hz ↦ by
        have hre := hball_re z (sphere_subset_closedBall hz)
        have him := hball_im z (sphere_subset_closedBall hz)
        have hb := hγ_bound z (by linarith) (by linarith); rw [hdeg] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)) (by positivity))
    rwa [one_div, inv_pow, div_inv_eq_mul, mul_comm] at hce
  have heu_bd :
      ‖iteratedDeriv k (logDeriv (ψ.character.eulerCorrection 𝔪)) s₀ / (k.factorial : ℂ)‖ ≤
        (4 : ℝ) ^ k * (3 * Real.log (Ideal.absNorm 𝔪.finitePart : ℝ)) := by
    have hce := norm_iteratedDeriv_div_factorial_le (by norm_num : (0 : ℝ) < 1 / 4)
      k heu_diff fun z hz ↦ norm_logDeriv_eulerCorrection_le_of_half_le_re χ
        (by linarith [(hball_re z (sphere_subset_closedBall hz)).1])
    rwa [one_div, inv_pow, div_inv_eq_mul, mul_comm] at hce
  have hs₀_ne0 : s₀ ≠ 0 := fun h0s ↦ by subst h0s; norm_num at hs₀_lo
  have hs₀_ne1 : s₀ ≠ 1 := fun h1s ↦ by subst h1s; norm_num at hs₀_lo
  have hpol_c : ContDiffAt ℂ (k : WithTop ℕ∞)
      (fun z : ℂ ↦ if χ = 1 then (z - 1)⁻¹ + z⁻¹ else 0) s₀ := by
    by_cases hχ1 : χ = 1
    · simp only [ite_eq_left hχ1]
      exact ((contDiffAt_id.sub contDiffAt_const).fun_inv (sub_ne_zero.mpr hs₀_ne1)).add
        (contDiffAt_id.fun_inv hs₀_ne0)
    · simp only [ite_eq_right hχ1]; exact contDiffAt_const
  have hent_c : ContDiffAt ℂ (k : WithTop ℕ∞) (logDeriv d.entireCompletion) s₀ :=
    (hld_an (hM.differentiable_entireCompletion.analyticAt s₀)
      fun h0z ↦ by linarith [(hstrip s₀ h0z).2]).contDiffAt
  have hγ_c : ContDiffAt ℂ (k : WithTop ℕ∞) (logDeriv d.gammaFactor) s₀ :=
    (hγ_diff.analyticAt (closedBall_mem_nhds s₀ (by norm_num))).contDiffAt
  have heu_c : ContDiffAt ℂ (k : WithTop ℕ∞) (logDeriv (ψ.character.eulerCorrection 𝔪)) s₀ :=
    (heu_diff.analyticAt (closedBall_mem_nhds s₀ (by norm_num))).contDiffAt
  have hiter_eq : iteratedDeriv k (fun z : ℂ ↦ -logDeriv (LSeries (TauCeti.normCoeff K
        χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) z) s₀ =
      iteratedDeriv k (fun z : ℂ ↦ if χ = 1 then (z - 1)⁻¹ + z⁻¹ else 0) s₀ -
        iteratedDeriv k (logDeriv d.entireCompletion) s₀ +
        (iteratedDeriv k (logDeriv d.gammaFactor) s₀ -
          iteratedDeriv k (logDeriv (ψ.character.eulerCorrection 𝔪)) s₀) := by
    rw [hrel_nhds.iteratedDeriv_eq,
      iteratedDeriv_fun_add (hpol_c.sub hent_c) ((contDiffAt_const.add hγ_c).sub heu_c),
      iteratedDeriv_fun_sub hpol_c hent_c, iteratedDeriv_fun_sub (contDiffAt_const.add hγ_c) heu_c,
      iteratedDeriv_fun_add contDiffAt_const hγ_c,
      iteratedDeriv_const, ite_eq_right (by omega : k ≠ 0), zero_add]
  have hpol_val : (-1 : ℂ) ^ k *
      iteratedDeriv k (fun z : ℂ ↦ if χ = 1 then (z - 1)⁻¹ + z⁻¹ else 0) s₀ / (k.factorial : ℂ) =
      P_pole + (if χ = 1 then s₀⁻¹ ^ (k + 1) else 0) := by
    by_cases hχ1 : χ = 1
    · simp only [P_pole, ite_eq_left hχ1]
      have hpair : (fun z : ℂ ↦ (z - 1)⁻¹ + z⁻¹) =
          fun z : ℂ ↦ ∑ ρ ∈ ({(1 : ℂ), (0 : ℂ)} : Finset ℂ), (1 : ℂ) / (z - ρ) := by
        ext z; rw [Finset.sum_pair (by norm_num : (1 : ℂ) ≠ 0)]; simp [one_div]
      have hsum := Finset.iteratedDeriv_sum_div_sub ({(1 : ℂ), (0 : ℂ)} : Finset ℂ) (fun _ ↦ 1)
        s₀ k fun hmem ↦ by simp [hs₀_ne1, hs₀_ne0] at hmem
      rw [hpair, hsum, Finset.sum_pair (by norm_num : (1 : ℂ) ≠ 0)]
      have hm1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp only [sub_zero, one_div, ← inv_pow]
      field_simp [hfac]
      linear_combination ((s₀ - 1)⁻¹ ^ (k + 1) + s₀⁻¹ ^ (k + 1)) * hm1
    · simp [P_pole, hχ1]
  let err : ℂ := (if χ = 1 then s₀⁻¹ ^ (k + 1) else 0) +
    (-1 : ℂ) ^ k * (iteratedDeriv k (logDeriv d.gammaFactor) s₀ / (k.factorial : ℂ)) -
    (-1 : ℂ) ^ k *
      (iteratedDeriv k (logDeriv (ψ.character.eulerCorrection 𝔪)) s₀ / (k.factorial : ℂ))
  refine ⟨err, ?_, ?_⟩
  · have h0_bd : ‖(if χ = 1 then s₀⁻¹ ^ (k + 1) else (0 : ℂ))‖ ≤ (4 : ℝ) ^ k * 1 := by
      split_ifs
      · rw [norm_pow, norm_inv]
        have hs1 : 1 ≤ ‖s₀‖ :=
          le_trans (by linarith) ((le_abs_self s₀.re).trans (Complex.abs_re_le_norm s₀))
        exact (pow_le_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_le_one_of_one_le₀ hs1)).trans
          (by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := k))
      · rw [norm_zero]; positivity
    have htri : ‖err‖ ≤ ‖(if χ = 1 then s₀⁻¹ ^ (k + 1) else (0 : ℂ))‖ +
        ‖iteratedDeriv k (logDeriv d.gammaFactor) s₀ / (k.factorial : ℂ)‖ +
        ‖iteratedDeriv k (logDeriv (ψ.character.eulerCorrection 𝔪)) s₀ / (k.factorial : ℂ)‖ := by
      calc ‖err‖ ≤ ‖(if χ = 1 then s₀⁻¹ ^ (k + 1) else (0 : ℂ)) +
            (-1 : ℂ) ^ k * (iteratedDeriv k (logDeriv d.gammaFactor) s₀ / (k.factorial : ℂ))‖ +
            ‖(-1 : ℂ) ^ k * (iteratedDeriv k (logDeriv (ψ.character.eulerCorrection 𝔪)) s₀ /
              (k.factorial : ℂ))‖ := norm_sub_le _ _
        _ ≤ ‖(if χ = 1 then s₀⁻¹ ^ (k + 1) else (0 : ℂ))‖ +
            ‖(-1 : ℂ) ^ k * (iteratedDeriv k (logDeriv d.gammaFactor) s₀ / (k.factorial : ℂ))‖ +
            ‖(-1 : ℂ) ^ k * (iteratedDeriv k (logDeriv (ψ.character.eulerCorrection 𝔪)) s₀ /
              (k.factorial : ℂ))‖ := by gcongr; exact norm_add_le _ _
        _ = _ := by simp
    linarith
  · have hent := (iteratedDeriv_logDeriv_entireCompletion_eq_tsum hM hord h0 hstrip hs₀_lo hk).2
    rw [hiter_eq]
    calc (-1 : ℂ) ^ k * _ / (k.factorial : ℂ)
        = (-1 : ℂ) ^ k * iteratedDeriv k (fun z : ℂ ↦ if χ = 1 then (z - 1)⁻¹ + z⁻¹ else 0) s₀ /
            (k.factorial : ℂ) -
          (-1 : ℂ) ^ k * iteratedDeriv k (logDeriv d.entireCompletion) s₀ / (k.factorial : ℂ) +
          (-1 : ℂ) ^ k * (iteratedDeriv k (logDeriv d.gammaFactor) s₀ / (k.factorial : ℂ)) -
          (-1 : ℂ) ^ k * (iteratedDeriv k (logDeriv (ψ.character.eulerCorrection 𝔪)) s₀ /
            (k.factorial : ℂ)) := by ring
      _ = _ := by rw [hpol_val, hent]; dsimp only [err]; ring

private lemma hecke_re_zero_sum_le {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    {d : AnalyticLFunctionData} (hd : HeckeTateSpecHD K (PrimitiveRayClassCharacter.of χ) d)
    {A Cγ : ℝ} (hA_nn : 0 ≤ A) (hCγ_pos : 0 < Cγ)
    (hCγ_bd : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv d.gammaFactor s‖ ≤ Cγ * (d.degree : ℝ) * Real.log (|s.im| + 3))
    (hzeta1 : ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
        (1 : RayClassCharacter 𝔪).toUnitaryIdealWeight.toIdealArithmeticFunction))
        ((1 + R : ℝ) : ℂ)).re ≤
        ((((1 + R : ℝ) : ℂ) - 1)⁻¹).re +
          A * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
            (3 : ℝ) ^ (Module.finrank ℚ K)))
    (hQ2 : 2 ≤ (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K))
    {T γ R : ℝ} (hT1 : 1 ≤ T) (hγT : |γ| ≤ T) (hR0 : 0 < R) (hR1 : R ≤ 1) :
    let M : ℝ := (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ (Module.finrank ℚ K)
    Summable (fun ρ' : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ' : ℝ) *
      (((1 + R : ℂ) + (γ : ℂ) * Complex.I - ρ')⁻¹).re) ∧
    ∑' ρ' : ℂ, (analyticOrderNatAt d.entireCompletion ρ' : ℝ) *
      (((1 + R : ℂ) + (γ : ℂ) * Complex.I - ρ')⁻¹).re ≤
        2 / R + (3 * Cγ + 3 * A + 6) * Real.log M := by
  intro M
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  have hQ2r : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hM_geQ : (Q : ℝ) ≤ M := le_mul_of_one_le_right hQpos.le (one_le_pow₀ hT1)
  have hlog2_le : Real.log 2 ≤ Real.log M := Real.log_le_log zero_lt_two (hQ2r.trans hM_geQ)
  have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log M := Real.log_le_log hQpos hM_geQ
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hn_log2 : (n : ℝ) * Real.log 2 ≤ Real.log (Q : ℝ) := by
    by_cases hn1 : n = 1
    · rw [hn1, Nat.cast_one, one_mul]; exact Real.log_le_log zero_lt_two hQ2r
    · have hn2 : 2 ≤ n := by have hpos := Module.finrank_pos (R := ℚ) (M := K); omega
      have h2n_le : 2 ^ n ≤ Q := (Nat.pow_le_pow_left hn2 n).trans <|
        (one_mul _).symm.trans_le <| Nat.mul_le_mul_right _
          (Nat.mul_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
            (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)))
      simpa [Real.log_pow] using Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
        (by exact_mod_cast h2n_le : (2 : ℝ) ^ n ≤ (Q : ℝ))
  have hlog_add3 : (n : ℝ) * Real.log (|γ| + 3) ≤ 3 * Real.log M := by
    have h1 : Real.log (|γ| + 3) ≤ Real.log (4 * T) :=
      Real.log_le_log (by linarith [abs_nonneg γ]) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow] at h1
    have hMlog : Real.log M = Real.log (Q : ℝ) + (n : ℝ) * Real.log T := by
      dsimp only [M]; rw [Real.log_mul hQpos.ne' (pow_pos (by linarith) n).ne', Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    push_cast at hmul; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (Q : ℝ))]
  have hlog_Q3 : Real.log ((Q : ℝ) * (3 : ℝ) ^ n) ≤ 3 * Real.log M := by
    rw [Real.log_mul hQpos.ne' (pow_pos (by norm_num) n).ne', Real.log_pow]
    have h34 : Real.log 3 ≤ 2 * Real.log 2 := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h34 (Nat.cast_nonneg n)]
  have hspec := hd
  obtain ⟨hdeg, hcond, _, hR, hC, hP0, hP1, _, hM, hFE, _, _, _⟩ := hd
  obtain ⟨hord, h0, hstrip⟩ := hecke_entireCompletion_properties hspec
  set s : ℂ := (1 + R : ℂ) + (γ : ℂ) * Complex.I
  have hs_re : s.re = 1 + R := by simp [s]
  have hs_im : s.im = γ := by simp [s]
  have hs_ne : d.entireCompletion s ≠ 0 := fun h0z ↦ by linarith [(hstrip s h0z).2, hs_re]
  obtain ⟨hsum_re, htsum_re⟩ := re_logDeriv_entireCompletion_eq_tsum hM hFE hord h0
    (fun ρ hρ ↦ ⟨(hstrip ρ hρ).1.le, (hstrip ρ hρ).2.le⟩) hs_ne
  refine ⟨hsum_re, ?_⟩
  rw [← htsum_re, ← logDeriv_apply]
  set ψ := PrimitiveRayClassCharacter.of χ
  have hγne : d.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC (by linarith)
  have hps := polarOrder_eq_zero_hd hspec (s := s)
    (fun h0s ↦ by have h := congrArg Complex.re h0s; simp [hs_re] at h; linarith)
    (fun h1s ↦ by have h := congrArg Complex.re h1s; simp [hs_re] at h; linarith)
  have hL_eq := lFunction_eq_LSeries_nhds_hd hspec (by linarith : 1 < s.re)
  have hL_ne := LSeries_unitary_ne_zero ψ.character.toUnitaryIdealWeight (by linarith : 1 < s.re)
  rw [logDeriv_entireCompletion_eq_add_logDeriv_lFunction hM hps hγne
    (hL_eq.eq_of_nhds.symm ▸ hL_ne)]
  simp only [Complex.add_re]
  have hpol_bd : (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)).re ≤ 1 / R + 1 := by
    by_cases h1 : ψ.character = 1
    · rw [hP1 h1]
      have hsup : (Finsupp.single (0 : ℂ) (1 : ℕ) + Finsupp.single (1 : ℂ) (1 : ℕ)).support =
          {(0 : ℂ), (1 : ℂ)} := by
        ext p; by_cases hp0 : p = 0 <;> by_cases hp1 : p = 1 <;>
          simp [Finsupp.mem_support_iff, hp0, hp1]
      rw [hsup, Finset.sum_pair (by norm_num : (0 : ℂ) ≠ 1)]
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by norm_num : (1 : ℂ) ≠ 0),
        Finsupp.single_eq_of_ne (by norm_num : (0 : ℂ) ≠ 1), add_zero, zero_add, Nat.cast_one,
        one_div, add_re, Complex.inv_re, Complex.normSq_apply, sub_re, sub_im, one_re, one_im,
        sub_zero, hs_re, hs_im, add_sub_cancel_left]
      have h1re : (1 + R) / ((1 + R) * (1 + R) + γ * γ) ≤ 1 := by
        rw [div_le_one (by nlinarith [sq_nonneg γ])]; nlinarith [sq_nonneg γ]
      have h2re : R / (R * R + γ * γ) ≤ R⁻¹ := by
        rw [← one_div, div_le_div_iff₀ (by nlinarith [sq_nonneg γ, mul_pos hR0 hR0]) hR0]
        nlinarith [sq_nonneg γ]
      linarith
    · rw [hP0 h1]; simp only [Finsupp.support_zero, Finset.sum_empty, zero_re]; positivity
  have hcond_bd : ((Real.log (d.conductor : ℕ) : ℂ) / 2).re ≤ Real.log M := by
    have hcd_le : (d.conductor : ℕ) ≤ Q := by
      rw [hcond]
      exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot))
        (map_dvd Ideal.absNorm
          (Modulus.dvd_iff.mp (PrimitiveRayClassCharacter.conductor_of_dvd χ)).1))).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos Module.finrank_pos))
    have h1 := (Real.log_le_log (Nat.cast_pos.mpr d.conductor.pos)
      (by exact_mod_cast hcd_le)).trans hlogQ_le
    simp only [Complex.div_ofNat_re, Complex.ofReal_re]; linarith
  have hγ_bd : (logDeriv d.gammaFactor s).re ≤ 3 * Cγ * Real.log M := by
    have h1 := (le_abs_self _).trans (Complex.abs_re_le_norm (logDeriv d.gammaFactor s))
    have h2 := hCγ_bd s (by linarith) (by linarith); rw [hdeg, hs_im] at h2
    nlinarith [h1.trans h2, mul_le_mul_of_nonneg_left hlog_add3 hCγ_pos.le]
  have hL_bd : (logDeriv (lFunction d) s).re ≤ 1 / R + (3 * A + 1) * Real.log M := by
    rw [show logDeriv (lFunction d) s = logDeriv (LSeries (TauCeti.normCoeff K
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction)) s by
      rw [logDeriv_apply, logDeriv_apply, hL_eq.deriv_eq, hL_eq.eq_of_nhds]]
    have h1 : (logDeriv (LSeries (TauCeti.normCoeff K
          ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction)) s).re ≤
        ‖-logDeriv (LSeries (TauCeti.normCoeff K
          ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction)) s‖ := by
      have hre := Complex.abs_re_le_norm (-logDeriv (LSeries (TauCeti.normCoeff K
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction)) s)
      rw [Complex.neg_re, abs_neg] at hre; exact (le_abs_self _).trans hre
    have htri : ‖-logDeriv (LSeries (TauCeti.normCoeff K
          ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction)) s‖ ≤
        (-logDeriv (LSeries (TauCeti.normCoeff K
          (1 : TauCeti.UnitaryIdealWeight K).toIdealArithmeticFunction))
          ((1 + R : ℝ) : ℂ)).re := by
      have hre1R : 1 < ((1 + R : ℝ) : ℂ).re := by simp [hR0]
      rw [neg_logDeriv_LSeries_eq_tsum_hd _ (by linarith),
        (re_neg_logDeriv_LSeries_eq_tsum (1 : TauCeti.UnitaryIdealWeight K) hre1R).2]
      have hsum1 := (re_neg_logDeriv_LSeries_eq_tsum (1 : TauCeti.UnitaryIdealWeight K) hre1R).1
      have hpt (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
          ‖Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
            (ψ.character.toUnitaryIdealWeight.val pe.1.asIdeal /
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)‖ ≤
          Real.log (Ideal.absNorm pe.1.asIdeal) *
            (((1 : TauCeti.UnitaryIdealWeight K).val pe.1.asIdeal /
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^ ((1 + R : ℝ) : ℂ)) ^ (pe.2 + 1)).re := by
        have hN2 := TauCeti.two_le_absNorm_asIdeal_real pe.1
        have hNpos : 0 < Ideal.absNorm pe.1.asIdeal :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp pe.1.ne_bot)
        have hlog_eq : ‖Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)‖ =
            Real.log (Ideal.absNorm pe.1.asIdeal) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _),
            Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
        have hval1 : (((1 : TauCeti.UnitaryIdealWeight K).val pe.1.asIdeal /
            (Ideal.absNorm pe.1.asIdeal : ℂ) ^ ((1 + R : ℝ) : ℂ)) ^ (pe.2 + 1)).re =
            ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + R))⁻¹ ^ (pe.2 + 1) := by
          have h1w : (1 : TauCeti.UnitaryIdealWeight K).val pe.1.asIdeal = 1 := by
            change (1 : TauCeti.MultiplicativeIdealWeight K) pe.1.asIdeal = 1
            rw [TauCeti.MultiplicativeIdealWeight.one_apply, ite_eq_right pe.1.ne_bot]
          rw [h1w, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
            one_div, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [norm_mul, hlog_eq, norm_pow, norm_div, Complex.norm_natCast_cpow_of_pos hNpos, hs_re,
          hval1]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
          (Real.log_nonneg (by linarith))
        rw [div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right
          (ψ.character.toUnitaryIdealWeight.norm_le_one pe.1.asIdeal) (by positivity)).trans_eq
          (one_mul _)
      have hsum_n := hsum1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
      exact (norm_tsum_le_tsum_norm hsum_n).trans (hsum_n.tsum_le_tsum hpt hsum1)
    have hzeta_bd : (-logDeriv (LSeries (TauCeti.normCoeff K
          (1 : TauCeti.UnitaryIdealWeight K).toIdealArithmeticFunction))
          ((1 + R : ℝ) : ℂ)).re ≤
        1 / R + A * Real.log ((Q : ℝ) * (3 : ℝ) ^ n) +
          Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) := by
      have h1m := hzeta1 hR0 hR1
      have heul := (euler_correction_logDeriv_bound (1 : RayClassCharacter 𝔪)
        (s := ((1 + R : ℝ) : ℂ)) (by simp [hR0])).2
      rw [show (PrimitiveRayClassCharacter.of
            (1 : RayClassCharacter 𝔪)).character.toUnitaryIdealWeight =
            (1 : TauCeti.UnitaryIdealWeight K) by
          rw [PrimitiveRayClassCharacter.of_one, PrimitiveRayClassCharacter.character_one,
            RayClassCharacter.toUnitaryIdealWeight_one]] at heul
      have hre_diff := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans heul)
      rw [sub_re] at hre_diff
      have hP_eq : ((((1 + R : ℝ) : ℂ) - 1)⁻¹).re = 1 / R := by
        rw [show ((1 + R : ℝ) : ℂ) - 1 = (R : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
          Complex.ofReal_re, one_div]
      rw [hP_eq] at h1m; linarith
    have hm_le_M : Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ Real.log M := by
      have hm_le_Q : Ideal.absNorm 𝔪.finitePart ≤ Q :=
        (show Ideal.absNorm 𝔪.finitePart = 1 * Ideal.absNorm 𝔪.finitePart * 1 by ring).trans_le
          (Nat.mul_le_mul (Nat.mul_le_mul_right _
            (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))) (Nat.pow_pos Module.finrank_pos))
      exact (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)))
        (by exact_mod_cast hm_le_Q)).trans hlogQ_le
    nlinarith [h1, htri, hzeta_bd, hlog_Q3, hm_le_M, hA_nn]
  have h1_le : (1 : ℝ) ≤ 2 * Real.log M := by
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt zero_lt_two]
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 4 := by
        rw [← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        exact Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  linarith [hpol_bd, hcond_bd, hγ_bd, hL_bd, h1_le, hlogM_nn, show 1 / R + 1 / R = 2 / R by ring]

/-- **Local zero-sum, disk-count, and outer-tail bounds** from `hHT`, uniform in
`M = |d_K| * N(𝔪_f) * n^n * T^n`. -/
theorem hecke_local_zero_sum_and_counts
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
    ∃ C_Z : ℝ, 1 ≤ C_Z ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : Modulus K)
        (χ : RayClassCharacter 𝔪) (d : AnalyticLFunctionData),
        (d.degree = Module.finrank ℚ K ∧
          (d.conductor : ℕ) = (NumberField.discr K).natAbs *
            Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart ∧
          d.coeff = TauCeti.normCoeff K (TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction
            (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight) ∧
          (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧ (∀ ν ∈ d.gammaC, ν = 0) ∧
          ((PrimitiveRayClassCharacter.of χ).character ≠ 1 → d.polarOrder = 0) ∧
          ((PrimitiveRayClassCharacter.of χ).character = 1 →
            d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
          d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
          d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
          ((PrimitiveRayClassCharacter.of χ).character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
          ((PrimitiveRayClassCharacter.of χ).character = 1 →
            ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) →
        2 ≤ (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) →
        ∀ {T γ : ℝ}, 1 ≤ T → |γ| ≤ T →
          let M : ℝ := (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ (Module.finrank ℚ K)
          (∀ {R : ℝ}, 0 < R → R ≤ 1 →
            Summable (fun ρ' : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ' : ℝ) *
              (((1 + R : ℂ) + (γ : ℂ) * Complex.I - ρ')⁻¹).re) ∧
            ∑' ρ' : ℂ, (analyticOrderNatAt d.entireCompletion ρ' : ℝ) *
              (((1 + R : ℂ) + (γ : ℂ) * Complex.I - ρ')⁻¹).re ≤ 2 / R + C_Z * Real.log M) ∧
          (∀ {η R : ℝ}, 0 < η → η ≤ R → R ≤ 1 →
            let s₀ : ℂ := (1 + η : ℂ) + (γ : ℂ) * Complex.I
            Set.Finite {ρ' : ℂ | d.entireCompletion ρ' = 0 ∧ ‖s₀ - ρ'‖ ≤ R} ∧
            ∀ S : Finset ℂ, (∀ ρ' ∈ S, ‖s₀ - ρ'‖ ≤ R) →
              (∑ ρ' ∈ S, (analyticOrderNatAt d.entireCompletion ρ' : ℝ)) ≤
                8 + 4 * C_Z * R * Real.log M) ∧
          (∀ {η : ℝ} {k : ℕ}, 0 < η → η ≤ 1 / 4 → 2 ≤ k →
            let s₀ : ℂ := (1 + η : ℂ) + (γ : ℂ) * Complex.I
            Summable (fun ρ' : ℂ ↦ if 1 < ‖s₀ - ρ'‖ then
              (analyticOrderNatAt d.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0) ∧
            (∑' ρ' : ℂ, if 1 < ‖s₀ - ρ'‖ then
              (analyticOrderNatAt d.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0) ≤
              4 * (2 + C_Z * Real.log M)) := by
  obtain ⟨_, A, _, hA1, hStrip⟩ := hecke_strip_and_band_bounds hHT
  obtain ⟨Cγ, hCγ_pos, hCγ_bd⟩ := norm_logDeriv_gammaFactor_le
  refine ⟨3 * Cγ + 3 * A + 6, by linarith, fun K _ _ 𝔪 χ d hd hQ2 T γ hT1 hγT ↦ ?_⟩
  intro M
  have hspec : HeckeTateSpecHD K (PrimitiveRayClassCharacter.of χ) d := hd
  have hM := hspec.2.2.2.2.2.2.2.2.1
  obtain ⟨_, h0, hstrip⟩ := hecke_entireCompletion_properties hspec
  have hzero_of_ord (ρ' : ℂ) (hm : analyticOrderNatAt d.entireCompletion ρ' ≠ 0) :
      d.entireCompletion ρ' = 0 := by
    by_contra hne
    exact hm (by rw [analyticOrderNatAt,
      (hM.differentiable_entireCompletion.analyticAt ρ').analyticOrderAt_eq_zero.mpr hne]; simp)
  have hzeta1 : ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
        (1 : RayClassCharacter 𝔪).toUnitaryIdealWeight.toIdealArithmeticFunction))
        ((1 + R : ℝ) : ℂ)).re ≤
        ((((1 + R : ℝ) : ℂ) - 1)⁻¹).re +
          A * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
            (3 : ℝ) ^ (Module.finrank ℚ K)) := fun {R} hR0 hR1 ↦ by
    have h1m := (hStrip K 𝔪).2.2.2.2.1 (1 : RayClassCharacter 𝔪)
      (σ := 1 + R) (t := 0) (γ := 0) (P := ((((1 + R : ℝ) : ℂ) - 1)⁻¹).re)
      (by linarith) (by linarith) (by simp) (fun _ ↦ by simp) (fun hne ↦ absurd rfl hne)
    simpa only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] using h1m
  have hpart1 : ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ρ' : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ' : ℝ) *
        (((1 + R : ℂ) + (γ : ℂ) * Complex.I - ρ')⁻¹).re) ∧
      ∑' ρ' : ℂ, (analyticOrderNatAt d.entireCompletion ρ' : ℝ) *
        (((1 + R : ℂ) + (γ : ℂ) * Complex.I - ρ')⁻¹).re ≤
          2 / R + (3 * Cγ + 3 * A + 6) * Real.log M := fun {R} hR0 hR1 ↦
    hecke_re_zero_sum_le χ hspec (by linarith) hCγ_pos
      (hCγ_bd d hspec.2.2.2.1 hspec.2.2.2.2.1).1 hzeta1 hQ2 hT1 hγT hR0 hR1
  have hinv_re_lb {z : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hre : a ≤ z.re) (hn : ‖z‖ ≤ b) :
      a / b ^ 2 ≤ (z⁻¹).re := by
    rw [Complex.inv_re]
    have hnsq_le : Complex.normSq z ≤ b ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact sq_le_sq' (by linarith [norm_nonneg z]) hn
    have hnsq_pos : 0 < Complex.normSq z := by
      rw [Complex.normSq_pos]; intro h0d
      have h := congrArg Complex.re h0d; rw [zero_re] at h; linarith
    exact div_le_div₀ (by linarith) hre hnsq_pos hnsq_le
  refine ⟨hpart1, fun {η R} hη0 hηR hR1 ↦ ?_, fun {η k} hη0 hη4 hk2 ↦ ?_⟩
  · intro s₀
    have hRpos : 0 < R := lt_of_lt_of_le hη0 hηR
    obtain ⟨hsum_R, hbd_R⟩ := hpart1 hRpos hR1
    set sR : ℂ := (1 + R : ℂ) + (γ : ℂ) * Complex.I
    have hterm_nn (ρ' : ℂ) : 0 ≤ (analyticOrderNatAt d.entireCompletion ρ' : ℝ) *
        ((sR - ρ')⁻¹).re := by
      by_cases hm : analyticOrderNatAt d.entireCompletion ρ' = 0
      · simp [hm]
      · have hre : 0 < (sR - ρ').re := by
          simp [sR]; linarith [(hstrip ρ' (hzero_of_ord ρ' hm)).2]
        rw [Complex.inv_re]
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hre.le (Complex.normSq_nonneg _))
    have hpt_ball (ρ' : ℂ) (hρ' : ‖s₀ - ρ'‖ ≤ R) :
        (analyticOrderNatAt d.entireCompletion ρ' : ℝ) ≤
          4 * R * ((analyticOrderNatAt d.entireCompletion ρ' : ℝ) * ((sR - ρ')⁻¹).re) := by
      by_cases hm : analyticOrderNatAt d.entireCompletion ρ' = 0
      · simp [hm]
      · have hre_ge : R ≤ (sR - ρ').re := by
          simp [sR]; linarith [(hstrip ρ' (hzero_of_ord ρ' hm)).2]
        have hdiff_s : ‖sR - s₀‖ = R - η := by
          rw [show sR - s₀ = ((R - η : ℝ) : ℂ) by dsimp only [sR, s₀]; push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have hnorm_le : ‖sR - ρ'‖ ≤ 2 * R :=
          (show ‖sR - ρ'‖ = ‖(sR - s₀) + (s₀ - ρ')‖ by ring_nf).trans_le
            ((norm_add_le _ _).trans (by rw [hdiff_s]; linarith))
        have hinv := hinv_re_lb hRpos (by positivity) hre_ge hnorm_le
        rw [show R / (2 * R) ^ 2 = (4 * R)⁻¹ by field_simp [hRpos.ne']; ring] at hinv
        have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4 * R)
        rw [mul_inv_cancel₀ (by positivity)] at hmul
        nlinarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt d.entireCompletion ρ')]
    have hfin : Set.Finite {ρ' : ℂ | d.entireCompletion ρ' = 0 ∧ ‖s₀ - ρ'‖ ≤ R} := by
      have hEv := hsum_R.tendsto_cofinite_zero.eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < (4 * R)⁻¹))
      refine (Filter.eventually_cofinite.mp hEv).subset fun ρ' ⟨h0r, hr⟩ ↦ ?_
      simp only [Set.mem_ofPred_eq, not_lt]
      have hord_pos : 1 ≤ analyticOrderNatAt d.entireCompletion ρ' := by
        have hE_an : AnalyticOnNhd ℂ d.entireCompletion Set.univ :=
          fun z _ ↦ hM.differentiable_entireCompletion.analyticAt z
        have hntop : analyticOrderAt d.entireCompletion ρ' ≠ ⊤ := fun htop ↦
          h0 (hE_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            isPreconnected_univ (mem_univ ρ') (analyticOrderAt_eq_top.mp htop) (mem_univ 0))
        have hne0 : analyticOrderAt d.entireCompletion ρ' ≠ 0 := by
          rw [(hM.differentiable_entireCompletion.analyticAt ρ').analyticOrderAt_ne_zero]; exact h0r
        cases ho : analyticOrderAt d.entireCompletion ρ' with
        | top => exact absurd ho hntop
        | coe m =>
          have hm : m ≠ 0 := fun hm0 ↦ hne0 (by simp [ho, hm0])
          simp only [analyticOrderNatAt, ho, ENat.toNat_natCast]; omega
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      exact (Nat.one_le_cast.mpr hord_pos).trans (hpt_ball ρ' hr)
    refine ⟨hfin, fun S hS ↦ ?_⟩
    calc ∑ ρ' ∈ S, (analyticOrderNatAt d.entireCompletion ρ' : ℝ)
        ≤ ∑ ρ' ∈ S, 4 * R * ((analyticOrderNatAt d.entireCompletion ρ' : ℝ) * ((sR - ρ')⁻¹).re) :=
          Finset.sum_le_sum fun ρ' hρ' ↦ hpt_ball ρ' (hS ρ' hρ')
      _ = 4 * R * ∑ ρ' ∈ S, (analyticOrderNatAt d.entireCompletion ρ' : ℝ) * ((sR - ρ')⁻¹).re := by
          rw [Finset.mul_sum]
      _ ≤ 4 * R * ∑' ρ' : ℂ, (analyticOrderNatAt d.entireCompletion ρ' : ℝ) * ((sR - ρ')⁻¹).re :=
          mul_le_mul_of_nonneg_left (hsum_R.sum_le_tsum S fun ρ' _ ↦ hterm_nn ρ') (by positivity)
      _ ≤ 4 * R * (2 / R + (3 * Cγ + 3 * A + 6) * Real.log M) :=
          mul_le_mul_of_nonneg_left hbd_R (by positivity)
      _ = 8 + 4 * (3 * Cγ + 3 * A + 6) * R * Real.log M := by field_simp [hRpos.ne']; ring
  · intro s₀
    obtain ⟨hsum1, hbd1⟩ := hpart1 zero_lt_one le_rfl
    set s1 : ℂ := (1 + 1 : ℂ) + (γ : ℂ) * Complex.I
    have hpt (ρ' : ℂ) :
        (if 1 < ‖s₀ - ρ'‖ then
          (analyticOrderNatAt d.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0) ≤
        4 * ((analyticOrderNatAt d.entireCompletion ρ' : ℝ) * ((s1 - ρ')⁻¹).re) := by
      by_cases hm : analyticOrderNatAt d.entireCompletion ρ' = 0
      · split_ifs <;> simp [hm]
      · have hre_ge : 1 ≤ (s1 - ρ').re := by
          simp [s1]; linarith [(hstrip ρ' (hzero_of_ord ρ' hm)).2]
        split_ifs with hgt
        · have hdiff_s : ‖s1 - s₀‖ = 1 - η := by
            rw [show s1 - s₀ = ((1 - η : ℝ) : ℂ) by dsimp only [s1, s₀]; push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          have hnorm_le : ‖s1 - ρ'‖ ≤ 2 * ‖s₀ - ρ'‖ :=
            (show ‖s1 - ρ'‖ = ‖(s1 - s₀) + (s₀ - ρ')‖ by ring_nf).trans_le
              ((norm_add_le _ _).trans (by rw [hdiff_s]; linarith))
          have hinv := hinv_re_lb zero_lt_one (by linarith) hre_ge hnorm_le
          have hinv_le : 1 / ‖s₀ - ρ'‖ ^ (k + 1) ≤ 4 * ((s1 - ρ')⁻¹).re := by
            calc 1 / ‖s₀ - ρ'‖ ^ (k + 1) ≤ 1 / ‖s₀ - ρ'‖ ^ 2 :=
                  div_le_div_of_nonneg_left zero_le_one (by positivity)
                    (pow_le_pow_right₀ hgt.le (by omega))
              _ = 4 * (1 / (2 * ‖s₀ - ρ'‖) ^ 2) := by
                  field_simp [(by linarith : 0 < ‖s₀ - ρ'‖).ne']; ring
              _ ≤ 4 * ((s1 - ρ')⁻¹).re := mul_le_mul_of_nonneg_left hinv (by norm_num)
          have hmul := mul_le_mul_of_nonneg_left hinv_le
            (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt d.entireCompletion ρ'))
          simpa only [mul_one_div, mul_left_comm] using hmul
        · rw [Complex.inv_re]
          exact mul_nonneg (by norm_num)
            (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (Complex.normSq_nonneg _)))
    have hsum_out : Summable fun ρ' : ℂ ↦ if 1 < ‖s₀ - ρ'‖ then
        (analyticOrderNatAt d.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0 :=
      (hsum1.mul_left 4).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hpt
    refine ⟨hsum_out, ?_⟩
    calc ∑' ρ' : ℂ, (if 1 < ‖s₀ - ρ'‖ then
            (analyticOrderNatAt d.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0)
        ≤ ∑' ρ' : ℂ, 4 * ((analyticOrderNatAt d.entireCompletion ρ' : ℝ) * ((s1 - ρ')⁻¹).re) :=
          hsum_out.tsum_le_tsum hpt (hsum1.mul_left 4)
      _ = 4 * ∑' ρ' : ℂ, (analyticOrderNatAt d.entireCompletion ρ' : ℝ) * ((s1 - ρ')⁻¹).re :=
          tsum_mul_left
      _ ≤ 4 * (2 / 1 + (3 * Cγ + 3 * A + 6) * Real.log M) :=
          mul_le_mul_of_nonneg_left hbd1 (by norm_num)
      _ = 4 * (2 + (3 * Cγ + 3 * A + 6) * Real.log M) := by norm_num

end TauCeti.LFunctions
