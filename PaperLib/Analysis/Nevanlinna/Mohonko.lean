module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.Complex.Schwarzian.Basic
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Schwarzian
import PaperLib.Analysis.Nevanlinna.SubnormalShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Mohon'ko Zero-Deficiency Theorems and Exponential Pole Growth

This module establishes the Mohon'ko--Halburd--Korhonen--Nie zero-deficiency theorems for
subnormal meromorphic solutions of delay-differential and delay-Schwarzian equations, together with
the Halburd--Korhonen pole-counting criterion for exponential growth (`hyperOrder ≥ 1`):

1. **Rational-shift invariance** of Nevanlinna growth (`IsTranscendental`, `IsSubnormal`),
   characteristic, and small error classes (`IsSmallError`) under subtraction of `evalRatFunc b`.
2. **Pointwise dominance engines and Mohon'ko zero-deficiency theorems** for delay-differential
   polynomial equations and general / univariate delay-Schwarzian equations.
3. **Halburd--Korhonen pole-counting criterion** deriving failure of subnormality,
   `1 ≤ hyperOrder f`, and positive exponential-growth `limsup` from contractive pole counts.

## Main declarations

* `ValueDistribution.isTranscendental_sub_evalRatFunc`,
  `ValueDistribution.isSubnormal_sub_evalRatFunc`
* `ValueDistribution.proximity_inv_isSmallError_of_posLog_le`,
  `ValueDistribution.proximity_inv_isSmallError_of_norm_inv_le`,
  `ValueDistribution.evalDelayDiffPoly`,
  `ValueDistribution.proximity_sub_evalRatFunc_inv_isSmallError_of_delayDiffPoly`,
  `ValueDistribution.logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_delayDiffPoly`,
  `ValueDistribution.proximity_sub_evalRatFunc_inv_isSmallError_of_general_delay_eq`,
  `ValueDistribution.logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_general_delay_eq`,
  `ValueDistribution.proximity_sub_evalRatFunc_inv_isSmallError_of_delaySchwarzian`,
  `logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_delaySchwarzian`,
  `ValueDistribution.logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_delaySchwarzian_div`
* `ValueDistribution.not_isSubnormal_of_sum_unintegratedCounting_le`,
  `ValueDistribution.one_le_hyperOrder_of_sum_unintegratedCounting_le`,
  `ValueDistribution.not_isSubnormal_of_unintegratedCounting_le`,
  `ValueDistribution.one_le_hyperOrder_of_unintegratedCounting_le`,
  `ValueDistribution.isSubnormal_iff_limsup_eq_zero`,
  `ValueDistribution.limsup_posLog_characteristic_div_pos_of_not_isSubnormal`
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal
open PaperLib.ValueDistribution

namespace ValueDistribution

/-! ### Section 1: Rational-Shift Invariance of Growth and Small Error Terms -/

section RationalShiftInvariance

/-- Subtracting a rational function changes the Nevanlinna characteristic by `O(Real.log)`. -/
theorem isBigO_characteristic_sub_evalRatFunc_log {f : ℂ → ℂ} (hf : Meromorphic f)
    (b : RatFunc ℂ) :
    (fun r ↦ characteristic (fun z ↦ f z - evalRatFunc b z) ⊤ r - characteristic f ⊤ r)
      =O[atTop] Real.log := by
  let g : ℂ → ℂ := fun z ↦ f z - evalRatFunc b z
  obtain ⟨C₁, hC₁⟩ := (isBigO_characteristic_evalRatFunc_log (-b)).bound
  obtain ⟨C₂, hC₂⟩ := (isBigO_characteristic_evalRatFunc_log b).bound
  refine IsBigO.of_bound (max C₁ 0 + max C₂ 0 + log 2) ?_
  filter_upwards [eventually_ge_atTop (exp 1), hC₁, hC₂] with r hr h1 h2
  have hr1 : 1 ≤ r := (one_le_exp zero_le_one).trans hr
  have hlog1 : 1 ≤ log r := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hr
  have hlog_nn : 0 ≤ log r := zero_le_one.trans hlog1
  rw [Real.norm_of_nonneg (characteristic_nonneg hr1), Real.norm_of_nonneg hlog_nn] at h1 h2
  have hup : characteristic g ⊤ r ≤
      characteristic f ⊤ r + characteristic (evalRatFunc (-b)) ⊤ r + log 2 := by
    rw [show g = f + evalRatFunc (-b) from funext fun z ↦ by
      simp [g, evalRatFunc_neg, sub_eq_add_neg]]
    exact characteristic_add_top_le hf (meromorphic_evalRatFunc (-b)) hr1
  have hlo : characteristic f ⊤ r ≤
      characteristic g ⊤ r + characteristic (evalRatFunc b) ⊤ r + log 2 := by
    conv_lhs => rw [show f = g + evalRatFunc b from funext fun z ↦ by simp [g]]
    exact characteristic_add_top_le (hf.fun_sub (meromorphic_evalRatFunc b))
      (meromorphic_evalRatFunc b) hr1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog_nn, abs_le]
  constructor <;> nlinarith [le_max_left C₁ 0, le_max_right C₁ 0, le_max_left C₂ 0,
    le_max_right C₂ 0, log_nonneg one_le_two]

/-- For transcendental meromorphic `f` and `b : RatFunc ℂ`,
`T(r, f - evalRatFunc b) - T(r, f)` is a small error term `IsSmallError f`. -/
theorem characteristic_sub_evalRatFunc_sub_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f)
    (b : RatFunc ℂ) :
    IsSmallError f
      (fun r ↦ characteristic (fun z ↦ f z - evalRatFunc b z) ⊤ r - characteristic f ⊤ r) :=
  IsSmallError.of_isBigO_log hf (isBigO_characteristic_sub_evalRatFunc_log hf.meromorphic b)

private lemma characteristic_sub_evalRatFunc_bounds {f : ℂ → ℂ} (hf : IsTranscendental f)
    (b : RatFunc ℂ) :
    ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ r / 2 ≤ characteristic (fun z ↦ f z - evalRatFunc b z) ⊤ r ∧
      characteristic (fun z ↦ f z - evalRatFunc b z) ⊤ r ≤ 2 * characteristic f ⊤ r := by
  obtain ⟨C, hC_pos, hC⟩ := (isBigO_characteristic_sub_evalRatFunc_log hf.meromorphic b).exists_pos
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp ((isTranscendental_def f).mp hf).2.2)
    (1 / (2 * C)) (by positivity)
  filter_upwards [eventually_ge_atTop (max R₀ 1), ((isTranscendental_def f).mp hf).2.1, hC.bound]
    with r hr hT_pos hrC
  have hlog_nn : 0 ≤ log r := log_nonneg ((le_max_right R₀ 1).trans hr)
  have hdist : log r / characteristic f ⊤ r < 1 / (2 * C) := by
    have hd := hR₀ r ((le_max_left R₀ 1).trans hr)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hT_pos.le)] at hd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog_nn] at hrC
  have hClog : C * log r ≤ characteristic f ⊤ r / 2 :=
    (mul_le_mul_of_nonneg_left ((div_lt_iff₀ hT_pos).mp hdist).le hC_pos.le).trans_eq
      (by field_simp [hC_pos.ne'])
  have := abs_le.mp (hrC.trans hClog)
  exact ⟨by linarith, by linarith⟩

/-- Transcendence is invariant under subtracting a rational function. -/
theorem isTranscendental_sub_evalRatFunc {f : ℂ → ℂ} (hf : IsTranscendental f) (b : RatFunc ℂ) :
    IsTranscendental (fun z ↦ f z - evalRatFunc b z) := by
  have hbd := characteristic_sub_evalRatFunc_bounds hf b
  rw [isTranscendental_def] at hf ⊢
  refine ⟨hf.1.fun_sub (meromorphic_evalRatFunc b),
    by filter_upwards [hf.2.1, hbd] with r hT h; linarith,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hf.2.2.const_mul 2)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ), hf.2.1, hbd] with r hr1 hT h
          exact div_nonneg (log_nonneg hr1) (by linarith)) ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hf.2.1, hbd] with r hr1 hT h
  exact (div_le_div_of_nonneg_left (log_nonneg hr1) (by linarith) h.1).trans_eq
    (by field_simp [hT.ne'])

/-- Subnormality of a transcendental meromorphic function is invariant under subtracting a rational
function. -/
theorem isSubnormal_sub_evalRatFunc {f : ℂ → ℂ} (hf : IsTranscendental f)
    (hsub : IsSubnormal f) (b : RatFunc ℂ) :
    IsSubnormal (fun z ↦ f z - evalRatFunc b z) := by
  have hbd := characteristic_sub_evalRatFunc_bounds hf b
  rw [isSubnormal_def] at hsub ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hsub.add (tendsto_const_nhds (x := log 2).div_atTop tendsto_id))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ div_nonneg posLog_nonneg hr.le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbd] with r hr1 h
  have hT_nn : 0 ≤ characteristic (fun z ↦ f z - evalRatFunc b z) ⊤ r := characteristic_nonneg hr1
  have hpl : posLog (characteristic (fun z ↦ f z - evalRatFunc b z) ⊤ r) ≤
      posLog (characteristic f ⊤ r) + log 2 := by
    have h1 := (posLog_le_posLog (by linarith) h.2).trans posLog_mul
    rw [posLog_eq_log (x := (2 : ℝ)) (by rw [abs_of_nonneg zero_le_two]; exact one_le_two)] at h1
    linarith
  rw [← add_div]; exact div_le_div_of_nonneg_right hpl (zero_le_one.trans hr1)

/-- The small error class `IsSmallError` of a transcendental meromorphic function is invariant
under subtracting a rational function. -/
theorem isSmallError_sub_evalRatFunc_iff {f : ℂ → ℂ} (hf : IsTranscendental f) (b : RatFunc ℂ)
    (S : ℝ → ℝ) :
    IsSmallError (fun z ↦ f z - evalRatFunc b z) S ↔ IsSmallError f S := by
  have hbd := characteristic_sub_evalRatFunc_bounds hf b
  constructor <;> (
    intro hS; obtain ⟨E, hE, hle⟩ := (isSmallError_def _ _).mp hS
    refine (isSmallError_def _ _).mpr ⟨E, hE, fun ε hε ↦ ?_⟩
    filter_upwards [hle (ε / 2) (half_pos hε), hbd] with r hr h hrE
    have := hr hrE; nlinarith)

/-- First Main Theorem bridge: if `m(r, 1 / (f - evalRatFunc b)) = S(r, f)`, then
`N(r, 1 / (f - evalRatFunc b)) - T(r, f) = S(r, f)`. -/
theorem logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_proximity {f : ℂ → ℂ}
    (hf : IsTranscendental f) (b : RatFunc ℂ)
    (hprox : IsSmallError f (proximity (fun z ↦ (f z - evalRatFunc b z)⁻¹) ⊤)) :
    IsSmallError f
      (fun r ↦ logCounting (fun z ↦ f z - evalRatFunc b z) 0 r - characteristic f ⊤ r) := by
  let g : ℂ → ℂ := fun z ↦ f z - evalRatFunc b z
  have hg : Meromorphic g := hf.meromorphic.fun_sub (meromorphic_evalRatFunc b)
  set K := max |log ‖g 0‖| |log ‖meromorphicTrailingCoeffAt g 0‖|
  have hfmt : IsSmallError f (fun r ↦ characteristic g⁻¹ ⊤ r - characteristic g ⊤ r) :=
    IsSmallError.of_abs_le (Eventually.of_forall fun r ↦ by
      rw [abs_sub_comm]
      exact (characteristic_sub_characteristic_inv_le hg (R := r)).trans (le_abs_self K))
      (IsSmallError.of_const hf K)
  have heq : (fun r ↦ logCounting g 0 r - characteristic f ⊤ r) =
      fun r ↦ (characteristic g⁻¹ ⊤ r - characteristic g ⊤ r) +
        (characteristic g ⊤ r - characteristic f ⊤ r) - proximity g⁻¹ ⊤ r := by
    ext r; change logCounting g 0 r - characteristic f ⊤ r =
      ((proximity g⁻¹ ⊤ r + logCounting g⁻¹ ⊤ r) - characteristic g ⊤ r) +
        (characteristic g ⊤ r - characteristic f ⊤ r) - proximity g⁻¹ ⊤ r
    rw [logCounting_inv]; ring
  exact ((hfmt.add (characteristic_sub_evalRatFunc_sub_isSmallError hf b)).sub
    hprox).congr_eventually (Eventually.of_forall fun r ↦ (congr_fun heq r).symm)

end RationalShiftInvariance

/-! ### Section 2: Pointwise Dominance Engines -/

section MohonkoEngine

private lemma circleAverage_mono_codiscreteWithin {f₁ f₂ : ℂ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf₁ : CircleIntegrable f₁ 0 r) (hf₂ : CircleIntegrable f₂ 0 r)
    (h : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), f₁ z ≤ f₂ z) :
    circleAverage f₁ 0 r ≤ circleAverage f₂ 0 r := by
  have hmin_int : CircleIntegrable (fun z ↦ min (f₁ z) (f₂ z)) 0 r := by
    rw [show (fun z ↦ min (f₁ z) (f₂ z)) =
        fun z ↦ (2 : ℝ)⁻¹ • (f₁ z + f₂ z - |f₁ z - f₂ z|) from funext fun z ↦ by
      rw [smul_eq_mul]; rcases le_total (f₁ z) (f₂ z) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring]
    exact ((hf₁.add hf₂).sub (hf₁.sub hf₂).abs).const_smul (a := (2 : ℝ)⁻¹)
  rw [circleAverage_congr_codiscreteWithin (h.mono fun _ hz ↦ (min_eq_left hz).symm) hr]
  exact circleAverage_mono hmin_int hf₂ fun _ _ ↦ min_le_right _ _

private def HasSmallCircleAverage (g : ℂ → ℂ) (F : ℂ → ℝ) : Prop :=
  (∀ᶠ r : ℝ in atTop, CircleIntegrable F 0 r) ∧ (∀ z : ℂ, 0 ≤ F z) ∧
    IsSmallError g (fun r ↦ circleAverage F 0 r)

private lemma hasSmallCircleAverage_const {g : ℂ → ℂ} (hg : IsTranscendental g) {c : ℝ}
    (hc : 0 ≤ c) : HasSmallCircleAverage g (fun _ ↦ c) :=
  ⟨Eventually.of_forall fun r ↦ circleIntegrable_const c 0 r, fun _ ↦ hc,
    (IsSmallError.of_const hg c).congr_eventually
      (Eventually.of_forall fun r ↦ (circleAverage_const c 0 r).symm)⟩

private lemma hasSmallCircleAverage_posLog_norm {g H : ℂ → ℂ} (hH : Meromorphic H)
    (hS : IsSmallError g (proximity H ⊤)) :
    HasSmallCircleAverage g (fun z ↦ posLog ‖H z‖) :=
  ⟨Eventually.of_forall fun _ ↦ hH.meromorphicOn.circleIntegrable_posLog_norm,
    fun _ ↦ posLog_nonneg, hS.congr_eventually (Eventually.of_forall fun r ↦ by rw [proximity_top])⟩

private lemma hasSmallCircleAverage_add {g : ℂ → ℂ} {F₁ F₂ : ℂ → ℝ}
    (h₁ : HasSmallCircleAverage g F₁) (h₂ : HasSmallCircleAverage g F₂) :
    HasSmallCircleAverage g (fun z ↦ F₁ z + F₂ z) :=
  ⟨by filter_upwards [h₁.1, h₂.1] with _ h1 h2; exact h1.add h2,
    fun z ↦ add_nonneg (h₁.2.1 z) (h₂.2.1 z),
    (h₁.2.2.add h₂.2.2).congr_eventually <| by
      filter_upwards [h₁.1, h₂.1] with _ h1 h2; exact (circleAverage_fun_add h1 h2).symm⟩

private lemma hasSmallCircleAverage_const_mul {g : ℂ → ℂ} {F : ℂ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : HasSmallCircleAverage g F) : HasSmallCircleAverage g (fun z ↦ c * F z) :=
  ⟨h.1.mono fun _ hr ↦ hr.const_smul (a := c), fun z ↦ mul_nonneg hc (h.2.1 z),
    (h.2.2.const_mul c).congr_eventually (Eventually.of_forall fun r ↦ by
      simpa [smul_eq_mul] using (circleAverage_fun_smul (a := c) (f := F) (c := 0) (R := r)).symm)⟩

private lemma hasSmallCircleAverage_sum {ι : Type*} {g : ℂ → ℂ} (hg : IsTranscendental g)
    (s : Finset ι) {F : ι → ℂ → ℝ} (hF : ∀ i ∈ s, HasSmallCircleAverage g (F i)) :
    HasSmallCircleAverage g (fun z ↦ ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasSmallCircleAverage_const hg le_rfl
  | insert a t ha ih =>
    simpa [Finset.sum_insert ha] using hasSmallCircleAverage_add
      (hF a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma proximity_inv_isSmallError_of_hasSmallCircleAverage {g : ℂ → ℂ}
    (hg : IsTranscendental g) {F : ℂ → ℝ} (hF : HasSmallCircleAverage g F)
    (hle : ∀ᶠ z in codiscrete ℂ, ‖g z‖ < 1 → posLog ‖(g z)⁻¹‖ ≤ F z) :
    IsSmallError g (proximity g⁻¹ ⊤) := by
  have hall : ∀ᶠ z in codiscrete ℂ, posLog ‖(g z)⁻¹‖ ≤ F z := hle.mono fun z hz ↦ by
    rcases lt_or_ge ‖g z‖ 1 with hlt | hge
    · exact hz hlt
    · rw [(posLog_eq_zero_iff ‖(g z)⁻¹‖).mpr (by
        rw [abs_of_nonneg (norm_nonneg _), norm_inv]; exact inv_le_one_of_one_le₀ hge)]
      exact hF.2.1 z
  refine IsSmallError.of_abs_le ?_ hF.2.2
  filter_upwards [eventually_ge_atTop (1 : ℝ), hF.1] with r hr1 hFint
  rw [abs_of_nonneg (proximity_nonneg (f := g⁻¹) (a := ⊤) r), proximity_top]
  exact (circleAverage_mono_codiscreteWithin (by linarith)
    hg.meromorphic.inv.meromorphicOn.circleIntegrable_posLog_norm hFint
    (hall.filter_mono (codiscreteWithin_mono (subset_univ _)))).trans (le_abs_self _)

private lemma proximity_isSmallError_of_isRationalFunction {g h : ℂ → ℂ} (hg : IsTranscendental g)
    (hh : IsRationalFunction h) : IsSmallError g (proximity h ⊤) := by
  obtain ⟨r, hr⟩ := (isRationalFunction_def h).mp hh
  exact (IsSmallError.of_isBigO_log hg (isBigO_proximity_evalRatFunc_log r)).congr_eventually <|
    (eventually_ge_atTop (1 : ℝ)).mono fun _ hR ↦ proximity_congr_codiscrete hr.symm (by linarith)

private lemma hasSmallCircleAverage_posLog_evalRatFunc {g : ℂ → ℂ} (hg : IsTranscendental g)
    (r : RatFunc ℂ) : HasSmallCircleAverage g (fun z ↦ posLog ‖evalRatFunc r z‖) :=
  hasSmallCircleAverage_posLog_norm (meromorphic_evalRatFunc r)
    (IsSmallError.of_isBigO_log hg (isBigO_proximity_evalRatFunc_log r))

private lemma hasSmallCircleAverage_posLog_evalRatFunc_inv {g : ℂ → ℂ} (hg : IsTranscendental g)
    (r : RatFunc ℂ) : HasSmallCircleAverage g (fun z ↦ posLog ‖(evalRatFunc r z)⁻¹‖) :=
  hasSmallCircleAverage_posLog_norm (meromorphic_evalRatFunc r).inv
    (proximity_isSmallError_of_isRationalFunction hg
      ((isRationalFunction_def _).mpr ⟨r⁻¹, (evalRatFunc_inv_eventuallyEq r).symm⟩))

/-- **Pointwise logarithmic dominance engine**: if `g : ℂ → ℂ` is transcendental meromorphic and
codiscretely `‖g z‖ < 1 → posLog ‖(g z)⁻¹‖ ≤ C + ∑ j ∈ J, w j * posLog ‖H j z‖` for meromorphic
functions `H j` with `m(r, H j) = S(r, g)` and non-negative weights `w j`, then
`m(r, g⁻¹) = S(r, g)`. -/
theorem proximity_inv_isSmallError_of_posLog_le {ι : Type*} {g : ℂ → ℂ}
    (hg : IsTranscendental g) (J : Finset ι) (H : ι → ℂ → ℂ) (w : ι → ℝ)
    (hHm : ∀ j ∈ J, Meromorphic (H j)) (hw : ∀ j ∈ J, 0 ≤ w j)
    (hHs : ∀ j ∈ J, IsSmallError g (proximity (H j) ⊤)) (C : ℝ)
    (hle : ∀ᶠ z in codiscrete ℂ, ‖g z‖ < 1 →
      posLog ‖(g z)⁻¹‖ ≤ C + ∑ j ∈ J, w j * posLog ‖H j z‖) :
    IsSmallError g (proximity g⁻¹ ⊤) :=
  proximity_inv_isSmallError_of_hasSmallCircleAverage hg
    (hasSmallCircleAverage_add (hasSmallCircleAverage_const hg (le_max_right C 0))
      (hasSmallCircleAverage_sum hg J fun j hj ↦ hasSmallCircleAverage_const_mul (hw j hj)
        (hasSmallCircleAverage_posLog_norm (hHm j hj) (hHs j hj))))
    (hle.mono fun z hz hlt ↦ by linarith [hz hlt, le_max_left C 0])

/-- **Pointwise norm dominance engine**: if `g : ℂ → ℂ` is transcendental meromorphic and
codiscretely `‖g z‖ < 1 → ‖g z‖⁻¹ ≤ ‖evalRatFunc Φ z‖⁻¹ * (C + ∑ j ∈ J, ‖H j z‖)` for a rational
function `Φ` and meromorphic functions `H j` with `m(r, H j) = S(r, g)`, then
`m(r, g⁻¹) = S(r, g)`. -/
theorem proximity_inv_isSmallError_of_norm_inv_le {ι : Type*} {g : ℂ → ℂ}
    (hg : IsTranscendental g) (Φ : RatFunc ℂ) (J : Finset ι) (H : ι → ℂ → ℂ)
    (hHm : ∀ j ∈ J, Meromorphic (H j)) (hHs : ∀ j ∈ J, IsSmallError g (proximity (H j) ⊤))
    (C : ℝ)
    (hle : ∀ᶠ z in codiscrete ℂ, ‖g z‖ < 1 →
      ‖g z‖⁻¹ ≤ ‖evalRatFunc Φ z‖⁻¹ * (C + ∑ j ∈ J, ‖H j z‖)) :
    IsSmallError g (proximity g⁻¹ ⊤) := by
  set C₀ : ℝ := log 2 + posLog (max C 0) + log (J.card : ℝ)
  refine proximity_inv_isSmallError_of_hasSmallCircleAverage hg
    (hasSmallCircleAverage_add (hasSmallCircleAverage_add
      (hasSmallCircleAverage_const hg (le_max_right C₀ 0))
      (hasSmallCircleAverage_posLog_evalRatFunc_inv hg Φ))
      (hasSmallCircleAverage_sum hg J fun j hj ↦
        hasSmallCircleAverage_posLog_norm (hHm j hj) (hHs j hj))) ?_
  filter_upwards [hle] with z hz hlt
  have hstep1 : ‖(g z)⁻¹‖ ≤ ‖(evalRatFunc Φ z)⁻¹‖ * (max C 0 + ∑ j ∈ J, ‖H j z‖) := by
    rw [norm_inv, norm_inv]
    exact (hz hlt).trans (mul_le_mul_of_nonneg_left (by linarith [le_max_left C 0])
      (inv_nonneg.mpr (norm_nonneg _)))
  have hstep2 := (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hstep1).trans
    posLog_mul
  linarith [posLog_add (x := max C 0) (y := ∑ j ∈ J, ‖H j z‖),
    posLog_sum J fun j ↦ ‖H j z‖, le_max_left C₀ 0]

/-! ### Section 3: Rational Closure and Codiscrete Regularity Helpers -/

private lemma meromorphic_iteratedDeriv' {h : ℂ → ℂ} (hh : Meromorphic h) (n : ℕ) :
    Meromorphic (iteratedDeriv n h) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hh
  | succ n ih => simpa [iteratedDeriv_succ] using ih.deriv

private lemma isRationalFunction_add {h₁ h₂ : ℂ → ℂ} (h₁r : IsRationalFunction h₁)
    (h₂r : IsRationalFunction h₂) : IsRationalFunction (fun z ↦ h₁ z + h₂ z) := by
  obtain ⟨r₁, hr₁⟩ := (isRationalFunction_def h₁).mp h₁r
  obtain ⟨r₂, hr₂⟩ := (isRationalFunction_def h₂).mp h₂r
  exact (isRationalFunction_def _).mpr ⟨r₁ + r₂, by
    filter_upwards [hr₁, hr₂, evalRatFunc_add_eventuallyEq r₁ r₂] with z h1 h2 ha; rw [h1, h2, ha]⟩

private lemma isRationalFunction_mul {h₁ h₂ : ℂ → ℂ} (h₁r : IsRationalFunction h₁)
    (h₂r : IsRationalFunction h₂) : IsRationalFunction (fun z ↦ h₁ z * h₂ z) := by
  obtain ⟨r₁, hr₁⟩ := (isRationalFunction_def h₁).mp h₁r
  obtain ⟨r₂, hr₂⟩ := (isRationalFunction_def h₂).mp h₂r
  exact (isRationalFunction_def _).mpr ⟨r₁ * r₂, by
    filter_upwards [hr₁, hr₂, evalRatFunc_mul_eventuallyEq r₁ r₂] with z h1 h2 hm; rw [h1, h2, hm]⟩

private lemma eventually_notMem_finite_codiscrete {S : Set ℂ} (hS : S.Finite) :
    ∀ᶠ z : ℂ in codiscrete ℂ, z ∉ S := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]; intro z
  exact mem_of_superset (inter_mem_nhdsWithin _
    ((hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ hmem ↦ hc ⟨hmem, hne⟩

private lemma isRationalFunction_evalRatFunc_shift (b : RatFunc ℂ) (c : ℂ) :
    IsRationalFunction (fun z ↦ evalRatFunc b (z + c)) := by
  set p := b.num.comp (Polynomial.X + Polynomial.C c)
  set q := b.denom.comp (Polynomial.X + Polynomial.C c)
  have hq : q ≠ 0 := fun hq0 ↦ RatFunc.denom_ne_zero b <| Polynomial.funext fun w ↦ by
    simpa [q, Polynomial.eval_comp] using congr_arg (Polynomial.eval (w - c)) hq0
  refine (isRationalFunction_def _).mpr ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
    algebraMap (Polynomial ℂ) (RatFunc ℂ) q, ?_⟩
  filter_upwards [evalRatFunc_eq_div_eventuallyEq hq rfl] with z hz
  rw [hz, evalRatFunc_def]; simp [p, q, Polynomial.eval_comp]

private lemma poly_eval_ne_zero_codiscrete' {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, p.eval z ≠ 0 :=
  eventually_notMem_finite_codiscrete <|
    p.roots.toFinset.finite_toSet.subset (t := {w : ℂ | p.eval w = 0}) fun w hw ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact hw

private lemma isRationalFunction_deriv_evalRatFunc (r : RatFunc ℂ) :
    IsRationalFunction (deriv (evalRatFunc r)) := by
  set W := Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom
  have hq2 : r.denom ^ 2 ≠ 0 := pow_ne_zero 2 (RatFunc.denom_ne_zero r)
  refine (isRationalFunction_def _).mpr ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) W /
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (r.denom ^ 2), ?_⟩
  filter_upwards [evalRatFunc_eq_div_eventuallyEq hq2 rfl,
    poly_eval_ne_zero_codiscrete' (RatFunc.denom_ne_zero r)] with z hdz hqz
  rw [hdz, show evalRatFunc r = (fun x ↦ r.num.eval x) / (fun x ↦ r.denom.eval x) from
    funext (evalRatFunc_def r), ((r.num.hasDerivAt z).div (r.denom.hasDerivAt z) hqz).deriv]
  simp [W]

private lemma isRationalFunction_iteratedDeriv_evalRatFunc (b : RatFunc ℂ) (k : ℕ) :
    IsRationalFunction (iteratedDeriv k (evalRatFunc b)) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using isRationalFunction_evalRatFunc b
  | succ k ih =>
    obtain ⟨r, hr⟩ := (isRationalFunction_def _).mp ih
    obtain ⟨dr, hdr⟩ := (isRationalFunction_def _).mp (isRationalFunction_deriv_evalRatFunc r)
    rw [iteratedDeriv_succ]
    exact (isRationalFunction_def _).mpr ⟨dr, Filter.EventuallyEq.trans
      (mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦
        Filter.EventuallyEq.nhdsNE_deriv (mem_codiscrete_iff_forall_mem_nhdsNE.mp hr z)) hdr⟩

private lemma evalRatFunc_ne_zero_codiscrete {r : RatFunc ℂ} (hr : r ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, evalRatFunc r z ≠ 0 := by
  filter_upwards [poly_eval_ne_zero_codiscrete' (RatFunc.num_ne_zero hr),
    poly_eval_ne_zero_codiscrete' (RatFunc.denom_ne_zero r)] with z hnum hden
  rw [evalRatFunc_def]; exact div_ne_zero hnum hden

private lemma eventually_ne_zero_codiscrete_of_transcendental {g : ℂ → ℂ}
    (hg : IsTranscendental g) : ∀ᶠ z : ℂ in codiscrete ℂ, g z ≠ 0 :=
  hg.meromorphic.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun z _ htop ↦
    hg.not_eventuallyEq_codiscrete_const
      ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
        hg.meromorphic).mp ⟨z, htop⟩⟩

private lemma eventually_deriv_ne_zero_codiscrete_of_transcendental {f : ℂ → ℂ}
    (hf : IsTranscendental f) : ∀ᶠ z : ℂ in codiscrete ℂ, deriv f z ≠ 0 := by
  refine hf.meromorphic.deriv.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun z _ htop ↦ ?_
  have hdz : deriv f =ᶠ[codiscrete ℂ] 0 :=
    (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      hf.meromorphic.deriv).mp ⟨z, htop⟩
  obtain ⟨z₀, hz₀⟩ := Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp
    hf.meromorphic.meromorphicOn.analyticAt_mem_codiscreteWithin (0 : ℂ))
  have hne : ∀ᶠ w in 𝓝[≠] z₀, deriv f w = 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hdz z₀
  have hval : deriv f z₀ = 0 := tendsto_nhds_unique
    (hz₀.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (EventuallyEq.symm hne))
  have hdz_nhds : ∀ᶠ w in 𝓝 z₀, deriv f w = 0 := by
    rw [eventually_nhdsWithin_iff] at hne
    exact hne.mono fun w hw ↦ if h : w = z₀ then h ▸ hval else hw h
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hz₀.eventually_analyticAt.and hdz_nhds)
  have hconst : ∀ w ∈ ball z₀ r, f w = f z₀ := fun w hw ↦
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
      (fun u hu ↦ (hr_sub u hu).1.differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hr_sub u hu).2) hw (mem_ball_self hr_pos)
  have hsub_top : meromorphicOrderAt (fun w ↦ f w - f z₀) z₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr <| eventually_nhdsWithin_of_eventually_nhds <|
      Metric.eventually_nhds_iff_ball.mpr ⟨r, hr_pos, fun w hw ↦ sub_eq_zero.mpr (hconst w hw)⟩
  exact hf.not_eventuallyEq_codiscrete_const ⟨f z₀,
    ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      (hf.meromorphic.fun_sub (Meromorphic.const (f z₀)))).mp ⟨z₀, hsub_top⟩).mono
        fun _ hw ↦ sub_eq_zero.mp hw⟩

/-! ### Section 4: General Delay-Differential and Delay-Schwarzian Mohon'ko Theorems -/

/-- Evaluate a multivariate polynomial `Ω : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ)` on
the derivatives `h, h', ..., h⁽ᵏ⁾` and shifts `h(· + c₁), ..., h(· + cₘ)` of `h : ℂ → ℂ`. -/
noncomputable def evalDelayDiffPoly {k m : ℕ}
    (Ω : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ)) (c : Fin m → ℂ)
    (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ d ∈ Ω.support, evalRatFunc (Ω.coeff d) z *
    ∏ i : Fin (k + 1) ⊕ Fin m,
      Sum.elim (fun j : Fin (k + 1) ↦ iteratedDeriv j.val h z)
        (fun l : Fin m ↦ h (z + c l)) i ^ d i

/-- Definitional unfolding of `ValueDistribution.evalDelayDiffPoly`. -/
theorem evalDelayDiffPoly_def {k m : ℕ}
    (Ω : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ)) (c : Fin m → ℂ) (h : ℂ → ℂ) (z : ℂ) :
    evalDelayDiffPoly Ω c h z =
      ∑ d ∈ Ω.support, evalRatFunc (Ω.coeff d) z *
        ∏ i : Fin (k + 1) ⊕ Fin m,
          Sum.elim (fun j : Fin (k + 1) ↦ iteratedDeriv j.val h z)
            (fun l : Fin m ↦ h (z + c l)) i ^ d i := by rfl

@[simp] theorem evalDelayDiffPoly_zero {k m : ℕ} (c : Fin m → ℂ) (h : ℂ → ℂ) (z : ℂ) :
    evalDelayDiffPoly (k := k) (0 : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ)) c h z = 0 := by
  simp [evalDelayDiffPoly]

@[simp] theorem evalDelayDiffPoly_C {k m : ℕ} (r : RatFunc ℂ) (c : Fin m → ℂ) (h : ℂ → ℂ) (z : ℂ) :
    evalDelayDiffPoly (k := k) (MvPolynomial.C r) c h z = evalRatFunc r z := by
  classical
  by_cases hr : r = 0
  · subst hr; simp
  · rw [evalDelayDiffPoly_def, MvPolynomial.support_C, ite_eq_right hr, Finset.sum_singleton]; simp

private lemma evalDelayDiffPoly_X {k m : ℕ} (i : Fin (k + 1) ⊕ Fin m) (c : Fin m → ℂ)
    (h : ℂ → ℂ) (z : ℂ) :
    evalDelayDiffPoly (k := k) (MvPolynomial.X i) c h z =
      Sum.elim (fun j : Fin (k + 1) ↦ iteratedDeriv j.val h z)
        (fun l : Fin m ↦ h (z + c l)) i := by
  rw [evalDelayDiffPoly_def, MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp only [↓reduceIte, evalRatFunc_one, one_mul]
  rw [Finset.prod_eq_single i (fun _ _ hai ↦ by simp [hai])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]
  simp

@[simp] theorem evalDelayDiffPoly_X_inl {k m : ℕ} (j : Fin (k + 1)) (c : Fin m → ℂ)
    (h : ℂ → ℂ) (z : ℂ) :
    evalDelayDiffPoly (k := k) (MvPolynomial.X (Sum.inl j)) c h z = iteratedDeriv j.val h z := by
  simpa using evalDelayDiffPoly_X (Sum.inl j) c h z

@[simp] theorem evalDelayDiffPoly_X_inr {k m : ℕ} (l : Fin m) (c : Fin m → ℂ)
    (h : ℂ → ℂ) (z : ℂ) :
    evalDelayDiffPoly (k := k) (MvPolynomial.X (Sum.inr l)) c h z = h (z + c l) := by
  simpa using evalDelayDiffPoly_X (Sum.inr l) c h z

private lemma evalDelayDiffPoly_add_eventuallyEq {k m : ℕ}
    (P Q : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ)) (c : Fin m → ℂ) (h : ℂ → ℂ) :
    evalDelayDiffPoly (P + Q) c h =ᶠ[codiscrete ℂ]
      fun z ↦ evalDelayDiffPoly P c h z + evalDelayDiffPoly Q c h z := by
  have hsub : ∀ (R : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ))
      (s : Finset (Fin (k + 1) ⊕ Fin m →₀ ℕ)), R.support ⊆ s → ∀ z,
      evalDelayDiffPoly R c h z = ∑ d ∈ s, evalRatFunc (R.coeff d) z *
        ∏ i : Fin (k + 1) ⊕ Fin m, Sum.elim (fun j : Fin (k + 1) ↦ iteratedDeriv j.val h z)
          (fun l : Fin m ↦ h (z + c l)) i ^ d i := fun R s hs z ↦ by
    rw [evalDelayDiffPoly_def]
    exact Finset.sum_subset hs fun d _ hd ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hd, evalRatFunc_zero, zero_mul]
  filter_upwards [(eventually_all_finset (P.support ∪ Q.support)).mpr fun d _ ↦
    evalRatFunc_add_eventuallyEq (P.coeff d) (Q.coeff d)] with z hz
  rw [hsub (P + Q) _ MvPolynomial.support_add, hsub P _ Finset.subset_union_left,
    hsub Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, add_apply, hz d hd, add_mul]

private lemma evalDelayDiffPoly_sub_eventuallyEq {k m : ℕ}
    (P Q : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ)) (c : Fin m → ℂ) (h : ℂ → ℂ) :
    evalDelayDiffPoly (P - Q) c h =ᶠ[codiscrete ℂ]
      fun z ↦ evalDelayDiffPoly P c h z - evalDelayDiffPoly Q c h z := by
  rw [sub_eq_add_neg]
  filter_upwards [evalDelayDiffPoly_add_eventuallyEq P (-Q) c h] with z hz
  rw [hz, show evalDelayDiffPoly (-Q) c h z = -evalDelayDiffPoly Q c h z by
    simp only [evalDelayDiffPoly_def, MvPolynomial.support_neg, AddMonoidAlgebra.coeff_neg,
      neg_apply, evalRatFunc_neg, neg_mul, Finset.sum_neg_distrib], sub_eq_add_neg]

private lemma evalDelayDiffPoly_mul_X {k m : ℕ}
    (P : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ)) (i : Fin (k + 1) ⊕ Fin m)
    (c : Fin m → ℂ) (h : ℂ → ℂ) (z : ℂ) :
    evalDelayDiffPoly (P * MvPolynomial.X i) c h z =
      evalDelayDiffPoly P c h z * evalDelayDiffPoly (MvPolynomial.X i) c h z := by
  classical
  have hsupp : (P * MvPolynomial.X i).support ⊆ P.support.image (· + Finsupp.single i 1) := by
    intro d hd; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X'] at hd
    split_ifs at hd with hi
    · exact Finset.mem_image.mpr ⟨d - Finsupp.single i 1, MvPolynomial.mem_support_iff.mpr hd,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
          (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))⟩
    · exact absurd rfl hd
  rw [evalDelayDiffPoly_def, Finset.sum_subset hsupp fun d _ hd ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hd, evalRatFunc_zero, zero_mul],
    Finset.sum_image fun _ _ _ _ heq ↦ add_right_cancel heq,
    evalDelayDiffPoly_def, Finset.sum_mul, evalDelayDiffPoly_X]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.coeff_mul_X]
  let val : Fin (k + 1) ⊕ Fin m → ℂ :=
    Sum.elim (fun j : Fin (k + 1) ↦ iteratedDeriv j.val h z) (fun l : Fin m ↦ h (z + c l))
  have hprod : ∏ a : Fin (k + 1) ⊕ Fin m,
        val a ^ ((d + Finsupp.single i (1 : ℕ) : Fin (k + 1) ⊕ Fin m →₀ ℕ) a) =
      (∏ a : Fin (k + 1) ⊕ Fin m, val a ^ d a) * val i := by
    have hrew : ∀ a, val a ^ ((d + Finsupp.single i (1 : ℕ) : Fin (k + 1) ⊕ Fin m →₀ ℕ) a) =
        val a ^ d a * if a = i then val i else 1 := fun a ↦ by
      rw [add_apply, pow_add, Finsupp.single_apply]
      by_cases hai : a = i; · subst hai; simp
      · simp [hai]
    simp_rw [hrew]; rw [Finset.prod_mul_distrib]; simp
  change evalRatFunc (P.coeff d) z *
      ∏ a, val a ^ ((d + Finsupp.single i (1 : ℕ) : Fin (k + 1) ⊕ Fin m →₀ ℕ) a) =
    evalRatFunc (P.coeff d) z * (∏ a, val a ^ d a) * val i
  rw [hprod]; ring

private lemma evalDelayDiffPoly_mul_eventuallyEq {k m : ℕ}
    (P Q : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ)) (c : Fin m → ℂ) (h : ℂ → ℂ) :
    evalDelayDiffPoly (P * Q) c h =ᶠ[codiscrete ℂ]
      fun z ↦ evalDelayDiffPoly P c h z * evalDelayDiffPoly Q c h z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hsupp : (MvPolynomial.C a * Q).support ⊆ Q.support := fun d hd ↦ by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
      exact MvPolynomial.mem_support_iff.mpr fun h0 ↦ hd (by simp [h0])
    filter_upwards [(eventually_all_finset Q.support).mpr fun d _ ↦
      evalRatFunc_mul_eventuallyEq a (Q.coeff d)] with z hz
    rw [evalDelayDiffPoly_C, evalDelayDiffPoly_def, evalDelayDiffPoly_def,
      Finset.sum_subset hsupp fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, evalRatFunc_zero, zero_mul], Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_; rw [MvPolynomial.coeff_C_mul, hz d hd]; ring
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul]
    filter_upwards [evalDelayDiffPoly_add_eventuallyEq (P₁ * Q) (P₂ * Q) c h, ih₁, ih₂,
      evalDelayDiffPoly_add_eventuallyEq P₁ P₂ c h] with z hadd h1 h2 hP
    rw [hadd, h1, h2, hP, add_mul]
  | mul_X P i ih =>
    rw [show P * MvPolynomial.X i * Q = P * Q * MvPolynomial.X i by ring]
    filter_upwards [ih] with z hz; rw [evalDelayDiffPoly_mul_X, evalDelayDiffPoly_mul_X, hz]; ring

private lemma isRationalFunction_evalDelayDiffPoly {k m : ℕ}
    (Ω : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ)) (c : Fin m → ℂ) (b : RatFunc ℂ) :
    IsRationalFunction (evalDelayDiffPoly Ω c (evalRatFunc b)) := by
  induction Ω using MvPolynomial.induction_on with
  | C a => exact (isRationalFunction_def _).mpr ⟨a, Eventually.of_forall fun z ↦ by simp⟩
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨r, hr⟩ := (isRationalFunction_def _).mp (isRationalFunction_add ih₁ ih₂)
    exact (isRationalFunction_def _).mpr
      ⟨r, (evalDelayDiffPoly_add_eventuallyEq P₁ P₂ c _).trans hr⟩
  | mul_X P i ih =>
    have hXi : IsRationalFunction (evalDelayDiffPoly (MvPolynomial.X i) c (evalRatFunc b)) := by
      cases i with
      | inl j =>
        rw [show evalDelayDiffPoly (MvPolynomial.X (Sum.inl j)) c (evalRatFunc b) =
          iteratedDeriv j.val (evalRatFunc b) from funext fun z ↦ evalDelayDiffPoly_X_inl j c _ z]
        exact isRationalFunction_iteratedDeriv_evalRatFunc b j.val
      | inr l =>
        rw [show evalDelayDiffPoly (MvPolynomial.X (Sum.inr l)) c (evalRatFunc b) =
          fun z ↦ evalRatFunc b (z + c l) from funext fun z ↦ evalDelayDiffPoly_X_inr l c _ z]
        exact isRationalFunction_evalRatFunc_shift b (c l)
    obtain ⟨r, hr⟩ := (isRationalFunction_def _).mp (isRationalFunction_mul ih hXi)
    exact (isRationalFunction_def _).mpr ⟨r, Filter.EventuallyEq.trans
      (Eventually.of_forall fun z ↦ evalDelayDiffPoly_mul_X P i c (evalRatFunc b) z) hr⟩

private lemma posLog_inv_le_of_mul_le {u v : ℂ} {B : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ‖v‖ ≤ ‖u‖ * B) : posLog ‖u⁻¹‖ ≤ posLog ‖v⁻¹‖ + posLog B := by
  have hinv : ‖u⁻¹‖ ≤ ‖v⁻¹‖ * B := by
    rw [norm_inv, norm_inv, inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div,
      div_le_div_iff₀ (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)]; linarith
  exact (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hinv).trans posLog_mul

private lemma norm_pow_add_sub_pow_le {u v : ℂ} {gM M : ℝ} (hgM : 0 ≤ gM) (hM1 : 1 ≤ M)
    (hu : ‖u‖ ≤ gM * M) (huv : ‖u + v‖ ≤ M) (hv : ‖v‖ ≤ M) (n : ℕ) :
    ‖(u + v) ^ n - v ^ n‖ ≤ gM * (n : ℝ) * M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (u + v) ^ (n + 1) - v ^ (n + 1) = u * (u + v) ^ n + v * ((u + v) ^ n - v ^ n) by ring]
    have h1 : ‖u * (u + v) ^ n‖ ≤ gM * M ^ (n + 1) := by
      rw [norm_mul, norm_pow, pow_succ']
      exact (mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) huv n) (by positivity)
        (by positivity)).trans_eq (by ring)
    have h2 : ‖v * ((u + v) ^ n - v ^ n)‖ ≤ gM * (n : ℝ) * M ^ (n + 1) := by
      rw [norm_mul, pow_succ']
      exact (mul_le_mul hv ih (norm_nonneg _) (by linarith)).trans_eq (by ring)
    have := (norm_add_le _ _).trans (add_le_add h1 h2); push_cast; linarith

private lemma norm_prod_sub_prod_le {σ : Type*} (s : Finset σ) {A B : σ → ℂ} {d : σ → ℕ}
    {gM M : ℝ} (hM : 0 ≤ M) (hA : ∀ i ∈ s, ‖A i‖ ≤ M ^ d i) (hB : ∀ i ∈ s, ‖B i‖ ≤ M ^ d i)
    (hAB : ∀ i ∈ s, ‖A i - B i‖ ≤ gM * (d i : ℝ) * M ^ d i) :
    ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ ≤ gM * (∑ i ∈ s, (d i : ℝ)) * M ^ (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      pow_add, show A a * ∏ i ∈ t, A i - B a * ∏ i ∈ t, B i =
        (A a - B a) * ∏ i ∈ t, A i + B a * (∏ i ∈ t, A i - ∏ i ∈ t, B i) by ring]
    have hprodA : ‖∏ i ∈ t, A i‖ ≤ M ^ (∑ i ∈ t, d i) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      gcongr with i hi; exact hA i (Finset.mem_insert_of_mem hi)
    have h1 : ‖(A a - B a) * ∏ i ∈ t, A i‖ ≤
        gM * (d a : ℝ) * (M ^ d a * M ^ (∑ i ∈ t, d i)) := by
      rw [norm_mul]
      exact (mul_le_mul (hAB a (Finset.mem_insert_self a t)) hprodA (norm_nonneg _)
        ((norm_nonneg _).trans (hAB a (Finset.mem_insert_self a t)))).trans_eq (by ring)
    have h2 : ‖B a * (∏ i ∈ t, A i - ∏ i ∈ t, B i)‖ ≤
        gM * (∑ i ∈ t, (d i : ℝ)) * (M ^ d a * M ^ (∑ i ∈ t, d i)) := by
      rw [norm_mul]
      exact (mul_le_mul (hB a (Finset.mem_insert_self a t))
        (ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hB i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hAB i (Finset.mem_insert_of_mem hi)))
        (norm_nonneg _) (pow_nonneg hM _)).trans_eq (by ring)
    linarith [norm_add_le ((A a - B a) * ∏ i ∈ t, A i) (B a * (∏ i ∈ t, A i - ∏ i ∈ t, B i))]

private lemma exists_evalDelayDiffPoly_sub_bound {k m : ℕ} {f : ℂ → ℂ}
    (hf : IsTranscendental f) (hsub : IsSubnormal f) (c : Fin m → ℂ) (b : RatFunc ℂ)
    (Ω : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ)) :
    let g := fun z ↦ f z - evalRatFunc b z
    ∃ (B : ℂ → ℝ) (F : ℂ → ℝ), HasSmallCircleAverage g F ∧
      (∀ z : ℂ, 0 ≤ B z ∧ posLog (B z) ≤ F z) ∧
      ∀ᶠ z in codiscrete ℂ, ‖g z‖ < 1 →
        ‖evalDelayDiffPoly Ω c f z - evalDelayDiffPoly Ω c (evalRatFunc b) z‖ ≤ ‖g z‖ * B z := by
  intro g
  have hg := isTranscendental_sub_evalRatFunc hf b
  have hg_sub := isSubnormal_sub_evalRatFunc hf hsub b
  let u : Fin (k + 1) ⊕ Fin m → ℂ → ℂ :=
    Sum.elim (fun j z ↦ iteratedDeriv j.val g z) (fun l z ↦ g (z + c l))
  let v : Fin (k + 1) ⊕ Fin m → ℂ → ℂ :=
    Sum.elim (fun j z ↦ iteratedDeriv j.val (evalRatFunc b) z) (fun l z ↦ evalRatFunc b (z + c l))
  let M : ℂ → ℝ := fun z ↦ 1 + ∑ i : Fin (k + 1) ⊕ Fin m, (‖u i z / g z‖ + ‖v i z‖)
  let deg (d : Fin (k + 1) ⊕ Fin m →₀ ℕ) : ℕ := ∑ i : Fin (k + 1) ⊕ Fin m, d i
  let B : ℂ → ℝ := fun z ↦
    ∑ d ∈ Ω.support, ‖evalRatFunc (Ω.coeff d) z‖ * (deg d : ℝ) * M z ^ deg d
  let FM : ℂ → ℝ := fun z ↦ log 2 + log (Fintype.card (Fin (k + 1) ⊕ Fin m) : ℝ) +
    ∑ i : Fin (k + 1) ⊕ Fin m, (log 2 + posLog ‖u i z / g z‖ + posLog ‖v i z‖)
  have hFM : HasSmallCircleAverage g FM := by
    have hcard1 : (1 : ℝ) ≤ Fintype.card (Fin (k + 1) ⊕ Fin m) := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast (show 1 ≤ k + 1 + m by omega)
    refine hasSmallCircleAverage_add
      (hasSmallCircleAverage_const hg (add_nonneg (log_nonneg one_le_two) (log_nonneg hcard1)))
      (hasSmallCircleAverage_sum hg Finset.univ fun i _ ↦ hasSmallCircleAverage_add
        (hasSmallCircleAverage_add (hasSmallCircleAverage_const hg (log_nonneg one_le_two)) ?_) ?_)
    · rcases i with j | l
      · exact hasSmallCircleAverage_posLog_norm
          ((meromorphic_iteratedDeriv' hg.meromorphic j.val).div hg.meromorphic)
          (proximity_iteratedDeriv_div_isSmallError hg j.val)
      · exact hasSmallCircleAverage_posLog_norm
          ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hg.meromorphic).div
            hg.meromorphic) (proximity_shift_div_isSmallError hg hg_sub (c l))
    · rcases i with j | l
      · exact hasSmallCircleAverage_posLog_norm
          (meromorphic_iteratedDeriv' (meromorphic_evalRatFunc b) j.val)
          (proximity_isSmallError_of_isRationalFunction hg
            (isRationalFunction_iteratedDeriv_evalRatFunc b j.val))
      · exact hasSmallCircleAverage_posLog_norm
          (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr
            (meromorphic_evalRatFunc b))
          (proximity_isSmallError_of_isRationalFunction hg
            (isRationalFunction_evalRatFunc_shift b (c l)))
  have hM_pl : ∀ z : ℂ, posLog (M z) ≤ FM z := fun z ↦ by
    have h1 := posLog_add (x := (1 : ℝ))
      (y := ∑ i : Fin (k + 1) ⊕ Fin m, (‖u i z / g z‖ + ‖v i z‖))
    have hs := posLog_sum (Finset.univ : Finset (Fin (k + 1) ⊕ Fin m))
      (fun i ↦ ‖u i z / g z‖ + ‖v i z‖)
    rw [Finset.card_univ] at hs
    have h2 := hs.trans (add_le_add_right (Finset.sum_le_sum fun i _ ↦ posLog_add) _)
    simp only [posLog_one, add_zero] at h1; dsimp only [M, FM]; linarith
  let F : ℂ → ℝ := fun z ↦ max (log (Ω.support.card : ℝ)) 0 +
    ∑ d ∈ Ω.support, (posLog ‖evalRatFunc (Ω.coeff d) z‖ + posLog (deg d : ℝ) + (deg d : ℝ) * FM z)
  have hF : HasSmallCircleAverage g F :=
    hasSmallCircleAverage_add (hasSmallCircleAverage_const hg (le_max_right _ _))
      (hasSmallCircleAverage_sum hg Ω.support fun d _ ↦ hasSmallCircleAverage_add
        (hasSmallCircleAverage_add (hasSmallCircleAverage_posLog_evalRatFunc hg (Ω.coeff d))
          (hasSmallCircleAverage_const hg posLog_nonneg))
        (hasSmallCircleAverage_const_mul (Nat.cast_nonneg _) hFM))
  refine ⟨B, F, hF, fun z ↦ ⟨Finset.sum_nonneg fun d _ ↦ by
      have hM0 : 0 ≤ M z := add_nonneg zero_le_one
        (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
      positivity, ?_⟩, ?_⟩
  · have h1 := posLog_sum Ω.support fun d ↦ ‖evalRatFunc (Ω.coeff d) z‖ * (deg d : ℝ) * M z ^ deg d
    have h2 : ∑ d ∈ Ω.support, posLog (‖evalRatFunc (Ω.coeff d) z‖ * (deg d : ℝ) * M z ^ deg d) ≤
        ∑ d ∈ Ω.support, (posLog ‖evalRatFunc (Ω.coeff d) z‖ + posLog (deg d : ℝ) +
          (deg d : ℝ) * FM z) := Finset.sum_le_sum fun d _ ↦ by
      linarith [posLog_mul (x := ‖evalRatFunc (Ω.coeff d) z‖ * (deg d : ℝ)) (y := M z ^ deg d),
        posLog_mul (x := ‖evalRatFunc (Ω.coeff d) z‖) (y := (deg d : ℝ)),
        posLog_pow (x := M z) (n := deg d),
        mul_le_mul_of_nonneg_left (hM_pl z) (Nat.cast_nonneg (deg d))]
    dsimp only [B, F]; linarith [le_max_left (log (Ω.support.card : ℝ)) 0]
  · filter_upwards [hg.meromorphic.meromorphicOn.analyticAt_mem_codiscreteWithin,
      (meromorphic_evalRatFunc b).meromorphicOn.analyticAt_mem_codiscreteWithin,
      eventually_ne_zero_codiscrete_of_transcendental hg] with z hgz_an hbz_an hgz0 hlt
    have hM1 : 1 ≤ M z := le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsub_eq : evalDelayDiffPoly Ω c f z - evalDelayDiffPoly Ω c (evalRatFunc b) z =
        ∑ d ∈ Ω.support, evalRatFunc (Ω.coeff d) z *
          (∏ i : Fin (k + 1) ⊕ Fin m, (u i z + v i z) ^ d i -
            ∏ i : Fin (k + 1) ⊕ Fin m, v i z ^ d i) := by
      rw [evalDelayDiffPoly_def, evalDelayDiffPoly_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [← mul_sub]; congr 2
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rcases i with j | l
        · simp only [Sum.elim_inl, u, v]
          rw [show f = fun w ↦ g w + evalRatFunc b w from funext fun w ↦ by simp [g],
            iteratedDeriv_fun_add (hgz_an.contDiffAt.of_le le_top) (hbz_an.contDiffAt.of_le le_top)]
        · simp [u, v, g]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_; cases i <;> rfl
    rw [hsub_eq]; refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_; rw [norm_mul]
    have hterm : ∀ i : Fin (k + 1) ⊕ Fin m,
        ‖u i z‖ ≤ ‖g z‖ * M z ∧ ‖u i z + v i z‖ ≤ M z ∧ ‖v i z‖ ≤ M z := fun i ↦ by
      have hsingle : ‖u i z / g z‖ + ‖v i z‖ ≤ M z := by
        have := Finset.single_le_sum (f := fun j : Fin (k + 1) ⊕ Fin m ↦ ‖u j z / g z‖ + ‖v j z‖)
          (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
        dsimp only [M]; linarith
      have hu_eq : ‖u i z‖ = ‖g z‖ * ‖u i z / g z‖ := by
        rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hgz0)]
      have hu_le : ‖u i z‖ ≤ ‖u i z / g z‖ := by
        rw [hu_eq]; exact mul_le_of_le_one_left (norm_nonneg _) hlt.le
      refine ⟨?_, (norm_add_le _ _).trans (by linarith), by linarith [norm_nonneg (u i z / g z)]⟩
      rw [hu_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (v i z)]) (norm_nonneg _)
    have hprod := norm_prod_sub_prod_le (Finset.univ : Finset (Fin (k + 1) ⊕ Fin m))
      (A := fun i ↦ (u i z + v i z) ^ d i) (B := fun i ↦ v i z ^ d i) (d := fun i ↦ d i)
      (gM := ‖g z‖) (M := M z) (zero_le_one.trans hM1)
      (fun i _ ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hterm i).2.1 _)
      (fun i _ ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hterm i).2.2 _)
      (fun i _ ↦ norm_pow_add_sub_pow_le (norm_nonneg _) hM1 (hterm i).1 (hterm i).2.1
        (hterm i).2.2 (d i))
    rw [show (∑ i : Fin (k + 1) ⊕ Fin m, (d i : ℝ)) = (deg d : ℝ) by
      dsimp only [deg]; push_cast; rfl] at hprod
    exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (by ring)

/-- **Mohon'ko--Halburd--Korhonen--Nie Zero-Deficiency Theorem (delay-differential polynomial
equations)**: if a transcendental subnormal meromorphic function `f` satisfies a polynomial
delay-differential equation `evalDelayDiffPoly Ω c f = 0` codiscretely and a rational function `b`
is not a solution, then `m(r, 1 / (f - evalRatFunc b)) = S(r, f)`. -/
theorem proximity_sub_evalRatFunc_inv_isSmallError_of_delayDiffPoly {k m : ℕ} {f : ℂ → ℂ}
    (hf : IsTranscendental f) (hsub : IsSubnormal f) (c : Fin m → ℂ) (b : RatFunc ℂ)
    (Ω : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ))
    (heq : evalDelayDiffPoly Ω c f =ᶠ[codiscrete ℂ] 0)
    (hb_ne : ¬ (evalDelayDiffPoly Ω c (evalRatFunc b) =ᶠ[codiscrete ℂ] 0)) :
    IsSmallError f (proximity (fun z ↦ (f z - evalRatFunc b z)⁻¹) ⊤) := by
  have hg := isTranscendental_sub_evalRatFunc hf b
  obtain ⟨Φ, hΦeq⟩ := (isRationalFunction_def _).mp (isRationalFunction_evalDelayDiffPoly Ω c b)
  have hΦ0 : Φ ≠ 0 := fun h0 ↦ hb_ne <| by subst h0; filter_upwards [hΦeq] with z hz; simpa using hz
  obtain ⟨B, F, hF, hB_le, hdiff⟩ := exists_evalDelayDiffPoly_sub_bound hf hsub c b Ω
  rw [← isSmallError_sub_evalRatFunc_iff hf b]
  refine proximity_inv_isSmallError_of_hasSmallCircleAverage hg
    (hasSmallCircleAverage_add (hasSmallCircleAverage_posLog_evalRatFunc_inv hg Φ) hF) ?_
  filter_upwards [heq, hΦeq, evalRatFunc_ne_zero_codiscrete hΦ0,
    eventually_ne_zero_codiscrete_of_transcendental hg, hdiff] with z hΩf hΦz hΦnz hgz0 hbd hlt
  have hΦ_le : ‖evalRatFunc Φ z‖ ≤ ‖f z - evalRatFunc b z‖ * B z := by
    have h1 := hbd hlt; rwa [hΩf, Pi.zero_apply, zero_sub, norm_neg, hΦz] at h1
  linarith [posLog_inv_le_of_mul_le hgz0 hΦnz hΦ_le, (hB_le z).2]

/-- Counting-function consequence of `proximity_sub_evalRatFunc_inv_isSmallError_of_delayDiffPoly`:
`N(r, 1 / (f - evalRatFunc b)) - T(r, f) = S(r, f)`. -/
theorem logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_delayDiffPoly {k m : ℕ} {f : ℂ → ℂ}
    (hf : IsTranscendental f) (hsub : IsSubnormal f) (c : Fin m → ℂ) (b : RatFunc ℂ)
    (Ω : MvPolynomial (Fin (k + 1) ⊕ Fin m) (RatFunc ℂ))
    (heq : evalDelayDiffPoly Ω c f =ᶠ[codiscrete ℂ] 0)
    (hb_ne : ¬ (evalDelayDiffPoly Ω c (evalRatFunc b) =ᶠ[codiscrete ℂ] 0)) :
    IsSmallError f
      (fun r ↦ logCounting (fun z ↦ f z - evalRatFunc b z) 0 r - characteristic f ⊤ r) :=
  logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_proximity hf b
    (proximity_sub_evalRatFunc_inv_isSmallError_of_delayDiffPoly hf hsub c b Ω heq hb_ne)

private lemma evalDelayDiffPoly_rename_castLE_eventuallyEq {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) (RatFunc ℂ)) (c : Fin m → ℂ) (h : ℂ → ℂ) :
    evalDelayDiffPoly (k := 3)
      (MvPolynomial.rename (Sum.map (Fin.castLE (by decide : 1 ≤ 4)) id) P) c h
      =ᶠ[codiscrete ℂ] evalDelayDiffPoly (k := 0) P c h := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.rename_C]; filter_upwards with z; simp
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add]
    filter_upwards [evalDelayDiffPoly_add_eventuallyEq _ _ c h,
      evalDelayDiffPoly_add_eventuallyEq P₁ P₂ c h, ih₁, ih₂] with z h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  | mul_X P i ih =>
    rw [map_mul, MvPolynomial.rename_X]
    filter_upwards [ih] with z hz
    rw [evalDelayDiffPoly_mul_X, evalDelayDiffPoly_mul_X, hz]
    rcases i with j | l; · fin_cases j; simp
    · simp

/-- **Mohon'ko--Halburd--Korhonen--Nie Zero-Deficiency Theorem (general delay-Schwarzian
equations)**: if a transcendental subnormal meromorphic function `f` satisfies
`S(f)(z) * Q(z, f(z), f(z + c₁), ..., f(z + cₘ)) = P(z, f(z), f(z + c₁), ..., f(z + cₘ))`
codiscretely, and for a rational function `b` either `Q(b) = 0` while `P(b) ≠ 0`, or `b` is
non-constant and `S(b) * Q(b) - P(b) ≠ 0`, then `m(r, 1 / (f - evalRatFunc b)) = S(r, f)`. -/
theorem proximity_sub_evalRatFunc_inv_isSmallError_of_general_delay_eq {m : ℕ} {f : ℂ → ℂ}
    (hf : IsTranscendental f) (hsub : IsSubnormal f) (c : Fin m → ℂ) (b : RatFunc ℂ)
    (P Q : MvPolynomial (Fin 1 ⊕ Fin m) (RatFunc ℂ))
    (heq : (fun z ↦ TauCeti.schwarzian f z * evalDelayDiffPoly (k := 0) Q c f z)
      =ᶠ[codiscrete ℂ] evalDelayDiffPoly (k := 0) P c f)
    (hcase :
      (evalDelayDiffPoly (k := 0) Q c (evalRatFunc b) =ᶠ[codiscrete ℂ] 0 ∧
        ¬ (evalDelayDiffPoly (k := 0) P c (evalRatFunc b) =ᶠ[codiscrete ℂ] 0)) ∨
      (¬ IsConstRatFunc b ∧
        ¬ ((fun z ↦ TauCeti.schwarzian (evalRatFunc b) z *
              evalDelayDiffPoly (k := 0) Q c (evalRatFunc b) z -
            evalDelayDiffPoly (k := 0) P c (evalRatFunc b) z) =ᶠ[codiscrete ℂ] 0))) :
    IsSmallError f (proximity (fun z ↦ (f z - evalRatFunc b z)⁻¹) ⊤) := by
  rcases hcase with ⟨hQb, hPb⟩ | ⟨hb_nc, hSb_ne⟩
  · have hg := isTranscendental_sub_evalRatFunc hf b
    obtain ⟨Φ, hΦeq⟩ := (isRationalFunction_def _).mp (isRationalFunction_evalDelayDiffPoly P c b)
    have hΦ0 : Φ ≠ 0 := fun h0 ↦ hPb <| by subst h0; filter_upwards [hΦeq] with z hz; simpa using hz
    obtain ⟨BQ, FQ, hFQ, hBQ_le, hdiffQ⟩ := exists_evalDelayDiffPoly_sub_bound hf hsub c b Q
    obtain ⟨BP, FP, hFP, hBP_le, hdiffP⟩ := exists_evalDelayDiffPoly_sub_bound hf hsub c b P
    rw [← isSmallError_sub_evalRatFunc_iff hf b]
    refine proximity_inv_isSmallError_of_hasSmallCircleAverage hg
      (hasSmallCircleAverage_add (hasSmallCircleAverage_add (hasSmallCircleAverage_add
        (hasSmallCircleAverage_posLog_evalRatFunc_inv hg Φ)
        (hasSmallCircleAverage_const hg (log_nonneg one_le_two)))
        (hasSmallCircleAverage_add (hasSmallCircleAverage_posLog_norm hf.meromorphic.schwarzian
          ((isSmallError_sub_evalRatFunc_iff hf b _).mpr
            ((show PaperLib.Complex.schwarzian f = TauCeti.schwarzian f from
              funext fun z ↦ by rw [PaperLib.Complex.schwarzian_apply, TauCeti.schwarzian_def]) ▸
              proximity_schwarzian_isSmallError hf)))
          hFQ)) hFP) ?_
    filter_upwards [heq, hQb, hΦeq, evalRatFunc_ne_zero_codiscrete hΦ0,
      eventually_ne_zero_codiscrete_of_transcendental hg, hdiffQ, hdiffP] with
      z hfz hQbz hΦz hΦnz hgz0 hbdQ hbdP hlt
    have hΦ_le : ‖evalRatFunc Φ z‖ ≤
        ‖f z - evalRatFunc b z‖ * (‖TauCeti.schwarzian f z‖ * BQ z + BP z) := by
      rw [show evalRatFunc Φ z = TauCeti.schwarzian f z *
          (evalDelayDiffPoly (k := 0) Q c f z - evalDelayDiffPoly (k := 0) Q c (evalRatFunc b) z) -
        (evalDelayDiffPoly (k := 0) P c f z - evalDelayDiffPoly (k := 0) P c (evalRatFunc b) z) by
          rw [hQbz, Pi.zero_apply, sub_zero, hfz, hΦz]; ring]
      have h1 := norm_sub_le (TauCeti.schwarzian f z * (evalDelayDiffPoly (k := 0) Q c f z -
        evalDelayDiffPoly (k := 0) Q c (evalRatFunc b) z))
        (evalDelayDiffPoly (k := 0) P c f z - evalDelayDiffPoly (k := 0) P c (evalRatFunc b) z)
      rw [norm_mul] at h1
      linarith [mul_le_mul_of_nonneg_left (hbdQ hlt) (norm_nonneg (TauCeti.schwarzian f z)),
        hbdP hlt]
    linarith [posLog_inv_le_of_mul_le hgz0 hΦnz hΦ_le,
      posLog_add (x := ‖TauCeti.schwarzian f z‖ * BQ z) (y := BP z),
      posLog_mul (x := ‖TauCeti.schwarzian f z‖) (y := BQ z), (hBQ_le z).2, (hBP_le z).2]
  · let emb : Fin 1 ⊕ Fin m → Fin 4 ⊕ Fin m := Sum.map (Fin.castLE (by decide : 1 ≤ 4)) id
    let P' := MvPolynomial.rename emb P; let Q' := MvPolynomial.rename emb Q
    let X₁ : MvPolynomial (Fin 4 ⊕ Fin m) (RatFunc ℂ) := MvPolynomial.X (Sum.inl 1)
    let X₂ : MvPolynomial (Fin 4 ⊕ Fin m) (RatFunc ℂ) := MvPolynomial.X (Sum.inl 2)
    let X₃ : MvPolynomial (Fin 4 ⊕ Fin m) (RatFunc ℂ) := MvPolynomial.X (Sum.inl 3)
    let Ω : MvPolynomial (Fin 4 ⊕ Fin m) (RatFunc ℂ) :=
      (MvPolynomial.C (RatFunc.C 2) * Q' * X₃ * X₁ - MvPolynomial.C (RatFunc.C 3) * Q' * X₂ * X₂) -
        MvPolynomial.C (RatFunc.C 2) * P' * X₁ * X₁
    have heval_Ω : ∀ h : ℂ → ℂ, evalDelayDiffPoly Ω c h =ᶠ[codiscrete ℂ] fun z ↦
        (2 * iteratedDeriv 3 h z * deriv h z - 3 * iteratedDeriv 2 h z ^ 2) *
          evalDelayDiffPoly (k := 0) Q c h z -
        2 * deriv h z ^ 2 * evalDelayDiffPoly (k := 0) P c h z := fun h ↦ by
      filter_upwards [evalDelayDiffPoly_sub_eventuallyEq _ _ c h,
        evalDelayDiffPoly_sub_eventuallyEq (MvPolynomial.C (RatFunc.C 2) * Q' * X₃ * X₁)
          (MvPolynomial.C (RatFunc.C 3) * Q' * X₂ * X₂) c h,
        evalDelayDiffPoly_mul_eventuallyEq (MvPolynomial.C (RatFunc.C 2)) Q' c h,
        evalDelayDiffPoly_mul_eventuallyEq (MvPolynomial.C (RatFunc.C 3)) Q' c h,
        evalDelayDiffPoly_mul_eventuallyEq (MvPolynomial.C (RatFunc.C 2)) P' c h,
        evalDelayDiffPoly_rename_castLE_eventuallyEq P c h,
        evalDelayDiffPoly_rename_castLE_eventuallyEq Q c h] with z h1 h2 h3 h4 h5 hP' hQ'
      dsimp only [Ω]; rw [h1, h2, evalDelayDiffPoly_mul_X, evalDelayDiffPoly_mul_X,
        evalDelayDiffPoly_mul_X, evalDelayDiffPoly_mul_X, evalDelayDiffPoly_mul_X,
        evalDelayDiffPoly_mul_X, h3, h4, h5, hP', hQ']
      simp only [evalDelayDiffPoly_C, evalRatFunc_C, evalDelayDiffPoly_X_inl]
      change 2 * evalDelayDiffPoly Q c h z * iteratedDeriv 3 h z * iteratedDeriv 1 h z -
          3 * evalDelayDiffPoly Q c h z * iteratedDeriv 2 h z * iteratedDeriv 2 h z -
        2 * evalDelayDiffPoly P c h z * iteratedDeriv 1 h z * iteratedDeriv 1 h z = _
      rw [iteratedDeriv_one]; ring
    have hclear : ∀ (h : ℂ → ℂ) (z : ℂ), deriv h z ≠ 0 →
        (2 * iteratedDeriv 3 h z * deriv h z - 3 * iteratedDeriv 2 h z ^ 2) *
          evalDelayDiffPoly (k := 0) Q c h z -
        2 * deriv h z ^ 2 * evalDelayDiffPoly (k := 0) P c h z =
        2 * deriv h z ^ 2 * (TauCeti.schwarzian h z * evalDelayDiffPoly (k := 0) Q c h z -
          evalDelayDiffPoly (k := 0) P c h z) := fun h z hdz ↦ by
      rw [TauCeti.schwarzian_def]; field_simp [mul_ne_zero two_ne_zero (pow_ne_zero 2 hdz)]
    have hΩf : evalDelayDiffPoly Ω c f =ᶠ[codiscrete ℂ] 0 := by
      filter_upwards [heval_Ω f, heq, eventually_deriv_ne_zero_codiscrete_of_transcendental hf]
        with z hz hfz hdz
      rw [hz, hclear f z hdz, hfz, sub_self, mul_zero]; rfl
    have hΩb_ne : ¬ (evalDelayDiffPoly Ω c (evalRatFunc b) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
      hSb_ne <| by
        filter_upwards [heval_Ω (evalRatFunc b), h0,
          eventually_notMem_finite_codiscrete (finite_deriv_evalRatFunc_zeros_of_not_const hb_nc)]
          with z hz h0z hdz
        rw [hz, hclear (evalRatFunc b) z hdz] at h0z
        exact (mul_eq_zero.mp h0z).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hdz))
    exact proximity_sub_evalRatFunc_inv_isSmallError_of_delayDiffPoly hf hsub c b Ω hΩf hΩb_ne

/-- Counting-function consequence of
`proximity_sub_evalRatFunc_inv_isSmallError_of_general_delay_eq`. -/
theorem logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_general_delay_eq {m : ℕ} {f : ℂ → ℂ}
    (hf : IsTranscendental f) (hsub : IsSubnormal f) (c : Fin m → ℂ) (b : RatFunc ℂ)
    (P Q : MvPolynomial (Fin 1 ⊕ Fin m) (RatFunc ℂ))
    (heq : (fun z ↦ TauCeti.schwarzian f z * evalDelayDiffPoly (k := 0) Q c f z)
      =ᶠ[codiscrete ℂ] evalDelayDiffPoly (k := 0) P c f)
    (hcase :
      (evalDelayDiffPoly (k := 0) Q c (evalRatFunc b) =ᶠ[codiscrete ℂ] 0 ∧
        ¬ (evalDelayDiffPoly (k := 0) P c (evalRatFunc b) =ᶠ[codiscrete ℂ] 0)) ∨
      (¬ IsConstRatFunc b ∧
        ¬ ((fun z ↦ TauCeti.schwarzian (evalRatFunc b) z *
              evalDelayDiffPoly (k := 0) Q c (evalRatFunc b) z -
            evalDelayDiffPoly (k := 0) P c (evalRatFunc b) z) =ᶠ[codiscrete ℂ] 0))) :
    IsSmallError f
      (fun r ↦ logCounting (fun z ↦ f z - evalRatFunc b z) 0 r - characteristic f ⊤ r) :=
  logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_proximity hf b
    (proximity_sub_evalRatFunc_inv_isSmallError_of_general_delay_eq hf hsub c b P Q heq hcase)

/-! ### Section 5: Univariate Delay-Schwarzian Root Mohon'ko Theorems -/

private noncomputable def ofRatPoly {m : ℕ} (H : Polynomial (RatFunc ℂ)) :
    MvPolynomial (Fin 1 ⊕ Fin m) (RatFunc ℂ) :=
  H.eval₂ MvPolynomial.C (MvPolynomial.X (Sum.inl 0))

private lemma evalDelayDiffPoly_ofRatPoly {m : ℕ} (H : Polynomial (RatFunc ℂ))
    (c : Fin m → ℂ) (h : ℂ → ℂ) :
    evalDelayDiffPoly (k := 0) (ofRatPoly H) c h =ᶠ[codiscrete ℂ] evalRatPoly H h := by
  induction H using Polynomial.induction_on with
  | C r => filter_upwards with z; simp [ofRatPoly]
  | add p q ihp ihq =>
    rw [show ofRatPoly (m := m) (p + q) = ofRatPoly p + ofRatPoly q from Polynomial.eval₂_add _ _]
    filter_upwards [evalDelayDiffPoly_add_eventuallyEq (ofRatPoly p) (ofRatPoly q) c h,
      evalRatPoly_add_eventuallyEq p q h, ihp, ihq] with z h1 h2 h3 h4; rw [h1, h2, h3, h4]
  | monomial n r ih =>
    rw [show Polynomial.C r * Polynomial.X ^ (n + 1) =
        (Polynomial.C r * Polynomial.X ^ n) * Polynomial.X by ring,
      show ofRatPoly (m := m) ((Polynomial.C r * Polynomial.X ^ n) * Polynomial.X) =
        ofRatPoly (Polynomial.C r * Polynomial.X ^ n) * MvPolynomial.X (Sum.inl 0) by
          simp [ofRatPoly, Polynomial.eval₂_mul]]
    filter_upwards [evalRatPoly_mul_eventuallyEq (Polynomial.C r * Polynomial.X ^ n)
      Polynomial.X h, ih] with z hmul h1
    rw [evalDelayDiffPoly_mul_X, h1, hmul, evalDelayDiffPoly_X_inl, Fin.val_zero,
      iteratedDeriv_zero, evalRatPoly_X]

private lemma evalRatPoly_evalRatFunc_eventuallyEq (H : Polynomial (RatFunc ℂ)) (b : RatFunc ℂ) :
    evalRatPoly H (evalRatFunc b) =ᶠ[codiscrete ℂ] evalRatFunc (H.eval b) := by
  induction H using Polynomial.induction_on with
  | C r => filter_upwards with z; simp
  | add p q ihp ihq =>
    rw [Polynomial.eval_add]
    filter_upwards [evalRatPoly_add_eventuallyEq p q (evalRatFunc b),
      evalRatFunc_add_eventuallyEq (p.eval b) (q.eval b), ihp, ihq] with z h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  | monomial n r ih =>
    rw [show Polynomial.C r * Polynomial.X ^ (n + 1) =
      (Polynomial.C r * Polynomial.X ^ n) * Polynomial.X by ring,
      Polynomial.eval_mul, Polynomial.eval_X]
    filter_upwards [evalRatPoly_mul_eventuallyEq (Polynomial.C r * Polynomial.X ^ n)
      Polynomial.X (evalRatFunc b),
      evalRatFunc_mul_eventuallyEq ((Polynomial.C r * Polynomial.X ^ n).eval b) b, ih]
      with z h1 h2 h3; rw [h1, h2, h3, evalRatPoly_X]

/-- **Delay-Schwarzian root Mohon'ko theorem**: if a transcendental subnormal meromorphic function
`f` satisfies `(f(z + 1) * f(z - 1) + a(z) * S(f)(z)) * Q(z, f(z)) = P(z, f(z))` codiscretely,
and `b : RatFunc ℂ` satisfies `Q.eval b = 0` and `P.eval b ≠ 0`, then
`m(r, 1 / (f - evalRatFunc b)) = S(r, f)`. -/
theorem proximity_sub_evalRatFunc_inv_isSmallError_of_delaySchwarzian {f : ℂ → ℂ}
    (hf : IsTranscendental f) (hsub : IsSubnormal f) (a b : RatFunc ℂ)
    (P Q : Polynomial (RatFunc ℂ)) (hQb : Q.eval b = 0) (hPb : P.eval b ≠ 0)
    (heq : (fun z ↦ (f (z + 1) * f (z - 1) + evalRatFunc a z * TauCeti.schwarzian f z) *
        evalRatPoly Q f z) =ᶠ[codiscrete ℂ] evalRatPoly P f) :
    IsSmallError f (proximity (fun z ↦ (f z - evalRatFunc b z)⁻¹) ⊤) := by
  let c : Fin 2 → ℂ := ![1, -1]
  let Q' : MvPolynomial (Fin 1 ⊕ Fin 2) (RatFunc ℂ) := MvPolynomial.C a * ofRatPoly Q
  let P' : MvPolynomial (Fin 1 ⊕ Fin 2) (RatFunc ℂ) :=
    ofRatPoly P - ofRatPoly Q * MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1)
  have hQ'_eval : ∀ h : ℂ → ℂ, evalDelayDiffPoly (k := 0) Q' c h =ᶠ[codiscrete ℂ]
      fun z ↦ evalRatFunc a z * evalRatPoly Q h z := fun h ↦ by
    filter_upwards [evalDelayDiffPoly_mul_eventuallyEq (MvPolynomial.C a) (ofRatPoly Q) c h,
      evalDelayDiffPoly_ofRatPoly Q c h] with z hm hQ; rw [hm, evalDelayDiffPoly_C, hQ]
  have hP'_eval : ∀ h : ℂ → ℂ, evalDelayDiffPoly (k := 0) P' c h =ᶠ[codiscrete ℂ]
      fun z ↦ evalRatPoly P h z - evalRatPoly Q h z * h (z + 1) * h (z - 1) := fun h ↦ by
    filter_upwards [evalDelayDiffPoly_sub_eventuallyEq (ofRatPoly P)
        (ofRatPoly Q * MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1)) c h,
      evalDelayDiffPoly_ofRatPoly P c h, evalDelayDiffPoly_ofRatPoly Q c h] with z hs hP hQ
    rw [hs, evalDelayDiffPoly_mul_X, evalDelayDiffPoly_mul_X, evalDelayDiffPoly_X_inr,
      evalDelayDiffPoly_X_inr, hP, hQ]; simp [c, sub_eq_add_neg]
  refine proximity_sub_evalRatFunc_inv_isSmallError_of_general_delay_eq hf hsub c b P' Q' ?_
    (Or.inl ⟨?_, ?_⟩)
  · filter_upwards [heq, hQ'_eval f, hP'_eval f] with z hfz hQ hP
    rw [hQ, hP]; linear_combination hfz
  · filter_upwards [hQ'_eval (evalRatFunc b), evalRatPoly_evalRatFunc_eventuallyEq Q b]
      with z hQ hQb'; rw [hQ, hQb', hQb, evalRatFunc_zero, mul_zero]; rfl
  · intro h0; exact hPb <| evalRatFunc_injective_codiscrete <| by
      filter_upwards [h0, hP'_eval (evalRatFunc b), evalRatPoly_evalRatFunc_eventuallyEq P b,
        evalRatPoly_evalRatFunc_eventuallyEq Q b] with z hz hP hPb' hQb'
      rw [hP, hPb', hQb', hQb, evalRatFunc_zero, zero_mul, zero_mul, sub_zero] at hz
      simpa using hz

/-- Counting-function form of `proximity_sub_evalRatFunc_inv_isSmallError_of_delaySchwarzian`:
`N(r, 1 / (f - evalRatFunc b)) - T(r, f) = S(r, f)`. -/
theorem logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_delaySchwarzian
    {f : ℂ → ℂ} (hf : IsTranscendental f) (hsub : IsSubnormal f) (a b : RatFunc ℂ)
    (P Q : Polynomial (RatFunc ℂ)) (hQb : Q.eval b = 0) (hPb : P.eval b ≠ 0)
    (heq : (fun z ↦ (f (z + 1) * f (z - 1) + evalRatFunc a z * TauCeti.schwarzian f z) *
        evalRatPoly Q f z) =ᶠ[codiscrete ℂ] evalRatPoly P f) :
    IsSmallError f
      (fun r ↦ logCounting (fun z ↦ f z - evalRatFunc b z) 0 r - characteristic f ⊤ r) :=
  logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_proximity hf b
    (proximity_sub_evalRatFunc_inv_isSmallError_of_delaySchwarzian hf hsub a b P Q hQb hPb heq)

/-- Quotient form of the delay-Schwarzian root Mohon'ko theorem for coprime `P, Q` with `Q ≠ 0`
and `Q.eval b = 0`: `N(r, 1 / (f - evalRatFunc b)) - T(r, f) = S(r, f)`. -/
theorem logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_delaySchwarzian_div
    {f : ℂ → ℂ} (hf : IsTranscendental f) (hsub : IsSubnormal f) (a b : RatFunc ℂ)
    (P Q : Polynomial (RatFunc ℂ)) (hcop : IsCoprime P Q) (hQ : Q ≠ 0) (hQb : Q.eval b = 0)
    (heq : (fun z ↦ f (z + 1) * f (z - 1) + evalRatFunc a z * TauCeti.schwarzian f z)
      =ᶠ[codiscrete ℂ] fun z ↦ evalRatPoly P f z / evalRatPoly Q f z) :
    IsSmallError f
      (fun r ↦ logCounting (fun z ↦ f z - evalRatFunc b z) 0 r - characteristic f ⊤ r) := by
  have hPb : P.eval b ≠ 0 := fun h0 ↦ by
    obtain ⟨U, V, hUV⟩ := hcop; have := congr_arg (Polynomial.eval b) hUV
    simp [Polynomial.eval_add, Polynomial.eval_mul, h0, hQb] at this
  have hQf_nz : ∀ᶠ z in codiscrete ℂ, evalRatPoly Q f z ≠ 0 :=
    (meromorphic_evalRatPoly Q hf.meromorphic).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
      fun z _ htop ↦ evalRatPoly_ne_zero_of_transcendental hQ hf.meromorphic
        (((isTranscendental_def f).mp hf).2.1.mono fun _ h ↦ h.ne')
        ((isTranscendental_def f).mp hf).2.2
        ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
          (meromorphic_evalRatPoly Q hf.meromorphic)).mp ⟨z, htop⟩)
  exact logCounting_sub_evalRatFunc_zero_sub_isSmallError_of_delaySchwarzian
    hf hsub a b P Q hQb hPb <| by
      filter_upwards [heq, hQf_nz] with z hz hqz; rw [hz, div_mul_cancel₀ _ hqz]

end MohonkoEngine

/-! ### Section 6: Halburd--Korhonen Pole-Counting Criterion for Exponential Growth -/

section ExponentialPoleGrowth

private lemma intervalIntegrable_unintegratedCounting_div' (g : ℂ → ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting g t / t) volume a b := by
  simpa [div_eq_mul_inv] using ((unintegratedCounting_mono g).monotoneOn
    (uIcc a b)).intervalIntegrable.mul_continuousOn fun x hx ↦
      (continuousAt_inv₀ (by
        rw [uIcc_of_le hab] at hx; exact (ha.trans_le hx.1).ne')).continuousWithinAt

/-- **Halburd--Korhonen Pole-Counting Criterion for Exponential Growth**: if `f` is transcendental
meromorphic, `I` is a nonempty finite index set of targets `b i` with full zero-counting
`N(r, 1 / (f - b i)) = T(r, f) + S(r, f)`, and eventually
`∑ i ∈ I, n(r, 1 / (f - b i)) ≤ I.card * τ * n(r + s, f) + C` for some `s ≥ 0`, `0 ≤ τ < 1`,
and `C : ℝ`, then `f` is not subnormal. -/
theorem not_isSubnormal_of_sum_unintegratedCounting_le {ι : Type*} {f : ℂ → ℂ}
    (hf : IsTranscendental f) (I : Finset ι) (hI : I.Nonempty) (b : ι → ℂ → ℂ)
    {s τ C : ℝ} (hs : 0 ≤ s) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hcount : ∀ᶠ r : ℝ in atTop,
      ∑ i ∈ I, unintegratedCounting (fun z ↦ (f z - b i z)⁻¹) r ≤
        (I.card : ℝ) * τ * unintegratedCounting f (r + s) + C)
    (hdef : ∀ i ∈ I, IsSmallError f
      (fun r ↦ logCounting (fun z ↦ f z - b i z) 0 r - characteristic f ⊤ r)) :
    ¬ IsSubnormal f := by
  intro hsub
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hcount
  set δ : ℝ := (1 - τ) / 2; have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  set r₀ : ℝ := max (max R₁ 1) (τ * s / δ + 1)
  have hr₀_R₁ : R₁ ≤ r₀ := (le_max_left R₁ 1).trans (le_max_left _ _)
  have hr₀_1 : 1 ≤ r₀ := (le_max_right R₁ 1).trans (le_max_left _ _)
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀_1
  set τ' : ℝ := τ * (1 + s / r₀)
  have hτ'_lt : τ' < 1 := by
    have h2 : τ * s < r₀ * δ :=
      (div_lt_iff₀ hδ_pos).mp (by linarith [le_max_right (max R₁ 1) (τ * s / δ + 1)])
    have h3 : τ * (s / r₀) < δ := by
      rw [← mul_div_assoc]; exact (div_lt_iff₀ hr₀_pos).mpr (by linarith)
    dsimp only [τ', δ] at *; linarith
  set C₀ : ℝ := max C 0; set C₁ : ℝ := ∑ i ∈ I, logCounting (fun z ↦ f z - b i z) 0 r₀
  have hint_bound : ∀ r ≥ r₀,
      ∑ i ∈ I, logCounting (fun z ↦ f z - b i z) 0 r ≤
        (I.card : ℝ) * τ' * logCounting f ⊤ (r + s) + C₀ * log r + C₁ := fun r hr ↦ by
    have hr_pos : 0 < r := hr₀_pos.trans_le hr
    have hint_lhs : ∀ i ∈ I, IntervalIntegrable
        (fun t : ℝ ↦ unintegratedCounting (fun z ↦ (f z - b i z)⁻¹) t / t) volume r₀ r :=
      fun i _ ↦ intervalIntegrable_unintegratedCounting_div' _ hr₀_pos hr
    have hint_sum : IntervalIntegrable
        (fun t : ℝ ↦ ∑ i ∈ I, unintegratedCounting (fun z ↦ (f z - b i z)⁻¹) t / t)
        volume r₀ r := by
      have h := IntervalIntegrable.sum I hint_lhs
      rwa [show (∑ i ∈ I, fun t : ℝ ↦ unintegratedCounting (fun z ↦ (f z - b i z)⁻¹) t / t) =
        fun t ↦ ∑ i ∈ I, unintegratedCounting (fun z ↦ (f z - b i z)⁻¹) t / t from
          funext fun t ↦ Finset.sum_apply t I _] at h
    have hint_f : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting f (t + s) / (t + s))
        volume r₀ r := by
      simpa [add_sub_cancel_right] using (intervalIntegrable_unintegratedCounting_div' f
        (a := r₀ + s) (b := r + s) (by linarith) (by linarith)).comp_add_right s
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume r₀ r :=
      ContinuousOn.intervalIntegrable fun x hx ↦
        (continuousAt_inv₀ (by rw [uIcc_of_le hr] at hx; exact (hr₀_pos.trans_le hx.1).ne')
          ).continuousWithinAt
    have hmono : ∫ t in r₀..r, (∑ i ∈ I, unintegratedCounting (fun z ↦ (f z - b i z)⁻¹) t / t) ≤
        ∫ t in r₀..r, ((I.card : ℝ) * τ' * (unintegratedCounting f (t + s) / (t + s)) +
          C₀ * t⁻¹) := by
      refine intervalIntegral.integral_mono_on hr hint_sum
        ((hint_f.const_mul _).add (hint_inv.const_mul C₀)) fun t ht ↦ ?_
      have ht_pos : 0 < t := hr₀_pos.trans_le ht.1; have hts_pos : 0 < t + s := by linarith
      rw [← Finset.sum_div]
      have hdiv := div_le_div_of_nonneg_right
        (show ∑ i ∈ I, unintegratedCounting (fun z ↦ (f z - b i z)⁻¹) t ≤
          (I.card : ℝ) * τ * unintegratedCounting f (t + s) + C₀ by
            linarith [hR₁ t (hr₀_R₁.trans ht.1), le_max_left C 0]) ht_pos.le
      rw [add_div, div_eq_mul_inv C₀ t] at hdiv
      have hfrac : (t + s) / t ≤ 1 + s / r₀ := by
        rw [add_div, div_self ht_pos.ne']; linarith [div_le_div_of_nonneg_left hs hr₀_pos ht.1]
      have hrew : (I.card : ℝ) * τ * unintegratedCounting f (t + s) / t =
          (I.card : ℝ) * τ * ((t + s) / t) * (unintegratedCounting f (t + s) / (t + s)) := by
        field_simp [ht_pos.ne', hts_pos.ne']
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℝ) ≤ (I.card : ℝ) * τ))
        (div_nonneg (unintegratedCounting_nonneg f (t + s)) hts_pos.le)
      linarith
    rw [intervalIntegral.integral_finsetSum hint_lhs,
      intervalIntegral.integral_add (hint_f.const_mul _) (hint_inv.const_mul C₀),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ unintegratedCounting f u / u) s,
      integral_unintegratedCounting_div_eq_logCounting_sub f (by linarith) (by linarith),
      integral_inv_of_pos hr₀_pos hr_pos] at hmono
    have hlhs_eq : ∑ i ∈ I, ∫ t in r₀..r, unintegratedCounting (fun z ↦ (f z - b i z)⁻¹) t / t =
        (∑ i ∈ I, logCounting (fun z ↦ f z - b i z) 0 r) - C₁ := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_unintegratedCounting_div_eq_logCounting_sub _ hr₀_pos hr]
      change logCounting (fun z ↦ f z - b i z)⁻¹ ⊤ r - logCounting (fun z ↦ f z - b i z)⁻¹ ⊤ r₀ = _
      rw [logCounting_inv]
    have hN0 : 0 ≤ logCounting f ⊤ (r₀ + s) := logCounting_nonneg (by linarith)
    rw [hlhs_eq] at hmono
    nlinarith [log_le_log (div_pos hr_pos hr₀_pos) (div_le_self hr_pos.le hr₀_1),
      le_max_right C 0, (by positivity : (0 : ℝ) ≤ (I.card : ℝ) * τ')]
  set ε : ℝ := (1 - τ') / 4; have hε : 0 < ε := by dsimp [ε]; linarith
  have hk_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  obtain ⟨E₀, hE₀, hbd₀⟩ := (isSmallError_def _ _).mp
    (by simpa using logCounting_top_shift_sub_isSmallError hf hsub (s₁ := 0) (s₂ := s) le_rfl hs)
  have hdef_ex : ∀ i : ι, ∃ E : Set ℝ, (i ∈ I → HasZeroUpperDensity E ∧
      ∀ᶠ r : ℝ in atTop, r ∉ E →
        |logCounting (fun z ↦ f z - b i z) 0 r - characteristic f ⊤ r| ≤
          ε * characteristic f ⊤ r) := fun i ↦ by
    by_cases hi : i ∈ I
    · obtain ⟨E, hE, hbd⟩ := (isSmallError_def _ _).mp (hdef i hi)
      exact ⟨E, fun _ ↦ ⟨hE, hbd ε hε⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hi⟩
  choose E hE using hdef_ex
  obtain ⟨E_log, hE_log, hbd_log⟩ := (isSmallError_def _ _).mp
    ((IsSmallError.of_isBigO_log hf (isBigO_const_mul_self C₀ log atTop)).add
      (IsSmallError.of_const hf C₁))
  have hEall : HasZeroUpperDensity ((E₀ ∪ ⋃ i ∈ I, E i) ∪ E_log) := hasZeroUpperDensity_union
    (hasZeroUpperDensity_union hE₀ (hasZeroUpperDensity_biUnion_finset I fun i hi ↦ (hE i hi).1))
    hE_log
  have hev_all : ∀ᶠ r : ℝ in atTop, r ∉ (E₀ ∪ ⋃ i ∈ I, E i) ∪ E_log → False := by
    filter_upwards [eventually_ge_atTop r₀, ((isTranscendental_def f).mp hf).2.1, hbd₀ ε hε,
      (eventually_all_finset I).mpr fun i hi ↦ (hE i hi).2,
      hbd_log ((I.card : ℝ) * ε) (mul_pos hk_pos hε)] with r hr hT_pos hsh hbi hlog hrE
    have hsum_lo : (I.card : ℝ) * (1 - ε) * characteristic f ⊤ r ≤
        ∑ i ∈ I, logCounting (fun z ↦ f z - b i z) 0 r := by
      rw [show (I.card : ℝ) * (1 - ε) * characteristic f ⊤ r =
          ∑ _ ∈ I, (1 - ε) * characteristic f ⊤ r by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]]
      exact Finset.sum_le_sum fun i hi ↦ by
        linarith [(abs_le.mp (hbi i hi fun h ↦ hrE (Or.inl (Or.inr (mem_biUnion hi h))))).1]
    have hN_up : logCounting f ⊤ (r + s) ≤ (1 + ε) * characteristic f ⊤ r := by
      have hm_nn : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
      have hNf : logCounting f ⊤ r ≤ characteristic f ⊤ r := by
        change logCounting f ⊤ r ≤ proximity f ⊤ r + logCounting f ⊤ r; linarith
      linarith [(abs_le.mp (hsh fun h ↦ hrE (Or.inl (Or.inl h)))).2]
    have hlog_up : C₀ * log r + C₁ ≤ (I.card : ℝ) * ε * characteristic f ⊤ r :=
      (le_abs_self _).trans (hlog fun h ↦ hrE (Or.inr h))
    have hcomb : (I.card : ℝ) * (1 - ε) * characteristic f ⊤ r ≤
        (I.card : ℝ) * τ' * ((1 + ε) * characteristic f ⊤ r) +
          (I.card : ℝ) * ε * characteristic f ⊤ r := by
      linarith [hint_bound r hr,
        mul_le_mul_of_nonneg_left hN_up (by positivity : (0 : ℝ) ≤ (I.card : ℝ) * τ')]
    have : 1 - ε ≤ τ' * (1 + ε) + ε := by nlinarith [mul_pos hk_pos hT_pos]
    dsimp only [ε] at this; nlinarith
  exact (hEall.frequently_notMem.and_eventually hev_all).exists.elim fun _ ⟨h1, h2⟩ ↦ h2 h1

/-- Under the hypotheses of `not_isSubnormal_of_sum_unintegratedCounting_le`, the hyper-order of
`f` satisfies `1 ≤ hyperOrder f`. -/
theorem one_le_hyperOrder_of_sum_unintegratedCounting_le {ι : Type*} {f : ℂ → ℂ}
    (hf : IsTranscendental f) (I : Finset ι) (hI : I.Nonempty) (b : ι → ℂ → ℂ)
    {s τ C : ℝ} (hs : 0 ≤ s) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hcount : ∀ᶠ r : ℝ in atTop,
      ∑ i ∈ I, unintegratedCounting (fun z ↦ (f z - b i z)⁻¹) r ≤
        (I.card : ℝ) * τ * unintegratedCounting f (r + s) + C)
    (hdef : ∀ i ∈ I, IsSmallError f
      (fun r ↦ logCounting (fun z ↦ f z - b i z) 0 r - characteristic f ⊤ r)) :
    1 ≤ hyperOrder f := by
  by_contra! hlt
  exact not_isSubnormal_of_sum_unintegratedCounting_le hf I hI b hs hτ0 hτ1 hcount hdef
    (isSubnormal_of_hyperOrder_lt_one hlt)

/-- Single-target corollary of `not_isSubnormal_of_sum_unintegratedCounting_le`. -/
theorem not_isSubnormal_of_unintegratedCounting_le {f b : ℂ → ℂ}
    (hf : IsTranscendental f) {s τ C : ℝ} (hs : 0 ≤ s) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hcount : ∀ᶠ r : ℝ in atTop,
      unintegratedCounting (fun z ↦ (f z - b z)⁻¹) r ≤ τ * unintegratedCounting f (r + s) + C)
    (hdef : IsSmallError f
      (fun r ↦ logCounting (fun z ↦ f z - b z) 0 r - characteristic f ⊤ r)) :
    ¬ IsSubnormal f :=
  not_isSubnormal_of_sum_unintegratedCounting_le hf ({()} : Finset Unit)
    (Finset.singleton_nonempty ()) (fun _ ↦ b) hs hτ0 hτ1
    (by simpa using hcount) (by simpa using hdef)

/-- Single-target corollary of `one_le_hyperOrder_of_sum_unintegratedCounting_le`. -/
theorem one_le_hyperOrder_of_unintegratedCounting_le {f b : ℂ → ℂ}
    (hf : IsTranscendental f) {s τ C : ℝ} (hs : 0 ≤ s) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hcount : ∀ᶠ r : ℝ in atTop,
      unintegratedCounting (fun z ↦ (f z - b z)⁻¹) r ≤ τ * unintegratedCounting f (r + s) + C)
    (hdef : IsSmallError f
      (fun r ↦ logCounting (fun z ↦ f z - b z) 0 r - characteristic f ⊤ r)) :
    1 ≤ hyperOrder f := by
  by_contra! hlt
  exact not_isSubnormal_of_unintegratedCounting_le hf hs hτ0 hτ1 hcount hdef
    (isSubnormal_of_hyperOrder_lt_one hlt)

/-- Subnormality is equivalent to vanishing of the exponential-growth limsup
`limsup (r ↦ ENNReal.ofReal (posLog (characteristic f ⊤ r) / r)) atTop`. -/
theorem isSubnormal_iff_limsup_eq_zero (f : ℂ → ℂ) :
    IsSubnormal f ↔
      limsup (fun r : ℝ ↦ ENNReal.ofReal (posLog (characteristic f ⊤ r) / r)) atTop = 0 := by
  constructor
  · intro hsub
    exact (show Tendsto (fun r : ℝ ↦ ENNReal.ofReal (posLog (characteristic f ⊤ r) / r))
      atTop (𝓝 0) by simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp ((isSubnormal_def f).mp hsub)).limsup_eq
  · intro hlim; rw [isSubnormal_def, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
      (eventually_lt_of_limsup_lt (by rw [hlim]; exact ENNReal.ofReal_pos.mpr hε)))
    refine ⟨R, fun r hr ↦ ?_⟩; obtain ⟨hr_pos, hr_lt⟩ := hR r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg posLog_nonneg hr_pos.le)]
    by_contra! hge; exact not_le.mpr hr_lt (ENNReal.ofReal_le_ofReal hge)

/-- Failure of subnormality is equivalent to strict positivity of the exponential-growth limsup
`limsup (r ↦ ENNReal.ofReal (posLog (characteristic f ⊤ r) / r)) atTop`. -/
theorem limsup_posLog_characteristic_div_pos_of_not_isSubnormal {f : ℂ → ℂ}
    (hnot : ¬ IsSubnormal f) :
    0 < limsup (fun r : ℝ ↦ ENNReal.ofReal (posLog (characteristic f ⊤ r) / r)) atTop :=
  pos_iff_ne_zero.mpr (mt (isSubnormal_iff_limsup_eq_zero f).mpr hnot)

end ExponentialPoleGrowth

end ValueDistribution
