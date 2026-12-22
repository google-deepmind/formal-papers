module

public import PaperLib.Analysis.LaplaceTransform.BromwichParam
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bromwich Time-Delay Shifts, Order-7 Causal Waveform, and Laplace Derivative Identities

This module develops three reusable components for Laplace-domain delay equations and causal
regularity analysis:

1. **Time-delay shifts in Bromwich inversion**: multiplication by $e^{-z \tau}$ ($\tau \ge 0$)
   preserves `HasHalfPlaneDecay` and `HasParamVerticalDecay` (for all $\tau \in \mathbb{R}$) and
   shifts `bromwichHalfPlane` and `bromwichHalfPlaneReal` from $t$ to $t - \tau$.
2. **Causal order-7 Bromwich waveform**: the rational Laplace transform
   $\widehat{w}_{s_0}(z) = (z + s_0 + 1)^{-7}$ (`bromwichOrder7Hat`) satisfies
   `HasHalfPlaneDecay (-(s₀ + 1 / 2)) 5`, so its real Bromwich inverse
   `bromwichOrder7Waveform s₀ σ` is $C^5$ on $\mathbb{R}$, vanishes on $(-\infty, 0]$, and
   coincides on $(0, \infty)$ with $\frac{t^6}{6!} e^{-(s_0 + 1) t} > 0$ via Lerch uniqueness and
   the Laplace–Riesz kernel.
3. **Unilateral Laplace delay and derivative identities**: delay shift identities on
   $(0, \infty)$ (`LaplaceTransform.laplaceTransform_sub_delay_eq`,
   `LaplaceTransform.laplaceTransform_sub_delay`) and improper integration by parts for first and
   second derivatives of real-valued profiles (`LaplaceTransform.laplaceTransform_deriv_eq`,
   `LaplaceTransform.laplaceTransform_deriv_eq_of_zero`,
   `LaplaceTransform.laplaceTransform_second_deriv_eq_of_zero`).

## Main declarations

- `HasHalfPlaneDecay.cexp_neg_mul`, `HasParamVerticalDecay.cexp_neg_mul`
- `bromwichHalfPlane_sub_delay`, `bromwichHalfPlaneReal_sub_delay`
- `bromwichOrder7Hat`, `bromwichOrder7Waveform`, `hasHalfPlaneDecay_bromwichOrder7Hat`,
  `contDiff_bromwichOrder7Waveform`, `bromwichOrder7Waveform_eq_zero_of_nonpos`,
  `bromwichOrder7Waveform_eq_of_pos`, `bromwichOrder7Waveform_pos`
- `LaplaceTransform.laplaceTransform_sub_delay_eq`, `LaplaceTransform.laplaceTransform_sub_delay`
- `LaplaceTransform.laplaceTransform_deriv_eq`,
  `LaplaceTransform.laplaceTransform_deriv_eq_of_zero`,
  `LaplaceTransform.laplaceTransform_second_deriv_eq_of_zero`

## References

* Deeksha Tomer, Bankim Chandra Mandal, *Dirichlet-Neumann and Neumann-Neumann Waveform
  Relaxation Methods for PDEs with Time Delay*, arXiv:2408.11171 (2024) (source licensed under
  CC BY 4.0).
-/

public section

section BromwichDelaySection

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

/-- Multiplying $F(z)$ by $e^{-z \tau}$ for $\tau \ge 0$ preserves `HasHalfPlaneDecay σ₀ m`. -/
theorem HasHalfPlaneDecay.cexp_neg_mul {σ₀ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasHalfPlaneDecay σ₀ m (fun z : ℂ ↦ Complex.exp (-z * (τ : ℂ)) * F z) := by
  refine ⟨((differentiable_id.neg.mul_const (τ : ℂ)).cexp.differentiableOn).mul hF.1,
    fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 σ₁ hσ₁
  refine ⟨Real.exp (-σ₁ * τ) * C, by positivity, fun z hz ↦ ?_⟩
  have hexp : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ Real.exp (-σ₁ * τ) := by
    rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul hexp (hb z hz) (norm_nonneg _) (Real.exp_pos _).le

private lemma iteratedDeriv_const_mul_complex (c : ℂ) (g : ℝ → ℂ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ c * g u) x = c * iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun u : ℝ ↦ c * g u) = fun u : ℝ ↦ c * iteratedDeriv k g u :=
      funext (ih ·)
    rw [iteratedDeriv_succ, hfun, deriv_const_mul_field, ← iteratedDeriv_succ]

/-- Multiplying $F(z, x)$ by $e^{-z \tau}$ for any $\tau \in \mathbb{R}$ preserves
`HasParamVerticalDecay σ U m`. -/
theorem HasParamVerticalDecay.cexp_neg_mul {σ : ℝ} {U : Set ℝ} {m : ℕ} {F : ℂ → ℝ → ℂ}
    (hF : HasParamVerticalDecay σ U m F) (τ : ℝ) :
    HasParamVerticalDecay σ U m (fun z x ↦ Complex.exp (-z * (τ : ℂ)) * F z x) := by
  refine ⟨fun y ↦ contDiffOn_const.mul (hF.1 y), fun x hx ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (hF.2.1 x hx)
  · obtain ⟨s, hs, hsU, hb⟩ := hF.2.2 x₀ hx₀
    refine ⟨s, hs, hsU, fun j k hjk ↦ ?_⟩
    obtain ⟨C, hC, hbd⟩ := hb j k hjk
    refine ⟨Real.exp (-σ * τ) * C, by positivity, fun y x hx ↦ ?_⟩
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hexp : ‖Complex.exp (-z * (τ : ℂ))‖ = Real.exp (-σ * τ) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
      simp [z]
    rw [iteratedDeriv_const_mul_complex, mul_left_comm, norm_mul, hexp, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hbd y x hx) (Real.exp_pos _).le

/-- Time-delay shift property for `bromwichHalfPlane`: multiplying $F(z)$ by $e^{-z \tau}$
shifts the Bromwich contour integral from $t$ to $t - \tau$. -/
theorem bromwichHalfPlane_sub_delay {σ₀ σ τ : ℝ} {F : ℂ → ℂ}
    (_hF : HasHalfPlaneDecay σ₀ 0 F) (_hσ : σ₀ < σ) (_hτ : 0 ≤ τ) (t : ℝ) :
    bromwichHalfPlane σ (fun z : ℂ ↦ Complex.exp (-z * (τ : ℂ)) * F z) t =
      bromwichHalfPlane σ F (t - τ) := by
  rw [bromwichHalfPlane_def, bromwichHalfPlane_def]
  refine verticalLineIntegral_congr fun y ↦ ?_
  set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Time-delay shift property for `bromwichHalfPlaneReal`: multiplying $F(z)$ by $e^{-z \tau}$
shifts the real Bromwich contour integral from $t$ to $t - \tau$. -/
theorem bromwichHalfPlaneReal_sub_delay {σ₀ σ τ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) (hτ : 0 ≤ τ) (t : ℝ) :
    bromwichHalfPlaneReal σ (fun z : ℂ ↦ Complex.exp (-z * (τ : ℂ)) * F z) t =
      bromwichHalfPlaneReal σ F (t - τ) := by
  rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_sub_delay hF hσ hτ t, bromwichHalfPlaneReal_def]

/-- Rational order-$7$ Laplace transform $\widehat{w}_{s_0}(z) = (z + s_0 + 1)^{-7}$. -/
@[expose] noncomputable def bromwichOrder7Hat (s₀ : ℝ) (z : ℂ) : ℂ :=
  1 / (z + (s₀ : ℂ) + 1) ^ 7

/-- Real Bromwich inversion waveform associated with `bromwichOrder7Hat s₀` along
$\mathrm{Re}(z) = \sigma$. -/
@[expose] noncomputable def bromwichOrder7Waveform (s₀ σ t : ℝ) : ℝ :=
  bromwichHalfPlaneReal σ (bromwichOrder7Hat s₀) t

/-- `bromwichOrder7Hat s₀` satisfies `HasHalfPlaneDecay (-(s₀ + 1 / 2)) 5`. -/
theorem hasHalfPlaneDecay_bromwichOrder7Hat (s₀ : ℝ) :
    HasHalfPlaneDecay (-(s₀ + 1 / 2)) 5 (bromwichOrder7Hat s₀) := by
  have hdiff : DifferentiableOn ℂ (bromwichOrder7Hat s₀) {z : ℂ | -(s₀ + 1 / 2) < z.re} := by
    intro z hz
    have hne : z + (s₀ : ℂ) + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
      linarith [mem_ofPred_eq.mp hz]
    exact (((differentiableAt_const (1 : ℂ)).div
      ((((differentiableAt_id (𝕜 := ℂ) (x := z)).add_const (s₀ : ℂ)).add_const 1).pow 7)
      (pow_ne_zero 7 hne))).differentiableWithinAt
  refine ⟨hdiff, fun σ₁ hσ₁ ↦ ?_⟩
  have hc : 0 < σ₁ + s₀ + 1 := by linarith
  let M : ℝ := max (σ₁ + s₀ + 1)⁻¹ 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  let A : ℝ := (2 + ‖(s₀ : ℂ) + 1‖) * M
  have hA : 0 < A := by positivity
  refine ⟨A ^ 7, by positivity, fun z hz ↦ ?_⟩
  have hre_pos : σ₁ + s₀ + 1 ≤ ‖z + (s₀ : ℂ) + 1‖ := by
    calc σ₁ + s₀ + 1 ≤ (z + (s₀ : ℂ) + 1).re := by simp; linarith
      _ ≤ |(z + (s₀ : ℂ) + 1).re| := le_abs_self _
      _ ≤ ‖z + (s₀ : ℂ) + 1‖ := Complex.abs_re_le_norm _
  have h1_le : 1 ≤ M * ‖z + (s₀ : ℂ) + 1‖ := by
    calc 1 = (σ₁ + s₀ + 1)⁻¹ * (σ₁ + s₀ + 1) := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ M * ‖z + (s₀ : ℂ) + 1‖ := mul_le_mul (le_max_left _ _) hre_pos hc.le hM.le
  have h1z_le : 1 + ‖z‖ ≤ A * ‖z + (s₀ : ℂ) + 1‖ := by
    have hnorm : ‖z‖ ≤ ‖z + (s₀ : ℂ) + 1‖ + ‖(s₀ : ℂ) + 1‖ := by
      simpa [add_assoc] using norm_sub_le (z + ((s₀ : ℂ) + 1)) ((s₀ : ℂ) + 1)
    have hz_le' : ‖z + (s₀ : ℂ) + 1‖ ≤ M * ‖z + (s₀ : ℂ) + 1‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hM_ge_one
    have hs_le' : ‖(s₀ : ℂ) + 1‖ ≤ ‖(s₀ : ℂ) + 1‖ * (M * ‖z + (s₀ : ℂ) + 1‖) :=
      le_mul_of_one_le_right (norm_nonneg _) h1_le
    calc 1 + ‖z‖ ≤ 1 + ‖z + (s₀ : ℂ) + 1‖ + ‖(s₀ : ℂ) + 1‖ := by linarith
      _ ≤ M * ‖z + (s₀ : ℂ) + 1‖ + M * ‖z + (s₀ : ℂ) + 1‖ +
            ‖(s₀ : ℂ) + 1‖ * (M * ‖z + (s₀ : ℂ) + 1‖) := by linarith
      _ = A * ‖z + (s₀ : ℂ) + 1‖ := by dsimp [A]; ring
  have hpos_z : 0 < ‖z + (s₀ : ℂ) + 1‖ := lt_of_lt_of_le hc hre_pos
  dsimp only [bromwichOrder7Hat]
  rw [one_div, norm_inv, norm_pow, show (5 + 2 : ℕ) = 7 by norm_num]
  calc (‖z + (s₀ : ℂ) + 1‖ ^ 7)⁻¹
      = A ^ 7 * ((A ^ 7)⁻¹ * (‖z + (s₀ : ℂ) + 1‖ ^ 7)⁻¹) := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 7 hA.ne'), one_mul]
    _ = A ^ 7 * ((A * ‖z + (s₀ : ℂ) + 1‖) ^ 7)⁻¹ := by
      congr 1
      rw [← mul_inv, ← mul_pow]
    _ ≤ A ^ 7 * ((1 + ‖z‖) ^ 7)⁻¹ := by gcongr
    _ = A ^ 7 / (1 + ‖z‖) ^ 7 := div_eq_mul_inv _ _

/-- `bromwichOrder7Waveform s₀ σ` is $C^5$ on $\mathbb{R}$ whenever
$-(s_0 + 1 / 2) < \sigma$. -/
theorem contDiff_bromwichOrder7Waveform {s₀ σ : ℝ} (hσ : -(s₀ + 1 / 2) < σ) :
    ContDiff ℝ 5 (bromwichOrder7Waveform s₀ σ) :=
  contDiff_bromwichHalfPlaneReal (hasHalfPlaneDecay_bromwichOrder7Hat s₀) hσ

/-- Causal vanishing of `bromwichOrder7Waveform`: zero for $t \le 0$. -/
theorem bromwichOrder7Waveform_eq_zero_of_nonpos {s₀ σ t : ℝ} (hσ : -(s₀ + 1 / 2) < σ)
    (ht : t ≤ 0) :
    bromwichOrder7Waveform s₀ σ t = 0 :=
  bromwichHalfPlaneReal_eq_zero_of_nonpos
    ((hasHalfPlaneDecay_bromwichOrder7Hat s₀).mono_order (Nat.zero_le 5)) hσ ht

/-- Closed-form evaluation of `bromwichOrder7Waveform` for $t > 0$:
$w_{s_0, \sigma}(t) = \frac{t^6}{6!} e^{-(s_0 + 1) t}$. -/
theorem bromwichOrder7Waveform_eq_of_pos {s₀ σ t : ℝ} (hσ : -(s₀ + 1 / 2) < σ) (ht : 0 < t) :
    bromwichOrder7Waveform s₀ σ t =
      t ^ 6 / (Nat.factorial 6 : ℝ) * Real.exp (-((s₀ + 1) * t)) := by
  have hdec0 : HasHalfPlaneDecay (-(s₀ + 1 / 2)) 0 (bromwichOrder7Hat s₀) :=
    (hasHalfPlaneDecay_bromwichOrder7Hat s₀).mono_order (Nat.zero_le 5)
  let f : ℝ → ℝ := bromwichOrder7Waveform s₀ σ
  let g : ℝ → ℝ := fun u ↦ u ^ 6 / (Nat.factorial 6 : ℝ) * Real.exp (-((s₀ + 1) * u))
  let r₀ : ℝ := -(s₀ + 1 / 4)
  have hr₀ : -(s₀ + 1 / 2) < r₀ := by dsimp [r₀]; linarith
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (continuous_bromwichHalfPlaneReal hdec0 hσ).continuousOn
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (by fun_prop : Continuous g).continuousOn
  have hf_int : IntegrableOn (fun u ↦ Real.exp (-(r₀ * u)) * f u) (Ioi 0) := by
    simpa only [f, bromwichOrder7Waveform, neg_mul] using
      integrableOn_exp_neg_mul_bromwichHalfPlaneReal hdec0 hσ hr₀
  have hriesz_eq : ∀ u ∈ Ioi (0 : ℝ),
      laplaceRieszKernel (s₀ + 1) (7 : ℂ) u = (g u : ℂ) := by
    intro u hu
    rw [laplaceRieszKernel_of_pos (s₀ + 1) (7 : ℂ) hu]
    have h71 : (7 : ℂ) - 1 = ((6 : ℕ) : ℂ) := by norm_num
    have hG7 : Complex.Gamma (7 : ℂ) = (Nat.factorial 6 : ℂ) := by
      simp
    have hexp : Complex.exp (-(((s₀ + 1 : ℝ) : ℂ) * (u : ℂ))) =
        (Real.exp (-((s₀ + 1) * u)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    rw [h71, Complex.cpow_natCast, hG7, hexp]
    dsimp only [g]
    push_cast
    ring
  have hg_int_of_ge : ∀ r ≥ r₀, IntegrableOn (fun u ↦ Real.exp (-(r * u)) * g u) (Ioi 0) := by
    intro r hr
    have hsum_pos : 0 < (s₀ + 1) + r := by dsimp [r₀] at hr; linarith
    have hint_c := (integrable_laplaceRieszKernel_mul_exp_neg_mul hsum_pos
      (by norm_num : (0 : ℝ) < (7 : ℂ).re)).integrableOn (s := Ioi 0)
    refine (Complex.reCLM.integrableOn_comp hint_c).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [hriesz_eq u hu, show -(Complex.ofReal r * (u : ℂ)) = ((-r * u : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, mul_comm, Complex.re_ofReal_mul, neg_mul]
    rfl
  have hg_int : IntegrableOn (fun u ↦ Real.exp (-(r₀ * u)) * g u) (Ioi 0) :=
    hg_int_of_ge r₀ le_rfl
  have hlap : ∀ r ≥ r₀,
      ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * f u =
        ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * g u := by
    intro r hr
    have hr_gt : -(s₀ + 1 / 2) < r := hr₀.trans_le hr
    have hsum_pos : 0 < (s₀ + 1) + r := by dsimp [r₀] at hr; linarith
    have h_lhs : (∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * f u) =
        1 / (r + s₀ + 1) ^ 7 := by
      have hbr := integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hdec0 hσ hr_gt
      simp_rw [neg_mul] at hbr
      dsimp only [f, bromwichOrder7Waveform]
      rw [hbr]
      dsimp only [bromwichOrder7Hat]
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_pow,
        ← Complex.ofReal_div, Complex.ofReal_re]
    have h_rhs : (∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * g u) =
        1 / (r + s₀ + 1) ^ 7 := by
      have hint_c := (integrable_laplaceRieszKernel_mul_exp_neg_mul hsum_pos
        (by norm_num : (0 : ℝ) < (7 : ℂ).re)).integrableOn (s := Ioi 0)
      have hcomm := Complex.reCLM.integral_comp_comm hint_c
      simp only [Complex.reCLM_apply] at hcomm
      have hcongr_ioi : (∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * g u) =
          (∫ u in Ioi (0 : ℝ),
            laplaceRieszKernel (s₀ + 1) (7 : ℂ) u * Complex.exp (-(Complex.ofReal r * u))).re := by
        rw [← hcomm]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        rw [hriesz_eq u hu, show -(Complex.ofReal r * (u : ℂ)) = ((-r * u : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp, mul_comm, Complex.re_ofReal_mul, neg_mul]
        rfl
      have hsupp : (∫ u in Ioi (0 : ℝ),
            laplaceRieszKernel (s₀ + 1) (7 : ℂ) u * Complex.exp (-(Complex.ofReal r * u))) =
          ∫ u : ℝ,
            laplaceRieszKernel (s₀ + 1) (7 : ℂ) u * Complex.exp (-(Complex.ofReal r * u)) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
        rw [laplaceRieszKernel_of_nonpos _ _ (not_lt.mp (mt mem_Ioi.mpr hu)), zero_mul]
      rw [hcongr_ioi, hsupp, integral_laplaceRieszKernel_mul_exp_neg_mul hsum_pos
        (by norm_num : (0 : ℝ) < (7 : ℂ).re)]
      have h7 : ((s₀ + 1 + r : ℝ) : ℂ) ^ (7 : ℂ) = ((s₀ + 1 + r : ℝ) : ℂ) ^ (7 : ℕ) := by
        norm_cast
      rw [h7, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      ring
    exact h_lhs.trans h_rhs.symm
  exact eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap ht

/-- Strict positivity of `bromwichOrder7Waveform s₀ σ t` for $t > 0$ when
$-(s_0 + 1 / 2) < \sigma$. -/
theorem bromwichOrder7Waveform_pos {s₀ σ t : ℝ} (hσ : -(s₀ + 1 / 2) < σ) (ht : 0 < t) :
    0 < bromwichOrder7Waveform s₀ σ t := by
  rw [bromwichOrder7Waveform_eq_of_pos hσ ht]
  positivity

end BromwichDelaySection

namespace LaplaceTransform

open MeasureTheory Set Filter
open scoped Topology

private lemma hasDerivAt_cexp_neg_mul_real (s : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ))) (-s * Complex.exp (-s * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun r : ℝ ↦ -s * (r : ℂ)) (-s) t := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
  exact hlin.cexp.congr_deriv (by ring)

private lemma integrableOn_cexp_neg_mul_ofReal_of_norm {f : ℝ → ℝ} {s : ℂ}
    (hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) (volume.restrict (Ioi 0)))
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re * t)) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0) := by
  have hmeas' : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi).mul hmeas
  refine hf.mono' hmeas' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real,
    neg_mul]

/-- General delay-shift decomposition for `LaplaceTransform.laplaceTransform` with $\tau \ge 0$:
$$\mathcal{L}\{f(\cdot - \tau)\}(s)
  = \int_{(0, \tau]} e^{-s t} f(t - \tau)\,dt + e^{-s \tau} \mathcal{L}\{f\}(s).$$ -/
theorem laplaceTransform_sub_delay_eq (f : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℂ)
    (hf : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f (t - τ) : ℂ)) (Set.Ioi 0)) :
    LaplaceTransform.laplaceTransform (fun t ↦ f (t - τ)) s =
      (∫ t in Set.Ioc 0 τ, Complex.exp (-s * (t : ℂ)) * (f (t - τ) : ℂ)) +
        Complex.exp (-s * (τ : ℂ)) * LaplaceTransform.laplaceTransform f s := by
  rw [laplaceTransform_def, laplaceTransform_def]
  have hsplit : (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f (t - τ) : ℂ)) =
      (∫ t in Ioc 0 τ, Complex.exp (-s * (t : ℂ)) * (f (t - τ) : ℂ)) +
        ∫ t in Ioi τ, Complex.exp (-s * (t : ℂ)) * (f (t - τ) : ℂ) := by
    rw [← Ioc_union_Ioi_eq_Ioi hτ,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hτ))]
  have htail : (∫ t in Ioi τ, Complex.exp (-s * (t : ℂ)) * (f (t - τ) : ℂ)) =
      Complex.exp (-s * (τ : ℂ)) * ∫ u in Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) * (f u : ℂ) := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self
        (Set.indicator (Ioi τ) (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f (t - τ) : ℂ))) τ]
    have hind : (fun u : ℝ ↦
        Set.indicator (Ioi τ) (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f (t - τ) : ℂ))
          (u + τ)) =
        Set.indicator (Ioi (0 : ℝ))
          (fun u : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (Complex.exp (-s * (u : ℂ)) * (f u : ℂ))) := by
      ext u
      by_cases hu : 0 < u
      · have hut : τ < u + τ := by linarith
        rw [Set.indicator_of_mem (mem_Ioi.mpr hut), Set.indicator_of_mem (mem_Ioi.mpr hu),
          add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      · have hut : ¬ τ < u + τ := by linarith
        rw [Set.indicator_of_notMem (mt mem_Ioi.mp hut), Set.indicator_of_notMem (mt mem_Ioi.mp hu)]
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul]
  rw [hsplit, htail]

/-- Causal delay-shift identity for `LaplaceTransform.laplaceTransform`: if $\tau \ge 0$ and
$f(t) = 0$ for all $t \le 0$, then
$\mathcal{L}\{f(\cdot - \tau)\}(s) = e^{-s \tau} \mathcal{L}\{f\}(s)$. -/
theorem laplaceTransform_sub_delay (f : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℂ)
    (hzero : ∀ t ≤ 0, f t = 0)
    (hf : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Set.Ioi 0)) :
    LaplaceTransform.laplaceTransform (fun t ↦ f (t - τ)) s =
      Complex.exp (-s * (τ : ℂ)) * LaplaceTransform.laplaceTransform f s := by
  have hf_shift : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f (t - τ) : ℂ)) (Ioi 0) := by
    have hind_int : Integrable
        (Set.indicator (Ioi (0 : ℝ)) (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * (f u : ℂ)))
        volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hf
    have hind_shift : Integrable
        (fun t : ℝ ↦ Complex.exp (-s * (τ : ℂ)) *
          Set.indicator (Ioi (0 : ℝ))
            (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * (f u : ℂ)) (t - τ)) volume :=
      (hind_int.comp_sub_right τ).const_mul (Complex.exp (-s * (τ : ℂ)))
    refine (hind_shift.integrableOn (s := Ioi 0)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    by_cases ht : τ < t
    · have ht0 : 0 < t - τ := sub_pos.mpr ht
      rw [Set.indicator_of_mem (mem_Ioi.mpr ht0), ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · have ht0 : ¬ 0 < t - τ := by linarith
      rw [Set.indicator_of_notMem (mt mem_Ioi.mp ht0), mul_zero,
        hzero (t - τ) (by linarith), Complex.ofReal_zero, mul_zero]
  rw [laplaceTransform_sub_delay_eq f hτ s hf_shift]
  have hhead : (∫ t in Ioc 0 τ, Complex.exp (-s * (t : ℂ)) * (f (t - τ) : ℂ)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [hzero (t - τ) (by linarith [ht.2]), Complex.ofReal_zero, mul_zero]
  rw [hhead, zero_add]

/-- First-derivative improper Laplace integration by parts on $(0, \infty)$ for real-valued
functions: $\mathcal{L}\{f'\}(s) = s\,\mathcal{L}\{f\}(s) - f(0)$. -/
theorem laplaceTransform_deriv_eq {f f' : ℝ → ℝ} {s : ℂ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re * t)) * ‖f t‖) (Set.Ioi 0))
    (hf' : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re * t)) * ‖f' t‖) (Set.Ioi 0))
    (htend : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(s.re * t)) * f t) Filter.atTop (nhds 0)) :
    LaplaceTransform.laplaceTransform f' s =
      s * LaplaceTransform.laplaceTransform f s - (f 0 : ℂ) := by
  have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hcont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  have hf'_meas : AEStronglyMeasurable (fun t : ℝ ↦ (f' t : ℂ)) (volume.restrict (Ioi 0)) := by
    have hdm : Measurable (deriv f) := measurable_deriv f
    have hderiv_meas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.ofReal (deriv f t))
        (volume.restrict (Ioi 0)) :=
      (Complex.continuous_ofReal.measurable.comp hdm).aestronglyMeasurable
    refine hderiv_meas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [(hderiv t ht).deriv]
  have hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0) :=
    integrableOn_cexp_neg_mul_ofReal_of_norm hf_meas hf
  have hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f' t : ℂ)) (Ioi 0) :=
    integrableOn_cexp_neg_mul_ofReal_of_norm hf'_meas hf'
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)
  let g' : ℝ → ℂ := fun t ↦
    Complex.exp (-s * (t : ℂ)) * (f' t : ℂ) - s * (Complex.exp (-s * (t : ℂ)) * (f t : ℂ))
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 :=
    (Continuous.continuousWithinAt (by fun_prop)).mul
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (hcont 0 (mem_Ici.mpr le_rfl)))
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have hprod := (hasDerivAt_cexp_neg_mul_real s t).mul (hderiv t ht).ofReal_comp
    refine hprod.congr_deriv ?_
    simp only [g']
    ring
  have hg'_int : IntegrableOn g' (Ioi 0) := hf'_int.sub (hf_int.const_mul s)
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖g t‖) = fun t : ℝ ↦ ‖Real.exp (-(s.re * t)) * f t‖ := by
      ext t
      dsimp only [g]
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real,
        norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
    rw [hnorm]
    exact tendsto_zero_iff_norm_tendsto_zero.mp htend
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int hg_tend
  have hg0 : g 0 = (f 0 : ℂ) := by simp [g]
  rw [hg0, zero_sub] at hftc
  have hsplit : ∫ t in Ioi (0 : ℝ), g' t =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f' t : ℂ)) -
        s * ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f t : ℂ) := by
    rw [integral_sub hf'_int (hf_int.const_mul s), integral_const_mul]
  rw [hsplit] at hftc
  rw [laplaceTransform_def, laplaceTransform_def]
  linear_combination hftc

/-- Zero-initial-value specialization of `LaplaceTransform.laplaceTransform_deriv_eq`: if
$f(0) = 0$, then $\mathcal{L}\{f'\}(s) = s\,\mathcal{L}\{f\}(s)$. -/
theorem laplaceTransform_deriv_eq_of_zero {f f' : ℝ → ℝ} {s : ℂ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0)
    (hf : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re * t)) * ‖f t‖) (Set.Ioi 0))
    (hf' : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re * t)) * ‖f' t‖) (Set.Ioi 0))
    (htend : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(s.re * t)) * f t) Filter.atTop (nhds 0)) :
    LaplaceTransform.laplaceTransform f' s = s * LaplaceTransform.laplaceTransform f s := by
  rw [laplaceTransform_deriv_eq hcont hderiv hf hf' htend, hf0, Complex.ofReal_zero, sub_zero]

/-- Second-derivative improper Laplace integration by parts on $(0, \infty)$ for real-valued
functions with vanishing initial position and velocity $f(0) = f'(0) = 0$:
$\mathcal{L}\{f''\}(s) = s^2\,\mathcal{L}\{f\}(s)$. -/
theorem laplaceTransform_second_deriv_eq_of_zero {f f' f'' : ℝ → ℝ} {s : ℂ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hcont' : ContinuousOn f' (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hderiv' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f' (f'' t) t)
    (hf0 : f 0 = 0)
    (hf'0 : f' 0 = 0)
    (hf : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re * t)) * ‖f t‖) (Set.Ioi 0))
    (hf' : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re * t)) * ‖f' t‖) (Set.Ioi 0))
    (hf'' : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re * t)) * ‖f'' t‖) (Set.Ioi 0))
    (htend : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(s.re * t)) * f t) Filter.atTop (nhds 0))
    (htend' : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(s.re * t)) * f' t) Filter.atTop (nhds 0)) :
    LaplaceTransform.laplaceTransform f'' s = s ^ 2 * LaplaceTransform.laplaceTransform f s := by
  have h1 := laplaceTransform_deriv_eq_of_zero hcont hderiv hf0 hf hf' htend
  have h2 := laplaceTransform_deriv_eq_of_zero hcont' hderiv' hf'0 hf' hf'' htend'
  rw [h2, h1]
  ring

end LaplaceTransform

end
