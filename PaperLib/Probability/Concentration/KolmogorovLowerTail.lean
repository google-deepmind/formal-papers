module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Basic

/-!
# Kolmogorov's Exponential Lower-Tail Inequality

This module establishes Kolmogorov's reverse sub-Gaussian exponential lower-tail inequality for
finite sums of mutually independent, centered, bounded real random variables using derivative-free
Esscher tilting bounds.

## Main declarations

- `ProbabilityTheory.iIndepFun.le_measureReal_sum_ge_tilted_of_abs_le`: tilted-parameter
  exponential lower-tail bound for independent centered bounded sums.
- `ProbabilityTheory.iIndepFun.le_measureReal_sum_ge_of_abs_le`: reverse sub-Gaussian
  `(1 + ε) * t^2 / (2 * V)` exponential lower-tail bound under upper and lower threshold regimes.

## References

* Ashwin Ram, Aaditya Ramdas, *An Asymptotic Law of the Iterated Logarithm for
  $\mathrm{KL}_{\inf}$*, arXiv:2602.05259 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

private lemma integrable_of_measurable_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
    calc Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hsq

private lemma nonneg_of_deriv2_nonneg_Iic {F F1 F2 : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF0 : F 0 = 0) (hF10 : F1 0 = 0) (hd1 : ∀ x, HasDerivAt F (F1 x) x)
    (hd2 : ∀ x, HasDerivAt F1 (F2 x) x) (hF2 : ∀ x < B, 0 ≤ F2 x) {u : ℝ} (hu : u ≤ B) :
    0 ≤ F u := by
  have hF1_mono : MonotoneOn F1 (Iic B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic B)
      (fun x _ ↦ (hd2 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd2 x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Iic]; intro x hx; rw [(hd2 x).deriv]; exact hF2 x hx
  rcases le_total 0 u with hu0 | hu0
  · have hmono : MonotoneOn F (Icc 0 B) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 B)
        (fun x _ ↦ (hd1 x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]; intro x hx; rw [(hd1 x).deriv, ← hF10]
      exact hF1_mono hB hx.2.le hx.1.le
    simpa [hF0] using hmono ⟨le_rfl, hB⟩ ⟨hu0, hu⟩ hu0
  · have hanti : AntitoneOn F (Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ ↦ (hd1 x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Iic]; intro x (hx : x < 0); rw [(hd1 x).deriv, ← hF10]
      exact hF1_mono (hx.le.trans hB) hB hx.le
    simpa [hF0] using hanti hu0 (le_rfl : (0 : ℝ) ∈ Iic 0) hu0

private lemma cubic_taylor_le_exp (u : ℝ) : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
  have hsq_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := fun x ↦
    ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
  have hcub_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := fun x ↦
    ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
  have h := nonneg_of_deriv2_nonneg_Iic (B := |u| + 1) (by positivity)
    (F := fun x ↦ Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6))
    (F1 := fun x ↦ Real.exp x - (1 + x + x ^ 2 / 2))
    (F2 := fun x ↦ Real.exp x - (1 + x)) (by simp) (by simp)
    (fun x ↦ (Real.hasDerivAt_exp x).sub
      (((((hasDerivAt_id x).const_add 1).add (hsq_d x)).add (hcub_d x)).congr_deriv (by ring)))
    (fun x ↦ (Real.hasDerivAt_exp x).sub
      ((((hasDerivAt_id x).const_add 1).add (hsq_d x)).congr_deriv (by ring)))
    (fun x _ ↦ by linarith [Real.add_one_le_exp x]) (u := u) (by linarith [le_abs_self u])
  linarith

private lemma exp_sub_one_sub_le_sq_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) :
    Real.exp u - 1 - u ≤ u ^ 2 := by
  have h := nonneg_of_deriv2_nonneg_Iic (B := 1 / 2) (by norm_num)
    (F := fun x ↦ x ^ 2 - (Real.exp x - 1 - x))
    (F1 := fun x ↦ 2 * x - (Real.exp x - 1)) (F2 := fun x ↦ 2 - Real.exp x)
    (by simp) (by simp)
    (fun x ↦ ((hasDerivAt_pow 2 x).congr_deriv (by ring)).sub
      (((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)))
    (fun x ↦ (((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)).sub
      ((Real.hasDerivAt_exp x).sub_const 1))
    (fun x hx ↦ by linarith [Real.exp_lt_exp.mpr hx, exp_half_lt_two]) hu
  linarith

private lemma exp_sub_half_sq_le_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (x - x ^ 2 / 2) ≤ 1 + x := by
  let q : ℝ → ℝ := fun y ↦ Real.log (1 + y) - y + y ^ 2 / 2
  have hq_deriv : ∀ y : ℝ, 0 ≤ y → HasDerivAt q (y ^ 2 / (1 + y)) y := fun y hy ↦ by
    have h1y : (0 : ℝ) < 1 + y := by linarith
    refine ((((hasDerivAt_id y).const_add 1).log h1y.ne' |>.sub (hasDerivAt_id y)).add
      (((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring))).congr_deriv ?_
    simp only [id_eq]; field_simp [h1y.ne']; ring
  have hq_mono : MonotoneOn q (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y (hy : 0 ≤ y) ↦ (hq_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hq_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro y (hy : 0 < y); rw [(hq_deriv y hy.le).deriv]; positivity
  have hle := hq_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [q, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))

private lemma integral_prod_comp_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hind : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, Measurable (X i)) {φ : ι → ℝ → ℝ} (hφ : ∀ i ∈ s, Measurable (φ i))
    {B : ι → ℝ} (hB : ∀ i ∈ s, ∀ ω, |φ i (X i ω)| ≤ B i) :
    ∫ ω, (∏ i ∈ s, φ i (X i ω)) ∂μ = ∏ i ∈ s, ∫ ω, φ i (X i ω) ∂μ := by
  let Y : s → Ω → ℝ := fun j ω ↦ φ j.val (X j.val ω)
  have hY_meas : ∀ j : s, Measurable (Y j) :=
      fun j ↦ (hφ j.val j.property).comp (hX j.val j.property)
  have hindY : iIndepFun Y μ :=
    (hind.precomp Subtype.val_injective).comp (fun j : s ↦ φ j.val) fun j ↦ hφ j.val j.property
  have h_sub : ∀ t : Finset s, ∫ ω, (∏ j ∈ t, Y j ω) ∂μ = ∏ j ∈ t, ∫ ω, Y j ω ∂μ := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons j t hj ih =>
      have h_ind_jt : IndepFun (Y j) (∏ k ∈ t, Y k) μ :=
        (hindY.indepFun_finsetProd_of_notMem hY_meas hj).symm
      have hYj_int : Integrable (Y j) μ :=
        integrable_of_measurable_abs_le (hY_meas j) fun ω ↦ hB j.val j.property ω
      have hPt_int : Integrable (fun ω ↦ ∏ k ∈ t, Y k ω) μ :=
        integrable_of_measurable_abs_le (Finset.measurable_prod t fun k _ ↦ hY_meas k) fun ω ↦ by
          rw [Finset.abs_prod]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hB k.val k.property ω
      have hPt_aesm : AEStronglyMeasurable (∏ k ∈ t, Y k) μ := by
        rw [show (∏ k ∈ t, Y k) = fun ω ↦ ∏ k ∈ t, Y k ω by ext ω; simp [Finset.prod_apply]]
        exact hPt_int.aestronglyMeasurable
      have hmul := h_ind_jt.integral_fun_mul_eq_mul_integral hYj_int.aestronglyMeasurable hPt_aesm
      simp only [Finset.prod_cons]
      rw [show (fun ω ↦ Y j ω * ∏ x ∈ t, Y x ω) = fun ω ↦ Y j ω * (∏ k ∈ t, Y k) ω by
        ext ω; simp [Finset.prod_apply], hmul]
      simp only [Finset.prod_apply, ih]
  have h_coe : ∀ ω, (∏ i ∈ s, φ i (X i ω)) = ∏ j : s, Y j ω := fun ω ↦
    (Finset.prod_coe_sort s fun i ↦ φ i (X i ω)).symm
  simp_rw [h_coe, h_sub Finset.univ]
  exact Finset.prod_coe_sort s fun i ↦ ∫ ω, φ i (X i ω) ∂μ

namespace iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Kolmogorov's exponential lower-tail inequality (tilted-parameter form)**: let `(ξ i)_{i ∈ s}`
be mutually independent, almost-everywhere measurable, centered real random variables satisfying
`|ξ i| ≤ M` a.e. with positive total variance `V = ∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ > 0`. Then for every
`lam > 0` with `lam * M ≤ 1 / 2`,
`(3 / 4) * exp (-(1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V - 2 * lam * exp (lam * M / 2) * √V) ≤
  μ.real {ω | lam * (1 - 2 * lam * M) * V - 2 * exp (lam * M / 2) * √V ≤ ∑ i ∈ s, ξ i ω}`. -/
theorem le_measureReal_sum_ge_tilted_of_abs_le {ξ : ι → Ω → ℝ}
    (hind : iIndepFun ξ μ) {s : Finset ι} (hξ : ∀ i ∈ s, AEMeasurable (ξ i) μ)
    (hmean : ∀ i ∈ s, ∫ ω, ξ i ω ∂μ = 0) {M lam : ℝ}
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |ξ i ω| ≤ M)
    (hV : 0 < ∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ) (hlam : 0 < lam) (hlamM : lam * M ≤ 1 / 2) :
    (3 / 4 : ℝ) * Real.exp (-(1 / 2) * (1 + 3 * lam * M) * lam ^ 2 *
        (∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ) -
        2 * lam * Real.exp (lam * M / 2) * Real.sqrt (∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ)) ≤
      μ.real {ω | lam * (1 - 2 * lam * M) * (∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ) -
        2 * Real.exp (lam * M / 2) * Real.sqrt (∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ) ≤
        ∑ i ∈ s, ξ i ω} := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hs_ne : s.Nonempty := by
    by_contra h_emp; simp [Finset.not_nonempty_iff_eq_empty.mp h_emp] at hV
  obtain ⟨i₀, hi₀⟩ := hs_ne
  obtain ⟨ω₀, hω₀⟩ := (hb i₀ hi₀).exists
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans hω₀
  have hlamM_nn : 0 ≤ lam * M := mul_nonneg hlam.le hM_nn
  classical
  let ξ₁ : ι → Ω → ℝ := fun i ↦
    if hi : i ∈ s then MeasureTheory.truncClosedBall M ∘ (hξ i hi).mk (ξ i) else ξ i
  have hξ₁_ae : ∀ i, ξ₁ i =ᵐ[μ] ξ i := fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [ξ₁, hi, ↓reduceDIte]
      filter_upwards [(hξ i hi).ae_eq_mk, hb i hi] with ω hmk hbound
      simp only [Function.comp_apply]
      rw [MeasureTheory.truncClosedBall_of_le (by simpa [Real.norm_eq_abs, ← hmk] using hbound),
        hmk]
    · simp [ξ₁, hi]
  have hind₁ : iIndepFun ξ₁ μ := hind.congr fun i ↦ (hξ₁_ae i).symm
  have hξ₁_meas : ∀ i ∈ s, Measurable (ξ₁ i) := fun i hi ↦ by
    simp only [ξ₁, hi, ↓reduceDIte]
    exact (MeasureTheory.measurable_truncClosedBall M).comp (hξ i hi).measurable_mk
  have hξ₁_bound : ∀ i ∈ s, ∀ ω, |ξ₁ i ω| ≤ M := fun i hi ω ↦ by
    simp only [ξ₁, hi, ↓reduceDIte, Function.comp_apply, ← Real.norm_eq_abs]
    exact MeasureTheory.norm_truncClosedBall_le hM_nn _
  have hξ₁_mean : ∀ i ∈ s, ∫ ω, ξ₁ i ω ∂μ = 0 := fun i hi ↦
    (integral_congr_ae (hξ₁_ae i)).trans (hmean i hi)
  have hξ₁_sq : ∀ i ∈ s, ∫ ω, ξ₁ i ω ^ 2 ∂μ = ∫ ω, ξ i ω ^ 2 ∂μ := fun i hi ↦
    integral_congr_ae ((hξ₁_ae i).mono fun _ h ↦ by dsimp only; rw [h])
  set V : ℝ := ∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ
  have hV_eq : ∑ i ∈ s, ∫ ω, ξ₁ i ω ^ 2 ∂μ = V := Finset.sum_congr rfl fun i hi ↦ hξ₁_sq i hi
  let v : ι → ℝ := fun i ↦ ∫ ω, ξ₁ i ω ^ 2 ∂μ
  let m : ι → ℝ := fun i ↦ ∫ ω, Real.exp (lam * ξ₁ i ω) ∂μ
  have hv_nn : ∀ i ∈ s, 0 ≤ v i := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hξ₁_int : ∀ i ∈ s, Integrable (ξ₁ i) μ := fun i hi ↦
    integrable_of_measurable_abs_le (hξ₁_meas i hi) (hξ₁_bound i hi)
  have hξ₁2_int : ∀ i ∈ s, Integrable (fun ω ↦ ξ₁ i ω ^ 2) μ := fun i hi ↦
    integrable_of_measurable_abs_le ((hξ₁_meas i hi).pow_const 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hξ₁_bound i hi ω) 2
  have hexp_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (lam * ξ₁ i ω)) μ := fun i hi ↦
    integrable_of_measurable_abs_le
      (Real.continuous_exp.measurable.comp ((hξ₁_meas i hi).const_mul lam))
      (B := Real.exp (lam * M)) fun ω ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self (ξ₁ i ω), hξ₁_bound i hi ω])
  have hv_le_M2 : ∀ i ∈ s, v i ≤ M ^ 2 := fun i hi ↦
    (integral_mono (hξ₁2_int i hi) (integrable_const _) fun ω ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ₁_bound i hi ω) 2).trans_eq (by simp)
  have hm_ge_exp : ∀ i ∈ s,
      Real.exp ((1 / 2) * (1 - lam * M) * lam ^ 2 * v i) ≤ m i := fun i hi ↦ by
    set c : ℝ := (1 / 2) * (1 - lam * M / 3) * lam ^ 2
    have hc_nn : 0 ≤ c := by dsimp only [c]; exact mul_nonneg (by linarith) (sq_nonneg _)
    have hpt : ∀ ω, 1 + lam * ξ₁ i ω + c * ξ₁ i ω ^ 2 ≤ Real.exp (lam * ξ₁ i ω) := fun ω ↦ by
      have hcub := cubic_taylor_le_exp (lam * ξ₁ i ω)
      have habs : |lam * ξ₁ i ω| ≤ lam * M := by
        rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left (hξ₁_bound i hi ω) hlam.le
      have h3 : -(lam * M) * (lam * ξ₁ i ω) ^ 2 ≤ (lam * ξ₁ i ω) ^ 3 :=
        (mul_le_mul_of_nonneg_right (abs_le.mp habs).1 (sq_nonneg _)).trans_eq (by ring)
      dsimp only [c]; linarith
    have hm_ge_lin : 1 + c * v i ≤ m i := by
      have h_int_eq : ∫ ω, ((1 + lam * ξ₁ i ω) + c * ξ₁ i ω ^ 2) ∂μ = 1 + c * v i := by
        rw [integral_add (f := fun ω ↦ 1 + lam * ξ₁ i ω) (g := fun ω ↦ c * ξ₁ i ω ^ 2)
          ((integrable_const 1).add ((hξ₁_int i hi).const_mul lam)) ((hξ₁2_int i hi).const_mul c),
          integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ lam * ξ₁ i ω)
          (integrable_const 1) ((hξ₁_int i hi).const_mul lam),
          integral_const_mul, integral_const_mul, hξ₁_mean i hi]
        simp [v]
      exact h_int_eq ▸ integral_mono (((integrable_const 1).add ((hξ₁_int i hi).const_mul lam)).add
        ((hξ₁2_int i hi).const_mul c)) (hexp_int i hi) hpt
    set x : ℝ := c * v i
    have hx_nn : 0 ≤ x := mul_nonneg hc_nn (hv_nn i hi)
    have hlv : lam ^ 2 * v i ≤ lam * M / 2 := by
      calc lam ^ 2 * v i ≤ lam ^ 2 * M ^ 2 :=
            mul_le_mul_of_nonneg_left (hv_le_M2 i hi) (sq_nonneg _)
        _ = (lam * M) * (lam * M) := by ring
        _ ≤ (1 / 2) * (lam * M) := mul_le_mul_of_nonneg_right hlamM hlamM_nn
        _ = lam * M / 2 := by ring
    have hexp_arg : (1 / 2) * (1 - lam * M) * lam ^ 2 * v i ≤ x - x ^ 2 / 2 := by
      have hx_le : x ≤ (1 / 2) * (lam ^ 2 * v i) := by
        have h1 : c ≤ (1 / 2) * lam ^ 2 := by
          dsimp only [c]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg lam)
        exact (mul_le_mul_of_nonneg_right h1 (hv_nn i hi)).trans_eq (by ring)
      have hx2 : x ^ 2 / 2 ≤ (lam * M / 16) * (lam ^ 2 * v i) := by
        calc x ^ 2 / 2 ≤ ((1 / 2) * (lam ^ 2 * v i)) ^ 2 / 2 := by gcongr
          _ = (1 / 8) * (lam ^ 2 * v i) * (lam ^ 2 * v i) := by ring
          _ ≤ (1 / 8) * (lam * M / 2) * (lam ^ 2 * v i) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) (hv_nn i hi))
          _ = (lam * M / 16) * (lam ^ 2 * v i) := by ring
      have hlin_x : x = (1 / 2 - lam * M / 6) * (lam ^ 2 * v i) := by dsimp only [x, c]; ring
      have h_target : (1 / 2) * (1 - lam * M) * lam ^ 2 * v i =
          (1 / 2 - lam * M / 2) * (lam ^ 2 * v i) := by ring
      have h_mid : (1 / 2 - lam * M / 2) * (lam ^ 2 * v i) ≤
          (1 / 2 - 11 * (lam * M) / 48) * (lam ^ 2 * v i) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) (hv_nn i hi))
      linarith
    exact (Real.exp_le_exp.mpr hexp_arg).trans
      ((exp_sub_half_sq_le_one_add hx_nn).trans hm_ge_lin)
  have hm_ge_one : ∀ i ∈ s, 1 ≤ m i := fun i hi ↦
    (Real.one_le_exp (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg lam)) (hv_nn i hi))).trans
      (hm_ge_exp i hi)
  have hm_pos : ∀ i ∈ s, 0 < m i := fun i hi ↦ zero_lt_one.trans_le (hm_ge_one i hi)
  have hm_le_exp : ∀ i ∈ s, m i ≤ Real.exp (lam * M) := fun i hi ↦
    (integral_mono (hexp_int i hi) (integrable_const (Real.exp (lam * M))) fun ω ↦
      Real.exp_le_exp.mpr (by nlinarith [le_abs_self (ξ₁ i ω), hξ₁_bound i hi ω])).trans_eq
      (by simp)
  let Z : ι → Ω → ℝ := fun i ω ↦ Real.exp (lam * ξ₁ i ω) / m i
  let μt : ι → ℝ := fun i ↦ ∫ ω, ξ₁ i ω * Z i ω ∂μ
  have hZ_meas : ∀ i ∈ s, Measurable (Z i) := fun i hi ↦
    (Real.continuous_exp.measurable.comp ((hξ₁_meas i hi).const_mul lam)).div_const (m i)
  have hZ_nn : ∀ i ∈ s, ∀ ω, 0 ≤ Z i ω := fun i hi ω ↦
    div_nonneg (Real.exp_pos _).le (hm_pos i hi).le
  have hZ_le : ∀ i ∈ s, ∀ ω, Z i ω ≤ Real.exp (lam * M) := fun i hi ω ↦
    (div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one (hm_ge_one i hi)).trans
      (by
        rw [div_one]
        exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self (ξ₁ i ω), hξ₁_bound i hi ω]))
  have hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 1 := fun i hi ↦ by
    dsimp only [Z]; rw [integral_div, div_self (hm_pos i hi).ne']
  have hμt_bounds : ∀ i ∈ s,
      lam * Real.exp (-(lam * M)) * (1 - lam * M) * v i ≤ μt i ∧
        μt i ≤ lam * (1 + lam * M) * v i := fun i hi ↦ by
    have hξexp_int : Integrable (fun ω ↦ ξ₁ i ω * Real.exp (lam * ξ₁ i ω)) μ :=
      integrable_of_measurable_abs_le ((hξ₁_meas i hi).mul
        (Real.continuous_exp.measurable.comp ((hξ₁_meas i hi).const_mul lam)))
        (B := M * Real.exp (lam * M)) fun ω ↦ by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hξ₁_bound i hi ω)
            (Real.exp_le_exp.mpr (by nlinarith [le_abs_self (ξ₁ i ω), hξ₁_bound i hi ω]))
            (Real.exp_pos _).le hM_nn
    let R : Ω → ℝ := fun ω ↦ ξ₁ i ω * (Real.exp (lam * ξ₁ i ω) - 1 - lam * ξ₁ i ω)
    have hR_int : Integrable R μ := by
      have heq : R = fun ω ↦ (ξ₁ i ω * Real.exp (lam * ξ₁ i ω) - ξ₁ i ω) - lam * ξ₁ i ω ^ 2 := by
        ext ω; dsimp only [R]; ring
      rw [heq]; exact (hξexp_int.sub (hξ₁_int i hi)).sub ((hξ₁2_int i hi).const_mul lam)
    have hR_abs : ∀ ω, |R ω| ≤ lam * (lam * M) * ξ₁ i ω ^ 2 := fun ω ↦ by
      dsimp only [R]
      have hu_le : lam * ξ₁ i ω ≤ 1 / 2 := by nlinarith [le_abs_self (ξ₁ i ω), hξ₁_bound i hi ω]
      have hrem_nn : 0 ≤ Real.exp (lam * ξ₁ i ω) - 1 - lam * ξ₁ i ω := by
        linarith [Real.add_one_le_exp (lam * ξ₁ i ω)]
      rw [abs_mul, abs_of_nonneg hrem_nn]
      exact (mul_le_mul (hξ₁_bound i hi ω) (exp_sub_one_sub_le_sq_of_le_half hu_le) hrem_nn
        hM_nn).trans_eq (by ring)
    have h_decomp : ∫ ω, ξ₁ i ω * Real.exp (lam * ξ₁ i ω) ∂μ = lam * v i + ∫ ω, R ω ∂μ := by
      have heq : (fun ω ↦ ξ₁ i ω * Real.exp (lam * ξ₁ i ω)) =
          fun ω ↦ (ξ₁ i ω + lam * ξ₁ i ω ^ 2) + R ω := by ext ω; dsimp only [R]; ring
      rw [heq, integral_add (f := fun ω ↦ ξ₁ i ω + lam * ξ₁ i ω ^ 2) (g := R)
        ((hξ₁_int i hi).add ((hξ₁2_int i hi).const_mul lam)) hR_int,
        integral_add (f := ξ₁ i) (g := fun ω ↦ lam * ξ₁ i ω ^ 2)
        (hξ₁_int i hi) ((hξ₁2_int i hi).const_mul lam),
        integral_const_mul, hξ₁_mean i hi, zero_add]
    have hR_int_abs : |∫ ω, R ω ∂μ| ≤ lam * (lam * M) * v i :=
      abs_integral_le_integral_abs.trans ((integral_mono hR_int.abs ((hξ₁2_int i hi).const_mul _)
        hR_abs).trans_eq (integral_const_mul _ _))
    have hnum_lo : lam * (1 - lam * M) * v i ≤ ∫ ω, ξ₁ i ω * Real.exp (lam * ξ₁ i ω) ∂μ := by
      linarith [(abs_le.mp hR_int_abs).1, h_decomp]
    have hnum_hi : ∫ ω, ξ₁ i ω * Real.exp (lam * ξ₁ i ω) ∂μ ≤ lam * (1 + lam * M) * v i := by
      linarith [(abs_le.mp hR_int_abs).2, h_decomp]
    have hμt_eq : μt i = (∫ ω, ξ₁ i ω * Real.exp (lam * ξ₁ i ω) ∂μ) / m i := by
      change ∫ ω, ξ₁ i ω * (Real.exp (lam * ξ₁ i ω) / m i) ∂μ = _
      simp_rw [← mul_div_assoc]; exact integral_div _ _
    rw [hμt_eq]
    have h1m : 0 ≤ 1 - lam * M := by linarith
    refine ⟨?_, (div_le_div_of_nonneg_right hnum_hi (hm_pos i hi).le).trans
      ((div_le_div_of_nonneg_left (by positivity) zero_lt_one (hm_ge_one i hi)).trans_eq
        (div_one _))⟩
    calc lam * Real.exp (-(lam * M)) * (1 - lam * M) * v i
        = (lam * (1 - lam * M) * v i) / Real.exp (lam * M) := by
          rw [Real.exp_neg, div_eq_mul_inv]; ring
      _ ≤ (lam * (1 - lam * M) * v i) / m i :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hlam.le h1m) (hv_nn i hi))
            (hm_pos i hi) (hm_le_exp i hi)
      _ ≤ (∫ ω, ξ₁ i ω * Real.exp (lam * ξ₁ i ω) ∂μ) / m i :=
          div_le_div_of_nonneg_right hnum_lo (hm_pos i hi).le
  let S₁ : Ω → ℝ := fun ω ↦ ∑ i ∈ s, ξ₁ i ω
  let μsum : ℝ := ∑ i ∈ s, μt i
  let PZ : Ω → ℝ := fun ω ↦ ∏ k ∈ s, Z k ω
  have hμt_abs : ∀ i ∈ s, |μt i| ≤ M := fun i hi ↦ by
    have h1 := (hμt_bounds i hi).1
    have h2 := (hμt_bounds i hi).2
    have h1m : 0 ≤ 1 - lam * M := by linarith
    rw [abs_of_nonneg (le_trans (mul_nonneg
      (mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le) h1m) (hv_nn i hi)) h1)]
    calc μt i ≤ lam * (1 + lam * M) * M ^ 2 :=
        h2.trans (mul_le_mul_of_nonneg_left (hv_le_M2 i hi) (by positivity))
      _ = (lam * M) * (1 + lam * M) * M := by ring
      _ ≤ (1 / 2) * (1 + 1 / 2) * M := by gcongr
      _ ≤ M := by linarith
  have hPZ_nn : ∀ ω, 0 ≤ PZ ω := fun ω ↦ Finset.prod_nonneg fun k hk ↦ hZ_nn k hk ω
  have hPZ_meas : Measurable PZ := Finset.measurable_prod s fun k hk ↦ hZ_meas k hk
  have hPZ_bound : ∀ ω, |PZ ω| ≤ ∏ _k ∈ s, Real.exp (lam * M) := fun ω ↦ by
    rw [abs_of_nonneg (hPZ_nn ω)]
    exact Finset.prod_le_prod₀ (fun k hk ↦ hZ_nn k hk ω) fun k hk ↦ hZ_le k hk ω
  have hPZ_int : Integrable PZ μ := integrable_of_measurable_abs_le hPZ_meas hPZ_bound
  have hPZ_mean : ∫ ω, PZ ω ∂μ = 1 := by
    have hprod := integral_prod_comp_of_iIndepFun hind₁ hξ₁_meas
      (φ := fun k x ↦ Real.exp (lam * x) / m k)
      (fun k _ ↦ (Real.continuous_exp.measurable.comp (measurable_id.const_mul lam)).div_const _)
      (B := fun _ ↦ Real.exp (lam * M))
      (fun k hk ω ↦ by
        change |Z k ω| ≤ Real.exp (lam * M)
        rw [abs_of_nonneg (hZ_nn k hk ω)]; exact hZ_le k hk ω)
    exact hprod.trans ((Finset.prod_congr rfl fun k hk ↦ hZ_mean k hk).trans Finset.prod_const_one)
  have h_tilted_var : ∫ ω, (S₁ ω - μsum) ^ 2 * PZ ω ∂μ ≤ Real.exp (lam * M) * V := by
    have h_expand : ∀ ω, (S₁ ω - μsum) ^ 2 * PZ ω =
        ∑ i ∈ s, ∑ j ∈ s, (ξ₁ i ω - μt i) * (ξ₁ j ω - μt j) * PZ ω := fun ω ↦ by
      have hsub : S₁ ω - μsum = ∑ i ∈ s, (ξ₁ i ω - μt i) := by
        simp only [S₁, μsum, Finset.sum_sub_distrib]
      rw [hsub, sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have h_term_int : ∀ i ∈ s, ∀ j ∈ s,
        Integrable (fun ω ↦ (ξ₁ i ω - μt i) * (ξ₁ j ω - μt j) * PZ ω) μ := fun i hi j hj ↦
      integrable_of_measurable_abs_le
        ((((hξ₁_meas i hi).sub_const _).mul ((hξ₁_meas j hj).sub_const _)).mul hPZ_meas)
        (B := 4 * M ^ 2 * ∏ _k ∈ s, Real.exp (lam * M)) fun ω ↦ by
          have hi_b : |ξ₁ i ω - μt i| ≤ 2 * M :=
            (abs_sub _ _).trans (by linarith [hξ₁_bound i hi ω, hμt_abs i hi])
          have hj_b : |ξ₁ j ω - μt j| ≤ 2 * M :=
            (abs_sub _ _).trans (by linarith [hξ₁_bound j hj ω, hμt_abs j hj])
          rw [abs_mul, abs_mul]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul hi_b hj_b (abs_nonneg _) (by positivity))
            (abs_nonneg _)).trans (by have := hPZ_bound ω; nlinarith)
    have h_cross_zero : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        ∫ ω, (ξ₁ i ω - μt i) * (ξ₁ j ω - μt j) * PZ ω ∂μ = 0 := fun i hi j hj hij ↦ by
      let φ : ι → ℝ → ℝ := fun k x ↦
        if k = i then (x - μt i) * (Real.exp (lam * x) / m i)
        else if k = j then (x - μt j) * (Real.exp (lam * x) / m j)
        else Real.exp (lam * x) / m k
      have hprod_pt : ∀ ω, (ξ₁ i ω - μt i) * (ξ₁ j ω - μt j) * PZ ω =
          ∏ k ∈ s, φ k (ξ₁ k ω) := fun ω ↦ by
        have h1 := Finset.mul_prod_erase s (fun k ↦ φ k (ξ₁ k ω)) hi
        have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
        have h2 := Finset.mul_prod_erase (s.erase i) (fun k ↦ φ k (ξ₁ k ω)) hj_er
        have h_rest : ∏ k ∈ (s.erase i).erase j, φ k (ξ₁ k ω) =
            ∏ k ∈ (s.erase i).erase j, Z k ω := Finset.prod_congr rfl fun k hk ↦ by
          simp [φ, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
            (Finset.mem_erase.mp hk).1, Z]
        have hZ1 := Finset.mul_prod_erase s (fun k ↦ Z k ω) hi
        have hZ2 := Finset.mul_prod_erase (s.erase i) (fun k ↦ Z k ω) hj_er
        rw [← h1, ← h2, h_rest]; simp only [φ, ↓reduceIte, hij.symm]
        dsimp only [PZ, Z] at hZ1 hZ2 ⊢; rw [← hZ1, ← hZ2]; ring
      simp_rw [hprod_pt]
      rw [integral_prod_comp_of_iIndepFun hind₁ hξ₁_meas
        (fun k _ ↦ by dsimp only [φ]; split_ifs <;> fun_prop)
        (B := fun _ ↦ (2 * M + 1) * Real.exp (lam * M))
        (fun k hk ω ↦ by
          dsimp only [φ]; split_ifs with hki hkj
          · subst hki; change |(ξ₁ k ω - μt k) * Z k ω| ≤ _
            rw [abs_mul, abs_of_nonneg (hZ_nn k hk ω)]
            exact mul_le_mul ((abs_sub _ _).trans (by linarith [hξ₁_bound k hk ω, hμt_abs k hk]))
              (hZ_le k hk ω) (hZ_nn k hk ω) (by positivity)
          · subst hkj; change |(ξ₁ k ω - μt k) * Z k ω| ≤ _
            rw [abs_mul, abs_of_nonneg (hZ_nn k hk ω)]
            exact mul_le_mul ((abs_sub _ _).trans (by linarith [hξ₁_bound k hk ω, hμt_abs k hk]))
              (hZ_le k hk ω) (hZ_nn k hk ω) (by positivity)
          · change |Z k ω| ≤ _; rw [abs_of_nonneg (hZ_nn k hk ω)]
            exact (hZ_le k hk ω).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)))]
      refine Finset.prod_eq_zero hi ?_
      simp only [φ, ↓reduceIte]
      have h1_int : Integrable (fun ω ↦ ξ₁ i ω * Z i ω) μ :=
        integrable_of_measurable_abs_le ((hξ₁_meas i hi).mul (hZ_meas i hi))
          (B := M * Real.exp (lam * M)) fun ω ↦ by
            rw [abs_mul, abs_of_nonneg (hZ_nn i hi ω)]
            exact mul_le_mul (hξ₁_bound i hi ω) (hZ_le i hi ω) (hZ_nn i hi ω) hM_nn
      have hZi_int : Integrable (Z i) μ :=
        integrable_of_measurable_abs_le (hZ_meas i hi)
          (B := Real.exp (lam * M)) fun ω ↦ by
            rw [abs_of_nonneg (hZ_nn i hi ω)]; exact hZ_le i hi ω
      have hrew : (fun ω ↦ (ξ₁ i ω - μt i) * (Real.exp (lam * ξ₁ i ω) / m i)) =
          fun ω ↦ ξ₁ i ω * Z i ω - μt i * Z i ω := by ext ω; dsimp only [Z]; ring
      rw [hrew, integral_sub (f := fun ω ↦ ξ₁ i ω * Z i ω) (g := fun ω ↦ μt i * Z i ω)
        h1_int (hZi_int.const_mul (μt i)), integral_const_mul, hZ_mean i hi, mul_one]
      simp [μt]
    have h_diag_le : ∀ i ∈ s,
        ∫ ω, (ξ₁ i ω - μt i) * (ξ₁ i ω - μt i) * PZ ω ∂μ ≤ Real.exp (lam * M) * v i :=
        fun i hi ↦ by
      let φ : ι → ℝ → ℝ := fun k x ↦
        if k = i then (x - μt i) ^ 2 * (Real.exp (lam * x) / m i)
        else Real.exp (lam * x) / m k
      have hprod_pt : ∀ ω, (ξ₁ i ω - μt i) * (ξ₁ i ω - μt i) * PZ ω =
          ∏ k ∈ s, φ k (ξ₁ k ω) := fun ω ↦ by
        have h1 := Finset.mul_prod_erase s (fun k ↦ φ k (ξ₁ k ω)) hi
        have hZ1 := Finset.mul_prod_erase s (fun k ↦ Z k ω) hi
        have h_rest : ∏ k ∈ s.erase i, φ k (ξ₁ k ω) = ∏ k ∈ s.erase i, Z k ω :=
          Finset.prod_congr rfl fun k hk ↦ by simp [φ, (Finset.mem_erase.mp hk).1, Z]
        rw [← h1, h_rest]; simp only [φ, ↓reduceIte]
        dsimp only [PZ, Z] at hZ1 ⊢; rw [← hZ1]; ring
      simp_rw [hprod_pt]
      rw [integral_prod_comp_of_iIndepFun hind₁ hξ₁_meas
        (fun k _ ↦ by dsimp only [φ]; split_ifs <;> fun_prop)
        (B := fun _ ↦ (4 * M ^ 2 + 1) * Real.exp (lam * M))
        (fun k hk ω ↦ by
          dsimp only [φ]; split_ifs with hki
          · subst hki; change |(ξ₁ k ω - μt k) ^ 2 * Z k ω| ≤ _
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hZ_nn k hk ω)]
            have habs : |ξ₁ k ω - μt k| ≤ 2 * M :=
              (abs_sub _ _).trans (by linarith [hξ₁_bound k hk ω, hμt_abs k hk])
            have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rw [sq_abs] at hsq
            exact mul_le_mul (by linarith) (hZ_le k hk ω) (hZ_nn k hk ω) (by positivity)
          · change |Z k ω| ≤ _; rw [abs_of_nonneg (hZ_nn k hk ω)]
            exact (hZ_le k hk ω).trans
              (le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)))]
      rw [← Finset.mul_prod_erase s _ hi]
      have h_er_one : ∏ k ∈ s.erase i, ∫ ω, φ k (ξ₁ k ω) ∂μ = 1 :=
        (Finset.prod_congr rfl fun k hk ↦ by simp [φ, (Finset.mem_erase.mp hk).1, Z]).trans
          ((Finset.prod_congr rfl fun k hk ↦ hZ_mean k (Finset.mem_erase.mp hk).2).trans
            Finset.prod_const_one)
      rw [h_er_one, mul_one]; simp only [φ, ↓reduceIte]
      have hZi_int : Integrable (Z i) μ :=
        integrable_of_measurable_abs_le (hZ_meas i hi)
          (B := Real.exp (lam * M)) fun ω ↦ by
            rw [abs_of_nonneg (hZ_nn i hi ω)]; exact hZ_le i hi ω
      have h1_int : Integrable (fun ω ↦ ξ₁ i ω ^ 2 * Z i ω) μ :=
        integrable_of_measurable_abs_le (((hξ₁_meas i hi).pow_const 2).mul (hZ_meas i hi))
          (B := M ^ 2 * Real.exp (lam * M)) fun ω ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hZ_nn i hi ω), ← sq_abs]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hξ₁_bound i hi ω) 2)
              (hZ_le i hi ω) (hZ_nn i hi ω) (sq_nonneg _)
      have h2_int : Integrable (fun ω ↦ ξ₁ i ω * Z i ω) μ :=
        integrable_of_measurable_abs_le ((hξ₁_meas i hi).mul (hZ_meas i hi))
          (B := M * Real.exp (lam * M)) fun ω ↦ by
            rw [abs_mul, abs_of_nonneg (hZ_nn i hi ω)]
            exact mul_le_mul (hξ₁_bound i hi ω) (hZ_le i hi ω) (hZ_nn i hi ω) hM_nn
      have h_id : ∫ ω, (ξ₁ i ω - μt i) ^ 2 * Z i ω ∂μ =
          (∫ ω, ξ₁ i ω ^ 2 * Z i ω ∂μ) - μt i ^ 2 := by
        have hrew : (fun ω ↦ (ξ₁ i ω - μt i) ^ 2 * Z i ω) =
            fun ω ↦ (ξ₁ i ω ^ 2 * Z i ω - 2 * μt i * (ξ₁ i ω * Z i ω)) + μt i ^ 2 * Z i ω := by
          ext ω; ring
        rw [hrew, integral_add
          (f := fun ω ↦ ξ₁ i ω ^ 2 * Z i ω - 2 * μt i * (ξ₁ i ω * Z i ω))
          (g := fun ω ↦ μt i ^ 2 * Z i ω)
          (h1_int.sub (h2_int.const_mul _)) (hZi_int.const_mul _),
          integral_sub (f := fun ω ↦ ξ₁ i ω ^ 2 * Z i ω)
          (g := fun ω ↦ 2 * μt i * (ξ₁ i ω * Z i ω)) h1_int (h2_int.const_mul _),
          integral_const_mul, integral_const_mul, hZ_mean i hi, mul_one]
        dsimp only [μt]; ring
      change ∫ ω, (ξ₁ i ω - μt i) ^ 2 * Z i ω ∂μ ≤ _
      rw [h_id]
      have h_sq_le : ∫ ω, ξ₁ i ω ^ 2 * Z i ω ∂μ ≤ Real.exp (lam * M) * v i :=
        (integral_mono h1_int ((hξ₁2_int i hi).const_mul _) fun ω ↦ by
          rw [mul_comm (Real.exp (lam * M))]
          exact mul_le_mul_of_nonneg_left (hZ_le i hi ω) (sq_nonneg _)).trans_eq
          (integral_const_mul _ _)
      linarith [sq_nonneg (μt i)]
    simp_rw [h_expand]
    rw [integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ h_term_int i hi j hj]
    calc ∑ i ∈ s, ∫ ω, ∑ j ∈ s, (ξ₁ i ω - μt i) * (ξ₁ j ω - μt j) * PZ ω ∂μ
        = ∑ i ∈ s, ∑ j ∈ s, ∫ ω, (ξ₁ i ω - μt i) * (ξ₁ j ω - μt j) * PZ ω ∂μ :=
          Finset.sum_congr rfl fun i hi ↦ integral_finsetSum s fun j hj ↦ h_term_int i hi j hj
      _ = ∑ i ∈ s, ∫ ω, (ξ₁ i ω - μt i) * (ξ₁ i ω - μt i) * PZ ω ∂μ := Finset.sum_congr rfl
          fun i hi ↦ by
            rw [← Finset.add_sum_erase s _ hi, Finset.sum_eq_zero fun j hj ↦
              h_cross_zero i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm,
              add_zero]
      _ ≤ ∑ i ∈ s, Real.exp (lam * M) * v i := Finset.sum_le_sum h_diag_le
      _ = Real.exp (lam * M) * V := by rw [← Finset.mul_sum, hV_eq]
  set h : ℝ := 2 * Real.exp (lam * M / 2) * Real.sqrt V
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_sq : h ^ 2 = 4 * Real.exp (lam * M) * V := by
    dsimp only [h]; rw [mul_pow, mul_pow, Real.sq_sqrt hV.le, ← Real.exp_natCast_mul]; ring_nf
  let A : Set Ω := {ω | |S₁ ω - μsum| ≤ h}
  have hS₁_meas : Measurable S₁ := Finset.measurable_sum s fun i hi ↦ hξ₁_meas i hi
  have hA_meas : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp (hS₁_meas.sub_const μsum)) measurable_const
  have hS₁_sub_bound : ∀ ω, |S₁ ω - μsum| ≤ 2 * s.card * M := fun ω ↦ by
    have hsub : S₁ ω - μsum = ∑ i ∈ s, (ξ₁ i ω - μt i) := by simp [S₁, μsum, Finset.sum_sub_distrib]
    rw [hsub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ s, |ξ₁ i ω - μt i|
        ≤ ∑ _i ∈ s, (2 * M) := Finset.sum_le_sum fun i hi ↦
          (abs_sub _ _).trans (by linarith [hξ₁_bound i hi ω, hμt_abs i hi])
      _ = 2 * s.card * M := by simp; ring
  have h_var_int : Integrable (fun ω ↦ (S₁ ω - μsum) ^ 2 * PZ ω) μ :=
    integrable_of_measurable_abs_le ((((hS₁_meas.sub_const μsum).pow_const 2)).mul hPZ_meas)
      (B := (2 * s.card * M) ^ 2 * ∏ _k ∈ s, Real.exp (lam * M)) fun ω ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hS₁_sub_bound ω) 2)
          (hPZ_bound ω) (abs_nonneg _) (sq_nonneg _)
  have hAc_le : ∫ ω, Aᶜ.indicator PZ ω ∂μ ≤ 1 / 4 := by
    have hmul : h ^ 2 * ∫ ω, Aᶜ.indicator PZ ω ∂μ ≤ Real.exp (lam * M) * V := by
      rw [← integral_const_mul]
      refine (integral_mono ((hPZ_int.indicator hA_meas.compl).const_mul _) h_var_int fun ω ↦ ?_)
        |>.trans h_tilted_var
      by_cases hω : ω ∈ A
      · rw [indicator_of_notMem (by simp [hω]), mul_zero]
        exact mul_nonneg (sq_nonneg _) (hPZ_nn ω)
      · rw [indicator_of_mem (by simp [hω])]
        have hsq : h ^ 2 ≤ (S₁ ω - μsum) ^ 2 := by
          rw [← sq_abs (S₁ ω - μsum)]; exact pow_le_pow_left₀ hh_pos.le (not_le.mp hω).le 2
        exact mul_le_mul_of_nonneg_right hsq (hPZ_nn ω)
    exact le_of_mul_le_mul_left (by linarith [hh_sq] : h ^ 2 * ∫ ω, Aᶜ.indicator PZ ω ∂μ ≤
      h ^ 2 * (1 / 4)) (sq_pos_of_pos hh_pos)
  have hA_ge : (3 / 4 : ℝ) ≤ ∫ ω, A.indicator PZ ω ∂μ := by
    have hsum : (fun ω ↦ A.indicator PZ ω + Aᶜ.indicator PZ ω) = PZ := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    have h_int_sum := integral_add (hPZ_int.indicator hA_meas) (hPZ_int.indicator hA_meas.compl)
    rw [hsum, hPZ_mean] at h_int_sum; linarith
  let Mprod : ℝ := ∏ i ∈ s, m i
  have hMprod_pos : 0 < Mprod := Finset.prod_pos fun i hi ↦ hm_pos i hi
  have hPZ_eq : ∀ ω, PZ ω = Real.exp (lam * S₁ ω) / Mprod := fun ω ↦ by
    dsimp only [PZ, Z, S₁, Mprod]; rw [Finset.mul_sum, Real.exp_sum, Finset.prod_div_distrib]
  have hA_upper : ∫ ω, A.indicator PZ ω ∂μ ≤
      μ.real A * (Real.exp (lam * μsum + lam * h) / Mprod) := by
    set C_up : ℝ := Real.exp (lam * μsum + lam * h) / Mprod
    refine (integral_mono (hPZ_int.indicator hA_meas) ((integrable_const C_up).indicator hA_meas)
      fun ω ↦ ?_).trans_eq (by rw [integral_indicator_const _ hA_meas, smul_eq_mul])
    by_cases hω : ω ∈ A
    · simp only [hω, indicator_of_mem, hPZ_eq ω, C_up]
      have hω' : |S₁ ω - μsum| ≤ h := hω
      have hS_le : S₁ ω ≤ μsum + h := by linarith [(abs_le.mp hω').2]
      exact div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hS_le hlam.le])) hMprod_pos.le
    · simp [hω]
  have h_meas_A : (3 / 4 : ℝ) * Mprod * Real.exp (-(lam * μsum) - lam * h) ≤ μ.real A := by
    have hpos : 0 < Mprod * Real.exp (-(lam * μsum) - lam * h) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (hA_ge.trans hA_upper) hpos.le
    have hexp : Real.exp (lam * μsum + lam * h) * Real.exp (-(lam * μsum) - lam * h) = 1 := by
      rw [← Real.exp_add]; simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    have hrhs : μ.real A * (Real.exp (lam * μsum + lam * h) / Mprod) *
        (Mprod * Real.exp (-(lam * μsum) - lam * h)) = μ.real A := by
      calc μ.real A * (Real.exp (lam * μsum + lam * h) / Mprod) *
            (Mprod * Real.exp (-(lam * μsum) - lam * h))
        = μ.real A * ((Real.exp (lam * μsum + lam * h) / Mprod * Mprod) *
            Real.exp (-(lam * μsum) - lam * h)) := by ring
      _ = μ.real A := by rw [div_mul_cancel₀ _ hMprod_pos.ne', hexp, mul_one]
    linarith
  have hMprod_ge : Real.exp ((1 / 2) * (1 - lam * M) * lam ^ 2 * V) ≤ Mprod := by
    rw [show (1 / 2) * (1 - lam * M) * lam ^ 2 * V =
      ∑ i ∈ s, (1 / 2) * (1 - lam * M) * lam ^ 2 * v i by rw [← hV_eq, Finset.mul_sum],
      Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hm_ge_exp
  have hμsum_hi : μsum ≤ lam * (1 + lam * M) * V :=
    (Finset.sum_le_sum fun i hi ↦ (hμt_bounds i hi).2).trans_eq (by rw [← Finset.mul_sum, hV_eq])
  have hμsum_lo : lam * (1 - 2 * lam * M) * V ≤ μsum := by
    have hexp_ge : 1 - 2 * lam * M ≤ Real.exp (-(lam * M)) * (1 - lam * M) := by
      have h1 : 1 - lam * M ≤ Real.exp (-(lam * M)) := by
        linarith [Real.add_one_le_exp (-(lam * M))]
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - lam * M)
      nlinarith [sq_nonneg (lam * M)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hlam.le) hV.le).trans
      (( by rw [← hV_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring :
        _ = ∑ i ∈ s, lam * Real.exp (-(lam * M)) * (1 - lam * M) * v i).trans_le
        (Finset.sum_le_sum fun i hi ↦ (hμt_bounds i hi).1))
  have hexp_lo :
      (3 / 4 : ℝ) * Real.exp (-(1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V - lam * h) ≤
        (3 / 4 : ℝ) * Mprod * Real.exp (-(lam * μsum) - lam * h) := by
    have h1 : Real.exp (-(lam * (lam * (1 + lam * M) * V)) - lam * h) ≤
        Real.exp (-(lam * μsum) - lam * h) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hμsum_hi hlam.le])
    have halg_exp : -(1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V - lam * h =
        (1 / 2) * (1 - lam * M) * lam ^ 2 * V + (-(lam * (lam * (1 + lam * M) * V)) - lam * h) := by
      ring
    rw [halg_exp, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hMprod_ge (by norm_num)) h1
      (Real.exp_pos _).le (mul_nonneg (by norm_num) hMprod_pos.le)
  have hA_sub : A ⊆ {ω | lam * (1 - 2 * lam * M) * V - h ≤ S₁ ω} := fun ω hω ↦ by
    have hω' : |S₁ ω - μsum| ≤ h := hω
    simp only [Set.mem_ofPred_eq]; linarith [(abs_le.mp hω').1]
  have hS_ae : ({ω | lam * (1 - 2 * lam * M) * V - h ≤ S₁ ω} : Set Ω) =ᵐ[μ]
      {ω | lam * (1 - 2 * lam * M) * V - h ≤ ∑ i ∈ s, ξ i ω} := by
    filter_upwards [(Filter.eventually_all_finset s).mpr fun i _ ↦ hξ₁_ae i] with ω hω
    simp [show S₁ ω = ∑ i ∈ s, ξ i ω from Finset.sum_congr rfl fun i hi ↦ hω i hi]
  calc (3 / 4 : ℝ) * Real.exp (-(1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V -
        2 * lam * Real.exp (lam * M / 2) * Real.sqrt V)
      = (3 / 4 : ℝ) * Real.exp (-(1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V - lam * h) := by
          dsimp only [h]; ring_nf
    _ ≤ (3 / 4 : ℝ) * Mprod * Real.exp (-(lam * μsum) - lam * h) := hexp_lo
    _ ≤ μ.real A := h_meas_A
    _ ≤ μ.real {ω | lam * (1 - 2 * lam * M) * V - h ≤ S₁ ω} := measureReal_mono hA_sub
    _ = μ.real {ω | lam * (1 - 2 * lam * M) * V -
          2 * Real.exp (lam * M / 2) * Real.sqrt V ≤ ∑ i ∈ s, ξ i ω} := measureReal_congr hS_ae

/-- **Kolmogorov's exponential lower-tail inequality (sub-Gaussian threshold form)**: for mutually
independent, almost-everywhere measurable, centered real random variables `(ξ i)_{i ∈ s}` with
`|ξ i| ≤ M` a.e. and `V = ∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ > 0`, and any `ε ∈ (0, 1]`, setting
`δ = min (ε / 20) (1 / 8)`, whenever `t > 0` satisfies `4 * √V ≤ δ * t` and
`(1 + 4 * δ) * t * M ≤ δ * V`, one has
`(3 / 4) * exp (-(1 + ε) * t ^ 2 / (2 * V)) ≤ μ.real {ω | t ≤ ∑ i ∈ s, ξ i ω}`. -/
theorem le_measureReal_sum_ge_of_abs_le {ξ : ι → Ω → ℝ}
    (hind : iIndepFun ξ μ) {s : Finset ι} (hξ : ∀ i ∈ s, AEMeasurable (ξ i) μ)
    (hmean : ∀ i ∈ s, ∫ ω, ξ i ω ∂μ = 0) {M t ε : ℝ}
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |ξ i ω| ≤ M)
    (hV : 0 < ∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 < t)
    (ht_lo : 4 * Real.sqrt (∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ) ≤ min (ε / 20) (1 / 8) * t)
    (ht_hi : (1 + 4 * min (ε / 20) (1 / 8)) * t * M ≤
      min (ε / 20) (1 / 8) * (∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ)) :
    (3 / 4 : ℝ) * Real.exp (-(1 + ε) * t ^ 2 / (2 * ∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ)) ≤
      μ.real {ω | t ≤ ∑ i ∈ s, ξ i ω} := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let V : ℝ := ∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂μ
  have hV' : 0 < V := hV
  let δ : ℝ := min (ε / 20) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_eighth : δ ≤ 1 / 8 := min_le_right _ _
  have hδ_eps : δ ≤ ε / 20 := min_le_left _ _
  let lam : ℝ := (1 + 4 * δ) * t / V
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hlamM_le_δ : lam * M ≤ δ := by
    dsimp only [lam]; rw [div_mul_eq_mul_div, div_le_iff₀ hV']; exact ht_hi
  have hlamM_half : lam * M ≤ 1 / 2 := hlamM_le_δ.trans (by linarith)
  have hexp_lt2 : Real.exp (lam * M / 2) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith [hlamM_half])).trans exp_half_lt_two.le
  have h_shift_le : 2 * Real.exp (lam * M / 2) * Real.sqrt V ≤ δ * t := by
    calc 2 * Real.exp (lam * M / 2) * Real.sqrt V ≤ 2 * 2 * Real.sqrt V := by gcongr
      _ = 4 * Real.sqrt V := by ring
      _ ≤ δ * t := ht_lo
  have h_thresh_ge : t ≤ lam * (1 - 2 * lam * M) * V -
      2 * Real.exp (lam * M / 2) * Real.sqrt V := by
    have hlamV : lam * V = (1 + 4 * δ) * t := div_mul_cancel₀ _ hV'.ne'
    have h1 : (1 + δ) * t ≤ lam * (1 - 2 * lam * M) * V := by
      rw [show lam * (1 - 2 * lam * M) * V = (lam * V) * (1 - 2 * (lam * M)) by ring, hlamV]
      have h2 : 1 + δ ≤ (1 + 4 * δ) * (1 - 2 * δ) := by nlinarith [sq_nonneg δ]
      have h3 : (1 + 4 * δ) * (1 - 2 * δ) ≤ (1 + 4 * δ) * (1 - 2 * (lam * M)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact (mul_le_mul_of_nonneg_right (h2.trans h3) ht.le).trans_eq (by ring)
    linarith
  have h_exp_le :
      (1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V +
          2 * lam * Real.exp (lam * M / 2) * Real.sqrt V ≤
        (1 + ε) * t ^ 2 / (2 * V) := by
    have h1 : (1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V ≤
        (1 / 2) * (1 + 3 * δ) * (1 + 4 * δ) ^ 2 * (t ^ 2 / V) := by
      have hsq : lam ^ 2 * V = (1 + 4 * δ) ^ 2 * (t ^ 2 / V) := by
        dsimp only [lam]; field_simp [hV'.ne']
      calc (1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V
          = ((1 / 2) * (1 + 3 * lam * M)) * (lam ^ 2 * V) := by ring
        _ ≤ ((1 / 2) * (1 + 3 * δ)) * (lam ^ 2 * V) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) hV'.le)
        _ = (1 / 2) * (1 + 3 * δ) * (1 + 4 * δ) ^ 2 * (t ^ 2 / V) := by rw [hsq]; ring
    have h2 : 2 * lam * Real.exp (lam * M / 2) * Real.sqrt V ≤
        (1 + 4 * δ) * δ * (t ^ 2 / V) := by
      calc 2 * lam * Real.exp (lam * M / 2) * Real.sqrt V
          = lam * (2 * Real.exp (lam * M / 2) * Real.sqrt V) := by ring
        _ ≤ lam * (δ * t) := mul_le_mul_of_nonneg_left h_shift_le hlam_pos.le
        _ = (1 + 4 * δ) * δ * (t ^ 2 / V) := by dsimp only [lam]; field_simp [hV'.ne']
    have hcoeff : (1 / 2) * (1 + 3 * δ) * (1 + 4 * δ) ^ 2 + (1 + 4 * δ) * δ ≤ (1 + ε) / 2 := by
      have hpoly : (1 + 3 * δ) * (1 + 4 * δ) ^ 2 + 2 * (1 + 4 * δ) * δ ≤ 1 + 20 * δ := by
        nlinarith [sq_nonneg δ]
      linarith
    exact (by linarith : _ ≤ ((1 / 2) * (1 + 3 * δ) * (1 + 4 * δ) ^ 2 + (1 + 4 * δ) * δ) *
      (t ^ 2 / V)).trans ((mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by ring))
  have h_tilted := hind.le_measureReal_sum_ge_tilted_of_abs_le hξ hmean hb hV hlam_pos hlamM_half
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    (h_tilted.trans (measureReal_mono fun ω hω ↦ h_thresh_ge.trans hω))
  change -(1 + ε) * t ^ 2 / (2 * V) ≤
    -(1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V - 2 * lam * Real.exp (lam * M / 2) * Real.sqrt V
  rw [show -(1 + ε) * t ^ 2 / (2 * V) = -((1 + ε) * t ^ 2 / (2 * V)) by ring,
    show -(1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V -
        2 * lam * Real.exp (lam * M / 2) * Real.sqrt V =
      -((1 / 2) * (1 + 3 * lam * M) * lam ^ 2 * V +
        2 * lam * Real.exp (lam * M / 2) * Real.sqrt V) by ring]
  exact neg_le_neg h_exp_le

end iIndepFun

end ProbabilityTheory
