/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralOperator.HarrisKernel
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Harris's Perron–Frobenius Theorem for Uniformly Positive Iterated Kernels

Establishes Harris's Theorem 10.1 (1963, *The Theory of Branching Processes*, Chapter III,
pp. 67–68) for bounded nonnegative measurable integral kernels `m : T → T → ℝ` on a finite-measure
space `(T, μ)` with `0 < μ Set.univ` whose `(k₀ + 1)`-th iterate `iteratedKernel μ m k₀` is
uniformly bounded above and below by positive constants `0 < aMin ≤ aMax`
(`MeasureTheory.IsHarrisKernel`).

Using elementary projective oscillation contraction of `A = (kernelOp μ m)^[k₀ + 1]`, we construct
the unique positive dominant eigenvalue `ρ > 0`, bounded uniformly positive measurable right and
adjoint eigenfunctions `f, g` normalized by `∫ x, f x * g x ∂μ = 1` (via Chapman–Kolmogorov),
uniform geometric convergence
`|iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y| ≤ C₁ * (f x * g y) * Δ ^ (n + 1)`, and
uniqueness up to positive scalar for integrable nonnegative (not a.e. zero) eigenfunctions.
Also proves eigenfunction continuity from iterated-kernel continuity, weak and strict eigenvalue
monotonicity, `Lᵖ(μ)` / `L²(μ)` regularity with exact Gelfand spectral radius
`gelfandRadius (regularKernelCLM m p hreg) = ρ`, and explicit examples on `[0, 1]`.

## Main declarations

- `kernelOp_ratio_contraction`.
- `harris_perron_frobenius`, `harris_perron_frobenius_ae_unique_right`,
  `harris_perron_frobenius_ae_unique_left`, `harrisEigenvalue`, `harrisEigenvalue_def`,
  `harrisEigenvalue_pos`, `harrisEigenvalue_eq_of_right_eigenfunction`,
  `harrisEigenvalue_eq_of_left_eigenfunction`, `harrisEigenvalue_flip`, `harrisEigenvalue_mono`,
  `harrisEigenvalue_mono_of_le`, `harrisEigenvalue_strictMono`.
- `continuous_eigenfunction_of_continuous_iteratedKernel`,
  `continuous_adjoint_eigenfunction_of_continuous_iteratedKernel`.
- `isRegularKernelLp_of_bdd`, `isRegularKernelLp_two_of_bdd`, `norm_regularKernelCLM_le_of_bdd`,
  `regularKernelCLM_toLp_eigenfunction`, `gelfandRadius_regularKernelCLM_eq`,
  `regularKernelCLM_two_harris_spectral`.
- `isHarrisKernel_const_one_unitIcc`, `harrisEigenvalue_const_one_unitIcc`,
  `gelfandRadius_regularKernelCLM_const_one_unitIcc`, `not_isHarrisKernel_zero`,
  `not_isHarrisKernel_zero_unitIcc`.

## References

* Michel Dekking, Karoly Simon, Balazs Szekely, Nora Szekeres, *The interior of randomly
  perturbed self-similar sets on the line*, arXiv:2305.00246 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Function Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Private integrability and iteration helpers -/

section IteratedCalculus

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

private theorem int_of_abs [IsFiniteMeasure μ] {f : T → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (.of_forall hB)

private theorem int_of_nonneg [IsFiniteMeasure μ] {f : T → ℝ} (hf : Measurable f)
    (hnn : ∀ x, 0 ≤ f x) {B : ℝ} (hB : ∀ x, f x ≤ B) : Integrable f μ :=
  int_of_abs hf fun x ↦ by rw [abs_of_nonneg (hnn x)]; exact hB x

private theorem int_bdd_mul {K h : T → ℝ} (hK : Measurable K) {B : ℝ}
    (hB : ∀ y, |K y| ≤ B) (hh : Integrable h μ) : Integrable (fun y ↦ K y * h y) μ :=
  (hh.norm.const_mul (max B 0)).mono' (hK.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hB y).trans (le_max_left _ _)) (norm_nonneg _))

private theorem int_slice_mul {m : T → T → ℝ} (hm_m : Measurable (uncurry m))
    (hm_nn : ∀ x y, 0 ≤ m x y) {M : ℝ} (hM : ∀ x y, m x y ≤ M) {h : T → ℝ} (hh : Integrable h μ)
    (x : T) : Integrable (fun y ↦ m x y * h y) μ :=
  int_bdd_mul (hm_m.comp measurable_prodMk_left)
    (fun y ↦ by rw [abs_of_nonneg (hm_nn x y)]; exact hM x y) hh

private theorem tendsto_mul_pow_succ {C Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1) :
    Tendsto (fun n : ℕ ↦ C * Δ ^ (n + 1)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hΔ0 hΔ1).comp (tendsto_add_atTop_nat 1)).const_mul C

private theorem iterate_eigenfunction {m : T → T → ℝ} {ρ : ℝ} {f : T → ℝ}
    (hf_eig : ∀ x, kernelOp μ m f x = ρ * f x) (n : ℕ) (x : T) :
    ((kernelOp μ m)^[n] f) x = ρ ^ n * f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', show (kernelOp μ m)^[n] f = fun y ↦ ρ ^ n * f y from
      funext ih, kernelOp_const_mul, hf_eig x, pow_succ']; ring

private theorem int_iterated_right [IsFiniteMeasure μ] {m : T → T → ℝ}
    (hm_m : Measurable (uncurry m)) (hm_nn : ∀ x y, 0 ≤ m x y)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y, m x y ≤ M) (n : ℕ) (y : T) :
    Integrable (fun τ ↦ iteratedKernel μ m n τ y) μ :=
  int_of_nonneg ((measurable_iteratedKernel hm_m n).comp measurable_prodMk_right)
    (fun τ ↦ iteratedKernel_nonneg μ hm_nn n τ y)
    (fun τ ↦ iteratedKernel_le hm_m hm_nn hM0 hM n τ y)

end IteratedCalculus

/-! ### Section 2: Projective oscillation contraction -/

section OscillationContraction

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

private def contractStep (μ : Measure T) (aMin aMax : ℝ) (u v : T → ℝ) (LU : ℝ × ℝ) : ℝ × ℝ :=
  let I := ∫ y, v y ∂μ; let P := ∫ y, (u y - LU.1 * v y) ∂μ; let Q := ∫ y, (LU.2 * v y - u y) ∂μ
  (LU.1 + (aMin / aMax) * (P / I), LU.2 - (aMin / aMax) * (Q / I))

private theorem contractStep_spec {K : T → T → ℝ}
    (hK_m : Measurable (uncurry K)) {aMin aMax : ℝ} (haMin : 0 < aMin)
    (hK_b : ∀ x y, aMin ≤ K x y ∧ K x y ≤ aMax)
    {u v : T → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (hv_nn : ∀ x, 0 ≤ v x) (hv_ip : 0 < ∫ y, v y ∂μ)
    {L U : ℝ} (hLU : L ≤ U) (huv : ∀ x, L * v x ≤ u x ∧ u x ≤ U * v x) :
    let res := contractStep μ aMin aMax u v (L, U)
    L ≤ res.1 ∧ res.1 ≤ res.2 ∧ res.2 ≤ U ∧ res.2 - res.1 = (1 - aMin / aMax) * (U - L) ∧
      ∀ x, res.1 * kernelOp μ K v x ≤ kernelOp μ K u x ∧
        kernelOp μ K u x ≤ res.2 * kernelOp μ K v x := by
  obtain ⟨x₀⟩ : Nonempty T := by
    by_contra h; rw [not_nonempty_iff] at h; simp [Subsingleton.elim v 0] at hv_ip
  have haMin_le : aMin ≤ aMax := (hK_b x₀ x₀).1.trans (hK_b x₀ x₀).2
  have haMax : 0 < aMax := haMin.trans_le haMin_le
  let I := ∫ y, v y ∂μ; let P := ∫ y, (u y - L * v y) ∂μ; let Q := ∫ y, (U * v y - u y) ∂μ
  have hP_nn : 0 ≤ P := integral_nonneg fun y ↦ sub_nonneg.mpr (huv y).1
  have hQ_nn : 0 ≤ Q := integral_nonneg fun y ↦ sub_nonneg.mpr (huv y).2
  have hP_int : Integrable (fun y ↦ u y - L * v y) μ := hu.sub (hv.const_mul L)
  have hQ_int : Integrable (fun y ↦ U * v y - u y) μ := (hv.const_mul U).sub hu
  have hPQ : P + Q = (U - L) * I := by
    dsimp only [P, Q, I]
    rw [← integral_add hP_int hQ_int, ← integral_const_mul]
    congr 1; ext y; ring
  have hwidth : (U - (aMin / aMax) * (Q / I)) - (L + (aMin / aMax) * (P / I)) =
      (1 - aMin / aMax) * (U - L) := by
    have : (U - (aMin / aMax) * (Q / I)) - (L + (aMin / aMax) * (P / I)) =
        (U - L) - (aMin / aMax) * ((P + Q) / I) := by ring
    rw [this, hPQ, mul_div_cancel_right₀ _ hv_ip.ne']; ring
  have hLU' : L + (aMin / aMax) * (P / I) ≤ U - (aMin / aMax) * (Q / I) := by
    have := mul_nonneg (sub_nonneg.mpr ((div_le_one haMax).mpr haMin_le)) (sub_nonneg.mpr hLU)
    linarith
  refine ⟨le_add_of_nonneg_right (by positivity), hLU', sub_le_self U (by positivity), hwidth,
    fun x ↦ ?_⟩
  have hK_nn : ∀ a b, 0 ≤ K a b := fun a b ↦ haMin.le.trans (hK_b a b).1
  have hKu := int_slice_mul hK_m hK_nn (fun a b ↦ (hK_b a b).2) hu x
  have hKv := int_slice_mul hK_m hK_nn (fun a b ↦ (hK_b a b).2) hv x
  have hAv_le : kernelOp μ K v x ≤ aMax * I := by
    rw [kernelOp_apply, ← integral_const_mul]
    exact integral_mono hKv (hv.const_mul aMax) fun y ↦
      mul_le_mul_of_nonneg_right (hK_b x y).2 (hv_nn y)
  have hmin : ∀ {w : T → ℝ}, Integrable w μ → (∀ y, 0 ≤ w y) →
      aMin * ∫ y, w y ∂μ ≤ kernelOp μ K w x := fun hw hnn ↦ by
    rw [kernelOp_apply, ← integral_const_mul]
    exact integral_mono (hw.const_mul aMin) (int_slice_mul hK_m hK_nn (fun a b ↦ (hK_b a b).2) hw x)
      fun y ↦ mul_le_mul_of_nonneg_right (hK_b x y).1 (hnn y)
  have hdiffL : aMin * P ≤ kernelOp μ K u x - L * kernelOp μ K v x := by
    rw [← kernelOp_const_mul,
      ← kernelOp_sub hKu (by simpa only [mul_left_comm] using hKv.const_mul L)]
    exact hmin hP_int fun y ↦ sub_nonneg.mpr (huv y).1
  have hdiffU : aMin * Q ≤ U * kernelOp μ K v x - kernelOp μ K u x := by
    rw [← kernelOp_const_mul,
      ← kernelOp_sub (by simpa only [mul_left_comm] using hKv.const_mul U) hKu]
    exact hmin hQ_int fun y ↦ sub_nonneg.mpr (huv y).2
  have hs : ∀ {R : ℝ}, 0 ≤ R → (aMin / aMax) * (R / I) * kernelOp μ K v x ≤ aMin * R := fun hR ↦
    (mul_le_mul_of_nonneg_left hAv_le (by positivity)).trans_eq (by
      field_simp [haMax.ne', hv_ip.ne']
      rw [mul_div_cancel_right₀ _ hv_ip.ne'])
  change (L + (aMin / aMax) * (P / I)) * kernelOp μ K v x ≤ kernelOp μ K u x ∧
    kernelOp μ K u x ≤ (U - (aMin / aMax) * (Q / I)) * kernelOp μ K v x
  exact ⟨by linarith [hs hP_nn], by linarith [hs hQ_nn]⟩

/-- **Projective oscillation contraction**: if `K` satisfies `0 < aMin ≤ K x y ≤ aMax` everywhere
and `L * v ≤ u ≤ U * v` for integrable `u, v` with `v ≥ 0` and `0 < ∫ v ∂μ`, then there exist
`L', U'` with `L ≤ L' ≤ U' ≤ U`, `U' - L' ≤ (1 - aMin / aMax) * (U - L)`, and
`L' * kernelOp μ K v ≤ kernelOp μ K u ≤ U' * kernelOp μ K v`. -/
theorem kernelOp_ratio_contraction {K : T → T → ℝ}
    (hK_meas : Measurable (uncurry K)) {aMin aMax : ℝ} (haMin : 0 < aMin)
    (hK_bounds : ∀ x y, aMin ≤ K x y ∧ K x y ≤ aMax)
    {u v : T → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (hv_nonneg : ∀ x, 0 ≤ v x) (hv_int_pos : 0 < ∫ y, v y ∂μ)
    {L U : ℝ} (hLU : L ≤ U) (huv : ∀ x, L * v x ≤ u x ∧ u x ≤ U * v x) :
    ∃ L' U', L ≤ L' ∧ L' ≤ U' ∧ U' ≤ U ∧
      U' - L' ≤ (1 - aMin / aMax) * (U - L) ∧
      ∀ x, L' * kernelOp μ K v x ≤ kernelOp μ K u x ∧
        kernelOp μ K u x ≤ U' * kernelOp μ K v x :=
  let h := contractStep_spec hK_meas haMin hK_bounds hu hv hv_nonneg hv_int_pos hLU huv
  ⟨_, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1.le, h.2.2.2.2⟩

end OscillationContraction

/-! ### Section 3: Harris's Theorem 10.1, canonical eigenvalue, and monotonicity -/

section HarrisTheorem

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

section PrivateHarrisEngine

private theorem nonempty_of_univ_pos (hμ_pos : 0 < μ Set.univ) : Nonempty T := by
  by_contra h; rw [not_nonempty_iff] at h
  have : (Set.univ : Set T) = ∅ := Set.univ_eq_empty_iff.mpr h; simp [this] at hμ_pos

private theorem delta_props {k₀ : ℕ} {aMin aMax : ℝ} (haMin : 0 < aMin) (hle : aMin ≤ aMax) :
    let θ := max (1 - aMin / aMax) (1 / 2)
    let Δ := θ ^ (1 / ((k₀ + 1 : ℕ) : ℝ))
    0 < θ ∧ θ < 1 ∧ 0 < Δ ∧ Δ < 1 ∧ Δ ^ (k₀ + 1) = θ := by
  have hθ0 : 0 < max (1 - aMin / aMax) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθ1 : max (1 - aMin / aMax) (1 / 2) < 1 :=
    max_lt (sub_lt_self 1 (div_pos haMin (haMin.trans_le hle))) (by norm_num)
  refine ⟨hθ0, hθ1, Real.rpow_pos_of_pos hθ0 _, Real.rpow_lt_one hθ0.le hθ1 (by positivity), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by positivity)), Real.rpow_one]

private theorem harris_conv_upper {m : T → T → ℝ} {ρ fMin fMax gMin gMax Δ C₁ : ℝ}
    {f g : T → ℝ} (hfMin : 0 < fMin) (hgMin : 0 < gMin) (hfMax : 0 ≤ fMax)
    (hf_b : ∀ x, fMin ≤ f x ∧ f x ≤ fMax) (hg_b : ∀ y, gMin ≤ g y ∧ g y ≤ gMax)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hC₁0 : 0 ≤ C₁)
    (hconv : ∀ (n : ℕ) (x y : T),
      |iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y| ≤ C₁ * (f x * g y) * Δ ^ (n + 1))
    (n : ℕ) (x y : T) :
    iteratedKernel μ m n x y / ρ ^ (n + 1) ≤ (1 + C₁) * (fMax * gMax) := by
  have h1 := (abs_sub_le_iff.mp (hconv n x y)).1
  have hfg := mul_le_mul (hf_b x).2 (hg_b y).2 (hgMin.le.trans (hg_b y).1) hfMax
  have hmul : C₁ * (f x * g y) * Δ ^ (n + 1) ≤ C₁ * (fMax * gMax) :=
    (mul_le_of_le_one_right
      (mul_nonneg hC₁0 (mul_nonneg (hfMin.le.trans (hf_b x).1) (hgMin.le.trans (hg_b y).1)))
      (pow_le_one₀ hΔ0.le hΔ1.le)).trans (mul_le_mul_of_nonneg_left hfg hC₁0)
  linarith

section FixedKernel

variable [IsFiniteMeasure μ] {m : T → T → ℝ} (hm_m : Measurable (uncurry m))
  (hm_nn : ∀ x y, 0 ≤ m x y) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y, m x y ≤ M)
include hm_m hm_nn hM0 hM

private theorem meas_bdd_iter {h : T → ℝ} (hh_m : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B)
    (n : ℕ) : Measurable ((kernelOp μ m)^[n] h) ∧
      ∀ x, |((kernelOp μ m)^[n] h) x| ≤ B * (M * μ.real Set.univ) ^ n := by
  induction n with
  | zero => simpa using ⟨hh_m, hB⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', kernelOp_def]
    refine ⟨((hm_m.mul
        (ih.1.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
      fun x ↦ abs_integral_le_integral_abs.trans <| (integral_mono
        (int_slice_mul hm_m hm_nn hM (int_of_abs ih.1 ih.2) x).abs (integrable_const _) fun y ↦ by
          rw [abs_mul, abs_of_nonneg (hm_nn x y)]
          exact mul_le_mul (hM x y) (ih.2 y) (abs_nonneg _) hM0).trans_eq
        (by rw [integral_const, smul_eq_mul, pow_succ]; ring)⟩

private theorem iter_lower {c₁ : ℝ} (hc₁ : 0 < c₁) (hrow : ∀ x, c₁ ≤ ∫ y, m x y ∂μ)
    {v : T → ℝ} (hv_m : Measurable v) {cv Bv : ℝ} (hcv : 0 < cv)
    (hv_b : ∀ x, cv ≤ v x ∧ v x ≤ Bv) (n : ℕ) (x : T) :
    cv * c₁ ^ n ≤ ((kernelOp μ m)^[n] v) x := by
  have hv_abs : ∀ y, |v y| ≤ Bv := fun y ↦ by
    rw [abs_of_nonneg (hcv.le.trans (hv_b y).1)]; exact (hv_b y).2
  induction n generalizing x with
  | zero => simpa using (hv_b x).1
  | succ n ih =>
    rw [Function.iterate_succ_apply', kernelOp_apply]
    have hvn := meas_bdd_iter (μ := μ) hm_m hm_nn hM0 hM hv_m hv_abs n
    have hm_int := int_of_nonneg (μ := μ) (hm_m.comp measurable_prodMk_left) (hm_nn x) (hM x)
    calc cv * c₁ ^ (n + 1) ≤ (cv * c₁ ^ n) * ∫ y, m x y ∂μ := by
          rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (hrow x) (by positivity)
      _ = ∫ y, m x y * (cv * c₁ ^ n) ∂μ := by rw [integral_mul_const, mul_comm]
      _ ≤ ∫ y, m x y * ((kernelOp μ m)^[n] v) y ∂μ := integral_mono (hm_int.mul_const _)
          (int_slice_mul hm_m hm_nn hM (int_of_abs hvn.1 hvn.2) x) fun y ↦
            mul_le_mul_of_nonneg_left (ih y) (hm_nn x y)

private theorem iter_bracket {u v : T → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    {L U : ℝ} (huv : ∀ x, L * v x ≤ u x ∧ u x ≤ U * v x) (r : ℕ) (x : T) :
    L * ((kernelOp μ m)^[r] v) x ≤ ((kernelOp μ m)^[r] u) x ∧
      ((kernelOp μ m)^[r] u) x ≤ U * ((kernelOp μ m)^[r] v) x := by
  cases r with
  | zero => exact huv x
  | succ r =>
    rw [kernelOp_iterate_succ hm_m hm_nn ⟨M, hM⟩ hu, kernelOp_iterate_succ hm_m hm_nn ⟨M, hM⟩ hv,
      ← integral_const_mul, ← integral_const_mul]
    have hK_nn := iteratedKernel_nonneg μ hm_nn r
    have hKu := int_slice_mul (measurable_iteratedKernel hm_m r) hK_nn
      (iteratedKernel_le hm_m hm_nn hM0 hM r) hu x
    have hKv := int_slice_mul (measurable_iteratedKernel hm_m r) hK_nn
      (iteratedKernel_le hm_m hm_nn hM0 hM r) hv x
    exact ⟨integral_mono (hKv.const_mul L) hKu fun y ↦ by
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (huv y).1 (hK_nn x y),
      integral_mono hKu (hKv.const_mul U) fun y ↦ by
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (huv y).2 (hK_nn x y)⟩

section PosKernel

variable (hμ_pos : 0 < μ Set.univ) {k₀ : ℕ} {aMin aMax : ℝ} (haMin : 0 < aMin)
  (hpos : ∀ x y, aMin ≤ iteratedKernel μ m k₀ x y ∧ iteratedKernel μ m k₀ x y ≤ aMax)
include hμ_pos haMin hpos

private theorem exists_row_lower : ∃ c₁ > 0, ∀ x, c₁ ≤ ∫ y, m x y ∂μ := by
  obtain ⟨y₀⟩ := nonempty_of_univ_pos hμ_pos
  have hV : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ Set.univ)
  have hm_int : ∀ x, Integrable (m x) μ := fun x ↦
    int_of_nonneg (hm_m.comp measurable_prodMk_left) (hm_nn x) (hM x)
  cases k₀ with
  | zero =>
    exact ⟨aMin * μ.real Set.univ, mul_pos haMin hV, fun x ↦ by
      simpa [integral_const, smul_eq_mul, mul_comm] using
        integral_mono (integrable_const aMin) (hm_int x) fun y ↦ (hpos x y).1⟩
  | succ k' =>
    let B : ℝ := M * (M * μ.real Set.univ) ^ k'
    have hbound : ∀ x, aMin ≤ B * ∫ τ, m x τ ∂μ := fun x ↦ by
      have h2 := integral_mono
        (int_slice_mul hm_m hm_nn hM (int_iterated_right hm_m hm_nn hM0 hM k' y₀) x)
        ((hm_int x).const_mul B) fun τ ↦ by
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (iteratedKernel_le hm_m hm_nn hM0 hM k' τ y₀) (hm_nn x τ)
      rw [integral_const_mul] at h2; exact (hpos x y₀).1.trans h2
    have hB_pos : 0 < B := by
      by_contra hB0; have hBeq : B = 0 := le_antisymm (not_lt.mp hB0) (by positivity)
      have := hbound y₀; rw [hBeq, zero_mul] at this; linarith
    exact ⟨aMin / B, div_pos haMin hB_pos, fun x ↦ (div_le_iff₀' hB_pos).mpr (hbound x)⟩

private theorem ratio_contraction_limit {u v : T → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    {Bu cv Bv : ℝ} (hBu : ∀ x, |u x| ≤ Bu) (hcv : 0 < cv) (hv_b : ∀ x, cv ≤ v x ∧ v x ≤ Bv)
    {L₀ U₀ : ℝ} (hLU₀ : L₀ ≤ U₀) (huv₀ : ∀ x, L₀ * v x ≤ u x ∧ u x ≤ U₀ * v x) :
    let Δ : ℝ := (max (1 - aMin / aMax) (1 / 2)) ^ (1 / ((k₀ + 1 : ℕ) : ℝ))
    ∃ c : ℝ, L₀ ≤ c ∧ c ≤ U₀ ∧ ∀ (n : ℕ) (x : T),
      |((kernelOp μ m)^[n] u) x / ((kernelOp μ m)^[n] v) x - c| ≤ 2 * (U₀ - L₀) * Δ ^ (n + 1) := by
  intro Δ; obtain ⟨x₀⟩ := nonempty_of_univ_pos hμ_pos
  have haMin_le : aMin ≤ aMax := (hpos x₀ x₀).1.trans (hpos x₀ x₀).2
  have ⟨hθ0, _, hΔ0', hΔ1', hΔN⟩ := delta_props (k₀ := k₀) haMin haMin_le
  have hΔ0 : 0 < Δ := hΔ0'; have hΔ1 : Δ < 1 := hΔ1'
  have hV : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ Set.univ)
  obtain ⟨c₁, hc₁, hrow⟩ := exists_row_lower hm_m hm_nn hM0 hM hμ_pos haMin hpos
  let N := k₀ + 1; let γ := 1 - aMin / aMax; let θ := max γ (1 / 2)
  have hγ0 : 0 ≤ γ := sub_nonneg.mpr ((div_le_one (haMin.trans_le haMin_le)).mpr haMin_le)
  have hθ_ge : (1 / 2 : ℝ) ≤ θ := le_max_right _ _
  let seq : ℕ → ℝ × ℝ := Nat.rec (L₀, U₀) fun q p ↦
    contractStep μ aMin aMax ((kernelOp μ m)^[q * N] u) ((kernelOp μ m)^[q * N] v) p
  have h_iu : ∀ k, Integrable ((kernelOp μ m)^[k] u) μ := fun k ↦
    let h := meas_bdd_iter hm_m hm_nn hM0 hM hu_m hBu k; int_of_abs h.1 h.2
  have h_iv : ∀ k, Integrable ((kernelOp μ m)^[k] v) μ := fun k ↦
    let h := meas_bdd_iter hm_m hm_nn hM0 hM hv_m
      (fun x ↦ by rw [abs_of_nonneg (hcv.le.trans (hv_b x).1)]; exact (hv_b x).2) k
    int_of_abs h.1 h.2
  have hv_lo := iter_lower hm_m hm_nn hM0 hM hc₁ hrow hv_m hcv hv_b
  have hv_ip : ∀ k, 0 < ∫ y, ((kernelOp μ m)^[k] v) y ∂μ := fun k ↦ by
    have hle := integral_mono (integrable_const (cv * c₁ ^ k)) (h_iv k) (hv_lo k)
    rw [integral_const, smul_eq_mul] at hle; exact lt_of_lt_of_le (by positivity) hle
  have hstep : ∀ q : ℕ, (seq q).1 ≤ (seq q).2 ∧ (seq q).2 - (seq q).1 = γ ^ q * (U₀ - L₀) ∧
      (∀ x, (seq q).1 * ((kernelOp μ m)^[q * N] v) x ≤ ((kernelOp μ m)^[q * N] u) x ∧
        ((kernelOp μ m)^[q * N] u) x ≤ (seq q).2 * ((kernelOp μ m)^[q * N] v) x) := by
    intro q; induction q with
    | zero => exact ⟨hLU₀, by simp [seq], by simpa [seq] using huv₀⟩
    | succ q ih =>
      have hc := contractStep_spec (measurable_iteratedKernel hm_m k₀) haMin hpos (h_iu (q * N))
        (h_iv (q * N)) (fun x ↦ le_trans (by positivity) (hv_lo _ x)) (hv_ip (q * N)) ih.1 ih.2.2
      have hi : ∀ {w : T → ℝ}, Integrable ((kernelOp μ m)^[q * N] w) μ → ∀ x,
          kernelOp μ (iteratedKernel μ m k₀) ((kernelOp μ m)^[q * N] w) x =
            ((kernelOp μ m)^[(q + 1) * N] w) x := fun hw x ↦ by
        rw [show (q + 1) * N = (k₀ + 1) + q * N by ring, Function.iterate_add_apply,
          kernelOp_iterate_succ hm_m hm_nn ⟨M, hM⟩ hw k₀ x, kernelOp_apply]
      refine ⟨hc.2.1, ?_, fun x ↦ by
        simpa only [hi (h_iu (q * N)), hi (h_iv (q * N))] using hc.2.2.2.2 x⟩
      change (contractStep μ aMin aMax _ _ (seq q)).2 - (contractStep μ aMin aMax _ _ (seq q)).1 = _
      rw [hc.2.2.2.1, ih.2.1, pow_succ']; ring
  have hnest : ∀ q, (seq q).1 ≤ (seq (q + 1)).1 ∧ (seq (q + 1)).2 ≤ (seq q).2 := fun q ↦
    let hc := contractStep_spec (measurable_iteratedKernel hm_m k₀) haMin hpos (h_iu (q * N))
      (h_iv (q * N)) (fun x ↦ le_trans (by positivity) (hv_lo _ x)) (hv_ip (q * N))
      (hstep q).1 (hstep q).2.2
    ⟨hc.1, hc.2.2.1⟩
  have hcross : ∀ p q, (seq p).1 ≤ (seq q).2 := fun p q ↦
    ((monotone_nat_of_le_succ fun k ↦ (hnest k).1) (le_max_left p q)).trans <|
      ((hstep (max p q)).1).trans
        ((antitone_nat_of_succ_le (f := fun k ↦ (seq k).2) fun k ↦ (hnest k).2) (le_max_right p q))
  let c := sSup (Set.range fun q ↦ (seq q).1)
  have hc_ge : ∀ q, (seq q).1 ≤ c := fun q ↦
    le_csSup ⟨(seq 0).2, by rintro _ ⟨p, rfl⟩; exact hcross p 0⟩ ⟨q, rfl⟩
  have hc_le : ∀ q, c ≤ (seq q).2 := fun q ↦
    csSup_le ⟨(seq 0).1, 0, rfl⟩ (by rintro _ ⟨p, rfl⟩; exact hcross p q)
  refine ⟨c, hc_ge 0, hc_le 0, fun n x ↦ ?_⟩
  have hbr := iter_bracket hm_m hm_nn hM0 hM
    (h_iu (n / N * N)) (h_iv (n / N * N)) (hstep (n / N)).2.2 (n % N) x
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show n % N + n / N * N = n by rw [add_comm, mul_comm]; exact Nat.div_add_mod n N] at hbr
  have hvn : 0 < ((kernelOp μ m)^[n] v) x := lt_of_lt_of_le (by positivity) (hv_lo n x)
  have habs : |((kernelOp μ m)^[n] u) x / ((kernelOp μ m)^[n] v) x - c| ≤
      γ ^ (n / N) * (U₀ - L₀) := (abs_sub_le_iff.mpr
    ⟨by linarith [(div_le_iff₀ hvn).mpr hbr.2, hc_ge (n / N)],
     by linarith [(le_div_iff₀ hvn).mpr hbr.1, hc_le (n / N)]⟩).trans_eq (hstep (n / N)).2.1
  have hγ_le_Δ : γ ^ (n / N) ≤ 2 * Δ ^ (n + 1) := by
    have hpow : θ * θ ^ (n / N) ≤ Δ ^ (n + 1) :=
      (by dsimp only [θ, γ, N]; rw [← pow_succ', ← hΔN, ← pow_mul] :
        θ * θ ^ (n / N) = Δ ^ (N * (n / N + 1))).trans_le
        (pow_le_pow_of_le_one hΔ0.le hΔ1.le
          (Nat.succ_le_of_lt (Nat.lt_mul_div_succ n (by positivity))))
    have := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ0 (le_max_left _ _) _) hθ0.le).trans hpow
    nlinarith [pow_nonneg hγ0 (n / N)]
  linarith [habs, mul_le_mul_of_nonneg_right hγ_le_Δ (sub_nonneg.mpr hLU₀)]

private theorem harris_build_right :
    let Δ : ℝ := (max (1 - aMin / aMax) (1 / 2)) ^ (1 / ((k₀ + 1 : ℕ) : ℝ))
    ∃ (ρ : ℝ) (f : T → ℝ) (fMin fMax : ℝ), 0 < ρ ∧ 0 < Δ ∧ Δ < 1 ∧
      Measurable f ∧ 0 < fMin ∧ (∀ x, fMin ≤ f x ∧ f x ≤ fMax) ∧
      (∀ x, kernelOp μ m f x = ρ * f x) := by
  intro Δ; obtain ⟨x₀⟩ := nonempty_of_univ_pos hμ_pos
  have ⟨_, _, hΔ0', hΔ1', _⟩ := delta_props (k₀ := k₀) haMin ((hpos x₀ x₀).1.trans (hpos x₀ x₀).2)
  have hΔ0 : 0 < Δ := hΔ0'; have hΔ1 : Δ < 1 := hΔ1'
  obtain ⟨c₁, hc₁, hrow⟩ := exists_row_lower hm_m hm_nn hM0 hM hμ_pos haMin hpos
  let φ : ℕ → T → ℝ := fun n ↦ (kernelOp μ m)^[n] (fun _ ↦ 1)
  have hφ_mb : ∀ n, Measurable (φ n) ∧ ∀ x, |φ n x| ≤ (M * μ.real Set.univ) ^ n := fun n ↦ by
    simpa only [one_mul] using meas_bdd_iter hm_m hm_nn hM0 hM (h := fun _ ↦ (1 : ℝ))
      measurable_const (B := 1) (fun _ ↦ by norm_num) n
  have hφ_lo : ∀ n x, c₁ ^ n ≤ φ n x := fun n x ↦ by
    simpa only [one_mul] using iter_lower hm_m hm_nn hM0 hM hc₁ hrow measurable_const zero_lt_one
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) n x
  have hφ1_lo : ∀ x, c₁ ≤ φ 1 x := fun x ↦ by simpa using hφ_lo 1 x
  have hφ1_hi : ∀ x, φ 1 x ≤ M * μ.real Set.univ := fun x ↦ by
    have := (hφ_mb 1).2 x; rwa [pow_one, abs_of_nonneg (hc₁.le.trans (hφ1_lo x))] at this
  have hU₀ : c₁ ≤ M * μ.real Set.univ := (hφ1_lo x₀).trans (hφ1_hi x₀)
  obtain ⟨ρ, hρ_lo, _, hρ_rate⟩ := ratio_contraction_limit hm_m hm_nn hM0 hM hμ_pos haMin hpos
    (hφ_mb 1).1 measurable_const (hφ_mb 1).2 zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) hU₀
    (fun x ↦ by simpa only [mul_one] using ⟨hφ1_lo x, hφ1_hi x⟩)
  have hρ_pos : 0 < ρ := hc₁.trans_le hρ_lo
  let ψ : ℕ → T → ℝ := fun n x ↦ φ n x / ρ ^ n; let A_ε := 2 * (M * μ.real Set.univ - c₁) / ρ
  have hAε0 : 0 ≤ A_ε := div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hU₀)) hρ_pos.le
  have hψ_pos : ∀ n x, 0 < ψ n x := fun n x ↦
    div_pos (lt_of_lt_of_le (pow_pos hc₁ n) (hφ_lo n x)) (pow_pos hρ_pos n)
  have hψ_ratio : ∀ n x, |ψ (n + 1) x / ψ n x - 1| ≤ A_ε * Δ ^ (n + 1) := fun n x ↦ by
    have hφn : 0 < φ n x := lt_of_lt_of_le (pow_pos hc₁ n) (hφ_lo n x)
    have hreq : ψ (n + 1) x / ψ n x - 1 = (φ (n + 1) x / φ n x - ρ) / ρ := by
      dsimp only [ψ]; field_simp [hφn.ne', hρ_pos.ne', (pow_pos hρ_pos n).ne']; rw [pow_succ]; ring
    have hrate : |φ (n + 1) x / φ n x - ρ| ≤ 2 * (M * μ.real Set.univ - c₁) * Δ ^ (n + 1) := by
      simpa only [φ, ← Function.iterate_add_apply] using hρ_rate n x
    rw [hreq, abs_div, abs_of_pos hρ_pos]
    exact (div_le_div_of_nonneg_right hrate hρ_pos.le).trans_eq (by dsimp only [A_ε]; ring)
  have hS_sum : Summable fun k : ℕ ↦ A_ε * Δ ^ (k + 1) := by
    simpa only [pow_succ', mul_left_comm, mul_assoc] using
      (summable_geometric_of_lt_one hΔ0.le hΔ1).mul_left (A_ε * Δ)
  let S_ε := ∑' k : ℕ, A_ε * Δ ^ (k + 1); let fMax := Real.exp S_ε
  have hψ_up : ∀ n x, ψ n x ≤ fMax := fun n x ↦ by
    have hprod : ψ n x ≤ Real.exp (∑ k ∈ Finset.range n, A_ε * Δ ^ (k + 1)) := by
      induction n with
      | zero => simp [ψ, φ]
      | succ n ih =>
        have hstep : ψ (n + 1) x / ψ n x ≤ Real.exp (A_ε * Δ ^ (n + 1)) :=
          (by linarith [(abs_le.mp (hψ_ratio n x)).2] : _ ≤ A_ε * Δ ^ (n + 1) + 1).trans
            (Real.add_one_le_exp _)
        calc ψ (n + 1) x = (ψ (n + 1) x / ψ n x) * ψ n x := by field_simp [(hψ_pos n x).ne']
          _ ≤ Real.exp (∑ k ∈ Finset.range (n + 1), A_ε * Δ ^ (k + 1)) :=
              (mul_le_mul hstep ih (hψ_pos n x).le (Real.exp_pos _).le).trans_eq
                (by rw [← Real.exp_add, Finset.sum_range_succ, add_comm])
    exact hprod.trans (Real.exp_le_exp.mpr
      (hS_sum.sum_le_tsum (Finset.range n) fun k _ ↦ by positivity))
  let f : T → ℝ := fun x ↦ limUnder atTop fun n ↦ ψ n x
  have hf_lim : ∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (f x)) := fun x ↦
    tendsto_nhds_limUnder <| cauchySeq_tendsto_of_complete <|
      cauchySeq_of_le_geometric Δ (fMax * A_ε * Δ) hΔ1 fun n ↦ by
        rw [Real.dist_eq, abs_sub_comm,
          show ψ (n + 1) x - ψ n x = ψ n x * (ψ (n + 1) x / ψ n x - 1) by
            field_simp [(hψ_pos n x).ne'], abs_mul, abs_of_pos (hψ_pos n x)]
        exact (mul_le_mul (hψ_up n x) (hψ_ratio n x) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
          (by rw [pow_succ']; ring)
  obtain ⟨n₀, hn₀⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_mul_pow_succ (C := A_ε) hΔ0.le hΔ1)) (1 / 2) (by norm_num)
  let fMin := (c₁ ^ n₀ / ρ ^ n₀) * Real.exp (-(2 * S_ε))
  have hf_lo : ∀ x, fMin ≤ f x := fun x ↦ by
    have htail : ∀ d : ℕ, (c₁ ^ n₀ / ρ ^ n₀) *
        Real.exp (-(2 * ∑ j ∈ Finset.range d, A_ε * Δ ^ (n₀ + j + 1))) ≤ ψ (n₀ + d) x := fun d ↦ by
      induction d with
      | zero => simpa using div_le_div_of_nonneg_right (hφ_lo n₀ x) (pow_nonneg hρ_pos.le n₀)
      | succ d ih =>
        have hk := hn₀ (n₀ + d) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
        set t : ℝ := A_ε * Δ ^ (n₀ + d + 1); have ht0 : 0 ≤ t := by positivity
        have hexp : Real.exp (-(2 * t)) ≤ 1 - t := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
          exact (by nlinarith [hk, ht0] : (1 : ℝ) ≤ (1 - t) * (1 + 2 * t)).trans
            (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * t)]) (by linarith))
        calc _ = Real.exp (-(2 * t)) * ((c₁ ^ n₀ / ρ ^ n₀) *
                Real.exp (-(2 * ∑ j ∈ Finset.range d, A_ε * Δ ^ (n₀ + j + 1)))) := by
              rw [Finset.sum_range_succ, mul_add, neg_add, Real.exp_add]; ring
          _ ≤ (ψ (n₀ + d + 1) x / ψ (n₀ + d) x) * ψ (n₀ + d) x :=
              mul_le_mul (by linarith [(abs_le.mp (hψ_ratio (n₀ + d) x)).1]) ih (by positivity)
                (div_nonneg (hψ_pos _ x).le (hψ_pos _ x).le)
          _ = ψ (n₀ + d + 1) x := by field_simp [(hψ_pos _ x).ne']
    refine ge_of_tendsto (by
      simpa only [Function.comp_def, add_comm] using
        (hf_lim x).comp (tendsto_add_atTop_nat n₀)) (.of_forall fun d ↦ ?_)
    have hsum_le : ∑ j ∈ Finset.range d, A_ε * Δ ^ (n₀ + j + 1) ≤ S_ε :=
      (by rw [Finset.sum_range_add]
          linarith [Finset.sum_nonneg (s := Finset.range n₀) fun k _ ↦
            (by positivity : 0 ≤ A_ε * Δ ^ (k + 1))] :
        _ ≤ ∑ k ∈ Finset.range (n₀ + d), A_ε * Δ ^ (k + 1)).trans
        (hS_sum.sum_le_tsum (Finset.range (n₀ + d)) fun k _ ↦ by positivity)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans
      (htail d)
  have hf_eig : ∀ x, kernelOp μ m f x = ρ * f x := fun x ↦ by
    have hLHS : Tendsto (fun n ↦ kernelOp μ m (ψ n) x) atTop (𝓝 (kernelOp μ m f x)) := by
      simp_rw [kernelOp_apply]
      exact tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ M * fMax)
        (fun n ↦ ((hm_m.comp measurable_prodMk_left).mul
          ((hφ_mb n).1.div_const _)).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ .of_forall fun y ↦ by
          dsimp only [ψ]
          rw [Real.norm_of_nonneg (mul_nonneg (hm_nn x y) (hψ_pos n y).le)]
          exact mul_le_mul (hM x y) (hψ_up n y) (hψ_pos n y).le hM0)
        (.of_forall fun y ↦ (hf_lim y).const_mul (m x y))
    have heq : (fun n ↦ kernelOp μ m (ψ n) x) = fun n ↦ ρ * ψ (n + 1) x := funext fun n ↦ by
      dsimp only [ψ]
      rw [show (fun y ↦ φ n y / ρ ^ n) = fun y ↦ (ρ ^ n)⁻¹ * φ n y from
          funext fun y ↦ div_eq_inv_mul _ _, kernelOp_const_mul,
        show kernelOp μ m (φ n) x = φ (n + 1) x from
          congrFun (Function.iterate_succ_apply' (kernelOp μ m) n (fun _ ↦ 1)).symm x, pow_succ]
      field_simp [hρ_pos.ne', (pow_pos hρ_pos n).ne']
    exact tendsto_nhds_unique hLHS (heq ▸ ((hf_lim x).comp (tendsto_add_atTop_nat 1)).const_mul ρ)
  exact ⟨ρ, f, fMin, fMax, hρ_pos, hΔ0, hΔ1,
    measurable_of_tendsto_metrizable (fun n ↦ (hφ_mb n).1.div_const _) (tendsto_pi_nhds.mpr hf_lim),
    by positivity, fun x ↦ ⟨hf_lo x, le_of_tendsto (hf_lim x) (.of_forall fun n ↦ hψ_up n x)⟩,
    hf_eig⟩

private theorem harris_build_left {ρ : ℝ} (hρ_pos : 0 < ρ) {f : T → ℝ} (hf_m : Measurable f)
    {fMin fMax : ℝ} (hfMin : 0 < fMin) (hf_b : ∀ x, fMin ≤ f x ∧ f x ≤ fMax)
    (hf_eig : ∀ x, kernelOp μ m f x = ρ * f x) :
    let Δ : ℝ := (max (1 - aMin / aMax) (1 / 2)) ^ (1 / ((k₀ + 1 : ℕ) : ℝ))
    ∃ (g : T → ℝ) (gMin gMax C₁ : ℝ), Measurable g ∧ 0 < gMin ∧
      (∀ y, gMin ≤ g y ∧ g y ≤ gMax) ∧ (∀ y, kernelAdjointOp μ m g y = ρ * g y) ∧ 0 ≤ C₁ ∧
      ∀ (n : ℕ) (x y : T),
        |iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y| ≤ C₁ * (f x * g y) * Δ ^ (n + 1) := by
  intro Δ; obtain ⟨x₀⟩ := nonempty_of_univ_pos hμ_pos
  have haMin_le : aMin ≤ aMax := (hpos x₀ x₀).1.trans (hpos x₀ x₀).2
  have haMax : 0 < aMax := haMin.trans_le haMin_le
  have hfMax : 0 < fMax := hfMin.trans_le ((hf_b x₀).1.trans (hf_b x₀).2)
  have ⟨_, _, hΔ0', hΔ1', _⟩ := delta_props (k₀ := k₀) haMin haMin_le
  have hΔ0 : 0 < Δ := hΔ0'; have hΔ1 : Δ < 1 := hΔ1'
  let N := k₀ + 1; let L_g := aMin / fMax; let U_g := aMax / fMin
  have hLg_pos : 0 < L_g := div_pos haMin hfMax
  have hLg_le : L_g ≤ U_g := (div_le_div_of_nonneg_right haMin_le hfMax.le).trans
    (div_le_div_of_nonneg_left haMax.le hfMin ((hf_b x₀).1.trans (hf_b x₀).2))
  have hg_ex : ∀ y : T, ∃ c : ℝ, L_g ≤ c ∧ c ≤ U_g ∧ ∀ (r : ℕ) (x : T),
      |iteratedKernel μ m (k₀ + r) x y / (ρ ^ r * f x) - c| ≤ 2 * (U_g - L_g) * Δ ^ (r + 1) := by
    intro y
    have hu_m : Measurable (fun x ↦ iteratedKernel μ m k₀ x y) :=
      (measurable_iteratedKernel hm_m k₀).comp measurable_prodMk_right
    obtain ⟨c, hc1, hc2, hcr⟩ := ratio_contraction_limit hm_m hm_nn hM0 hM hμ_pos haMin hpos
      hu_m hf_m
      (fun x ↦ by rw [abs_of_nonneg (haMin.le.trans (hpos x y).1)]; exact (hpos x y).2)
      hfMin hf_b hLg_le fun x ↦
        ⟨((mul_le_mul_of_nonneg_left (hf_b x).2 hLg_pos.le).trans_eq
            (div_mul_cancel₀ _ hfMax.ne')).trans (hpos x y).1,
         (hpos x y).2.trans <| ((div_mul_cancel₀ _ hfMin.ne').symm.le).trans
            (mul_le_mul_of_nonneg_left (hf_b x).1 (div_nonneg haMax.le hfMin.le))⟩
    exact ⟨c, hc1, hc2, fun r x ↦ by
      simpa only [kernelOp_iterate_iteratedKernel, add_comm r k₀,
        iterate_eigenfunction hf_eig r x] using hcr r x⟩
  let g : T → ℝ := fun y ↦ (hg_ex y).choose / ρ ^ N
  let gMin := L_g / ρ ^ N; let gMax := U_g / ρ ^ N
  have hgMin_pos : 0 < gMin := div_pos hLg_pos (pow_pos hρ_pos N)
  have hg_b : ∀ y, gMin ≤ g y ∧ g y ≤ gMax := fun y ↦
    ⟨div_le_div_of_nonneg_right (hg_ex y).choose_spec.1 (pow_nonneg hρ_pos.le N),
     div_le_div_of_nonneg_right (hg_ex y).choose_spec.2.1 (pow_nonneg hρ_pos.le N)⟩
  have hg_rate : ∀ (r : ℕ) (x y : T),
      |iteratedKernel μ m (k₀ + r) x y / (ρ ^ (k₀ + r + 1) * f x) - g y| ≤
        (2 * (U_g - L_g) / ρ ^ N) * Δ ^ (r + 1) := fun r x y ↦ by
    have hfx : 0 < f x := hfMin.trans_le (hf_b x).1
    have heq : iteratedKernel μ m (k₀ + r) x y / (ρ ^ (k₀ + r + 1) * f x) - g y =
        (iteratedKernel μ m (k₀ + r) x y / (ρ ^ r * f x) - (hg_ex y).choose) / ρ ^ N := by
      dsimp only [g, N]
      field_simp [hfx.ne', (pow_pos hρ_pos r).ne', (pow_pos hρ_pos (k₀ + 1)).ne',
        (pow_pos hρ_pos (k₀ + r + 1)).ne']
      rw [show k₀ + r + 1 = r + (k₀ + 1) by omega, pow_add]; ring
    rw [heq, abs_div, abs_of_pos (pow_pos hρ_pos N)]
    exact (div_le_div_of_nonneg_right ((hg_ex y).choose_spec.2.2 r x)
      (pow_nonneg hρ_pos.le N)).trans_eq (by ring)
  have hg_lim : ∀ x y,
      Tendsto (fun r : ℕ ↦ iteratedKernel μ m (k₀ + r) x y / (ρ ^ (k₀ + r + 1) * f x))
        atTop (𝓝 (g y)) := fun x y ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ by rw [Real.norm_eq_abs]; exact hg_rate r x y)
      (tendsto_mul_pow_succ hΔ0.le hΔ1)
  have hg_eig : ∀ y, kernelAdjointOp μ m g y = ρ * g y := fun y ↦ by
    have hfx₀ : 0 < f x₀ := hfMin.trans_le (hf_b x₀).1
    have hLHS : Tendsto (fun r : ℕ ↦
        ∫ τ, (iteratedKernel μ m (k₀ + r) x₀ τ / (ρ ^ (k₀ + r + 1) * f x₀)) * m τ y ∂μ)
        atTop (𝓝 (kernelAdjointOp μ m g y)) := by
      rw [kernelAdjointOp_apply]
      refine tendsto_integral_of_dominated_convergence (μ := μ)
        (fun _ ↦ (gMax + 2 * (U_g - L_g) / ρ ^ N) * M)
        (fun r ↦ ((((measurable_iteratedKernel hm_m (k₀ + r)).comp
          measurable_prodMk_left).div_const _).mul
          (hm_m.comp measurable_prodMk_right)).aestronglyMeasurable)
        (integrable_const _) (fun r ↦ .of_forall fun τ ↦ ?_)
        (.of_forall fun τ ↦ (hg_lim x₀ τ).mul_const (m τ y))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm_nn τ y)]
      have h1 := (abs_sub_le_iff.mp (hg_rate r x₀ τ)).1
      have hmul : (2 * (U_g - L_g) / ρ ^ N) * Δ ^ (r + 1) ≤ 2 * (U_g - L_g) / ρ ^ N :=
        mul_le_of_le_one_right (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hLg_le))
          (pow_nonneg hρ_pos.le N)) (pow_le_one₀ hΔ0.le hΔ1.le)
      have hle : |iteratedKernel μ m (k₀ + r) x₀ τ / (ρ ^ (k₀ + r + 1) * f x₀)| ≤
          gMax + 2 * (U_g - L_g) / ρ ^ N := by
        rw [abs_of_nonneg (div_nonneg (iteratedKernel_nonneg μ hm_nn _ x₀ τ) (by positivity))]
        linarith [(hg_b τ).2]
      exact mul_le_mul hle (hM τ y) (hm_nn τ y) (by positivity)
    have heq : (fun r : ℕ ↦
        ∫ τ, (iteratedKernel μ m (k₀ + r) x₀ τ / (ρ ^ (k₀ + r + 1) * f x₀)) * m τ y ∂μ) =
        fun r ↦ ρ * (iteratedKernel μ m (k₀ + (r + 1)) x₀ y /
          (ρ ^ (k₀ + (r + 1) + 1) * f x₀)) := funext fun r ↦ by
      rw [show (fun τ ↦ (iteratedKernel μ m (k₀ + r) x₀ τ /
          (ρ ^ (k₀ + r + 1) * f x₀)) * m τ y) = fun τ ↦
            (ρ ^ (k₀ + r + 1) * f x₀)⁻¹ * (iteratedKernel μ m (k₀ + r) x₀ τ * m τ y) from
        funext fun τ ↦ by ring, integral_const_mul,
        ← iteratedKernel_succ_right hm_m hm_nn ⟨M, hM⟩ (k₀ + r) x₀ y,
        show k₀ + (r + 1) = k₀ + r + 1 by omega]
      field_simp [hρ_pos.ne', hfx₀.ne', (pow_pos hρ_pos (k₀ + r + 1)).ne',
        (pow_pos hρ_pos (k₀ + r + 2)).ne']; rw [pow_succ]; ring
    exact tendsto_nhds_unique hLHS
      (heq ▸ ((hg_lim x₀ y).comp (tendsto_add_atTop_nat 1)).const_mul ρ)
  let C_tail := 2 * (U_g - L_g) / (L_g * Δ ^ k₀)
  let B_small := (M / ρ) * (max (M * μ.real Set.univ / ρ) 1) ^ k₀
  let C₁ := max C_tail ((B_small + fMax * gMax) / (fMin * gMin * Δ ^ k₀))
  have hCt0 : 0 ≤ C_tail :=
    div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hLg_le)) (by positivity)
  have hC₁0 : 0 ≤ C₁ := hCt0.trans (le_max_left _ _)
  refine ⟨g, gMin, gMax, C₁, measurable_of_tendsto_metrizable
      (fun r ↦ ((measurable_iteratedKernel hm_m (k₀ + r)).comp measurable_prodMk_left).div_const _)
      (tendsto_pi_nhds.mpr fun y ↦ hg_lim x₀ y),
    hgMin_pos, hg_b, hg_eig, hC₁0, fun n x y ↦ ?_⟩
  have hfx : 0 < f x := hfMin.trans_le (hf_b x).1
  have hgy : 0 < g y := hgMin_pos.trans_le (hg_b y).1
  by_cases hn : k₀ ≤ n
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hmul : |iteratedKernel μ m (k₀ + r) x y / ρ ^ (k₀ + r + 1) - f x * g y| ≤
        (2 * (U_g - L_g) / ρ ^ N) * f x * Δ ^ (r + 1) := by
      rw [show iteratedKernel μ m (k₀ + r) x y / ρ ^ (k₀ + r + 1) - f x * g y =
          f x * (iteratedKernel μ m (k₀ + r) x y / (ρ ^ (k₀ + r + 1) * f x) - g y) by
        field_simp [hfx.ne'], abs_mul, abs_of_pos hfx]
      exact (mul_le_mul_of_nonneg_left (hg_rate r x y) hfx.le).trans_eq (by ring)
    have hstep : C_tail * (f x * gMin) * Δ ^ (k₀ + r + 1) =
        (2 * (U_g - L_g) / ρ ^ N) * f x * Δ ^ (r + 1) := by
      dsimp only [C_tail, gMin]
      field_simp [hLg_pos.ne', (pow_pos hΔ0 k₀).ne', (pow_pos hρ_pos N).ne']
      rw [show k₀ + r + 1 = k₀ + (r + 1) by omega, pow_add]; ring
    have h2 : (2 * (U_g - L_g) / ρ ^ N) * f x * Δ ^ (r + 1) ≤
        C_tail * (f x * g y) * Δ ^ (k₀ + r + 1) := by
      rw [← hstep]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_b y).1 hfx.le) hCt0)
        (by positivity)
    exact (hmul.trans h2).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hfx.le hgy.le)) (by positivity)
  · push Not at hn
    have hKn_le : iteratedKernel μ m n x y / ρ ^ (n + 1) ≤ B_small :=
      ((div_le_div_of_nonneg_right (iteratedKernel_le hm_m hm_nn hM0 hM n x y)
        (pow_nonneg hρ_pos.le _)).trans_eq (by rw [div_pow, pow_succ']; ring)).trans <|
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (le_max_left _ _) n).trans
          (pow_le_pow_right₀ (le_max_right _ _) hn.le)) (by positivity)
    have habs : |iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y| ≤ B_small + fMax * gMax := by
      have := div_nonneg (iteratedKernel_nonneg μ hm_nn n x y) (pow_nonneg hρ_pos.le (n + 1))
      have := mul_le_mul (hf_b x).2 (hg_b y).2 hgy.le hfMax.le
      rw [abs_le]; exact ⟨by linarith, by linarith [mul_nonneg hfx.le hgy.le]⟩
    have hden : fMin * gMin * Δ ^ k₀ ≤ (f x * g y) * Δ ^ (n + 1) :=
      mul_le_mul (mul_le_mul (hf_b x).1 (hg_b y).1 hgMin_pos.le hfx.le)
        (pow_le_pow_of_le_one hΔ0.le hΔ1.le (by omega)) (pow_nonneg hΔ0.le k₀)
        (mul_nonneg hfx.le hgy.le)
    calc |iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y|
        ≤ ((B_small + fMax * gMax) / (fMin * gMin * Δ ^ k₀)) * (fMin * gMin * Δ ^ k₀) :=
          habs.trans_eq (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ C₁ * ((f x * g y) * Δ ^ (n + 1)) :=
          mul_le_mul (le_max_right _ _) hden (by positivity) hC₁0
      _ = C₁ * (f x * g y) * Δ ^ (n + 1) := by ring

end PosKernel

end FixedKernel

private theorem harris_norm_eq_one [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm_m : Measurable (uncurry m)) (hm_nn : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) {ρ : ℝ} (hρ : 0 < ρ) {f g : T → ℝ}
    {fMin fMax : ℝ} (hfMin : 0 < fMin) (hf_b : ∀ x, fMin ≤ f x ∧ f x ≤ fMax)
    {gMin gMax : ℝ} (hgMin : 0 < gMin) (hg_b : ∀ y, gMin ≤ g y ∧ g y ≤ gMax)
    {Δ C₁ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hC₁0 : 0 ≤ C₁)
    (hconv : ∀ (n : ℕ) (x y : T),
      |iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y| ≤ C₁ * (f x * g y) * Δ ^ (n + 1)) :
    ∫ x, f x * g x ∂μ = 1 := by
  obtain ⟨x₀⟩ := nonempty_of_univ_pos hμ_pos
  have hfMax : 0 < fMax := hfMin.trans_le ((hf_b x₀).1.trans (hf_b x₀).2)
  have hgMax : 0 < gMax := hgMin.trans_le ((hg_b x₀).1.trans (hg_b x₀).2)
  have hK_lim : ∀ x y,
      Tendsto (fun n : ℕ ↦ iteratedKernel μ m n x y / ρ ^ (n + 1)) atTop (𝓝 (f x * g y)) :=
    fun x y ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by rw [Real.norm_eq_abs]; exact hconv n x y)
        (tendsto_mul_pow_succ hΔ0.le hΔ1)
  have hK_bdd : ∀ n x y, |iteratedKernel μ m n x y / ρ ^ (n + 1)| ≤ (1 + C₁) * (fMax * gMax) :=
    fun n x y ↦ by
      rw [abs_of_nonneg (div_nonneg (iteratedKernel_nonneg μ hm_nn n x y) (pow_nonneg hρ.le _))]
      exact harris_conv_upper hfMin hgMin hfMax.le hf_b hg_b hΔ0 hΔ1 hC₁0 hconv n x y
  have hLHS : Tendsto (fun n : ℕ ↦ iteratedKernel μ m (n + n + 1) x₀ x₀ / ρ ^ (n + n + 1 + 1))
      atTop (𝓝 (f x₀ * g x₀)) :=
    (hK_lim x₀ x₀).comp (tendsto_atTop_mono (fun n ↦ by omega : ∀ n : ℕ, n ≤ n + n + 1) tendsto_id)
  have hRHS : Tendsto (fun n : ℕ ↦ ∫ τ, (iteratedKernel μ m n x₀ τ / ρ ^ (n + 1)) *
      (iteratedKernel μ m n τ x₀ / ρ ^ (n + 1)) ∂μ)
      atTop (𝓝 (f x₀ * g x₀ * ∫ τ, f τ * g τ ∂μ)) := by
    have hF_m : ∀ n, AEStronglyMeasurable (fun τ ↦
        (iteratedKernel μ m n x₀ τ / ρ ^ (n + 1)) * (iteratedKernel μ m n τ x₀ / ρ ^ (n + 1))) μ :=
      fun n ↦ ((((measurable_iteratedKernel hm_m n).comp measurable_prodMk_left).div_const _).mul
        (((measurable_iteratedKernel hm_m n).comp
          measurable_prodMk_right).div_const _)).aestronglyMeasurable
    have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ ((1 + C₁) * (fMax * gMax)) ^ 2)
      hF_m (integrable_const _) (fun n ↦ .of_forall fun τ ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hK_bdd n x₀ τ) (hK_bdd n τ x₀) (abs_nonneg _) (by positivity))
      (.of_forall fun τ ↦ (hK_lim x₀ τ).mul (hK_lim τ x₀))
    convert hlim using 2; rw [← integral_const_mul]; congr 1; ext τ; ring
  have heq : (fun n : ℕ ↦ iteratedKernel μ m (n + n + 1) x₀ x₀ / ρ ^ (n + n + 1 + 1)) =
      fun n ↦ ∫ τ, (iteratedKernel μ m n x₀ τ / ρ ^ (n + 1)) *
        (iteratedKernel μ m n τ x₀ / ρ ^ (n + 1)) ∂μ := funext fun n ↦ by
    rw [iteratedKernel_add hm_m hm_nn hm_bdd n n x₀ x₀,
      show n + n + 1 + 1 = (n + 1) + (n + 1) by omega, pow_add, div_eq_inv_mul,
      ← integral_const_mul]
    congr 1; ext τ; ring
  have hprod := tendsto_nhds_unique (heq ▸ hLHS) hRHS
  exact mul_left_cancel₀
    (mul_pos (hfMin.trans_le (hf_b x₀).1) (hgMin.trans_le (hg_b x₀).1)).ne' (by linarith)

private theorem harris_right_unique_ae [IsFiniteMeasure μ]
    {m : T → T → ℝ} (hm_m : Measurable (uncurry m)) (hm_nn : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) {ρ : ℝ} (hρ : 0 < ρ) {f g : T → ℝ}
    (hg_m : Measurable g) {gMin gMax : ℝ} (hgMin : 0 < gMin) (hg_b : ∀ y, gMin ≤ g y ∧ g y ≤ gMax)
    (hg_eig : ∀ y, kernelAdjointOp μ m g y = ρ * g y)
    {Δ C₁ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hconv : ∀ (n : ℕ) (x y : T),
      |iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y| ≤ C₁ * (f x * g y) * Δ ^ (n + 1))
    {r : ℝ} {h : T → ℝ} (hh_int : Integrable h μ) (hh_nn : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hh_ne : ¬ h =ᵐ[μ] 0) (hh_eig : (fun x ↦ kernelOp μ m h x) =ᵐ[μ] fun x ↦ r * h x) :
    r = ρ ∧ ∃ c > 0, h =ᵐ[μ] fun x ↦ c * f x := by
  have hg_abs : ∀ y, |g y| ≤ gMax := fun y ↦ by
    rw [abs_of_nonneg (hgMin.le.trans (hg_b y).1)]; exact (hg_b y).2
  have hgh_int : Integrable (fun y ↦ g y * h y) μ := int_bdd_mul hg_m hg_abs hh_int
  have hh_int_pos : 0 < ∫ y, h y ∂μ := lt_of_le_of_ne (integral_nonneg_of_ae hh_nn)
    (Ne.symm fun h0 ↦ hh_ne ((integral_eq_zero_iff_of_nonneg_ae hh_nn hh_int).mp h0))
  let c : ℝ := ∫ y, g y * h y ∂μ
  have hc_pos : 0 < c := lt_of_lt_of_le (mul_pos hgMin hh_int_pos) <| by
    rw [← integral_const_mul]; refine integral_mono_ae (hh_int.const_mul gMin) hgh_int ?_
    filter_upwards [hh_nn] with y hy; exact mul_le_mul_of_nonneg_right (hg_b y).1 hy
  have hr_eq : r = ρ := mul_right_cancel₀ hc_pos.ne' <|
    calc r * c = ∫ x, g x * (r * h x) ∂μ := by
          dsimp only [c]; rw [← integral_const_mul]; congr 1; ext x; ring
      _ = ∫ x, g x * kernelOp μ m h x ∂μ :=
          integral_congr_ae (hh_eig.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      _ = ∫ y, kernelAdjointOp μ m g y * h y ∂μ :=
          integral_mul_kernelOp hm_m hm_nn hm_bdd hg_m ⟨gMax, hg_abs⟩ hh_int
      _ = ρ * c := by dsimp only [c]; simp_rw [hg_eig, mul_assoc, integral_const_mul]
  refine ⟨hr_eq, c, hc_pos, ?_⟩
  have hiter_ae : ∀ n : ℕ, ((kernelOp μ m)^[n + 1] h) =ᵐ[μ] fun x ↦ ρ ^ (n + 1) * h x := by
    intro n; induction n with
    | zero =>
      filter_upwards [hh_eig] with x hx
      change kernelOp μ m h x = ρ ^ 1 * h x; rw [pow_one, ← hr_eq]; exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']; filter_upwards [hh_eig] with x hx
      change kernelOp μ m ((kernelOp μ m)^[n + 1] h) x = ρ ^ (n + 2) * h x
      have hstep : kernelOp μ m ((kernelOp μ m)^[n + 1] h) x = ρ ^ (n + 1) * kernelOp μ m h x := by
        rw [kernelOp_apply, ← kernelOp_const_mul, kernelOp_apply]
        exact integral_congr_ae (ih.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
      rw [hstep, hx, hr_eq, pow_succ']; ring
  have h_all : ∀ᵐ x ∂μ, ∀ n : ℕ,
      h x = ∫ y, (iteratedKernel μ m n x y / ρ ^ (n + 1)) * h y ∂μ := by
    rw [ae_all_iff]; intro n; filter_upwards [hiter_ae n] with x hx
    rw [kernelOp_iterate_succ hm_m hm_nn hm_bdd hh_int] at hx
    calc h x = (ρ ^ (n + 1))⁻¹ * ∫ y, iteratedKernel μ m n x y * h y ∂μ := by
          rw [hx]; field_simp [(pow_pos hρ (n + 1)).ne']
      _ = ∫ y, (iteratedKernel μ m n x y / ρ ^ (n + 1)) * h y ∂μ := by
          rw [← integral_const_mul]; congr 1; ext y; ring
  obtain ⟨M₀, hM₀⟩ := hm_bdd; filter_upwards [h_all] with x hx
  have hdiff_le : ∀ n : ℕ, |h x - c * f x| ≤ (C₁ * f x * c) * Δ ^ (n + 1) := fun n ↦ by
    have hI1 : Integrable (fun y ↦ (iteratedKernel μ m n x y / ρ ^ (n + 1)) * h y) μ :=
      int_bdd_mul (((measurable_iteratedKernel hm_m n).comp measurable_prodMk_left).div_const _)
        (fun y ↦ by
          rw [abs_of_nonneg (div_nonneg (iteratedKernel_nonneg μ hm_nn n x y)
            (pow_nonneg hρ.le _))]
          exact div_le_div_of_nonneg_right (iteratedKernel_le hm_m hm_nn (le_max_right _ _)
            (fun a b ↦ (hM₀ a b).trans (le_max_left _ _)) n x y) (pow_nonneg hρ.le _)) hh_int
    have hI2 : Integrable (fun y ↦ (f x * g y) * h y) μ := by
      simpa only [mul_assoc] using hgh_int.const_mul (f x)
    have hcf : c * f x = ∫ y, (f x * g y) * h y ∂μ := by
      dsimp only [c]; rw [mul_comm, ← integral_const_mul]; congr 1; ext y; ring
    have hbd_eq : (fun y ↦ (C₁ * (f x * g y) * Δ ^ (n + 1)) * h y) =
        fun y ↦ (C₁ * f x * Δ ^ (n + 1)) * (g y * h y) := funext fun y ↦ by ring
    rw [hx n, hcf, ← integral_sub hI1 hI2,
      show (fun y ↦ (iteratedKernel μ m n x y / ρ ^ (n + 1)) * h y - (f x * g y) * h y) =
        fun y ↦ (iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y) * h y from
        funext fun y ↦ (sub_mul _ _ _).symm]
    calc |∫ y, (iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y) * h y ∂μ|
        ≤ ∫ y, |(iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y) * h y| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, (C₁ * (f x * g y) * Δ ^ (n + 1)) * h y ∂μ := by
          refine integral_mono_ae ((hI1.sub hI2).congr (.of_forall fun y ↦
            (sub_mul _ _ _).symm)).abs (hbd_eq ▸ hgh_int.const_mul _) ?_
          filter_upwards [hh_nn] with y hy
          rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul_of_nonneg_right (hconv n x y) hy
      _ = (C₁ * f x * c) * Δ ^ (n + 1) := by rw [hbd_eq, integral_const_mul]; dsimp only [c]; ring
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto' (tendsto_mul_pow_succ hΔ0.le hΔ1) hdiff_le))

private theorem ae_eig_to_pointwise {m : T → T → ℝ} {ρ c : ℝ} (hρ : 0 < ρ) {f h : T → ℝ}
    (hf_eig : ∀ x, kernelOp μ m f x = ρ * f x) (hh_eig : ∀ x, kernelOp μ m h x = ρ * h x)
    (hae : h =ᵐ[μ] fun x ↦ c * f x) (x : T) : h x = c * f x := by
  have h2 : kernelOp μ m h x = kernelOp μ m (fun y ↦ c * f y) x := by
    rw [kernelOp_apply, kernelOp_apply]
    exact integral_congr_ae (hae.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  rw [hh_eig x, kernelOp_const_mul, hf_eig x] at h2; nlinarith

end PrivateHarrisEngine

/-- **Harris's Theorem 10.1 (1963)** (*The Theory of Branching Processes*, Ch. III, pp. 67–68):
For a bounded nonnegative measurable kernel `m : T → T → ℝ` on a finite-measure space `(T, μ)`
with `0 < μ Set.univ` whose `(k₀ + 1)`-th iterate `iteratedKernel μ m k₀` is uniformly bounded
above and below by positive constants, there exist a unique positive Perron–Frobenius eigenvalue
`ρ > 0`, bounded uniformly positive measurable right and left eigenfunctions `f, g` normalized by
`∫ x, f x * g x ∂μ = 1`, and geometric rate constants `0 < Δ < 1`, `C₁ ≥ 0` such that
`|iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y| ≤ C₁ * (f x * g y) * Δ ^ (n + 1)` for all
`n, x, y`, and every integrable nonnegative (not a.e. zero) right or left eigenfunction has
eigenvalue `ρ` and is a positive scalar multiple of `f` or `g`. -/
theorem harris_perron_frobenius [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M)
    (hpos : ∃ (k₀ : ℕ) (aMin aMax : ℝ), 0 < aMin ∧
      ∀ x y, aMin ≤ iteratedKernel μ m k₀ x y ∧ iteratedKernel μ m k₀ x y ≤ aMax) :
    ∃ (ρ : ℝ) (f g : T → ℝ) (Δ C₁ : ℝ),
      0 < ρ ∧
      Measurable f ∧ (∃ fMin fMax, 0 < fMin ∧ ∀ x, fMin ≤ f x ∧ f x ≤ fMax) ∧
      (∀ x, kernelOp μ m f x = ρ * f x) ∧
      Measurable g ∧ (∃ gMin gMax, 0 < gMin ∧ ∀ y, gMin ≤ g y ∧ g y ≤ gMax) ∧
      (∀ y, kernelAdjointOp μ m g y = ρ * g y) ∧
      (∫ x, f x * g x ∂μ = 1) ∧
      0 < Δ ∧ Δ < 1 ∧ 0 ≤ C₁ ∧
      (∀ (n : ℕ) (x y : T),
        |iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y| ≤
          C₁ * (f x * g y) * Δ ^ (n + 1)) ∧
      (∀ {r : ℝ} {h : T → ℝ}, Integrable h μ → (∀ x, 0 ≤ h x) → ¬ (h =ᵐ[μ] 0) →
        (∀ x, kernelOp μ m h x = r * h x) → r = ρ ∧ ∃ c > 0, ∀ x, h x = c * f x) ∧
      (∀ {r : ℝ} {h : T → ℝ}, Integrable h μ → (∀ y, 0 ≤ h y) → ¬ (h =ᵐ[μ] 0) →
        (∀ y, kernelAdjointOp μ m h y = r * h y) → r = ρ ∧ ∃ c > 0, ∀ y, h y = c * g y) := by
  obtain ⟨M₀, hM₀⟩ := hm_bdd; obtain ⟨k₀, aMin, aMax, haMin, hk_pos⟩ := hpos
  let M : ℝ := max M₀ 0; have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ x y, m x y ≤ M := fun x y ↦ (hM₀ x y).trans (le_max_left M₀ 0)
  obtain ⟨ρ, f, fMin, fMax, hρ, hΔ0, hΔ1, hf_m, hfMin, hf_b, hf_eig⟩ :=
    harris_build_right hm_meas hm_nonneg hM0 hM hμ_pos haMin hk_pos
  obtain ⟨g, gMin, gMax, C₁, hg_m, hgMin, hg_b, hg_eig, hC₁0, hconv⟩ :=
    harris_build_left hm_meas hm_nonneg hM0 hM hμ_pos haMin hk_pos hρ hf_m hfMin hf_b hf_eig
  have hnorm := harris_norm_eq_one hμ_pos hm_meas hm_nonneg ⟨M, hM⟩ hρ hfMin hf_b hgMin hg_b
    hΔ0 hΔ1 hC₁0 hconv
  refine ⟨ρ, f, g, _, C₁, hρ, hf_m, ⟨fMin, fMax, hfMin, hf_b⟩, hf_eig, hg_m,
    ⟨gMin, gMax, hgMin, hg_b⟩, hg_eig, hnorm, hΔ0, hΔ1, hC₁0, hconv, ?_, ?_⟩
  · intro r h hi hnn hne heig
    obtain ⟨hr, c, hc, hae⟩ := harris_right_unique_ae hm_meas hm_nonneg ⟨M, hM⟩ hρ hg_m hgMin hg_b
      hg_eig hΔ0 hΔ1 hconv hi (.of_forall hnn) hne (.of_forall heig)
    exact ⟨hr, c, hc, ae_eig_to_pointwise hρ hf_eig (hr ▸ heig) hae⟩
  · intro r h hi hnn hne heig
    have hconv' : ∀ (n : ℕ) (y x : T),
        |iteratedKernel μ (flip m) n y x / ρ ^ (n + 1) - g y * f x| ≤
          C₁ * (g y * f x) * _ ^ (n + 1) := fun n y x ↦ by
      rw [iteratedKernel_flip hm_meas hm_nonneg ⟨M, hM⟩, mul_comm (g y) (f x)]; exact hconv n x y
    have hgeig : ∀ y, kernelOp μ (flip m) g y = ρ * g y := fun y ↦ by
      rw [← kernelAdjointOp_eq_kernelOp_flip]; exact hg_eig y
    have hheig : ∀ y, kernelOp μ (flip m) h y = r * h y := fun y ↦ by
      rw [← kernelAdjointOp_eq_kernelOp_flip]; exact heig y
    obtain ⟨hr, c, hc, hae⟩ := harris_right_unique_ae (m := flip m) (hm_meas.comp measurable_swap)
      (fun a b ↦ hm_nonneg b a) ⟨M, fun a b ↦ hM b a⟩ hρ hf_m hfMin hf_b
      (fun x ↦ by rw [kernelAdjointOp_eq_kernelOp_flip]; exact hf_eig x)
      hΔ0 hΔ1 hconv' hi (.of_forall hnn) hne (.of_forall hheig)
    exact ⟨hr, c, hc, ae_eig_to_pointwise hρ hgeig (hr ▸ hheig) hae⟩

/-- The canonical Perron–Frobenius eigenvalue of a Harris kernel `m` on `(T, μ)`. -/
def harrisEigenvalue [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm : IsHarrisKernel μ m) : ℝ :=
  (harris_perron_frobenius hμ_pos hm.measurable hm.nonneg hm.bdd
    hm.exists_pos_iteratedKernel).choose

/-- Definitional unfolding of `MeasureTheory.harrisEigenvalue`. -/
theorem harrisEigenvalue_def [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm : IsHarrisKernel μ m) :
    harrisEigenvalue hμ_pos hm =
      (harris_perron_frobenius hμ_pos hm.measurable hm.nonneg hm.bdd
        hm.exists_pos_iteratedKernel).choose := by rfl

private theorem harris_exists [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm : IsHarrisKernel μ m) :
    let ρ := harrisEigenvalue hμ_pos hm
    ∃ (f g : T → ℝ) (Δ C₁ : ℝ), 0 < ρ ∧
      Measurable f ∧ (∃ fMin fMax, 0 < fMin ∧ ∀ x, fMin ≤ f x ∧ f x ≤ fMax) ∧
      (∀ x, kernelOp μ m f x = ρ * f x) ∧
      Measurable g ∧ (∃ gMin gMax, 0 < gMin ∧ ∀ y, gMin ≤ g y ∧ g y ≤ gMax) ∧
      (∀ y, kernelAdjointOp μ m g y = ρ * g y) ∧
      0 < Δ ∧ Δ < 1 ∧ 0 ≤ C₁ ∧
      ∀ (n : ℕ) (x y : T),
        |iteratedKernel μ m n x y / ρ ^ (n + 1) - f x * g y| ≤ C₁ * (f x * g y) * Δ ^ (n + 1) := by
  obtain ⟨f, g, Δ, C₁, h1, h2, h3, h4, h5, h6, h7, _, h8, h9, h10, h11, _⟩ :=
    (harris_perron_frobenius hμ_pos hm.measurable hm.nonneg hm.bdd
      hm.exists_pos_iteratedKernel).choose_spec
  exact ⟨f, g, Δ, C₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- The Harris Perron–Frobenius eigenvalue is strictly positive. -/
theorem harrisEigenvalue_pos [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm : IsHarrisKernel μ m) : 0 < harrisEigenvalue hμ_pos hm := by
  obtain ⟨_, _, _, _, hpos, _⟩ := harris_exists hμ_pos hm; exact hpos

/-- A.e. uniqueness of the eigenvalue for nonnegative integrable right eigenfunctions. -/
theorem harris_perron_frobenius_ae_unique_right [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm : IsHarrisKernel μ m) {r : ℝ} {h : T → ℝ}
    (hh_int : Integrable h μ) (hh_nn : ∀ᵐ x ∂μ, 0 ≤ h x) (hh_ne : ¬ h =ᵐ[μ] 0)
    (hh_eig : (fun x ↦ kernelOp μ m h x) =ᵐ[μ] fun x ↦ r * h x) :
    r = harrisEigenvalue hμ_pos hm := by
  obtain ⟨_, g, _, _, hρ, _, _, _, hg_m, ⟨gMin, gMax, hgMin, hg_b⟩, hg_eig,
    hΔ0, hΔ1, _, hconv⟩ := harris_exists hμ_pos hm
  exact (harris_right_unique_ae hm.measurable hm.nonneg hm.bdd hρ hg_m hgMin hg_b hg_eig
    hΔ0 hΔ1 hconv hh_int hh_nn hh_ne hh_eig).1

/-- A.e. uniqueness of the eigenvalue for nonnegative integrable adjoint eigenfunctions. -/
theorem harris_perron_frobenius_ae_unique_left [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm : IsHarrisKernel μ m) {r : ℝ} {h : T → ℝ}
    (hh_int : Integrable h μ) (hh_nn : ∀ᵐ y ∂μ, 0 ≤ h y) (hh_ne : ¬ h =ᵐ[μ] 0)
    (hh_eig : (fun y ↦ kernelAdjointOp μ m h y) =ᵐ[μ] fun y ↦ r * h y) :
    r = harrisEigenvalue hμ_pos hm := by
  obtain ⟨f, g, _, _, hρ, hf_m, ⟨fMin, fMax, hfMin, hf_b⟩, hf_eig, _, _, _,
    hΔ0, hΔ1, _, hconv⟩ := harris_exists hμ_pos hm
  exact (harris_right_unique_ae (m := flip m) hm.flip.measurable hm.flip.nonneg hm.flip.bdd hρ
    hf_m hfMin hf_b (fun x ↦ by rw [kernelAdjointOp_eq_kernelOp_flip]; exact hf_eig x) hΔ0 hΔ1
    (fun n y x ↦ by
      rw [iteratedKernel_flip hm.measurable hm.nonneg hm.bdd, mul_comm (g y) (f x)]
      exact hconv n x y)
    hh_int hh_nn hh_ne (by simpa only [← kernelAdjointOp_eq_kernelOp_flip] using hh_eig)).1

/-- Any integrable nonnegative (not a.e. zero) right eigenfunction determines `harrisEigenvalue`. -/
theorem harrisEigenvalue_eq_of_right_eigenfunction [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm : IsHarrisKernel μ m) {r : ℝ} {h : T → ℝ}
    (hh_int : Integrable h μ) (hh_nn : ∀ x, 0 ≤ h x) (hh_ne : ¬ h =ᵐ[μ] 0)
    (hh_eig : ∀ x, kernelOp μ m h x = r * h x) : harrisEigenvalue hμ_pos hm = r :=
  (harris_perron_frobenius_ae_unique_right hμ_pos hm hh_int (.of_forall hh_nn) hh_ne
    (.of_forall hh_eig)).symm

/-- Any integrable nonnegative (not a.e. zero) adjoint eigenfunction determines
`harrisEigenvalue`. -/
theorem harrisEigenvalue_eq_of_left_eigenfunction [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm : IsHarrisKernel μ m) {r : ℝ} {h : T → ℝ}
    (hh_int : Integrable h μ) (hh_nn : ∀ y, 0 ≤ h y) (hh_ne : ¬ h =ᵐ[μ] 0)
    (hh_eig : ∀ y, kernelAdjointOp μ m h y = r * h y) : harrisEigenvalue hμ_pos hm = r :=
  (harris_perron_frobenius_ae_unique_left hμ_pos hm hh_int (.of_forall hh_nn) hh_ne
    (.of_forall hh_eig)).symm

/-- Reversal symmetry: `flip m` has the same Harris Perron–Frobenius eigenvalue as `m`. -/
theorem harrisEigenvalue_flip [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm : IsHarrisKernel μ m) :
    harrisEigenvalue hμ_pos hm.flip = harrisEigenvalue hμ_pos hm := by
  obtain ⟨_, g, _, _, _, _, _, _, hg_m, ⟨gMin, gMax, hgMin, hg_b⟩, hg_eig, _⟩ :=
    harris_exists hμ_pos hm
  exact harrisEigenvalue_eq_of_right_eigenfunction hμ_pos hm.flip
    (int_of_nonneg hg_m (fun y ↦ hgMin.le.trans (hg_b y).1) (fun y ↦ (hg_b y).2))
    (fun y ↦ hgMin.le.trans (hg_b y).1)
    (fun h0 ↦ hμ_pos.ne' (measure_mono_null (fun y _ ↦ (hgMin.trans_le (hg_b y).1).ne') h0))
    (fun y ↦ by rw [← kernelAdjointOp_eq_kernelOp_flip]; exact hg_eig y)

private theorem harrisEigenvalue_gap [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m₁ m₂ : T → T → ℝ} (hm₁ : IsHarrisKernel μ m₁) (hm₂ : IsHarrisKernel μ m₂)
    (hle : ∀ x y, m₁ x y ≤ m₂ x y) :
    ∃ c₁ c₂ I : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < I ∧
      c₂ * c₁ * ∫ x, ∫ y, (m₂ x y - m₁ x y) ∂μ ∂μ ≤
        (harrisEigenvalue hμ_pos hm₂ - harrisEigenvalue hμ_pos hm₁) * I := by
  obtain ⟨f₁, _, _, _, _, hf₁_m, ⟨fMin₁, fMax₁, hfMin₁, hf₁_b⟩, hf₁_eig, _⟩ :=
    harris_exists hμ_pos hm₁
  obtain ⟨_, g₂, _, _, _, _, _, _, hg₂_m, ⟨gMin₂, gMax₂, hgMin₂, hg₂_b⟩, hg₂_eig, _⟩ :=
    harris_exists hμ_pos hm₂
  have hV : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ Set.univ)
  have hf₁_int := int_of_nonneg (μ := μ) hf₁_m (fun x ↦ hfMin₁.le.trans (hf₁_b x).1)
    (fun x ↦ (hf₁_b x).2)
  have hg₂_abs : ∀ x, |g₂ x| ≤ gMax₂ := fun x ↦ by
    rw [abs_of_nonneg (hgMin₂.le.trans (hg₂_b x).1)]; exact (hg₂_b x).2
  have hgf_int : Integrable (fun x ↦ g₂ x * f₁ x) μ := int_bdd_mul hg₂_m hg₂_abs hf₁_int
  have hI_pos : 0 < ∫ x, g₂ x * f₁ x ∂μ := by
    have h := integral_mono (integrable_const (gMin₂ * fMin₁)) hgf_int fun x ↦
      mul_le_mul (hg₂_b x).1 (hf₁_b x).1 hfMin₁.le (hgMin₂.le.trans (hg₂_b x).1)
    rw [integral_const, smul_eq_mul] at h; exact lt_of_lt_of_le (by positivity) h
  obtain ⟨M₂, hM₂⟩ := hm₂.bdd; let M := max M₂ 0
  have hM₂' : ∀ x y, m₂ x y ≤ M := fun x y ↦ (hM₂ x y).trans (le_max_left _ _)
  have hM₁' : ∀ x y, m₁ x y ≤ M := fun x y ↦ (hle x y).trans (hM₂' x y)
  have hdiff_nn : ∀ x y, 0 ≤ m₂ x y - m₁ x y := fun x y ↦ sub_nonneg.mpr (hle x y)
  have hdiff_le : ∀ x y, m₂ x y - m₁ x y ≤ M := fun x y ↦ by linarith [hm₁.nonneg x y, hM₂' x y]
  have hdiff_int : ∀ x, Integrable (fun y ↦ m₂ x y - m₁ x y) μ := fun x ↦
    int_of_nonneg ((hm₂.measurable.sub hm₁.measurable).comp measurable_prodMk_left)
      (hdiff_nn x) (hdiff_le x)
  have hgap : ∀ x, gMin₂ * fMin₁ * ∫ y, (m₂ x y - m₁ x y) ∂μ ≤
      g₂ x * kernelOp μ m₂ f₁ x - g₂ x * kernelOp μ m₁ f₁ x := fun x ↦ by
    have hsub : kernelOp μ m₂ f₁ x - kernelOp μ m₁ f₁ x = ∫ y, (m₂ x y - m₁ x y) * f₁ y ∂μ := by
      rw [kernelOp_apply, kernelOp_apply,
        ← integral_sub (int_slice_mul hm₂.measurable hm₂.nonneg hM₂' hf₁_int x)
          (int_slice_mul hm₁.measurable hm₁.nonneg hM₁' hf₁_int x)]
      congr 1; ext y; ring
    have hinner : fMin₁ * ∫ y, (m₂ x y - m₁ x y) ∂μ ≤ ∫ y, (m₂ x y - m₁ x y) * f₁ y ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono ((hdiff_int x).const_mul fMin₁)
        (int_slice_mul (hm₂.measurable.sub hm₁.measurable) hdiff_nn hdiff_le hf₁_int x) fun y ↦ ?_
      rw [mul_comm fMin₁]; exact mul_le_mul_of_nonneg_left (hf₁_b y).1 (hdiff_nn x y)
    rw [← mul_sub, hsub, mul_assoc]
    exact mul_le_mul (hg₂_b x).1 hinner (mul_nonneg hfMin₁.le (integral_nonneg (hdiff_nn x)))
      (hgMin₂.le.trans (hg₂_b x).1)
  have houter_int : Integrable (fun x ↦ ∫ y, (m₂ x y - m₁ x y) ∂μ) μ :=
    int_of_nonneg
      (hm₂.measurable.sub hm₁.measurable).stronglyMeasurable.integral_prod_right'.measurable
      (fun x ↦ integral_nonneg (hdiff_nn x)) fun x ↦ by
        simpa [integral_const, smul_eq_mul, mul_comm] using
          integral_mono (hdiff_int x) (integrable_const M) (hdiff_le x)
  have hRHS_int : Integrable (fun x ↦ g₂ x * kernelOp μ m₂ f₁ x) μ :=
    let hmb := meas_bdd_iter (μ := μ) hm₂.measurable hm₂.nonneg (le_max_right M₂ 0) hM₂' hf₁_m
      (B := fMax₁)
      (fun x ↦ by rw [abs_of_nonneg (hfMin₁.le.trans (hf₁_b x).1)]; exact (hf₁_b x).2) 1
    int_bdd_mul hg₂_m hg₂_abs (int_of_abs hmb.1 hmb.2)
  have hLHS_int : Integrable (fun x ↦ g₂ x * kernelOp μ m₁ f₁ x) μ :=
    (hgf_int.const_mul (harrisEigenvalue hμ_pos hm₁)).congr (.of_forall fun x ↦ by
      change harrisEigenvalue hμ_pos hm₁ * (g₂ x * f₁ x) = g₂ x * kernelOp μ m₁ f₁ x
      rw [hf₁_eig x]; ring)
  have hint := integral_mono (houter_int.const_mul (gMin₂ * fMin₁)) (hRHS_int.sub hLHS_int) hgap
  change ∫ x, gMin₂ * fMin₁ * ∫ y, (m₂ x y - m₁ x y) ∂μ ∂μ ≤
      ∫ x, (g₂ x * kernelOp μ m₂ f₁ x - g₂ x * kernelOp μ m₁ f₁ x) ∂μ at hint
  rw [integral_const_mul, integral_sub hRHS_int hLHS_int,
    integral_mul_kernelOp hm₂.measurable hm₂.nonneg hm₂.bdd hg₂_m ⟨gMax₂, hg₂_abs⟩ hf₁_int] at hint
  have h2 : ∫ y, kernelAdjointOp μ m₂ g₂ y * f₁ y ∂μ =
      harrisEigenvalue hμ_pos hm₂ * ∫ x, g₂ x * f₁ x ∂μ := by
    simp_rw [hg₂_eig, mul_assoc, integral_const_mul]
  have h1 : ∫ x, g₂ x * kernelOp μ m₁ f₁ x ∂μ =
      harrisEigenvalue hμ_pos hm₁ * ∫ x, g₂ x * f₁ x ∂μ := by
    simp_rw [hf₁_eig, ← integral_const_mul]; congr 1; ext x; ring
  rw [h2, h1, ← sub_mul] at hint
  exact ⟨fMin₁, gMin₂, ∫ x, g₂ x * f₁ x ∂μ, hfMin₁, hgMin₂, hI_pos, hint⟩

/-- **Monotonicity of the Perron–Frobenius eigenvalue**: if `m₁ ≤ m₂` pointwise for Harris kernels
`m₁, m₂`, then `harrisEigenvalue hμ_pos hm₁ ≤ harrisEigenvalue hμ_pos hm₂`. -/
theorem harrisEigenvalue_mono [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m₁ m₂ : T → T → ℝ} (hm₁ : IsHarrisKernel μ m₁) (hm₂ : IsHarrisKernel μ m₂)
    (hle : ∀ x y, m₁ x y ≤ m₂ x y) :
    harrisEigenvalue hμ_pos hm₁ ≤ harrisEigenvalue hμ_pos hm₂ := by
  obtain ⟨c₁, c₂, I, hc₁, hc₂, hI, hgap⟩ := harrisEigenvalue_gap hμ_pos hm₁ hm₂ hle
  have hnn : 0 ≤ (harrisEigenvalue hμ_pos hm₂ - harrisEigenvalue hμ_pos hm₁) * I :=
    (mul_nonneg (mul_nonneg hc₂.le hc₁.le)
      (integral_nonneg fun x ↦ integral_nonneg fun y ↦ sub_nonneg.mpr (hle x y))).trans hgap
  linarith [nonneg_of_mul_nonneg_left hnn hI]

/-- Monotonicity when only the smaller kernel `m₁` is assumed to satisfy `IsHarrisKernel`,
inferring `IsHarrisKernel μ m₂` automatically from `m₁ ≤ m₂` and boundedness/measurability. -/
theorem harrisEigenvalue_mono_of_le [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m₁ m₂ : T → T → ℝ} (hm₁ : IsHarrisKernel μ m₁)
    (hm₂_meas : Measurable (uncurry m₂)) (hm₂_bdd : ∃ M₂, ∀ x y, m₂ x y ≤ M₂)
    (hle : ∀ x y, m₁ x y ≤ m₂ x y) :
    harrisEigenvalue hμ_pos hm₁ ≤ harrisEigenvalue hμ_pos (hm₁.mono hm₂_meas hm₂_bdd hle) :=
  harrisEigenvalue_mono hμ_pos hm₁ (hm₁.mono hm₂_meas hm₂_bdd hle) hle

/-- **Strict monotonicity of the Perron–Frobenius eigenvalue**: if `m₁ ≤ m₂` pointwise for Harris
kernels and `0 < ∫ x, ∫ y, (m₂ x y - m₁ x y) ∂μ ∂μ`, then
`harrisEigenvalue hμ_pos hm₁ < harrisEigenvalue hμ_pos hm₂`. -/
theorem harrisEigenvalue_strictMono [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m₁ m₂ : T → T → ℝ} (hm₁ : IsHarrisKernel μ m₁) (hm₂ : IsHarrisKernel μ m₂)
    (hle : ∀ x y, m₁ x y ≤ m₂ x y) (hstrict : 0 < ∫ x, ∫ y, (m₂ x y - m₁ x y) ∂μ ∂μ) :
    harrisEigenvalue hμ_pos hm₁ < harrisEigenvalue hμ_pos hm₂ := by
  obtain ⟨c₁, c₂, I, hc₁, hc₂, hI, hgap⟩ := harrisEigenvalue_gap hμ_pos hm₁ hm₂ hle
  linarith [pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos (mul_pos hc₂ hc₁) hstrict) hgap) hI.le]

end HarrisTheorem

/-! ### Section 4: Continuity of eigenfunctions -/

section Continuity

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
  [MeasurableSpace T] {μ : Measure T}

/-- **Continuity of right eigenfunctions**: if `m` is bounded nonnegative measurable on a
finite-measure first-countable space and some iterate `iteratedKernel μ m k` is continuous in its
first variable for every fixed second variable, then every integrable eigenfunction `f` with
nonzero eigenvalue `ρ` is continuous. -/
theorem continuous_eigenfunction_of_continuous_iteratedKernel [IsFiniteMeasure μ]
    {m : T → T → ℝ} (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) {ρ : ℝ} (hρ : ρ ≠ 0) {f : T → ℝ}
    (hf_int : Integrable f μ) (hf_eig : ∀ x, kernelOp μ m f x = ρ * f x)
    {k : ℕ} (hk_cont : ∀ y, Continuous fun x ↦ iteratedKernel μ m k x y) :
    Continuous f := by
  obtain ⟨M₀, hM₀⟩ := hm_bdd; let M := max M₀ 0; have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ x y, m x y ≤ M := fun x y ↦ (hM₀ x y).trans (le_max_left M₀ 0)
  have hf_eq : f = fun x ↦ (ρ ^ (k + 1))⁻¹ * ∫ y, iteratedKernel μ m k x y * f y ∂μ := by
    ext x; have h := kernelOp_iterate_succ hm_meas hm_nonneg ⟨M, hM⟩ hf_int k x
    rw [iterate_eigenfunction hf_eig (k + 1) x] at h
    rw [← h, inv_mul_cancel_left₀ (pow_ne_zero (k + 1) hρ)]
  rw [hf_eq]
  refine continuous_const.mul <| continuous_of_dominated
    (bound := fun y ↦ (M * (M * μ.real Set.univ) ^ k) * ‖f y‖)
    (fun x ↦ ((measurable_iteratedKernel hm_meas k).comp
      measurable_prodMk_left).aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (fun x ↦ .of_forall fun y ↦ by
      rw [norm_mul, Real.norm_of_nonneg (iteratedKernel_nonneg μ hm_nonneg k x y)]
      exact mul_le_mul_of_nonneg_right (iteratedKernel_le hm_meas hm_nonneg hM0 hM k x y)
        (norm_nonneg _))
    (hf_int.norm.const_mul _) (.of_forall fun y ↦ (hk_cont y).mul continuous_const)

/-- **Continuity of adjoint eigenfunctions**: dual version of
`continuous_eigenfunction_of_continuous_iteratedKernel` when `y ↦ iteratedKernel μ m k x y` is
continuous for each fixed `x`. -/
theorem continuous_adjoint_eigenfunction_of_continuous_iteratedKernel [IsFiniteMeasure μ]
    {m : T → T → ℝ} (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) {ρ : ℝ} (hρ : ρ ≠ 0) {g : T → ℝ}
    (hg_int : Integrable g μ) (hg_eig : ∀ y, kernelAdjointOp μ m g y = ρ * g y)
    {k : ℕ} (hk_cont : ∀ x, Continuous fun y ↦ iteratedKernel μ m k x y) :
    Continuous g :=
  continuous_eigenfunction_of_continuous_iteratedKernel (m := flip m)
    (hm_meas.comp measurable_swap) (fun a b ↦ hm_nonneg b a) (hm_bdd.imp fun M hM a b ↦ hM b a)
    hρ hg_int (fun y ↦ by rw [← kernelAdjointOp_eq_kernelOp_flip]; exact hg_eig y) fun x ↦ by
      simpa only [iteratedKernel_flip hm_meas hm_nonneg hm_bdd] using hk_cont x

end Continuity

/-! ### Section 5: `Lᵖ` / `L²(μ)` integral operator and exact Gelfand spectral radius -/

section LpConnection

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

private theorem lintegral_enorm_le_of_bdd [IsFiniteMeasure μ] {f : T → ℝ} {B : ℝ≥0}
    (hB : ∀ x, ‖f x‖ₑ ≤ (B : ℝ≥0∞)) :
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ((B * (μ Set.univ).toNNReal : ℝ≥0) : ℝ≥0∞) :=
  (lintegral_mono hB).trans_eq <| by
    rw [lintegral_const, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)]

/-- Any bounded nonnegative measurable kernel on a finite-measure space is Krasnosel'skii regular
on `Lᵖ(μ)` for every `1 ≤ p ≤ ∞`. -/
theorem isRegularKernelLp_of_bdd [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {m : T → T → ℝ} (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) : IsRegularKernelLp μ p m := by
  obtain ⟨M₀, hM₀⟩ := hm_bdd; let M : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
  have hM : ∀ x y, ‖m x y‖ₑ ≤ (M : ℝ≥0∞) := fun x y ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (hm_nonneg x y)]
    exact (ENNReal.ofReal_le_ofReal ((hM₀ x y).trans (le_max_left _ _))).trans_eq
      (ENNReal.ofReal_eq_coe_nnreal (le_max_right _ _))
  exact isRegularKernelLp_of_schur hm_meas.aestronglyMeasurable hp
    (.of_forall fun x ↦ lintegral_enorm_le_of_bdd (hM x))
    (.of_forall fun y ↦ lintegral_enorm_le_of_bdd fun x ↦ hM x y)

/-- Any bounded nonnegative measurable kernel on a finite-measure space is Krasnosel'skii regular
on `L²(μ)`. -/
theorem isRegularKernelLp_two_of_bdd [IsFiniteMeasure μ]
    {m : T → T → ℝ} (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) : IsRegularKernelLp μ 2 m :=
  isRegularKernelLp_of_bdd (by norm_num) hm_meas hm_nonneg hm_bdd

/-- Operator-norm bound `‖regularKernelCLM K p hreg‖ ≤ B * μ.real Set.univ` for a kernel bounded
in norm by `B ≥ 0` on a finite-measure space (`1 ≤ p ≤ ∞`). -/
theorem norm_regularKernelCLM_le_of_bdd [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : T → T → ℝ} (hreg : IsRegularKernelLp μ p K) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x y, ‖K x y‖ ≤ B) : ‖regularKernelCLM K p hreg‖ ≤ B * μ.real Set.univ := by
  let B₀ : ℝ≥0 := ⟨B, hB0⟩; let A : ℝ≥0 := B₀ * (μ Set.univ).toNNReal
  have hK_e : ∀ t s, ‖K t s‖ₑ ≤ (B₀ : ℝ≥0∞) := fun t s ↦ by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (hB t s)).trans_eq (ENNReal.ofReal_eq_coe_nnreal hB0)
  have hp1 : 1 ≤ p := Fact.out
  refine (norm_regularKernelCLM_le hreg (C := A) fun g hg ↦ ?_).trans_eq (by rfl)
  have hschur := TauCeti.eLpNorm_lintegral_mul_le hreg.aestronglyMeasurable.eNorm hg hp1
    (.of_forall fun t ↦ lintegral_enorm_le_of_bdd (hK_e t))
    (.of_forall fun s ↦ lintegral_enorm_le_of_bdd fun t ↦ hK_e t s)
  rw [← TauCeti.coe_rpow_one_sub_toReal_inv_mul_rpow_toReal_inv hp1 A A] at hschur
  have hAA : A ^ (1 - p.toReal⁻¹) * A ^ p.toReal⁻¹ = A := by
    by_cases hA0 : A = 0
    · rw [hA0]
      rcases eq_or_ne p.toReal⁻¹ 0 with hp0 | hp0
      · rw [hp0, sub_zero, NNReal.rpow_one, NNReal.rpow_zero, mul_one]
      · rw [NNReal.zero_rpow hp0, mul_zero]
    · rw [← NNReal.rpow_add hA0, sub_add_cancel, NNReal.rpow_one]
  rwa [hAA] at hschur

/-- A bounded uniformly positive right eigenfunction `f` of `kernelOp μ m` descends to a nonzero
eigenvector `hf_mem.toLp f` of `regularKernelCLM m p hreg` with the same eigenvalue `ρ`. -/
theorem regularKernelCLM_toLp_eigenfunction [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : T → T → ℝ} (hreg : IsRegularKernelLp μ p m)
    {ρ : ℝ} {f : T → ℝ} (hf_meas : Measurable f)
    {fMin fMax : ℝ} (hfMin : 0 < fMin) (hf_b : ∀ x, fMin ≤ f x ∧ f x ≤ fMax)
    (hf_eig : ∀ x, kernelOp μ m f x = ρ * f x) :
    ∃ (hf_mem : MemLp f p μ),
      hf_mem.toLp f ≠ 0 ∧ regularKernelCLM m p hreg (hf_mem.toLp f) = ρ • hf_mem.toLp f := by
  have hf_mem : MemLp f p μ := MemLp.of_bound hf_meas.aestronglyMeasurable fMax
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hfMin.le.trans (hf_b x).1)]; exact (hf_b x).2)
  refine ⟨hf_mem, fun h0 ↦ hμ_pos.ne' (measure_mono_null
    (fun x _ ↦ (hfMin.trans_le (hf_b x).1).ne')
    (hf_mem.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero ℝ p μ))), ?_⟩
  rw [regularKernelCLM_eq_iff]
  filter_upwards [Lp.coeFn_smul ρ (hf_mem.toLp f), hf_mem.coeFn_toLp] with x hsmul hcoe
  have hx := hf_eig x
  rw [kernelOp_apply] at hx
  rw [integral_congr_ae (hf_mem.coeFn_toLp.mono fun y hy ↦ by rw [hy]), hx, hsmul,
    Pi.smul_apply, smul_eq_mul, hcoe]

/-- **Exact Gelfand spectral radius on `Lᵖ(μ)`**: for every `1 ≤ p ≤ ∞` and every Harris kernel `m`
on a finite-measure space with `0 < μ Set.univ`, the Gelfand spectral radius of
`regularKernelCLM m p hreg` equals `harrisEigenvalue hμ_pos hm`. -/
theorem gelfandRadius_regularKernelCLM_eq [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : T → T → ℝ} (hm : IsHarrisKernel μ m)
    (hreg : IsRegularKernelLp μ p m) :
    gelfandRadius (regularKernelCLM m p hreg) = harrisEigenvalue hμ_pos hm := by
  let T_op := regularKernelCLM m p hreg; let ρ := harrisEigenvalue hμ_pos hm
  obtain ⟨f, g, Δ, C₁, hρ, hf_m, ⟨fMin, fMax, hfMin, hf_b⟩, hf_eig, _,
    ⟨gMin, gMax, hgMin, hg_b⟩, _, hΔ0, hΔ1, hC₁0, hconv⟩ := harris_exists hμ_pos hm
  obtain ⟨hf_mem, hv_ne, hv_eig⟩ :=
    regularKernelCLM_toLp_eigenfunction hμ_pos hreg hf_m hfMin hf_b hf_eig
  let v : Lp ℝ p μ := hf_mem.toLp f
  have hv_pow : ∀ n : ℕ, (T_op ^ n) v = ρ ^ n • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        hv_eig, smul_smul, pow_succ', mul_comm]
  have hlow : ρ ≤ gelfandRadius T_op := by
    have hpow_le : ∀ n : ℕ, ρ ^ n ≤ ‖T_op ^ n‖ := fun n ↦
      le_of_mul_le_mul_right ((by rw [hv_pow n, norm_smul, Real.norm_of_nonneg (pow_nonneg hρ.le n)]
        : ρ ^ n * ‖v‖ = ‖(T_op ^ n) v‖).trans_le ((T_op ^ n).le_opNorm v)) (norm_pos_iff.mpr hv_ne)
    refine ge_of_tendsto (tendsto_gelfandRadius T_op) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (Real.pow_rpow_inv_natCast hρ.le hn).symm.trans_le
      (Real.rpow_le_rpow (pow_nonneg hρ.le n) (hpow_le n) (by positivity))
  have hhigh : gelfandRadius T_op ≤ ρ := by
    obtain ⟨x₀⟩ := nonempty_of_univ_pos hμ_pos
    have hfMax0 : 0 ≤ fMax := (hfMin.le.trans (hf_b x₀).1).trans (hf_b x₀).2
    have hgMax0 : 0 ≤ gMax := (hgMin.le.trans (hg_b x₀).1).trans (hg_b x₀).2
    let B₀ := (1 + C₁) * (fMax * gMax)
    refine gelfandRadius_le_of_bound (C := max 1 (B₀ * μ.real Set.univ)) hρ.le fun n ↦ ?_
    cases n with
    | zero =>
      rw [pow_zero, pow_zero, mul_one]
      exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Lp ℝ p μ)).trans (le_max_left _ _)
    | succ n =>
      have hreg_n := hreg.isRegularKernelLp_iteratedKernel n
      have hTpow_eq : T_op ^ (n + 1) = regularKernelCLM (iteratedKernel μ m n) p hreg_n := by
        apply ContinuousLinearMap.ext; intro u; refine Lp.ext ?_
        exact (hreg.coeFn_pow_succ_ae_eq_iteratedKernel T_op
          (coeFn_regularKernelCLM hreg) n u).trans (coeFn_regularKernelCLM hreg_n u).symm
      rw [hTpow_eq]
      have hbound : ∀ x y, ‖iteratedKernel μ m n x y‖ ≤ B₀ * ρ ^ (n + 1) := fun x y ↦ by
        rw [Real.norm_of_nonneg (iteratedKernel_nonneg μ hm.nonneg n x y)]
        exact (div_le_iff₀ (pow_pos hρ (n + 1))).mp
          (harris_conv_upper hfMin hgMin hfMax0 hf_b hg_b hΔ0 hΔ1 hC₁0 hconv n x y)
      exact ((norm_regularKernelCLM_le_of_bdd hreg_n (by positivity) hbound).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.le _))
  exact le_antisymm hhigh hlow

/-- **`L²(μ)` spectral summary for Harris kernels**: `m` is regular on `L²(μ)`, its `L²` operator
`regularKernelCLM m 2 hreg` has `ρ = harrisEigenvalue hμ_pos hm` as an eigenvalue with a strictly
positive bounded measurable eigenvector `MemLp.toLp f`, and `gelfandRadius` equals `ρ`. -/
theorem regularKernelCLM_two_harris_spectral [IsFiniteMeasure μ] (hμ_pos : 0 < μ Set.univ)
    {m : T → T → ℝ} (hm : IsHarrisKernel μ m) :
    let hreg := isRegularKernelLp_two_of_bdd (μ := μ) hm.measurable hm.nonneg hm.bdd
    let ρ := harrisEigenvalue hμ_pos hm
    gelfandRadius (regularKernelCLM m 2 hreg) = ρ ∧
      ∃ (f : T → ℝ) (hf_mem : MemLp f 2 μ),
        (∃ fMin fMax, 0 < fMin ∧ ∀ x, fMin ≤ f x ∧ f x ≤ fMax) ∧
        hf_mem.toLp f ≠ 0 ∧
        regularKernelCLM m 2 hreg (hf_mem.toLp f) = ρ • hf_mem.toLp f := by
  let hreg := isRegularKernelLp_two_of_bdd (μ := μ) hm.measurable hm.nonneg hm.bdd
  obtain ⟨f, _, _, _, _, hf_m, ⟨fMin, fMax, hfMin, hf_b⟩, hf_eig, _⟩ := harris_exists hμ_pos hm
  obtain ⟨hf_mem, hv_ne, hv_eig⟩ :=
    regularKernelCLM_toLp_eigenfunction hμ_pos hreg hf_m hfMin hf_b hf_eig
  exact ⟨gelfandRadius_regularKernelCLM_eq hμ_pos hm hreg,
    f, hf_mem, ⟨fMin, fMax, hfMin, hf_b⟩, hv_ne, hv_eig⟩

end LpConnection

/-! ### Section 6: Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

private theorem restrict_unitIcc_univ :
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- **Positive `[Nontrivial]` witness**: the constant kernel `1` on `(ℝ, volume.restrict [0, 1])`
satisfies `IsHarrisKernel`. -/
theorem isHarrisKernel_const_one_unitIcc :
    IsHarrisKernel ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (fun _ _ ↦ (1 : ℝ)) :=
  isHarrisKernel_of_pos_bdd measurable_const zero_lt_one fun _ _ ↦ ⟨le_rfl, le_rfl⟩

/-- **Positive witness eigenvalue**: the constant kernel `1` on `[0, 1]` with restricted Lebesgue
measure has Harris Perron–Frobenius eigenvalue `1`. -/
theorem harrisEigenvalue_const_one_unitIcc
    (hμ_pos : 0 < ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) Set.univ) :
    harrisEigenvalue hμ_pos isHarrisKernel_const_one_unitIcc = 1 := by
  refine harrisEigenvalue_eq_of_right_eigenfunction hμ_pos isHarrisKernel_const_one_unitIcc
    (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one)
    (fun h0 ↦ hμ_pos.ne' (measure_mono_null (fun _ _ ↦ one_ne_zero) h0)) fun x ↦ ?_
  simp [kernelOp_apply, Measure.real]

/-- **Positive witness Gelfand radius**: the `L²` operator of the constant kernel `1` on
`volume.restrict [0, 1]` has Gelfand spectral radius `1`. -/
theorem gelfandRadius_regularKernelCLM_const_one_unitIcc :
    gelfandRadius (regularKernelCLM (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (fun _ _ : ℝ ↦ (1 : ℝ)) 2
      (isRegularKernelLp_two_of_bdd (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        isHarrisKernel_const_one_unitIcc.measurable isHarrisKernel_const_one_unitIcc.nonneg
        isHarrisKernel_const_one_unitIcc.bdd)) = 1 := by
  have hpos : 0 < ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) Set.univ := by
    rw [restrict_unitIcc_univ]; exact zero_lt_one
  rw [gelfandRadius_regularKernelCLM_eq hpos isHarrisKernel_const_one_unitIcc,
    harrisEigenvalue_const_one_unitIcc hpos]

/-- **Negative/sharpness witness (general)**: on any nonempty measurable space, the zero kernel
fails `IsHarrisKernel` because all its iterates vanish identically. -/
theorem not_isHarrisKernel_zero {T : Type*} [MeasurableSpace T] [Nonempty T] (μ : Measure T) :
    ¬ IsHarrisKernel μ (fun _ _ ↦ (0 : ℝ)) := by
  intro h; obtain ⟨k₀, aMin, _, haMin, hpos⟩ := h.exists_pos_iteratedKernel
  obtain ⟨x₀⟩ := ‹Nonempty T›
  have h0 := (hpos x₀ x₀).1; rw [iteratedKernel_zero_kernel] at h0; linarith

/-- **Negative/sharpness witness on `[0, 1]`**: the zero kernel fails `IsHarrisKernel` on
`volume.restrict [0, 1]`, and its `L²` operator has Gelfand spectral radius `0`. -/
theorem not_isHarrisKernel_zero_unitIcc :
    ¬ IsHarrisKernel ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (fun _ _ ↦ (0 : ℝ)) ∧
      gelfandRadius (regularKernelCLM (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (fun _ _ : ℝ ↦ (0 : ℝ)) 2
        (isRegularKernelLp_two_of_bdd (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          measurable_const (fun _ _ ↦ le_rfl) ⟨0, fun _ _ ↦ le_rfl⟩)) = 0 := by
  refine ⟨not_isHarrisKernel_zero _, ?_⟩
  have hT0 : regularKernelCLM (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (fun _ _ : ℝ ↦ (0 : ℝ)) 2
      (isRegularKernelLp_two_of_bdd (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        measurable_const (fun _ _ ↦ le_rfl) ⟨0, fun _ _ ↦ le_rfl⟩) = 0 := by
    apply ContinuousLinearMap.ext; intro u; refine Lp.ext <| (coeFn_regularKernelCLM _ u).trans ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))] with x hx
    simp only [zero_mul, integral_zero, zero_apply]; exact hx.symm
  rw [hT0, gelfandRadius_zero]

end Witnesses

end MeasureTheory

end
