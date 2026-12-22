module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Analysis.Fourier.Hardy.Basic
public import TauCeti.MeasureTheory.Integral.SchurTest

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Discrete Schur's Tests, Hilbert's Matrix Inequality, and Hankel Boundedness

This module establishes discrete unweighted and weighted $\ell^2$ Schur's tests, Hilbert's
classical bilinear inequality with the sharp constant $\pi$, and boundedness of Hankel operators on
$\ell^2(\mathbb{N}, \mathbb{C})$ and the boundary Hardy space `TauCeti.HardySpace` whose
coefficients satisfy the decay bound $\|a_n\| \le C / (n + 1)$.

## Main declarations

* `Fourier.lintegral_count_mul_le_of_schur`, `Fourier.tsum_norm_sum_mul_le_of_schur`: discrete
  unweighted $\ell^2$ Schur's tests derived from `TauCeti.lintegral_rpow_lintegral_mul_le` on
  `Measure.count`.
* `Fourier.weightedSchur_finset_sum_le`, `Fourier.weightedSchur_tsum_le`, `Fourier.weightedSchurOp`:
  weighted discrete $\ell^2$ Schur's tests (via Cauchy--Schwarz) and the resulting bounded linear
  operator on $\ell^2$.
* `Fourier.hilbertWeightKernel`, `Fourier.convexOn_hilbertWeightKernel`,
  `Fourier.integral_hilbertWeightKernel`, `Fourier.tsum_hilbertWeight_le`: convexity midpoint
  comparison and exact arctangent evaluation giving the sharp $\pi$ weight bound for
  $w_j = (j + 1/2)^{-1/2}$.
* `Fourier.hilbert_finset_le`, `Fourier.hilbert_bilinear_le`, `Fourier.hilbertHankelEll2`,
  `Fourier.hankelOpOfBound_memℓp`, `Fourier.exists_hardySpace_hankel_of_bound`: Hilbert's matrix
  inequality, bounded Hankel operators on $\ell^2(\mathbb{N}, \mathbb{C})$ and
  `TauCeti.HardySpace`, and the concrete Hilbert matrix witness $a_n = (n + 1)^{-1}$ with exact
  operator norm `Fourier.norm_hilbertMatrixEll2_eq_pi` and `Fourier.norm_hilbertMatrixHardy_eq_pi`.

## References

* A. R. Mirotin, *$\mu$-Hankel Operators on Compact Abelian Groups*, arXiv:2208.06215 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Fourier

/-! ### 1. Discrete Unweighted and Weighted $\ell^2$ Schur's Tests -/

section DiscreteSchur

private theorem summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hne : ∑' a, ENNReal.ofReal (f a) ≠ ⊤) : Summable f := by
  let g : α → ℝ≥0 := fun a ↦ ⟨f a, hf a⟩
  have hcoe : (∑' a, (g a : ℝ≥0∞)) ≠ ⊤ := by
    refine ne_of_eq_of_ne ?_ hne
    exact tsum_congr fun a ↦ (ENNReal.ofReal_eq_coe_nnreal (hf a)).symm
  exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hcoe)

/-- Discrete unweighted `ℓ²` Schur's test in `ℝ≥0∞` on `Measure.count`, derived from
`TauCeti.lintegral_rpow_lintegral_mul_le`. -/
theorem lintegral_count_mul_le_of_schur
    {ι κ : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Countable κ]
    {k : ι → κ → ℝ≥0∞} {g : κ → ℝ≥0∞} {A B : ℝ≥0∞}
    (hA : ∀ i, ∫⁻ j, k i j ∂Measure.count ≤ A)
    (hB : ∀ j, ∫⁻ i, k i j ∂Measure.count ≤ B) :
    ∫⁻ i, (∫⁻ j, k i j * g j ∂Measure.count) ^ (2 : ℝ) ∂Measure.count ≤
      A * B * ∫⁻ j, g j ^ (2 : ℝ) ∂Measure.count := by
  have hk : AEMeasurable (Function.uncurry k)
      ((Measure.count : Measure ι).prod (Measure.count : Measure κ)) :=
    Measurable.of_discrete.aemeasurable
  have hg : AEMeasurable g (Measure.count : Measure κ) := Measurable.of_discrete.aemeasurable
  have h := TauCeti.lintegral_rpow_lintegral_mul_le hk hg (p := 2) (by norm_num)
    (Filter.Eventually.of_forall hA) (Filter.Eventually.of_forall hB)
  have h2 : (2 : ℝ) - 1 = 1 := by norm_num
  rwa [h2, ENNReal.rpow_one] at h

/-- Discrete unweighted `ℓ²` Schur's test for nonnegative `ℝ`-valued kernels and real or complex
`ℓ²` sequences, bounding the nonnegative double sum `∑' i, ∑' j, ‖x i‖ * ‖y j‖ * k i j` and
establishing joint summability. -/
theorem tsum_norm_mul_norm_mul_le_of_schur
    {𝕜 ι κ : Type*} [RCLike 𝕜] [Countable ι] [Countable κ]
    {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j) {A B : ℝ}
    (hA_sum : ∀ i, Summable fun j ↦ k i j) (hA : ∀ i, ∑' j, k i j ≤ A)
    (hB_sum : ∀ j, Summable fun i ↦ k i j) (hB : ∀ j, ∑' i, k i j ≤ B)
    {x : ι → 𝕜} {y : κ → 𝕜} (hx : Memℓp x 2) (hy : Memℓp y 2) :
    Summable (fun p : ι × κ ↦ ‖x p.1‖ * ‖y p.2‖ * k p.1 p.2) ∧
      ∑' i, ∑' j, ‖x i‖ * ‖y j‖ * k i j ≤
        Real.sqrt (A * B) * ‖(⟨x, hx⟩ : lp (fun _ : ι ↦ 𝕜) 2)‖ *
          ‖(⟨y, hy⟩ : lp (fun _ : κ ↦ 𝕜) 2)‖ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · refine ⟨summable_empty, ?_⟩
    simp [Subsingleton.elim (⟨x, hx⟩ : lp (fun _ : ι ↦ 𝕜) 2) 0]
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
  · refine ⟨summable_empty, ?_⟩
    simp [Subsingleton.elim (⟨y, hy⟩ : lp (fun _ : κ ↦ 𝕜) 2) 0]
  have hA0 : 0 ≤ A := (tsum_nonneg (hk i₀)).trans (hA i₀)
  have hB0 : 0 ≤ B := (tsum_nonneg (fun i ↦ hk i j₀)).trans (hB j₀)
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSpace κ := ⊤
  let ke : ι → κ → ℝ≥0∞ := fun i j ↦ ENNReal.ofReal (k i j)
  let ge : κ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ‖y j‖
  have hrow : ∀ i, ∫⁻ j, ke i j ∂Measure.count ≤ ENNReal.ofReal A := by
    intro i
    rw [lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg (hk i) (hA_sum i)]
    exact ENNReal.ofReal_le_ofReal (hA i)
  have hcol : ∀ j, ∫⁻ i, ke i j ∂Measure.count ≤ ENNReal.ofReal B := by
    intro j
    rw [lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hk i j) (hB_sum j)]
    exact ENNReal.ofReal_le_ofReal (hB j)
  have hschur := lintegral_count_mul_le_of_schur (g := ge) hrow hcol
  simp only [lintegral_count] at hschur
  let ylp : lp (fun _ : κ ↦ 𝕜) 2 := ⟨y, hy⟩
  let xlp : lp (fun _ : ι ↦ 𝕜) 2 := ⟨x, hx⟩
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hy_sq : ∑' j, ge j ^ (2 : ℝ) = ENNReal.ofReal (‖ylp‖ ^ 2) := by
    have hsum_y := (memℓp_gen_iff h2pos).1 hy
    have hnorm := (lp.norm_rpow_eq_tsum (p := 2) h2pos ylp).symm
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum_y hnorm
    have htsum_y : ∑' j, ‖y j‖ ^ 2 = ‖ylp‖ ^ 2 := hnorm
    rw [← htsum_y, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_y]
    refine tsum_congr fun j ↦ ?_
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  have hrhs_lt : ENNReal.ofReal A * ENNReal.ofReal B * ∑' j, ge j ^ (2 : ℝ) < ∞ := by
    rw [hy_sq]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top
  have hrow_fin : ∀ i, (∑' j, ke i j * ge j) < ∞ := by
    intro i
    have hi_le : (∑' j, ke i j * ge j) ^ (2 : ℝ) ≤
        ∑' i', (∑' j, ke i' j * ge j) ^ (2 : ℝ) :=
      le_tsum (fun i' ↦ (∑' j, ke i' j * ge j) ^ (2 : ℝ)) i
    have hi_lt : (∑' j, ke i j * ge j) ^ (2 : ℝ) < ∞ :=
      (hi_le.trans hschur).trans_lt hrhs_lt
    by_contra hinf
    rw [not_lt, top_le_iff] at hinf
    rw [hinf, ENNReal.top_rpow_of_pos (by norm_num)] at hi_lt
    exact lt_irrefl ∞ hi_lt
  have hrow_sum : ∀ i, Summable fun j ↦ k i j * ‖y j‖ := by
    intro i
    have hne : ∑' j, ENNReal.ofReal (k i j * ‖y j‖) ≠ ⊤ := by
      have hcongr : (fun j ↦ ENNReal.ofReal (k i j * ‖y j‖)) = fun j ↦ ke i j * ge j := by
        ext j
        exact ENNReal.ofReal_mul (hk i j)
      rw [hcongr]
      exact (hrow_fin i).ne
    exact summable_of_tsum_ofReal_ne_top (fun j ↦ mul_nonneg (hk i j) (norm_nonneg _)) hne
  let F : ι → ℝ := fun i ↦ ∑' j, k i j * ‖y j‖
  have hF_nn : ∀ i, 0 ≤ F i := fun i ↦ tsum_nonneg fun j ↦ mul_nonneg (hk i j) (norm_nonneg _)
  have hF_ofReal : ∀ i, ENNReal.ofReal (F i) = ∑' j, ke i j * ge j := by
    intro i
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hk i j) (norm_nonneg _)) (hrow_sum i)]
    refine tsum_congr fun j ↦ ENNReal.ofReal_mul (hk i j)
  have hF_sq_eq : (fun i ↦ ENNReal.ofReal (‖F i‖ ^ 2)) =
      fun i ↦ (∑' j, ke i j * ge j) ^ (2 : ℝ) := by
    ext i
    rw [Real.norm_of_nonneg (hF_nn i), ENNReal.ofReal_pow (hF_nn i), ← ENNReal.rpow_two, hF_ofReal]
  have hF_mem : Memℓp F 2 := by
    rw [memℓp_gen_iff h2pos]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_tsum_ofReal_ne_top (fun _ ↦ by positivity)
      (by rw [hF_sq_eq]; exact (hschur.trans_lt hrhs_lt).ne)
  let Flp : lp (fun _ : ι ↦ ℝ) 2 := ⟨F, hF_mem⟩
  have hFlp_norm : ‖Flp‖ ≤ Real.sqrt (A * B) * ‖ylp‖ := by
    have hsq_enn : ENNReal.ofReal (‖Flp‖ ^ 2) = ∑' i, (∑' j, ke i j * ge j) ^ (2 : ℝ) := by
      have hsum_F := (memℓp_gen_iff h2pos).1 hF_mem
      have hnorm := (lp.norm_rpow_eq_tsum (p := 2) h2pos Flp).symm
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum_F hnorm
      change ∑' i, ‖F i‖ ^ 2 = ‖Flp‖ ^ 2 at hnorm
      rw [← hnorm, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_F, hF_sq_eq]
    have hsq_le : ENNReal.ofReal (‖Flp‖ ^ 2) ≤ ENNReal.ofReal (A * B * ‖ylp‖ ^ 2) := by
      rw [hsq_enn]
      refine hschur.trans ?_
      rw [hy_sq, ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (mul_nonneg hA0 hB0)]
    have hsq_real : ‖Flp‖ ^ 2 ≤ A * B * ‖ylp‖ ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsq_le
    calc ‖Flp‖ = Real.sqrt (‖Flp‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A * B * ‖ylp‖ ^ 2) := Real.sqrt_le_sqrt hsq_real
      _ = Real.sqrt (A * B) * ‖ylp‖ := by
        rw [Real.sqrt_mul (mul_nonneg hA0 hB0), Real.sqrt_sq (norm_nonneg _)]
  have hcs_sum : Summable fun i ↦ ‖x i‖ * F i := by
    simpa [Flp, xlp, Real.norm_of_nonneg (hF_nn _)] using
      lp.summable_mul (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two)
        (lp.toNorm xlp) (lp.toNorm Flp)
  have hcs_le : ∑' i, ‖x i‖ * F i ≤ ‖xlp‖ * ‖Flp‖ := by
    simpa [Flp, xlp, lp.norm_toNorm, Real.norm_of_nonneg (hF_nn _)] using
      lp.tsum_mul_le_mul_norm' (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two)
        (lp.toNorm xlp) (lp.toNorm Flp)
  have hprod_sum : Summable fun p : ι × κ ↦ ‖x p.1‖ * ‖y p.2‖ * k p.1 p.2 := by
    refine (summable_prod_of_nonneg fun p ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hk p.1 p.2)).2
      ⟨fun i ↦ ?_, ?_⟩
    · have := (hrow_sum i).mul_left ‖x i‖
      refine this.congr fun j ↦ by ring
    · refine hcs_sum.congr fun i ↦ ?_
      simp only [F, ← tsum_mul_left]
      exact tsum_congr fun j ↦ by ring
  refine ⟨hprod_sum, ?_⟩
  calc ∑' i, ∑' j, ‖x i‖ * ‖y j‖ * k i j
      = ∑' i, ‖x i‖ * F i := by
        refine tsum_congr fun i ↦ ?_
        simp only [F, ← tsum_mul_left]
        exact tsum_congr fun j ↦ by ring
    _ ≤ ‖xlp‖ * ‖Flp‖ := hcs_le
    _ ≤ ‖xlp‖ * (Real.sqrt (A * B) * ‖ylp‖) := mul_le_mul_of_nonneg_left hFlp_norm (norm_nonneg _)
    _ = Real.sqrt (A * B) * ‖xlp‖ * ‖ylp‖ := by ring

private theorem norm_tsum_tsum_mul_le
    {𝕜 ι κ : Type*} [RCLike 𝕜] {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    {x : ι → 𝕜} {y : κ → 𝕜}
    (hprod : Summable fun p : ι × κ ↦ ‖x p.1‖ * ‖y p.2‖ * k p.1 p.2) :
    ‖∑' i, ∑' j, x i * y j * (k i j : 𝕜)‖ ≤ ∑' i, ∑' j, ‖x i‖ * ‖y j‖ * k i j := by
  have hprod_outer : Summable fun i ↦ ∑' j, ‖x i‖ * ‖y j‖ * k i j :=
    ((summable_prod_of_nonneg fun p ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hk p.1 p.2)).1 hprod).2
  have hprod_k : Summable fun p : ι × κ ↦ x p.1 * y p.2 * (k p.1 p.2 : 𝕜) := by
    refine .of_norm <| hprod.congr fun p ↦ ?_
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hk p.1 p.2)]
  have hrow_le : ∀ i, ‖∑' j, x i * y j * (k i j : 𝕜)‖ ≤ ∑' j, ‖x i‖ * ‖y j‖ * k i j := by
    intro i
    calc ‖∑' j, x i * y j * (k i j : 𝕜)‖
        ≤ ∑' j, ‖x i * y j * (k i j : 𝕜)‖ :=
          norm_tsum_le_tsum_norm (hprod_k.prod_factor i).norm
      _ = ∑' j, ‖x i‖ * ‖y j‖ * k i j := by
        refine tsum_congr fun j ↦ ?_
        rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hk i j)]
  have houter_norm : Summable fun i ↦ ‖∑' j, x i * y j * (k i j : 𝕜)‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hrow_le hprod_outer
  calc ‖∑' i, ∑' j, x i * y j * (k i j : 𝕜)‖
      ≤ ∑' i, ‖∑' j, x i * y j * (k i j : 𝕜)‖ := norm_tsum_le_tsum_norm houter_norm
    _ ≤ ∑' i, ∑' j, ‖x i‖ * ‖y j‖ * k i j :=
      Summable.tsum_le_tsum hrow_le houter_norm hprod_outer

/-- Discrete unweighted `ℓ²` Schur's test for real or complex `ℓ²` sequences. -/
theorem tsum_norm_sum_mul_le_of_schur
    {𝕜 ι κ : Type*} [RCLike 𝕜] [Countable ι] [Countable κ]
    {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j) {A B : ℝ}
    (hA_sum : ∀ i, Summable fun j ↦ k i j) (hA : ∀ i, ∑' j, k i j ≤ A)
    (hB_sum : ∀ j, Summable fun i ↦ k i j) (hB : ∀ j, ∑' i, k i j ≤ B)
    {x : ι → 𝕜} {y : κ → 𝕜} (hx : Memℓp x 2) (hy : Memℓp y 2) :
    ‖∑' i, ∑' j, x i * y j * (k i j : 𝕜)‖ ≤
      Real.sqrt (A * B) * ‖(⟨x, hx⟩ : lp (fun _ : ι ↦ 𝕜) 2)‖ *
        ‖(⟨y, hy⟩ : lp (fun _ : κ ↦ 𝕜) 2)‖ :=
  have ⟨hprod, hle⟩ := tsum_norm_mul_norm_mul_le_of_schur hk hA_sum hA hB_sum hB hx hy
  (norm_tsum_tsum_mul_le hk hprod).trans hle

private theorem weightedSchur_sq_bound
    {α β : Type*} {k : α → β → ℝ} (hk : ∀ a b, 0 ≤ k a b)
    {w₁ : α → ℝ} (hw₁ : ∀ a, 0 < w₁ a) {w₂ : β → ℝ} (hw₂ : ∀ b, 0 < w₂ b)
    {A : ℝ} (hsum : ∀ a, Summable fun b ↦ k a b * w₂ b)
    (hA : ∀ a, ∑' b, k a b * w₂ b ≤ A * w₁ a)
    (s : Finset α) (t : Finset β) (x : α → ℂ) :
    ∑ a ∈ s, ∑ b ∈ t, (Real.sqrt (k a b * w₂ b / w₁ a) * ‖x a‖) ^ 2 ≤ A * ∑ a ∈ s, ‖x a‖ ^ 2 := by
  calc ∑ a ∈ s, ∑ b ∈ t, (Real.sqrt (k a b * w₂ b / w₁ a) * ‖x a‖) ^ 2
      = ∑ a ∈ s, ‖x a‖ ^ 2 * ((∑ b ∈ t, k a b * w₂ b) / w₁ a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hterm : ∀ b ∈ t, (Real.sqrt (k a b * w₂ b / w₁ a) * ‖x a‖) ^ 2 =
            ‖x a‖ ^ 2 * (k a b * w₂ b / w₁ a) := fun b _ ↦ by
          rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (hk a b) (hw₂ b).le) (hw₁ a).le),
            mul_comm]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_div]
    _ ≤ ∑ a ∈ s, ‖x a‖ ^ 2 * ((∑' b, k a b * w₂ b) / w₁ a) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            ((hsum a).sum_le_tsum t fun b _ ↦ mul_nonneg (hk a b) (hw₂ b).le) (hw₁ a).le)
          (sq_nonneg _)
    _ ≤ ∑ a ∈ s, ‖x a‖ ^ 2 * A :=
        Finset.sum_le_sum fun a _ ↦ by gcongr; exact (div_le_iff₀ (hw₁ a)).2 (hA a)
    _ = A * ∑ a ∈ s, ‖x a‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]

/-- Finite-support weighted discrete `ℓ²` Schur's test via Cauchy--Schwarz. -/
theorem weightedSchur_finset_sum_le
    {ι κ : Type*} {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    {w₁ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) {w₂ : κ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    {A B : ℝ} (hrow_sum : ∀ i, Summable fun j ↦ k i j * w₂ j)
    (hrow : ∀ i, ∑' j, k i j * w₂ j ≤ A * w₁ i)
    (hcol_sum : ∀ j, Summable fun i ↦ k i j * w₁ i)
    (hcol : ∀ j, ∑' i, k i j * w₁ i ≤ B * w₂ j)
    (s : Finset ι) (t : Finset κ) (x : ι → ℂ) (y : κ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ t, ‖x i‖ * ‖y j‖ * k i j ≤
      Real.sqrt (A * B) * Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ j ∈ t, ‖y j‖ ^ 2) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, _⟩
  · simp
  rcases t.eq_empty_or_nonempty with rfl | ⟨j₀, _⟩
  · simp
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((tsum_nonneg fun j ↦ mul_nonneg (hk i₀ j) (hw₂ j).le).trans (hrow i₀)) (hw₁ i₀)
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((tsum_nonneg fun i ↦ mul_nonneg (hk i j₀) (hw₁ i).le).trans (hcol j₀)) (hw₂ j₀)
  let u : ι × κ → ℝ := fun p ↦ Real.sqrt (k p.1 p.2 * w₂ p.2 / w₁ p.1) * ‖x p.1‖
  let v : ι × κ → ℝ := fun p ↦ Real.sqrt (k p.1 p.2 * w₁ p.1 / w₂ p.2) * ‖y p.2‖
  have huv_eq : ∀ p : ι × κ, u p * v p = ‖x p.1‖ * ‖y p.2‖ * k p.1 p.2 := by
    rintro ⟨i, j⟩
    have h1 : 0 ≤ k i j * w₂ j / w₁ i :=
      div_nonneg (mul_nonneg (hk i j) (hw₂ j).le) (hw₁ i).le
    have h2 : (k i j * w₂ j / w₁ i) * (k i j * w₁ i / w₂ j) = k i j ^ 2 := by
      have hw1ne : w₁ i ≠ 0 := (hw₁ i).ne'
      have hw2ne : w₂ j ≠ 0 := (hw₂ j).ne'
      field_simp
    calc u (i, j) * v (i, j)
        = (Real.sqrt (k i j * w₂ j / w₁ i) * Real.sqrt (k i j * w₁ i / w₂ j)) *
            (‖x i‖ * ‖y j‖) := by simp only [u, v]; ring
      _ = Real.sqrt ((k i j * w₂ j / w₁ i) * (k i j * w₁ i / w₂ j)) * (‖x i‖ * ‖y j‖) := by
          rw [← Real.sqrt_mul h1]
      _ = ‖x i‖ * ‖y j‖ * k i j := by rw [h2, Real.sqrt_sq (hk i j)]; ring
  have hu_bound : ∑ p ∈ s ×ˢ t, u p ^ 2 ≤ A * ∑ i ∈ s, ‖x i‖ ^ 2 := by
    rw [Finset.sum_product]
    exact weightedSchur_sq_bound hk hw₁ hw₂ hrow_sum hrow s t x
  have hv_bound : ∑ p ∈ s ×ˢ t, v p ^ 2 ≤ B * ∑ j ∈ t, ‖y j‖ ^ 2 := by
    rw [Finset.sum_product_right]
    exact weightedSchur_sq_bound (fun j i ↦ hk i j) hw₂ hw₁ hcol_sum hcol t s y
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ t) u v
  have hsum_eq : ∑ p ∈ s ×ˢ t, u p * v p = ∑ i ∈ s, ∑ j ∈ t, ‖x i‖ * ‖y j‖ * k i j := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ huv_eq (i, j)
  have hsq : (∑ i ∈ s, ∑ j ∈ t, ‖x i‖ * ‖y j‖ * k i j) ^ 2 ≤
      (A * B) * ((∑ i ∈ s, ‖x i‖ ^ 2) * (∑ j ∈ t, ‖y j‖ ^ 2)) := by
    rw [← hsum_eq]
    calc (∑ p ∈ s ×ˢ t, u p * v p) ^ 2
        ≤ (∑ p ∈ s ×ˢ t, u p ^ 2) * (∑ p ∈ s ×ˢ t, v p ^ 2) := hcs
      _ ≤ (A * ∑ i ∈ s, ‖x i‖ ^ 2) * (B * ∑ j ∈ t, ‖y j‖ ^ 2) :=
          mul_le_mul hu_bound hv_bound (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (mul_nonneg hA0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = (A * B) * ((∑ i ∈ s, ‖x i‖ ^ 2) * (∑ j ∈ t, ‖y j‖ ^ 2)) := by ring
  calc ∑ i ∈ s, ∑ j ∈ t, ‖x i‖ * ‖y j‖ * k i j
      = Real.sqrt ((∑ i ∈ s, ∑ j ∈ t, ‖x i‖ * ‖y j‖ * k i j) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hk i j))).symm
    _ ≤ Real.sqrt ((A * B) * ((∑ i ∈ s, ‖x i‖ ^ 2) * (∑ j ∈ t, ‖y j‖ ^ 2))) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (A * B) * Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ j ∈ t, ‖y j‖ ^ 2) := by
        rw [Real.sqrt_mul (mul_nonneg hA0 hB0),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_assoc]

/-- Joint product summability and absolute bound for weighted discrete `ℓ²` Schur's test. -/
theorem weightedSchur_summable_prod_and_le
    {ι κ : Type*} {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    {w₁ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) {w₂ : κ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    {A B : ℝ} (hrow_sum : ∀ i, Summable fun j ↦ k i j * w₂ j)
    (hrow : ∀ i, ∑' j, k i j * w₂ j ≤ A * w₁ i)
    (hcol_sum : ∀ j, Summable fun i ↦ k i j * w₁ i)
    (hcol : ∀ j, ∑' i, k i j * w₁ i ≤ B * w₂ j)
    {x : ι → ℂ} {y : κ → ℂ} (hx : Memℓp x 2) (hy : Memℓp y 2) :
    Summable (fun p : ι × κ ↦ ‖x p.1‖ * ‖y p.2‖ * k p.1 p.2) ∧
      ∑' i, ∑' j, ‖x i‖ * ‖y j‖ * k i j ≤
        Real.sqrt (A * B) * ‖(⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ *
          ‖(⟨y, hy⟩ : lp (fun _ : κ ↦ ℂ) 2)‖ := by
  classical
  let xlp : lp (fun _ : ι ↦ ℂ) 2 := ⟨x, hx⟩
  let ylp : lp (fun _ : κ ↦ ℂ) 2 := ⟨y, hy⟩
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hx_sum := (memℓp_gen_iff h2pos).1 hx
  have hy_sum := (memℓp_gen_iff h2pos).1 hy
  have hx_sq := (lp.norm_rpow_eq_tsum (p := 2) h2pos xlp).symm
  have hy_sq := (lp.norm_rpow_eq_tsum (p := 2) h2pos ylp).symm
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx_sum hy_sum hx_sq hy_sq
  have hx_norm : Real.sqrt (∑' i, ‖x i‖ ^ 2) = ‖xlp‖ := by
    change ∑' i, ‖x i‖ ^ 2 = ‖xlp‖ ^ 2 at hx_sq
    rw [hx_sq, Real.sqrt_sq (norm_nonneg _)]
  have hy_norm : Real.sqrt (∑' j, ‖y j‖ ^ 2) = ‖ylp‖ := by
    change ∑' j, ‖y j‖ ^ 2 = ‖ylp‖ ^ 2 at hy_sq
    rw [hy_sq, Real.sqrt_sq (norm_nonneg _)]
  have hfin : ∀ u : Finset (ι × κ),
      ∑ p ∈ u, ‖x p.1‖ * ‖y p.2‖ * k p.1 p.2 ≤ Real.sqrt (A * B) * ‖xlp‖ * ‖ylp‖ := by
    intro u
    let s : Finset ι := u.image Prod.fst
    let t : Finset κ := u.image Prod.snd
    have hu_sub : u ⊆ s ×ˢ t := by
      rintro ⟨i, j⟩ hij
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hij, Finset.mem_image_of_mem _ hij⟩
    have hs_le : Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) ≤ ‖xlp‖ := by
      rw [← hx_norm]
      exact Real.sqrt_le_sqrt (hx_sum.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
    have ht_le : Real.sqrt (∑ j ∈ t, ‖y j‖ ^ 2) ≤ ‖ylp‖ := by
      rw [← hy_norm]
      exact Real.sqrt_le_sqrt (hy_sum.sum_le_tsum t fun _ _ ↦ sq_nonneg _)
    calc ∑ p ∈ u, ‖x p.1‖ * ‖y p.2‖ * k p.1 p.2
        ≤ ∑ p ∈ s ×ˢ t, ‖x p.1‖ * ‖y p.2‖ * k p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hu_sub
            (fun p _ _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hk p.1 p.2))
      _ = ∑ i ∈ s, ∑ j ∈ t, ‖x i‖ * ‖y j‖ * k i j := by rw [Finset.sum_product]
      _ ≤ Real.sqrt (A * B) * Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) *
            Real.sqrt (∑ j ∈ t, ‖y j‖ ^ 2) :=
          weightedSchur_finset_sum_le hk hw₁ hw₂ hrow_sum hrow hcol_sum hcol s t x y
      _ ≤ Real.sqrt (A * B) * ‖xlp‖ * ‖ylp‖ := by gcongr
  have hsum_prod : Summable (fun p : ι × κ ↦ ‖x p.1‖ * ‖y p.2‖ * k p.1 p.2) :=
    summable_of_sum_le
      (fun p ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hk p.1 p.2)) hfin
  refine ⟨hsum_prod, ?_⟩
  rw [← hsum_prod.tsum_prod]
  exact hsum_prod.tsum_le_of_sum_le hfin

/-- Weighted discrete `ℓ²` Schur's test for complex `ℓ²` sequences. -/
theorem weightedSchur_tsum_le
    {ι κ : Type*} {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    {w₁ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) {w₂ : κ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    {A B : ℝ} (hrow_sum : ∀ i, Summable fun j ↦ k i j * w₂ j)
    (hrow : ∀ i, ∑' j, k i j * w₂ j ≤ A * w₁ i)
    (hcol_sum : ∀ j, Summable fun i ↦ k i j * w₁ i)
    (hcol : ∀ j, ∑' i, k i j * w₁ i ≤ B * w₂ j)
    {x : ι → ℂ} {y : κ → ℂ} (hx : Memℓp x 2) (hy : Memℓp y 2) :
    ‖∑' i, ∑' j, x i * y j * (k i j : ℂ)‖ ≤
      Real.sqrt (A * B) * ‖(⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ *
        ‖(⟨y, hy⟩ : lp (fun _ : κ ↦ ℂ) 2)‖ :=
  have ⟨hprod, hle⟩ := weightedSchur_summable_prod_and_le
    hk hw₁ hw₂ hrow_sum hrow hcol_sum hcol hx hy
  (norm_tsum_tsum_mul_le hk hprod).trans hle

/-- Row-wise absolute summability against `‖y j‖` for a weighted Schur kernel. -/
theorem summable_weightedSchur_row_abs
    {ι κ : Type*} {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    {w₁ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) {w₂ : κ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    {A B : ℝ} (hrow_sum : ∀ i, Summable fun j ↦ k i j * w₂ j)
    (hrow : ∀ i, ∑' j, k i j * w₂ j ≤ A * w₁ i)
    (hcol_sum : ∀ j, Summable fun i ↦ k i j * w₁ i)
    (hcol : ∀ j, ∑' i, k i j * w₁ i ≤ B * w₂ j)
    (i : ι) (y : lp (fun _ : κ ↦ ℂ) 2) :
    Summable fun j ↦ ‖y j‖ * k i j := by
  classical
  let x : ι → ℂ := Pi.single i 1
  have hx : Memℓp x 2 := by
    have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    refine (memℓp_gen_iff h2pos).2 ?_
    refine summable_of_ne_finset_zero (s := {i}) fun i' hi' ↦ ?_
    simp [x, Pi.single_eq_of_ne (Finset.mem_singleton.not.1 hi')]
  have ⟨hprod, _⟩ := weightedSchur_summable_prod_and_le
    hk hw₁ hw₂ hrow_sum hrow hcol_sum hcol hx y.memℓp
  have hfac := hprod.prod_factor i
  refine hfac.congr fun j ↦ ?_
  simp [x]

/-- Row-wise absolute summability for a matrix dominated by a weighted Schur kernel. -/
theorem summable_weightedSchur_row
    {ι κ : Type*} {M : ι → κ → ℂ} {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hM : ∀ i j, ‖M i j‖ ≤ k i j)
    {w₁ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) {w₂ : κ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    {A B : ℝ} (hrow_sum : ∀ i, Summable fun j ↦ k i j * w₂ j)
    (hrow : ∀ i, ∑' j, k i j * w₂ j ≤ A * w₁ i)
    (hcol_sum : ∀ j, Summable fun i ↦ k i j * w₁ i)
    (hcol : ∀ j, ∑' i, k i j * w₁ i ≤ B * w₂ j)
    (i : ι) (y : lp (fun _ : κ ↦ ℂ) 2) :
    Summable fun j ↦ M i j * y j := by
  have hrow_k := summable_weightedSchur_row_abs hk hw₁ hw₂ hrow_sum hrow hcol_sum hcol i y
  refine .of_norm_bounded hrow_k fun j ↦ ?_
  calc ‖M i j * y j‖ = ‖M i j‖ * ‖y j‖ := norm_mul _ _
    _ ≤ k i j * ‖y j‖ := mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _)
    _ = ‖y j‖ * k i j := mul_comm _ _

/-- Square-summability and `ℓ²` norm bound for the matrix-vector product `i ↦ ∑' j, M i j * y j`
of a matrix dominated by a weighted Schur kernel. -/
theorem memℓp_weightedSchur_apply
    {ι κ : Type*} {M : ι → κ → ℂ} {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hM : ∀ i j, ‖M i j‖ ≤ k i j)
    {w₁ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) {w₂ : κ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    {A B : ℝ} (hrow_sum : ∀ i, Summable fun j ↦ k i j * w₂ j)
    (hrow : ∀ i, ∑' j, k i j * w₂ j ≤ A * w₁ i)
    (hcol_sum : ∀ j, Summable fun i ↦ k i j * w₁ i)
    (hcol : ∀ j, ∑' i, k i j * w₁ i ≤ B * w₂ j)
    (y : lp (fun _ : κ ↦ ℂ) 2) :
    ∃ hmem : Memℓp (fun i ↦ ∑' j, M i j * y j) 2,
      ‖(⟨fun i ↦ ∑' j, M i j * y j, hmem⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ≤
        Real.sqrt (A * B) * ‖y‖ := by
  classical
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  let Ty : ι → ℂ := fun i ↦ ∑' j, M i j * y j
  have hrow_M : ∀ i, Summable fun j ↦ M i j * y j :=
    fun i ↦ summable_weightedSchur_row hk hM hw₁ hw₂ hrow_sum hrow hcol_sum hcol i y
  have hrow_k : ∀ i, Summable fun j ↦ ‖y j‖ * k i j :=
    fun i ↦ summable_weightedSchur_row_abs hk hw₁ hw₂ hrow_sum hrow hcol_sum hcol i y
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, ‖Ty i‖ ^ 2 ≤ (Real.sqrt (A * B) * ‖y‖) ^ 2 := by
    intro s
    let S : ℝ := ∑ i ∈ s, ‖Ty i‖ ^ 2
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (‖Ty _‖)) with hS0 | hSpos
    · rw [← hS0]
      exact sq_nonneg _
    let x : ι → ℂ := fun i ↦ if i ∈ s then star (Ty i) else 0
    have hx : Memℓp x 2 := (memℓp_gen_iff h2pos).2
      (summable_of_ne_finset_zero (s := s) fun i hi ↦ by simp [x, hi])
    let xlp : lp (fun _ : ι ↦ ℂ) 2 := ⟨x, hx⟩
    have hx_norm : ‖xlp‖ = Real.sqrt S := by
      have hx_sq := (lp.norm_rpow_eq_tsum (p := 2) h2pos xlp).symm
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx_sq
      change ∑' i, ‖x i‖ ^ 2 = ‖xlp‖ ^ 2 at hx_sq
      rw [← Real.sqrt_sq (norm_nonneg xlp), ← hx_sq,
        tsum_eq_sum (s := s) (fun i hi ↦ by simp [x, hi])]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp [x, hi]
    have hx_sum_eq : (∑ i ∈ s, x i * Ty i) = (S : ℂ) := by
      simp only [x, S, Complex.ofReal_sum, Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, Complex.conj_mul']
    have ⟨hprod, hle⟩ := weightedSchur_summable_prod_and_le
      hk hw₁ hw₂ hrow_sum hrow hcol_sum hcol hx y.memℓp
    have hprod_outer : Summable fun i ↦ ∑' j, ‖x i‖ * ‖y j‖ * k i j :=
      ((summable_prod_of_nonneg fun p ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hk p.1 p.2)).1 hprod).2
    have hS_le : S ≤ Real.sqrt (A * B) * Real.sqrt S * ‖y‖ := by
      calc S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hSpos.le]
        _ = ‖∑ i ∈ s, x i * Ty i‖ := by rw [← hx_sum_eq]
        _ ≤ ∑ i ∈ s, ‖x i * Ty i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ s, ‖x i‖ * ∑' j, ‖y j‖ * k i j := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc ‖Ty i‖ ≤ ∑' j, ‖M i j * y j‖ := norm_tsum_le_tsum_norm (hrow_M i).norm
            _ ≤ ∑' j, ‖y j‖ * k i j := Summable.tsum_le_tsum (fun j ↦ by
                rw [norm_mul, mul_comm (‖y j‖)]
                exact mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _))
              (hrow_M i).norm (hrow_k i)
        _ = ∑ i ∈ s, ∑' j, ‖x i‖ * ‖y j‖ * k i j := Finset.sum_congr rfl fun i _ ↦ by
            rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring
        _ ≤ ∑' i, ∑' j, ‖x i‖ * ‖y j‖ * k i j := hprod_outer.sum_le_tsum s fun i _ ↦
            tsum_nonneg fun j ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hk i j)
        _ ≤ Real.sqrt (A * B) * ‖xlp‖ * ‖y‖ := hle
        _ = Real.sqrt (A * B) * Real.sqrt S * ‖y‖ := by rw [hx_norm]
    have hsqrt_le : Real.sqrt S ≤ Real.sqrt (A * B) * ‖y‖ := by
      have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.2 hSpos
      rw [← mul_le_mul_iff_left₀ hsqrt_pos]
      nlinarith [Real.mul_self_sqrt hSpos.le]
    exact (Real.sqrt_le_iff.1 hsqrt_le).2
  have hsum_Ty : Summable fun i ↦ ‖Ty i‖ ^ 2 := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  have hmem : Memℓp Ty 2 := (memℓp_gen_iff h2pos).2 (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum_Ty)
  refine ⟨hmem, ?_⟩
  let Tylp : lp (fun _ : ι ↦ ℂ) 2 := ⟨Ty, hmem⟩
  have hnorm := (lp.norm_rpow_eq_tsum (p := 2) h2pos Tylp).symm
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  change ‖Tylp‖ ≤ Real.sqrt (A * B) * ‖y‖
  change ∑' i, ‖Ty i‖ ^ 2 = ‖Tylp‖ ^ 2 at hnorm
  rw [← Real.sqrt_sq (norm_nonneg Tylp), ← hnorm]
  exact (Real.sqrt_le_sqrt (hsum_Ty.tsum_le_of_sum_le hfin)).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

/-- Bounded linear operator on `ℓ²` induced by a matrix `M : ι → κ → ℂ` dominated by a weighted
Schur kernel. -/
def weightedSchurOp
    {ι κ : Type*} (M : ι → κ → ℂ) {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hM : ∀ i j, ‖M i j‖ ≤ k i j)
    {w₁ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) {w₂ : κ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    {A B : ℝ} (hrow_sum : ∀ i, Summable fun j ↦ k i j * w₂ j)
    (hrow : ∀ i, ∑' j, k i j * w₂ j ≤ A * w₁ i)
    (hcol_sum : ∀ j, Summable fun i ↦ k i j * w₁ i)
    (hcol : ∀ j, ∑' i, k i j * w₁ i ≤ B * w₂ j) :
    lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        ⟨fun i ↦ ∑' j, M i j * y j,
          (memℓp_weightedSchur_apply hk hM hw₁ hw₂ hrow_sum hrow hcol_sum hcol y).choose⟩
      map_add' := fun y₁ y₂ ↦ by
        ext i
        simp only [FunLike.coe_add, Pi.add_apply, mul_add]
        exact (summable_weightedSchur_row hk hM hw₁ hw₂ hrow_sum hrow hcol_sum hcol i y₁).tsum_add
          (summable_weightedSchur_row hk hM hw₁ hw₂ hrow_sum hrow hcol_sum hcol i y₂)
      map_smul' := fun c y ↦ by
        ext i
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc ∑' j, M i j * (c * y j) = ∑' j, c * (M i j * y j) :=
              tsum_congr fun j ↦ by ring
          _ = c * ∑' j, M i j * y j := tsum_mul_left }
    (Real.sqrt (A * B))
    (fun y ↦ (memℓp_weightedSchur_apply hk hM hw₁ hw₂ hrow_sum hrow hcol_sum hcol y).choose_spec)

@[simp]
theorem weightedSchurOp_apply
    {ι κ : Type*} (M : ι → κ → ℂ) {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hM : ∀ i j, ‖M i j‖ ≤ k i j)
    {w₁ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) {w₂ : κ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    {A B : ℝ} (hrow_sum : ∀ i, Summable fun j ↦ k i j * w₂ j)
    (hrow : ∀ i, ∑' j, k i j * w₂ j ≤ A * w₁ i)
    (hcol_sum : ∀ j, Summable fun i ↦ k i j * w₁ i)
    (hcol : ∀ j, ∑' i, k i j * w₁ i ≤ B * w₂ j)
    (y : lp (fun _ : κ ↦ ℂ) 2) (i : ι) :
    weightedSchurOp M hk hM hw₁ hw₂ hrow_sum hrow hcol_sum hcol y i = ∑' j, M i j * y j := by
  rfl

theorem norm_weightedSchurOp_le
    {ι κ : Type*} (M : ι → κ → ℂ) {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hM : ∀ i j, ‖M i j‖ ≤ k i j)
    {w₁ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) {w₂ : κ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    {A B : ℝ} (hrow_sum : ∀ i, Summable fun j ↦ k i j * w₂ j)
    (hrow : ∀ i, ∑' j, k i j * w₂ j ≤ A * w₁ i)
    (hcol_sum : ∀ j, Summable fun i ↦ k i j * w₁ i)
    (hcol : ∀ j, ∑' i, k i j * w₁ i ≤ B * w₂ j) :
    ‖weightedSchurOp M hk hM hw₁ hw₂ hrow_sum hrow hcol_sum hcol‖ ≤ Real.sqrt (A * B) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

theorem inner_single_weightedSchurOp_single
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (M : ι → κ → ℂ) {k : ι → κ → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hM : ∀ i j, ‖M i j‖ ≤ k i j)
    {w₁ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) {w₂ : κ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    {A B : ℝ} (hrow_sum : ∀ i, Summable fun j ↦ k i j * w₂ j)
    (hrow : ∀ i, ∑' j, k i j * w₂ j ≤ A * w₁ i)
    (hcol_sum : ∀ j, Summable fun i ↦ k i j * w₁ i)
    (hcol : ∀ j, ∑' i, k i j * w₁ i ≤ B * w₂ j)
    (i : ι) (j : κ) :
    ⟪lp.single 2 i (1 : ℂ),
      weightedSchurOp M hk hM hw₁ hw₂ hrow_sum hrow hcol_sum hcol (lp.single 2 j (1 : ℂ))⟫_ℂ =
      M i j := by
  rw [lp.inner_single_left, weightedSchurOp_apply]
  simp only [RCLike.inner_apply, map_one, mul_one, lp.single_apply, Pi.single_apply, mul_ite,
    mul_zero]
  rw [tsum_eq_single j (fun j' hj' ↦ by simp [hj'])]
  simp

/-- Two bounded linear operators between `ℓ²` spaces with equal matrix coefficients on `lp.single`
vectors are equal. -/
theorem eq_of_forall_inner_lpSingle
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {T₁ T₂ : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (h : ∀ i j, ⟪lp.single 2 i (1 : ℂ), T₁ (lp.single 2 j (1 : ℂ))⟫_ℂ =
      ⟪lp.single 2 i (1 : ℂ), T₂ (lp.single 2 j (1 : ℂ))⟫_ℂ) :
    T₁ = T₂ := by
  have hcol : ∀ j, T₁ (lp.single 2 j (1 : ℂ)) = T₂ (lp.single 2 j (1 : ℂ)) := by
    intro j
    ext i
    have hi := h i j
    rw [lp.inner_single_left, lp.inner_single_left] at hi
    simpa [RCLike.inner_apply] using hi
  ext1 y
  have hy := lp.hasSum_single (p := 2) (E := fun _ : κ ↦ ℂ) ENNReal.ofNat_ne_top y
  have h1 := hy.mapL T₁
  have h2 := hy.mapL T₂
  have hterm : ∀ j, T₁ (lp.single 2 j (y j)) = T₂ (lp.single 2 j (y j)) := by
    intro j
    have hsm : lp.single (E := fun _ : κ ↦ ℂ) 2 j (y j) =
        y j • lp.single (E := fun _ : κ ↦ ℂ) 2 j (1 : ℂ) := by
      ext m
      simp [lp.single_apply, Pi.single_apply]
    rw [hsm, map_smul, map_smul, hcol j]
  exact h1.unique (h2.congr_fun fun j ↦ hterm j)

end DiscreteSchur

/-! ### 2. Hilbert Kernel Weight Estimate (`≤ π`) -/

section HilbertWeight

/-- The auxiliary kernel `g_A(t) = ((A + t) * √t)⁻¹` used to bound the Hilbert matrix weights. -/
@[expose] def hilbertWeightKernel (A t : ℝ) : ℝ :=
  ((A + t) * Real.sqrt t)⁻¹

theorem hilbertWeightKernel_def (A t : ℝ) :
    hilbertWeightKernel A t = ((A + t) * Real.sqrt t)⁻¹ :=
  rfl

@[simp]
theorem hilbertWeightKernel_apply (A t : ℝ) :
    hilbertWeightKernel A t = ((A + t) * Real.sqrt t)⁻¹ :=
  rfl

private noncomputable def hilbertWeightDeriv1 (A t : ℝ) : ℝ :=
  -((A + t) ^ 2)⁻¹ * (Real.sqrt t)⁻¹ + (A + t)⁻¹ * -(2 * t * Real.sqrt t)⁻¹

private noncomputable def hilbertWeightDeriv2 (A t : ℝ) : ℝ :=
  (2 * ((A + t) ^ 3)⁻¹ * (Real.sqrt t)⁻¹ + -((A + t) ^ 2)⁻¹ * -(2 * t * Real.sqrt t)⁻¹) +
    (-((A + t) ^ 2)⁻¹ * -(2 * t * Real.sqrt t)⁻¹ + (A + t)⁻¹ * (3 * (4 * t ^ 2 * Real.sqrt t)⁻¹))

private theorem hasDerivAt_add_inv {A t : ℝ} (hAt : A + t ≠ 0) :
    HasDerivAt (fun s ↦ (A + s)⁻¹) (-((A + t) ^ 2)⁻¹) t := by
  convert ((hasDerivAt_id' t).const_add A).inv hAt using 1
  field_simp

private theorem hasDerivAt_inv_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (Real.sqrt s)⁻¹) (-(2 * t * Real.sqrt t)⁻¹) t := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  convert (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne' using 1
  field_simp
  rw [hsq]

private theorem hasDerivAt_hilbertWeightKernel {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    HasDerivAt (hilbertWeightKernel A) (hilbertWeightDeriv1 A t) t := by
  have hmul : HasDerivAt (fun s ↦ (A + s)⁻¹ * (Real.sqrt s)⁻¹)
      (hilbertWeightDeriv1 A t) t :=
    (hasDerivAt_add_inv (by positivity : A + t ≠ 0)).mul (hasDerivAt_inv_sqrt ht)
  refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [hilbertWeightKernel_apply, mul_inv]

private theorem hasDerivAt_hilbertWeightDeriv1 {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    HasDerivAt (hilbertWeightDeriv1 A) (hilbertWeightDeriv2 A t) t := by
  have hAt : A + t ≠ 0 := by positivity
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hu := hasDerivAt_add_inv hAt
  have hv := hasDerivAt_inv_sqrt ht
  have hu' : HasDerivAt (fun s ↦ -((A + s) ^ 2)⁻¹) (2 * ((A + t) ^ 3)⁻¹) t := by
    have hsqA : HasDerivAt (fun s ↦ (A + s) ^ 2) (2 * (A + t)) t := by
      convert ((hasDerivAt_id' t).const_add A).pow 2 using 1; ring
    convert (hsqA.inv (pow_ne_zero 2 hAt)).neg using 1
    field_simp
  have hv' : HasDerivAt (fun s ↦ -(2 * s * Real.sqrt s)⁻¹)
      (3 * (4 * t ^ 2 * Real.sqrt t)⁻¹) t := by
    have hmul : HasDerivAt (fun s ↦ 2 * s * Real.sqrt s) (3 * Real.sqrt t) t := by
      have h2s : HasDerivAt (fun s ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul 2
      convert h2s.mul (Real.hasDerivAt_sqrt ht.ne') using 1
      field_simp; rw [hsq]; ring
    convert (hmul.inv (by positivity)).neg using 1
    field_simp; norm_num
  exact (hu'.mul hv).add (hu.mul hv')

private theorem hilbertWeightDeriv2_pos {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    0 < hilbertWeightDeriv2 A t := by
  have h1 : 0 < 2 * ((A + t) ^ 3)⁻¹ * (Real.sqrt t)⁻¹ := by positivity
  have h2 : 0 < -((A + t) ^ 2)⁻¹ * -(2 * t * Real.sqrt t)⁻¹ := by
    rw [neg_mul_neg]
    positivity
  have h3 : 0 < (A + t)⁻¹ * (3 * (4 * t ^ 2 * Real.sqrt t)⁻¹) := by positivity
  unfold hilbertWeightDeriv2
  linarith

/-- For `A > 0`, `hilbertWeightKernel A` is convex on `(0, ∞)`. -/
theorem convexOn_hilbertWeightKernel {A : ℝ} (hA : 0 < A) :
    ConvexOn ℝ (Set.Ioi 0) (hilbertWeightKernel A) := by
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) ?_ ?_ ?_ ?_
  · refine ContinuousOn.inv₀ ?_ fun t ht ↦ ?_
    · exact ((continuous_const.add continuous_id).mul Real.continuous_sqrt).continuousOn
    · have ht' : 0 < t := ht
      positivity
  · rw [interior_Ioi]
    intro t ht
    exact (hasDerivAt_hilbertWeightKernel hA ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    have heq : deriv (hilbertWeightKernel A) =ᶠ[𝓝 t] hilbertWeightDeriv1 A :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦
        (hasDerivAt_hilbertWeightKernel hA hs).deriv
    exact ((hasDerivAt_hilbertWeightDeriv1 hA ht).congr_of_eventuallyEq
      heq).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    have heq : deriv (hilbertWeightKernel A) =ᶠ[𝓝 t] hilbertWeightDeriv1 A :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦
        (hasDerivAt_hilbertWeightKernel hA hs).deriv
    have hderiv2 : HasDerivAt (deriv (hilbertWeightKernel A)) (hilbertWeightDeriv2 A t) t :=
      (hasDerivAt_hilbertWeightDeriv1 hA ht).congr_of_eventuallyEq heq
    change 0 ≤ deriv (deriv (hilbertWeightKernel A)) t
    rw [hderiv2.deriv]
    exact (hilbertWeightDeriv2_pos hA ht).le

/-- Midpoint comparison for `hilbertWeightKernel A` on `[j, j + 1]` via convexity. -/
theorem hilbertWeightKernel_midpoint_le_integral {A : ℝ} (hA : 0 < A) (j : ℕ)
    (hint : IntervalIntegrable (hilbertWeightKernel A) volume (j : ℝ) ((j + 1 : ℕ) : ℝ)) :
    hilbertWeightKernel A ((j : ℝ) + 1 / 2) ≤
      ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), hilbertWeightKernel A t := by
  let c : ℝ := (j : ℝ) + 1 / 2
  have hc0 : 0 < c := by positivity
  have hc : c ∈ Set.Ioi (0 : ℝ) := hc0
  have hconv := convexOn_hilbertWeightKernel hA
  have hderiv := hasDerivAt_hilbertWeightKernel hA hc
  let m : ℝ := hilbertWeightDeriv1 A c
  have htan : ∀ t ∈ Set.Ioi (0 : ℝ),
      hilbertWeightKernel A c + m * (t - c) ≤ hilbertWeightKernel A t := by
    intro t ht
    rcases lt_trichotomy t c with htc | rfl | hct
    · have hsl : slope (hilbertWeightKernel A) t c ≤ m :=
        hconv.slope_le_of_hasDerivAt ht hc htc hderiv
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 htc)] at hsl
      linarith
    · linarith
    · have hsl : m ≤ slope (hilbertWeightKernel A) c t :=
        hconv.le_slope_of_hasDerivAt hc ht hct hderiv
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hct)] at hsl
      linarith
  let line : ℝ → ℝ := fun t ↦ hilbertWeightKernel A c + m * (t - c)
  have hj_le : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
  have hline_int : IntervalIntegrable line volume (j : ℝ) ((j + 1 : ℕ) : ℝ) :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hline_eval : ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), line t = hilbertWeightKernel A c := by
    let F : ℝ → ℝ := fun t ↦ hilbertWeightKernel A c * t + m * (t - c) ^ 2 / 2
    have hF : ∀ t ∈ uIcc (j : ℝ) ((j + 1 : ℕ) : ℝ), HasDerivAt F (line t) t := by
      intro t _
      have h1 : HasDerivAt (fun s ↦ hilbertWeightKernel A c * s) (hilbertWeightKernel A c) t := by
        simpa using (hasDerivAt_id' t).const_mul (hilbertWeightKernel A c)
      have h2 : HasDerivAt (fun s ↦ m * (s - c) ^ 2 / 2) (m * (t - c)) t := by
        have hs := ((hasDerivAt_id' t).sub_const c).pow 2
        have hms := (hs.const_mul m).div_const 2
        convert hms using 1
        ring
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hline_int]
    simp only [F, c, Nat.cast_add, Nat.cast_one]
    ring
  rw [← hline_eval, intervalIntegral.integral_of_le hj_le, intervalIntegral.integral_of_le hj_le]
  refine setIntegral_mono_on hline_int.1 hint.1 measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := lt_of_le_of_lt (Nat.cast_nonneg j) ht.1
  exact htan t ht0

/-- Integrability and exact arctangent evaluation of `∫ t in 0..N, hilbertWeightKernel A t`. -/
theorem intervalIntegrable_and_integral_hilbertWeightKernel {A : ℝ} (hA : 0 < A) (N : ℕ) :
    IntervalIntegrable (hilbertWeightKernel A) volume 0 (N : ℝ) ∧
      ∫ t in (0 : ℝ)..(N : ℝ), hilbertWeightKernel A t =
        (2 / Real.sqrt A) * Real.arctan (Real.sqrt ((N : ℝ) / A)) := by
  let F : ℝ → ℝ := fun t ↦ (2 / Real.sqrt A) * Real.arctan (Real.sqrt (t / A))
  have h0N : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hF_cont : ContinuousOn F (uIcc (0 : ℝ) (N : ℝ)) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.mul
      (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (continuous_id.div_const A)))
  have hF_deriv : ∀ t ∈ Ioo (min (0 : ℝ) (N : ℝ)) (max (0 : ℝ) (N : ℝ)),
      HasDerivAt F (hilbertWeightKernel A t) t := by
    intro t ht
    rw [min_eq_left h0N, max_eq_right h0N] at ht
    have ht0 : 0 < t := ht.1
    have hdiv : HasDerivAt (fun s ↦ s / A) (1 / A) t := by
      simpa using (hasDerivAt_id' t).div_const A
    have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (s / A)) (1 / (2 * Real.sqrt (t / A)) * (1 / A)) t :=
      (Real.hasDerivAt_sqrt (div_pos ht0 hA).ne').comp t hdiv
    have harctan : HasDerivAt F ((2 / Real.sqrt A) * ((1 / (1 + (Real.sqrt (t / A)) ^ 2)) *
        (1 / (2 * Real.sqrt (t / A)) * (1 / A)))) t :=
      ((Real.hasDerivAt_arctan (Real.sqrt (t / A))).comp t hsqrt).const_mul (2 / Real.sqrt A)
    convert harctan using 1
    have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
    have hsqA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 hA).ne'
    rw [hilbertWeightKernel_apply, Real.sq_sqrt (div_pos ht0 hA).le, Real.sqrt_div ht0.le A]
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
    field_simp
  have hnn : ∀ t ∈ Ioo (min (0 : ℝ) (N : ℝ)) (max (0 : ℝ) (N : ℝ)),
      0 ≤ hilbertWeightKernel A t := fun t ht ↦ by
    rw [min_eq_left h0N, max_eq_right h0N] at ht
    have ht0 : 0 < t := ht.1
    rw [hilbertWeightKernel_apply]; positivity
  have hint : IntervalIntegrable (hilbertWeightKernel A) volume 0 (N : ℝ) :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg hF_cont hF_deriv hnn
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0N
    (by simpa [uIcc_of_le h0N] using hF_cont)
    (fun t ht ↦ hF_deriv t (by simpa [min_eq_left h0N, max_eq_right h0N] using ht)) hint]
  simp [F, Real.arctan_zero]

theorem intervalIntegrable_hilbertWeightKernel {A : ℝ} (hA : 0 < A) (N : ℕ) :
    IntervalIntegrable (hilbertWeightKernel A) volume 0 (N : ℝ) :=
  (intervalIntegrable_and_integral_hilbertWeightKernel hA N).1

theorem integral_hilbertWeightKernel {A : ℝ} (hA : 0 < A) (N : ℕ) :
    ∫ t in (0 : ℝ)..(N : ℝ), hilbertWeightKernel A t =
      (2 / Real.sqrt A) * Real.arctan (Real.sqrt ((N : ℝ) / A)) :=
  (intervalIntegrable_and_integral_hilbertWeightKernel hA N).2

theorem integral_hilbertWeightKernel_lt {A : ℝ} (hA : 0 < A) (N : ℕ) :
    ∫ t in (0 : ℝ)..(N : ℝ), hilbertWeightKernel A t < Real.pi / Real.sqrt A := by
  rw [integral_hilbertWeightKernel hA N]
  have hpos : 0 < 2 / Real.sqrt A := by positivity
  calc (2 / Real.sqrt A) * Real.arctan (Real.sqrt ((N : ℝ) / A))
      < (2 / Real.sqrt A) * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) hpos
    _ = Real.pi / Real.sqrt A := by ring

private theorem intervalIntegrable_hilbertWeightKernel_sub {A : ℝ} (hA : 0 < A) {a b N : ℕ}
    (ha : a ≤ b) (hb : b ≤ N) :
    IntervalIntegrable (hilbertWeightKernel A) volume (a : ℝ) (b : ℝ) := by
  refine (intervalIntegrable_hilbertWeightKernel hA N).mono_set ?_
  rw [uIcc_of_le (by exact_mod_cast ha), uIcc_of_le (Nat.cast_nonneg N)]
  exact Set.Icc_subset_Icc (Nat.cast_nonneg a) (by exact_mod_cast hb)

/-- Partial-sum bound for the weighted Hilbert kernel sums. -/
theorem sum_hilbertWeight_lt (n N : ℕ) :
    ∑ j ∈ Finset.range N, (((n : ℝ) + j + 1) * Real.sqrt ((j : ℝ) + 1 / 2))⁻¹ <
      Real.pi / Real.sqrt ((n : ℝ) + 1 / 2) := by
  let A : ℝ := (n : ℝ) + 1 / 2
  have hA : 0 < A := by positivity
  have hint_step : ∀ k < N,
      IntervalIntegrable (hilbertWeightKernel A) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    fun k hk ↦ intervalIntegrable_hilbertWeightKernel_sub hA (Nat.le_succ k) hk
  have hterm : ∀ j ∈ Finset.range N,
      (((n : ℝ) + j + 1) * Real.sqrt ((j : ℝ) + 1 / 2))⁻¹ ≤
        ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), hilbertWeightKernel A t := by
    intro j hj
    have hmid := hilbertWeightKernel_midpoint_le_integral hA j (hint_step j (Finset.mem_range.1 hj))
    convert hmid using 1
    rw [hilbertWeightKernel_apply,
      show A + ((j : ℝ) + 1 / 2) = (n : ℝ) + j + 1 by simp only [A]; ring]
  calc ∑ j ∈ Finset.range N, (((n : ℝ) + j + 1) * Real.sqrt ((j : ℝ) + 1 / 2))⁻¹
      ≤ ∑ j ∈ Finset.range N, ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), hilbertWeightKernel A t :=
        Finset.sum_le_sum hterm
    _ = ∫ t in (0 : ℝ)..(N : ℝ), hilbertWeightKernel A t := by
        simpa using intervalIntegral.sum_integral_adjacent_intervals hint_step
    _ < Real.pi / Real.sqrt A := integral_hilbertWeightKernel_lt hA N

private theorem finset_sum_hilbertWeight_le (n : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, (((n : ℝ) + j + 1) * Real.sqrt ((j : ℝ) + 1 / 2))⁻¹ ≤
      Real.pi / Real.sqrt ((n : ℝ) + 1 / 2) := by
  let N : ℕ := s.sup id + 1
  have hs_sub : s ⊆ Finset.range N :=
    fun j hj ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  calc ∑ j ∈ s, (((n : ℝ) + j + 1) * Real.sqrt ((j : ℝ) + 1 / 2))⁻¹
      ≤ ∑ j ∈ Finset.range N, (((n : ℝ) + j + 1) * Real.sqrt ((j : ℝ) + 1 / 2))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
    _ ≤ Real.pi / Real.sqrt ((n : ℝ) + 1 / 2) := (sum_hilbertWeight_lt n N).le

/-- Summability of the Hilbert kernel weights for every `n : ℕ`. -/
theorem summable_hilbertWeight (n : ℕ) :
    Summable fun j : ℕ ↦ (((n : ℝ) + j + 1) * Real.sqrt ((j : ℝ) + 1 / 2))⁻¹ :=
  summable_of_sum_le (fun _ ↦ by positivity) (finset_sum_hilbertWeight_le n)

/-- Sharp `π` bound for the unweighted-divided Hilbert kernel row sums with weights
`(j + 1/2)^{-1/2}`. -/
theorem tsum_hilbertWeight_inv_le (n : ℕ) :
    ∑' j : ℕ, (((n : ℝ) + j + 1) * Real.sqrt ((j : ℝ) + 1 / 2))⁻¹ ≤
      Real.pi / Real.sqrt ((n : ℝ) + 1 / 2) :=
  (summable_hilbertWeight n).tsum_le_of_sum_le (finset_sum_hilbertWeight_le n)

/-- Sharp `π` bound in ratio form for every `n : ℕ`. -/
theorem tsum_hilbertWeight_le (n : ℕ) :
    ∑' j : ℕ, (1 / ((n : ℝ) + j + 1)) *
        (Real.sqrt ((n : ℝ) + 1 / 2) / Real.sqrt ((j : ℝ) + 1 / 2)) ≤ Real.pi := by
  have h1 := tsum_hilbertWeight_inv_le n
  have hpos : 0 ≤ Real.sqrt ((n : ℝ) + 1 / 2) := Real.sqrt_nonneg _
  have hmul : Real.sqrt ((n : ℝ) + 1 / 2) *
      ∑' j : ℕ, (((n : ℝ) + j + 1) * Real.sqrt ((j : ℝ) + 1 / 2))⁻¹ ≤ Real.pi := by
    calc Real.sqrt ((n : ℝ) + 1 / 2) *
          ∑' j : ℕ, (((n : ℝ) + j + 1) * Real.sqrt ((j : ℝ) + 1 / 2))⁻¹
        ≤ Real.sqrt ((n : ℝ) + 1 / 2) * (Real.pi / Real.sqrt ((n : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left h1 hpos
      _ = Real.pi := by
          have hne : Real.sqrt ((n : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
          field_simp
  rw [← tsum_mul_left] at hmul
  refine le_of_eq_of_le (tsum_congr fun j ↦ ?_) hmul
  have h1ne : (n : ℝ) + j + 1 ≠ 0 := by positivity
  have h2ne : Real.sqrt ((j : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

end HilbertWeight

/-! ### 3. Hilbert's Inequality and Bounded Hankel Operators -/

section HilbertAndHankel

private noncomputable def hilbertKernel (j k : ℕ) : ℝ :=
  ((j : ℝ) + k + 1)⁻¹

private noncomputable def hilbertWeight (j : ℕ) : ℝ :=
  (Real.sqrt ((j : ℝ) + 1 / 2))⁻¹

private theorem hilbertKernel_nonneg (j k : ℕ) : 0 ≤ hilbertKernel j k := by
  unfold hilbertKernel
  positivity

private theorem hilbertWeight_pos (j : ℕ) : 0 < hilbertWeight j := by
  unfold hilbertWeight
  positivity

private theorem summable_hilbertKernel_mul_weight (j : ℕ) :
    Summable fun k : ℕ ↦ hilbertKernel j k * hilbertWeight k := by
  have h := summable_hilbertWeight j
  refine h.congr fun k ↦ ?_
  simp only [hilbertKernel, hilbertWeight, mul_inv]

private theorem tsum_hilbertKernel_mul_weight_le (j : ℕ) :
    ∑' k : ℕ, hilbertKernel j k * hilbertWeight k ≤ Real.pi * hilbertWeight j := by
  have h := tsum_hilbertWeight_inv_le j
  have hcongr : (fun k : ℕ ↦ hilbertKernel j k * hilbertWeight k) =
      fun k : ℕ ↦ (((j : ℝ) + k + 1) * Real.sqrt ((k : ℝ) + 1 / 2))⁻¹ := by
    ext k
    simp only [hilbertKernel, hilbertWeight, mul_inv]
  rw [hcongr]
  simpa [hilbertWeight, div_eq_mul_inv] using h

private theorem summable_hilbertKernel_mul_weight_col (k : ℕ) :
    Summable fun j : ℕ ↦ hilbertKernel j k * hilbertWeight j := by
  have h := summable_hilbertKernel_mul_weight k
  refine h.congr fun j ↦ ?_
  simp only [hilbertKernel, add_comm (j : ℝ) (k : ℝ)]

private theorem tsum_hilbertKernel_mul_weight_col_le (k : ℕ) :
    ∑' j : ℕ, hilbertKernel j k * hilbertWeight j ≤ Real.pi * hilbertWeight k := by
  have h := tsum_hilbertKernel_mul_weight_le k
  have hcongr : (fun j : ℕ ↦ hilbertKernel j k * hilbertWeight j) =
      fun j : ℕ ↦ hilbertKernel k j * hilbertWeight j := by
    ext j
    simp only [hilbertKernel, add_comm (j : ℝ) (k : ℝ)]
  rwa [hcongr]

/-- Finite-sum form of Hilbert's matrix inequality. -/
theorem hilbert_finset_le (s t : Finset ℕ) (x y : ℕ → ℂ) :
    ∑ j ∈ s, ∑ k ∈ t, ‖x j‖ * ‖y k‖ / ((j : ℝ) + k + 1) ≤
      Real.pi * Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) * Real.sqrt (∑ k ∈ t, ‖y k‖ ^ 2) := by
  have h := weightedSchur_finset_sum_le hilbertKernel_nonneg hilbertWeight_pos hilbertWeight_pos
    summable_hilbertKernel_mul_weight tsum_hilbertKernel_mul_weight_le
    summable_hilbertKernel_mul_weight_col tsum_hilbertKernel_mul_weight_col_le s t x y
  have hpi : Real.sqrt (Real.pi * Real.pi) = Real.pi := Real.sqrt_mul_self Real.pi_pos.le
  rw [hpi] at h
  simpa [hilbertKernel, div_eq_mul_inv] using h

/-- Hilbert's classical bilinear inequality on `ℓ²(ℕ, ℂ)` with sharp constant `π`. -/
theorem hilbert_bilinear_le {x y : ℕ → ℂ} (hx : Memℓp x 2) (hy : Memℓp y 2) :
    ∑' j, ∑' k, ‖x j‖ * ‖y k‖ / ((j : ℝ) + k + 1) ≤
      Real.pi * ‖(⟨x, hx⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ *
        ‖(⟨y, hy⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ := by
  have ⟨_, hle⟩ := weightedSchur_summable_prod_and_le hilbertKernel_nonneg hilbertWeight_pos
    hilbertWeight_pos summable_hilbertKernel_mul_weight tsum_hilbertKernel_mul_weight_le
    summable_hilbertKernel_mul_weight_col tsum_hilbertKernel_mul_weight_col_le hx hy
  have hpi : Real.sqrt (Real.pi * Real.pi) = Real.pi := Real.sqrt_mul_self Real.pi_pos.le
  rw [hpi] at hle
  simpa [hilbertKernel, div_eq_mul_inv] using hle

/-- Complex bilinear form of Hilbert's inequality on `ℓ²(ℕ, ℂ)`. -/
theorem norm_tsum_hilbert_bilinear_le {x y : ℕ → ℂ} (hx : Memℓp x 2) (hy : Memℓp y 2) :
    ‖∑' j, ∑' k, x j * y k / ((j : ℂ) + k + 1)‖ ≤
      Real.pi * ‖(⟨x, hx⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ *
        ‖(⟨y, hy⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ := by
  have h := weightedSchur_tsum_le hilbertKernel_nonneg hilbertWeight_pos hilbertWeight_pos
    summable_hilbertKernel_mul_weight tsum_hilbertKernel_mul_weight_le
    summable_hilbertKernel_mul_weight_col tsum_hilbertKernel_mul_weight_col_le hx hy
  have hpi : Real.sqrt (Real.pi * Real.pi) = Real.pi := Real.sqrt_mul_self Real.pi_pos.le
  rw [hpi] at h
  simpa [hilbertKernel, div_eq_mul_inv] using h

private theorem mul_hilbertKernel_nonneg {C : ℝ} (hC : 0 ≤ C) (j k : ℕ) :
    0 ≤ C * hilbertKernel j k :=
  mul_nonneg hC (hilbertKernel_nonneg j k)

private theorem norm_hankel_le_mul_hilbertKernel {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C / ((n : ℝ) + 1)) (j k : ℕ) :
    ‖a (j + k)‖ ≤ C * hilbertKernel j k := by
  have h := ha (j + k)
  simpa [hilbertKernel, div_eq_mul_inv, add_assoc] using h

private theorem summable_mul_hilbertKernel_row (C : ℝ) (j : ℕ) :
    Summable fun k : ℕ ↦ (C * hilbertKernel j k) * hilbertWeight k :=
  ((summable_hilbertKernel_mul_weight j).mul_left C).congr fun k ↦ by ring

private theorem tsum_mul_hilbertKernel_row_le {C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    ∑' k : ℕ, (C * hilbertKernel j k) * hilbertWeight k ≤ (C * Real.pi) * hilbertWeight j := by
  calc ∑' k : ℕ, (C * hilbertKernel j k) * hilbertWeight k
      = C * ∑' k : ℕ, hilbertKernel j k * hilbertWeight k := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
    _ ≤ C * (Real.pi * hilbertWeight j) :=
        mul_le_mul_of_nonneg_left (tsum_hilbertKernel_mul_weight_le j) hC
    _ = (C * Real.pi) * hilbertWeight j := by ring

private theorem summable_mul_hilbertKernel_col (C : ℝ) (k : ℕ) :
    Summable fun j : ℕ ↦ (C * hilbertKernel j k) * hilbertWeight j :=
  ((summable_hilbertKernel_mul_weight_col k).mul_left C).congr fun j ↦ by ring

private theorem tsum_mul_hilbertKernel_col_le {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∑' j : ℕ, (C * hilbertKernel j k) * hilbertWeight j ≤ (C * Real.pi) * hilbertWeight k := by
  calc ∑' j : ℕ, (C * hilbertKernel j k) * hilbertWeight j
      = C * ∑' j : ℕ, hilbertKernel j k * hilbertWeight j := by
        rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring
    _ ≤ C * (Real.pi * hilbertWeight k) :=
        mul_le_mul_of_nonneg_left (tsum_hilbertKernel_mul_weight_col_le k) hC
    _ = (C * Real.pi) * hilbertWeight k := by ring

/-- Bounded Hankel operator on `ℓ²(ℕ, ℂ)` associated to a symbol sequence `a : ℕ → ℂ` satisfying
`‖a n‖ ≤ C / (n + 1)`. -/
def hilbertHankelEll2 (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C / ((n : ℝ) + 1)) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  weightedSchurOp (fun j k ↦ a (j + k))
    (mul_hilbertKernel_nonneg hC) (norm_hankel_le_mul_hilbertKernel ha)
    hilbertWeight_pos hilbertWeight_pos
    (summable_mul_hilbertKernel_row C) (tsum_mul_hilbertKernel_row_le hC)
    (summable_mul_hilbertKernel_col C) (tsum_mul_hilbertKernel_col_le hC)

@[simp]
theorem hilbertHankelEll2_apply (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C / ((n : ℝ) + 1)) (y : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    hilbertHankelEll2 a C hC ha y j = ∑' k, a (j + k) * y k := by
  rw [hilbertHankelEll2, weightedSchurOp_apply]

theorem norm_hilbertHankelEll2_le (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C / ((n : ℝ) + 1)) :
    ‖hilbertHankelEll2 a C hC ha‖ ≤ C * Real.pi := by
  have h := norm_weightedSchurOp_le (fun j k ↦ a (j + k))
    (mul_hilbertKernel_nonneg hC) (norm_hankel_le_mul_hilbertKernel ha)
    hilbertWeight_pos hilbertWeight_pos
    (summable_mul_hilbertKernel_row C) (tsum_mul_hilbertKernel_row_le hC)
    (summable_mul_hilbertKernel_col C) (tsum_mul_hilbertKernel_col_le hC)
  rwa [Real.sqrt_mul_self (mul_nonneg hC Real.pi_pos.le)] at h

theorem inner_single_hilbertHankelEll2_single (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C / ((n : ℝ) + 1)) (j k : ℕ) :
    ⟪lp.single 2 j (1 : ℂ), hilbertHankelEll2 a C hC ha (lp.single 2 k (1 : ℂ))⟫_ℂ = a (j + k) := by
  rw [hilbertHankelEll2]
  exact inner_single_weightedSchurOp_single (fun j k ↦ a (j + k)) _ _ _ _ _ _ _ _ j k

/-- Existence and uniqueness of the bounded Hankel operator on `ℓ²(ℕ, ℂ)` with matrix entries
`a (j + k)` under the decay hypothesis `‖a n‖ ≤ C / (n + 1)`. -/
theorem hankelOpOfBound_memℓp (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C / ((n : ℝ) + 1)) :
    ∃! T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ j k : ℕ, ⟪lp.single 2 j (1 : ℂ), T (lp.single 2 k (1 : ℂ))⟫_ℂ = a (j + k)) ∧
        ‖T‖ ≤ C * Real.pi := by
  refine ⟨hilbertHankelEll2 a C hC ha,
    ⟨inner_single_hilbertHankelEll2_single a C hC ha, norm_hilbertHankelEll2_le a C hC ha⟩, ?_⟩
  rintro T ⟨hT, _⟩
  refine eq_of_forall_inner_lpSingle fun j k ↦ ?_
  rw [hT j k, inner_single_hilbertHankelEll2_single]

/-- Bounded Hankel operator on `TauCeti.HardySpace` induced via `TauCeti.hardyBasis`. -/
def hilbertHankelHardy (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C / ((n : ℝ) + 1)) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((hilbertHankelEll2 a C hC ha).comp
      TauCeti.hardyBasis.repr.toLinearIsometry.toContinuousLinearMap)

theorem inner_hardyBasis_hilbertHankelHardy (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C / ((n : ℝ) + 1)) (j k : ℕ) :
    ⟪TauCeti.hardyBasis j, hilbertHankelHardy a C hC ha (TauCeti.hardyBasis k)⟫_ℂ = a (j + k) := by
  simp only [hilbertHankelHardy, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← TauCeti.hardyBasis.repr.inner_map_map, TauCeti.hardyBasis.repr.apply_symm_apply]
  simp only [TauCeti.hardyBasis.repr_self]
  exact inner_single_hilbertHankelEll2_single a C hC ha j k

theorem norm_hilbertHankelHardy_le (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C / ((n : ℝ) + 1)) :
    ‖hilbertHankelHardy a C hC ha‖ ≤ C * Real.pi := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC Real.pi_pos.le) fun f ↦ ?_
  simp only [hilbertHankelHardy, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [TauCeti.hardyBasis.repr.symm.norm_map]
  calc ‖hilbertHankelEll2 a C hC ha (TauCeti.hardyBasis.repr f)‖
      ≤ ‖hilbertHankelEll2 a C hC ha‖ * ‖TauCeti.hardyBasis.repr f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * Real.pi) * ‖f‖ := by
        rw [TauCeti.hardyBasis.repr.norm_map]
        exact mul_le_mul_of_nonneg_right (norm_hilbertHankelEll2_le a C hC ha) (norm_nonneg _)

/-- Transport of bounded Hankel operators with `‖a n‖ ≤ C / (n + 1)` to `TauCeti.HardySpace`. -/
theorem exists_hardySpace_hankel_of_bound (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C / ((n : ℝ) + 1)) :
    ∃ Γ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
      (∀ j k : ℕ, ⟪TauCeti.hardyBasis j, Γ (TauCeti.hardyBasis k)⟫_ℂ = a (j + k)) ∧
        ‖Γ‖ ≤ C * Real.pi :=
  ⟨hilbertHankelHardy a C hC ha,
    inner_hardyBasis_hilbertHankelHardy a C hC ha, norm_hilbertHankelHardy_le a C hC ha⟩

private theorem norm_inv_nat_add_one_le (n : ℕ) :
    ‖((n : ℂ) + 1)⁻¹‖ ≤ 1 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_inv, one_div]
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le]

/-- Classical Hilbert matrix operator `H_{j,k} = (j + k + 1)⁻¹` on `ℓ²(ℕ, ℂ)`. -/
def hilbertMatrixEll2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  hilbertHankelEll2 (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) 1 zero_le_one norm_inv_nat_add_one_le

theorem inner_single_hilbertMatrixEll2_single (j k : ℕ) :
    ⟪lp.single 2 j (1 : ℂ), hilbertMatrixEll2 (lp.single 2 k (1 : ℂ))⟫_ℂ =
      ((j : ℂ) + k + 1)⁻¹ := by
  rw [hilbertMatrixEll2, inner_single_hilbertHankelEll2_single]
  push_cast
  ring_nf

theorem norm_hilbertMatrixEll2_le : ‖hilbertMatrixEll2‖ ≤ Real.pi := by
  rw [hilbertMatrixEll2]
  simpa using norm_hilbertHankelEll2_le (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) 1 zero_le_one
    norm_inv_nat_add_one_le

/-- Classical Hilbert matrix operator on `TauCeti.HardySpace`. -/
def hilbertMatrixHardy : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  hilbertHankelHardy (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) 1 zero_le_one norm_inv_nat_add_one_le

theorem inner_hardyBasis_hilbertMatrixHardy (j k : ℕ) :
    ⟪TauCeti.hardyBasis j, hilbertMatrixHardy (TauCeti.hardyBasis k)⟫_ℂ =
      ((j : ℂ) + k + 1)⁻¹ := by
  rw [hilbertMatrixHardy, inner_hardyBasis_hilbertHankelHardy]
  push_cast
  ring_nf

theorem norm_hilbertMatrixHardy_le : ‖hilbertMatrixHardy‖ ≤ Real.pi := by
  rw [hilbertMatrixHardy]
  simpa using norm_hilbertHankelHardy_le (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) 1 zero_le_one
    norm_inv_nat_add_one_le

private theorem arctan_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  let f : ℝ → ℝ := fun t ↦ t - Real.arctan t
  have hd : ∀ t : ℝ, HasDerivAt f (1 - 1 / (1 + t ^ 2)) t :=
    fun t ↦ (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)
  have hm : Monotone f := monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ by
    rw [(hd t).deriv]
    exact sub_nonneg.2 (div_le_one_of_le₀ (by linarith [sq_nonneg t]) (by positivity))
  have h0 := hm hx
  simp only [f, Real.arctan_zero, sub_zero] at h0
  linarith

private theorem sum_inv_mul_sqrt_le (K : ℕ) :
    ∑ j ∈ Finset.range K, (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))⁻¹ ≤ 3 := by
  let s : ℕ → ℝ := fun j ↦ Real.sqrt ((j : ℝ) + 1)
  let F : ℕ → ℝ := fun j ↦ 2 * (s j)⁻¹
  have hstep : ∀ j : ℕ, (((j + 1 : ℕ) : ℝ) + 1)⁻¹ * (s (j + 1))⁻¹ ≤ F j - F (j + 1) := by
    intro j
    have hs0 : 0 < s j := Real.sqrt_pos.2 (by positivity)
    have hs1 : 0 < s (j + 1) := Real.sqrt_pos.2 (by positivity)
    have hsle : s j ≤ s (j + 1) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have hs0_sq : s j ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hs1_sq : s (j + 1) ^ 2 = ((j + 1 : ℕ) : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hdiff : (s (j + 1) - s j) * (s (j + 1) + s j) = 1 := by
      calc (s (j + 1) - s j) * (s (j + 1) + s j) = s (j + 1) ^ 2 - s j ^ 2 := by ring
        _ = 1 := by rw [hs1_sq, hs0_sq]; push_cast; ring
    have hsub : F j - F (j + 1) = 2 / ((s (j + 1) + s j) * s j * s (j + 1)) := by
      simp only [F]; field_simp; linarith
    have hlhs : (((j + 1 : ℕ) : ℝ) + 1)⁻¹ * (s (j + 1))⁻¹ =
        2 / (2 * s (j + 1) ^ 2 * s (j + 1)) := by rw [hs1_sq]; field_simp
    rw [hlhs, hsub]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  cases K with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ']
    have hsum : ∑ j ∈ Finset.range k,
        ((((j + 1 : ℕ) : ℝ) + 1) * Real.sqrt (((j + 1 : ℕ) : ℝ) + 1))⁻¹ ≤ 2 := by
      calc ∑ j ∈ Finset.range k,
            ((((j + 1 : ℕ) : ℝ) + 1) * Real.sqrt (((j + 1 : ℕ) : ℝ) + 1))⁻¹
          = ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) + 1)⁻¹ * (s (j + 1))⁻¹ :=
            Finset.sum_congr rfl fun j _ ↦ by simp only [s, mul_inv]
        _ ≤ ∑ j ∈ Finset.range k, (F j - F (j + 1)) := Finset.sum_le_sum fun j _ ↦ hstep j
        _ = F 0 - F k := Finset.sum_range_sub' F k
        _ ≤ 2 := by
            have hF0 : F 0 = 2 := by simp [F, s]
            linarith [show 0 ≤ F k by positivity]
    simp only [Nat.cast_zero, zero_add]
    have h0 : ((1 : ℝ) * Real.sqrt 1)⁻¹ = 1 := by simp
    linarith

private theorem sum_inv_add_one_mul_le (M K : ℕ) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    ∑ j ∈ Finset.range (M * K), ((j : ℝ) + 1)⁻¹ ≤
      (∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹) + M := by
  have hle : K ≤ M * K := Nat.le_mul_of_pos_left K hM
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  rw [show M * K = K + (M * K - K) by omega, Finset.sum_range_add]
  gcongr
  calc ∑ j ∈ Finset.range (M * K - K), (((K + j : ℕ) : ℝ) + 1)⁻¹
      ≤ ∑ _ ∈ Finset.range (M * K - K), (K : ℝ)⁻¹ :=
        Finset.sum_le_sum fun j _ ↦ inv_anti₀ hKpos (by push_cast; linarith)
    _ = ((M * K - K : ℕ) : ℝ) * (K : ℝ)⁻¹ := by simp
    _ ≤ (M : ℝ) := by
        rw [Nat.cast_sub hle, Nat.cast_mul]
        have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
        calc ((M : ℝ) * K - K) * (K : ℝ)⁻¹ = (M : ℝ) - 1 := by field_simp
          _ ≤ M := by linarith

private theorem integral_hilbertWeightKernel_one_to_le (j N : ℕ) :
    (2 / Real.sqrt ((j : ℝ) + 1)) *
        (Real.arctan (Real.sqrt (((N + 1 : ℕ) : ℝ) / ((j : ℝ) + 1))) -
          Real.arctan (Real.sqrt (1 / ((j : ℝ) + 1)))) ≤
      ∑ k ∈ Finset.range N, (((j : ℝ) + k + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
  let A : ℝ := (j : ℝ) + 1
  have hA : 0 < A := by positivity
  have hint_01 := intervalIntegrable_hilbertWeightKernel hA 1
  simp only [Nat.cast_one] at hint_01
  have hint_1N : IntervalIntegrable (hilbertWeightKernel A) volume 1 ((N + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_one] using
      intervalIntegrable_hilbertWeightKernel_sub hA (by omega : 1 ≤ N + 1) le_rfl
  let pts : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)
  have hint_step : ∀ k < N,
      IntervalIntegrable (hilbertWeightKernel A) volume (pts k) (pts (k + 1)) := fun k hk ↦
    intervalIntegrable_hilbertWeightKernel_sub hA (N := N + 1) (by omega : k + 1 ≤ k + 2) (by omega)
  have hsum_int : ∑ k ∈ Finset.range N, ∫ t in pts k..pts (k + 1), hilbertWeightKernel A t =
      ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), hilbertWeightKernel A t := by
    simpa [pts] using intervalIntegral.sum_integral_adjacent_intervals hint_step
  have heval : (2 / Real.sqrt A) *
      (Real.arctan (Real.sqrt (((N + 1 : ℕ) : ℝ) / A)) - Real.arctan (Real.sqrt (1 / A))) =
      ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), hilbertWeightKernel A t := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1N
    have h01 := integral_hilbertWeightKernel hA 1
    have h0N := integral_hilbertWeightKernel hA (N + 1)
    simp only [Nat.cast_one] at h01
    linarith
  rw [heval, ← hsum_int]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.1 hk
  calc ∫ t in pts k..pts (k + 1), hilbertWeightKernel A t
      ≤ ∫ _ in pts k..pts (k + 1), (((j : ℝ) + k + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
        refine intervalIntegral.integral_mono_on (by simp only [pts]; norm_cast; omega)
          (hint_step k hkN) (continuous_const.intervalIntegrable _ _) fun t ht ↦ ?_
        have hkt : (k : ℝ) + 1 ≤ t := by simpa [pts, Nat.cast_add, Nat.cast_one] using ht.1
        have ht0 : 0 ≤ t := le_trans (by positivity) hkt
        rw [hilbertWeightKernel_apply]
        exact inv_anti₀ (by positivity) (mul_le_mul (by simp only [A]; linarith)
          (Real.sqrt_le_sqrt hkt) (by positivity) (by positivity))
    _ = (((j : ℝ) + k + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; simp only [pts]; push_cast; ring

private noncomputable def hilbertTestSeq (N j : ℕ) : ℂ :=
  if j < N then (((Real.sqrt ((j : ℝ) + 1))⁻¹ : ℝ) : ℂ) else 0

private noncomputable def hilbertTestLp (N : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨hilbertTestSeq N, by
    refine (memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2
      (summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_)
    have hj' : ¬ j < N := by simpa [Finset.mem_range] using hj
    simp [hilbertTestSeq, hj']⟩

private theorem norm_sq_hilbertTestLp (N : ℕ) :
    ‖hilbertTestLp N‖ ^ 2 = ∑ j ∈ Finset.range N, ((j : ℝ) + 1)⁻¹ := by
  have hnorm := (lp.norm_rpow_eq_tsum (p := 2) (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (hilbertTestLp N)).symm
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  change ∑' j, ‖hilbertTestSeq N j‖ ^ 2 = ‖hilbertTestLp N‖ ^ 2 at hnorm
  rw [← hnorm, tsum_eq_sum (s := Finset.range N) (fun j hj ↦ by
    have hj' : ¬ j < N := by simpa [Finset.mem_range] using hj
    simp [hilbertTestSeq, hj'])]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < N := Finset.mem_range.1 hj
  simp only [hilbertTestSeq, hj', ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]

private theorem norm_inner_hilbertMatrixEll2_testLp (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      (((j : ℝ) + k + 1) * Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
      ‖hilbertMatrixEll2‖ * ‖hilbertTestLp N‖ ^ 2 := by
  let x := hilbertTestLp N
  have hcs : ‖⟪x, hilbertMatrixEll2 x⟫_ℂ‖ ≤ ‖hilbertMatrixEll2‖ * ‖x‖ ^ 2 := by
    calc ‖⟪x, hilbertMatrixEll2 x⟫_ℂ‖ ≤ ‖x‖ * ‖hilbertMatrixEll2 x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖hilbertMatrixEll2‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hilbertMatrixEll2.le_opNorm x) (norm_nonneg x)
      _ = ‖hilbertMatrixEll2‖ * ‖x‖ ^ 2 := by ring
  have hinner : ⟪x, hilbertMatrixEll2 x⟫_ℂ =
      ((∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (((j : ℝ) + k + 1) * Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range N) (fun j hj ↦ by
      have hj' : ¬ j < N := by simpa [Finset.mem_range] using hj
      have hx0 : x j = 0 := by simp [x, hilbertTestLp, hilbertTestSeq, hj']
      simp [hx0]), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < N := Finset.mem_range.1 hj
    rw [hilbertMatrixEll2, hilbertHankelEll2_apply, tsum_eq_sum (s := Finset.range N) (fun k hk ↦ by
      have hk' : ¬ k < N := by simpa [Finset.mem_range] using hk
      have hxk : x k = 0 := by simp [x, hilbertTestLp, hilbertTestSeq, hk']
      simp [hxk])]
    simp only [x, hilbertTestLp, lp.coe_mk, hilbertTestSeq, hj', ↓reduceIte, RCLike.inner_apply,
      Complex.conj_ofReal, Finset.sum_mul, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < N := Finset.mem_range.1 hk
    simp only [hk', ↓reduceIte, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
      ← Complex.ofReal_one, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1; rw [Nat.cast_add, mul_inv, mul_inv]; ring
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by positivity)] at hcs
  exact hcs

/-- Sharpness lower bound for the Hilbert matrix operator norm on `ℓ²(ℕ, ℂ)`. -/
theorem pi_le_norm_hilbertMatrixEll2 : Real.pi ≤ ‖hilbertMatrixEll2‖ := by
  by_contra hlt
  rw [not_le] at hlt
  set δ : ℝ := (Real.pi - ‖hilbertMatrixEll2‖) / 4 with hδ_eq
  have hδ : 0 < δ := by linarith
  let M : ℕ := Nat.ceil ((1 / δ) ^ 2) + 1
  have hM1 : 1 ≤ M := by omega
  have hsqrtM : (Real.sqrt (M : ℝ))⁻¹ ≤ δ := by
    have hM_sq : (1 / δ) ^ 2 ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h1 : 1 / δ ≤ Real.sqrt (M : ℝ) :=
      (Real.sqrt_sq (by positivity : 0 ≤ 1 / δ)).symm.le.trans (Real.sqrt_le_sqrt hM_sq)
    exact (inv_anti₀ (by positivity) h1).trans (by rw [one_div, inv_inv])
  have harctanM : Real.pi - 2 * δ ≤ 2 * Real.arctan (Real.sqrt (M : ℝ)) := by
    have hinv := Real.arctan_inv_of_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < M))
    linarith [(arctan_le_of_nonneg (by positivity : 0 ≤ (Real.sqrt (M : ℝ))⁻¹)).trans hsqrtM]
  have hbound : ∀ K : ℕ,
      ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹ ≤ (6 + ‖hilbertMatrixEll2‖ * M) / (2 * δ) := by
    intro K
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp only [Finset.range_zero, Finset.sum_empty]; positivity
    let N : ℕ := M * K
    have hKN : K ≤ N := Nat.le_mul_of_pos_left K hM1
    have hlower :
        2 * Real.arctan (Real.sqrt (M : ℝ)) * (∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹) - 6 ≤
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            (((j : ℝ) + k + 1) * Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
      calc 2 * Real.arctan (Real.sqrt (M : ℝ)) * (∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹) - 6
          ≤ 2 * Real.arctan (Real.sqrt (M : ℝ)) * (∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹) -
              2 * ∑ j ∈ Finset.range K, (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))⁻¹ := by
            linarith [sum_inv_mul_sqrt_le K]
        _ = ∑ j ∈ Finset.range K, (Real.sqrt ((j : ℝ) + 1))⁻¹ * ((2 / Real.sqrt ((j : ℝ) + 1)) *
              (Real.arctan (Real.sqrt (M : ℝ)) - (Real.sqrt ((j : ℝ) + 1))⁻¹)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsq : Real.sqrt ((j : ℝ) + 1) ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt (by positivity)
            have hne : Real.sqrt ((j : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
            field_simp; rw [hsq]
        _ ≤ ∑ j ∈ Finset.range K, (Real.sqrt ((j : ℝ) + 1))⁻¹ *
              ((2 / Real.sqrt ((j : ℝ) + 1)) *
                (Real.arctan (Real.sqrt (((N + 1 : ℕ) : ℝ) / ((j : ℝ) + 1))) -
                  Real.arctan (Real.sqrt (1 / ((j : ℝ) + 1))))) := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            have hjK : j < K := Finset.mem_range.1 hj
            have hdiv_ge : (M : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / ((j : ℝ) + 1) := by
              rw [le_div_iff₀ (by positivity)]
              have hj_le : (j : ℝ) + 1 ≤ K := by exact_mod_cast hjK
              have hNK : (M : ℝ) * K ≤ ((N + 1 : ℕ) : ℝ) := by
                simp only [N, Nat.cast_add, Nat.cast_mul, Nat.cast_one]; linarith
              nlinarith [show (0 : ℝ) ≤ M from by positivity]
            have h3 : Real.sqrt (1 / ((j : ℝ) + 1)) = (Real.sqrt ((j : ℝ) + 1))⁻¹ := by
              rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
            linarith [Real.arctan_mono (Real.sqrt_le_sqrt hdiv_ge),
              arctan_le_of_nonneg (by positivity : 0 ≤ Real.sqrt (1 / ((j : ℝ) + 1)))]
        _ ≤ ∑ j ∈ Finset.range K, (Real.sqrt ((j : ℝ) + 1))⁻¹ *
              ∑ k ∈ Finset.range N, (((j : ℝ) + k + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (integral_hilbertWeightKernel_one_to_le j N) (by positivity)
        _ = ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range N,
              (((j : ℝ) + k + 1) * Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [mul_inv, mul_inv, mul_inv]; ring
        _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
              (((j : ℝ) + k + 1) * Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKN) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ by positivity
    have hupper : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (((j : ℝ) + k + 1) * Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
        ‖hilbertMatrixEll2‖ * ((∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹) + M) :=
      (norm_inner_hilbertMatrixEll2_testLp N).trans <| by
        rw [norm_sq_hilbertTestLp]
        exact mul_le_mul_of_nonneg_left (sum_inv_add_one_mul_le M K hM1 hK) (norm_nonneg _)
    have hHK_nn : 0 ≤ ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hdiff : 2 * δ ≤ 2 * Real.arctan (Real.sqrt (M : ℝ)) - ‖hilbertMatrixEll2‖ := by linarith
    have hmul : (∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹) * (2 * δ) ≤
        (2 * Real.arctan (Real.sqrt (M : ℝ)) - ‖hilbertMatrixEll2‖) *
          ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdiff hHK_nn
    rw [le_div_iff₀ (by positivity)]
    linarith [hlower, hupper, hmul]
  have hsum : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) := by
    refine summable_of_sum_le (c := (6 + ‖hilbertMatrixEll2‖ * M) / (2 * δ))
      (fun _ ↦ by positivity) fun s ↦ ?_
    let K : ℕ := s.sup id + 1
    calc ∑ j ∈ s, (1 : ℝ) / ((j : ℝ) + 1)
        ≤ ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹ := by
          simp only [one_div]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))
            fun _ _ _ ↦ by positivity
      _ ≤ (6 + ‖hilbertMatrixEll2‖ * M) / (2 * δ) := hbound K
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).1 (hsum.congr fun n ↦ by push_cast; ring))

theorem norm_hilbertMatrixEll2_eq_pi : ‖hilbertMatrixEll2‖ = Real.pi :=
  le_antisymm norm_hilbertMatrixEll2_le pi_le_norm_hilbertMatrixEll2

/-- Sharpness lower bound for the Hilbert matrix operator norm on `TauCeti.HardySpace`. -/
theorem pi_le_norm_hilbertMatrixHardy : Real.pi ≤ ‖hilbertMatrixHardy‖ := by
  have hle : ‖hilbertMatrixEll2‖ ≤ ‖hilbertMatrixHardy‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg hilbertMatrixHardy) fun x ↦ ?_
    let f : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm x
    have hmap : hilbertMatrixHardy f = TauCeti.hardyBasis.repr.symm (hilbertMatrixEll2 x) := by
      rw [hilbertMatrixHardy, hilbertHankelHardy, hilbertMatrixEll2]; simp [f]
    calc ‖hilbertMatrixEll2 x‖
        = ‖hilbertMatrixHardy f‖ := by rw [hmap, TauCeti.hardyBasis.repr.symm.norm_map]
      _ ≤ ‖hilbertMatrixHardy‖ * ‖f‖ := hilbertMatrixHardy.le_opNorm f
      _ = ‖hilbertMatrixHardy‖ * ‖x‖ := by rw [TauCeti.hardyBasis.repr.symm.norm_map]
  exact pi_le_norm_hilbertMatrixEll2.trans hle

theorem norm_hilbertMatrixHardy_eq_pi : ‖hilbertMatrixHardy‖ = Real.pi :=
  le_antisymm norm_hilbertMatrixHardy_le pi_le_norm_hilbertMatrixHardy

end HilbertAndHankel

end Fourier
