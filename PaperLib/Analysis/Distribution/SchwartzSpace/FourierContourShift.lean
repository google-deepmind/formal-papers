module

public import Mathlib.Analysis.Distribution.TemperedDistribution

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Horizontal Contour Shifts and Coordinate Surjectivity on Tempered Distributions

1. **Horizontal contour shifts (`Complex`)**: shifting integration from `ℝ` to `ℝ + i η` and from
   `ℝ^d` to `ℝ^d + i η` for strip-holomorphic or entire functions under `O((1 + t^2)⁻¹)`,
   product `C ∏ j, (1 + t_j^2)⁻¹`, or polynomial `C / (1 + ∑ j, |t_j|)^(d + 2)` decay, with or
   without `exp(2πi ⟨x, z⟩)`.
2. **Coordinate intertwining and surjectivity (`SchwartzMap`, `TemperedDistribution`)**:
   a continuous linear left inverse on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` for `x_j ·` via a smooth
   Hadamard cutoff decomposition, exact Fourier intertwining identities, and surjectivity of
   `coordMulCLM j` and `coordPartialDerivCLM j` on `𝓢'(EuclideanSpace ℝ (Fin d), ℂ)`.

## Main declarations

* `Complex.integrable_shift_im_of_differentiableOn`,
  `Complex.integral_shift_im_of_differentiableOn`,
  `Complex.integral_mul_exp_shift_im_of_differentiableOn`, `Complex.integral_mul_exp_shift_im`,
  `Complex.integral_pi_shift_im`, `Complex.integral_pi_mul_exp_shift_im`,
  `Complex.integral_pi_mul_exp_shift_im_of_sum_abs_bound`,
  `Complex.integral_gaussian_mul_exp_shift_im`, `Complex.integral_pi_gaussian_mul_exp_shift_im`
* `SchwartzMap.exists_leftInverse_smulLeftCLM_coord`
* `TemperedDistribution.coordPartialDerivCLM`, `TemperedDistribution.coordPartialDerivCLM_def`,
  `TemperedDistribution.coordPartialDerivCLM_apply`,
  `TemperedDistribution.coordPartialDerivCLM_apply_apply`, `TemperedDistribution.coordMulCLM`,
  `TemperedDistribution.coordMulCLM_def`, `TemperedDistribution.coordMulCLM_apply`,
  `TemperedDistribution.coordMulCLM_apply_apply`,
  `TemperedDistribution.fourier_coordPartialDerivCLM_eq_smul_coordMulCLM`,
  `TemperedDistribution.coordMulCLM_eq_smul_fourierInv_coordPartialDerivCLM`,
  `TemperedDistribution.surjective_coordMulCLM`,
  `TemperedDistribution.surjective_coordPartialDerivCLM`,
  `TemperedDistribution.coordMulCLM_delta_single_ne_zero`,
  `TemperedDistribution.coordPartialDerivCLM_delta_zero_ne_zero`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexOrder ContDiff FourierTransform Interval LineDeriv SchwartzMap Topology

/-! ### Horizontal Contour Shifts in One and Several Complex Variables -/

namespace Complex

section OneDim

/-- A function holomorphic on `ℝ × [0, η]` with uniform `O((1 + t^2)⁻¹)` decay is integrable on
every horizontal line inside the strip. -/
theorem integrable_shift_im_of_differentiableOn {f : ℂ → ℂ} {η C : ℝ}
    (hf : DifferentiableOn ℂ f (Set.univ ×ℂ Set.uIcc 0 η))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 η, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + t ^ 2))
    {y : ℝ} (hy : y ∈ Set.uIcc 0 η) :
    Integrable fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I) := by
  have hdom : Integrable fun t : ℝ ↦ C / (1 + t ^ 2) := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
  exact hdom.mono'
    (hf.continuousOn.comp_continuous (continuous_ofReal.add continuous_const) fun _ ↦ by
      simp [mem_reProdIm, hy]).aestronglyMeasurable
    (.of_forall fun t ↦ hbound t y hy)

/-- **One-dimensional horizontal contour shift (strip-holomorphic form).** Shifting the contour
from `ℝ` to `ℝ + η * I` preserves `∫ t, f t` when `f` is holomorphic on `ℝ × [0, η]` with uniform
`O((1 + t^2)⁻¹)` decay. -/
theorem integral_shift_im_of_differentiableOn {f : ℂ → ℂ} {η C : ℝ}
    (hf : DifferentiableOn ℂ f (Set.univ ×ℂ Set.uIcc 0 η))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 η, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + t ^ 2)) :
    ∫ t : ℝ, f (t : ℂ) = ∫ t : ℝ, f ((t : ℂ) + (η : ℂ) * I) := by
  have hlim0 := intervalIntegral_tendsto_integral
    (by simpa using integrable_shift_im_of_differentiableOn hf hbound left_mem_uIcc)
    tendsto_neg_atTop_atBot tendsto_id
  have hlimη := intervalIntegral_tendsto_integral
    (integrable_shift_im_of_differentiableOn hf hbound right_mem_uIcc)
    tendsto_neg_atTop_atBot tendsto_id
  have hvert : ∀ s : ℝ → ℝ, (∀ A, s A ^ 2 = A ^ 2) →
      Tendsto (fun A : ℝ ↦ I * ∫ y in (0 : ℝ)..η, f ((s A : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    intro s hs
    have hvan : Tendsto (fun A : ℝ ↦ C / (1 + A ^ 2) * |η - 0|) atTop (𝓝 0) := by
      have hsq := tendsto_atTop_add_const_left atTop (1 : ℝ)
        (tendsto_pow_atTop (by decide : 2 ≠ 0))
      have hdiv : Tendsto (fun A : ℝ ↦ C / (1 + A ^ 2)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul C
      simpa using hdiv.mul_const |η - 0|
    refine squeeze_zero_norm (fun A ↦ ?_) hvan
    rw [norm_mul, norm_I, one_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
      simpa [hs A] using hbound (s A) y (Set.uIoc_subset_uIcc hy)
  have hrect : ∀ A : ℝ, (∫ t in -A..A, f (t : ℂ)) = (∫ t in -A..A, f ((t : ℂ) + (η : ℂ) * I)) -
      I * (∫ y in (0 : ℝ)..η, f ((A : ℂ) + (y : ℂ) * I)) +
      I * (∫ y in (0 : ℝ)..η, f (((-A : ℝ) : ℂ) + (y : ℂ) * I)) := fun A ↦ by
    have hsub : [[-A, A]] ×ℂ [[0, η]] ⊆ Set.univ ×ℂ Set.uIcc 0 η :=
      reProdIm_subset_iff.mpr (prod_mono_left (subset_univ _))
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((-A : ℝ) : ℂ) ((A : ℂ) + (η : ℂ) * I) (hf.mono (by simpa [ofReal_neg] using hsub))
    simp only [ofReal_neg, neg_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, neg_im, neg_zero, add_im, mul_im, zero_add, smul_eq_mul] at hcg
    have hcg' : (∫ t in -A..A, f (t : ℂ)) - (∫ t in -A..A, f ((t : ℂ) + (η : ℂ) * I)) +
        I * (∫ y in (0 : ℝ)..η, f ((A : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in (0 : ℝ)..η, f (((-A : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := by
      simpa [ofReal_neg] using hcg
    linear_combination hcg'
  have hcomb := (hlimη.sub (hvert id fun _ ↦ rfl)).add (hvert Neg.neg fun A ↦ neg_sq A)
  simp only [sub_zero, add_zero] at hcomb
  exact tendsto_nhds_unique hlim0 (hcomb.congr fun A ↦ (hrect A).symm)

private lemma norm_exp_two_pi_I_mul_le (x η t : ℝ) {y : ℝ} (hy : y ∈ Set.uIcc 0 η) :
    ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * ((t : ℂ) + (y : ℂ) * I))‖ ≤
      Real.exp (2 * Real.pi * |x| * |η|) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (2 * Real.pi * I * (x : ℂ) * ((t : ℂ) + (y : ℂ) * I)).re = -(2 * Real.pi * x * y) := by
    simp [mul_add, mul_re, mul_im, add_re]
  have hy_abs : |y| ≤ |η| := by
    rcases Set.mem_uIcc.mp hy with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
    · rw [abs_of_nonpos h0, abs_of_nonpos (h1.trans h0)]; linarith
  rw [hre]
  calc -(2 * Real.pi * x * y) ≤ |-(2 * Real.pi * x * y)| := le_abs_self _
    _ = 2 * Real.pi * |x| * |y| := by
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    _ ≤ 2 * Real.pi * |x| * |η| := by gcongr

/-- **One-dimensional Fourier horizontal contour shift (strip-holomorphic form).** If `g : ℂ → ℂ`
is holomorphic on `ℝ × [0, η]` with uniform `O((1 + t^2)⁻¹)` decay, then shifting the contour in
`∫ t, g(t) * exp(2πi x t)` from `ℝ` to `ℝ + η * I` preserves the integral. -/
theorem integral_mul_exp_shift_im_of_differentiableOn {g : ℂ → ℂ} {x η C : ℝ}
    (hg : DifferentiableOn ℂ g (Set.univ ×ℂ Set.uIcc 0 η))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 η, ‖g ((t : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + t ^ 2)) :
    ∫ t : ℝ, g (t : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (t : ℂ)) =
      ∫ t : ℝ, g ((t : ℂ) + (η : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * (x : ℂ) * ((t : ℂ) + (η : ℂ) * I)) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hbound 0 0 left_mem_uIcc)
  refine integral_shift_im_of_differentiableOn
    (f := fun z ↦ g z * Complex.exp (2 * Real.pi * I * (x : ℂ) * z))
    (C := C * Real.exp (2 * Real.pi * |x| * |η|))
    (hg.mul ((differentiable_const _ |>.mul differentiable_id).cexp.differentiableOn))
    fun t y hy ↦ ?_
  rw [norm_mul, mul_div_right_comm]
  exact mul_le_mul (hbound t y hy) (norm_exp_two_pi_I_mul_le x η t hy) (norm_nonneg _)
    (div_nonneg hC0 (by positivity))

/-- **One-dimensional Fourier horizontal contour shift (entire form).** If `g : ℂ → ℂ` is entire
and satisfies `‖g (t + y * I)‖ ≤ C / (1 + t ^ 2)` uniformly for `t : ℝ` and `y ∈ [[0, η]]`, then
shifting the contour in `∫ t, g(t) * exp(2πi x t)` from `ℝ` to `ℝ + η * I` preserves the
integral. -/
theorem integral_mul_exp_shift_im {g : ℂ → ℂ} {x η C : ℝ}
    (hg : Differentiable ℂ g)
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 η, ‖g ((t : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + t ^ 2)) :
    ∫ t : ℝ, g (t : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (t : ℂ)) =
      ∫ t : ℝ, g ((t : ℂ) + (η : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * (x : ℂ) * ((t : ℂ) + (η : ℂ) * I)) :=
  integral_mul_exp_shift_im_of_differentiableOn hg.differentiableOn hbound

end OneDim

section MultiDim

private lemma integral_pi_shift_im_single {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {η : Fin d → ℝ} {B : (Fin d → ℝ) → ℝ} (hf : Differentiable ℂ f) (hB : Integrable B)
    (hbound : ∀ (t y : Fin d → ℝ), (∀ j, y j ∈ Set.uIcc 0 (η j)) →
      ‖f (fun j ↦ (t j : ℂ) + (y j : ℂ) * I)‖ ≤ B t)
    (hslice : ∀ (i : Fin d) (t : Fin d → ℝ), ∃ C : ℝ, ∀ s : ℝ,
      B (Function.update t i s) ≤ C / (1 + s ^ 2))
    (i : Fin d) {y : Fin d → ℝ} (hy : ∀ j, y j ∈ Set.uIcc 0 (η j)) (hyi : y i = 0) :
    ∫ t : Fin d → ℝ, f (fun j ↦ (t j : ℂ) + (y j : ℂ) * I) =
      ∫ t : Fin d → ℝ, f (fun j ↦ (t j : ℂ) + (Function.update y i (η i) j : ℂ) * I) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hy' : ∀ j, Function.update y i (η i) j ∈ Set.uIcc 0 (η j) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using hy j
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
    let insR (s : ℝ) (t' : Fin m → ℝ) : Fin (m + 1) → ℝ := i.insertNth (α := fun _ ↦ ℝ) s t'
    have hFub : ∀ (w : Fin (m + 1) → ℝ), (∀ j, w j ∈ Set.uIcc 0 (η j)) →
        (∫ t : Fin (m + 1) → ℝ, f (fun j ↦ (t j : ℂ) + (w j : ℂ) * I)) =
          ∫ t' : Fin m → ℝ, ∫ s : ℝ, f (fun j ↦ (insR s t' j : ℂ) + (w j : ℂ) * I) := by
      intro w hw
      have hint : Integrable fun t : Fin (m + 1) → ℝ ↦ f (fun j ↦ (t j : ℂ) + (w j : ℂ) * I) :=
        hB.mono' (hf.continuous.comp (continuous_pi fun j ↦
          (continuous_ofReal.comp (continuous_apply j)).add continuous_const)).aestronglyMeasurable
          (.of_forall fun t ↦ hbound t w hw)
      rw [← hmp.integral_comp']
      have hprod : Integrable
          (fun p : ℝ × (Fin m → ℝ) ↦ f (fun j ↦ (insR p.1 p.2 j : ℂ) + (w j : ℂ) * I))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        simpa [insR, Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply] using
          (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint
      exact MeasureTheory.integral_prod_symm _ hprod
    rw [hFub y hy, hFub (Function.update y i (η i)) hy']
    refine integral_congr_ae (.of_forall fun t' ↦ ?_)
    let g₁ : ℂ → ℂ := fun z ↦
      f (i.insertNth (α := fun _ ↦ ℂ) z (fun k : Fin m ↦ (t' k : ℂ) + (y (i.succAbove k) : ℂ) * I))
    have hg₁ : Differentiable ℂ g₁ := hf.comp (differentiable_pi.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp)
    obtain ⟨C, hC⟩ := hslice i (insR 0 t')
    have heval : ∀ (s u : ℝ),
        i.insertNth (α := fun _ ↦ ℂ) ((s : ℂ) + (u : ℂ) * I)
          (fun k : Fin m ↦ (t' k : ℂ) + (y (i.succAbove k) : ℂ) * I) =
        fun j ↦ (insR s t' j : ℂ) + (Function.update y i u j : ℂ) * I := fun s u ↦ funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [insR]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [insR]
    have hupd_t : ∀ s : ℝ, Function.update (insR 0 t') i s = insR s t' := fun s ↦ funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [insR]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [insR]
    have hy0 : Function.update y i 0 = y := by rw [← hyi, Function.update_eq_self]
    have h1d := integral_shift_im_of_differentiableOn (f := g₁) (η := η i) (C := C)
      hg₁.differentiableOn fun s u hu ↦ by
        have hwu : ∀ j, Function.update y i u j ∈ Set.uIcc 0 (η j) := fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa using hu
          · simpa [Function.update_of_ne hj] using hy j
        have hge : g₁ ((s : ℂ) + (u : ℂ) * I) =
            f (fun j ↦ (insR s t' j : ℂ) + (Function.update y i u j : ℂ) * I) := by
          simp [g₁, heval]
        rw [hge]
        exact ((hbound (insR s t') (Function.update y i u) hwu).trans_eq
          (congrArg B (hupd_t s).symm)).trans (hC s)
    have h0eq : ∀ s : ℝ, f (fun j ↦ (insR s t' j : ℂ) + (y j : ℂ) * I) = g₁ (s : ℂ) := fun s ↦ by
      have h := heval s 0; simp only [ofReal_zero, zero_mul, add_zero, hy0] at h; simp [g₁, h]
    simpa [h0eq, g₁, heval] using h1d

/-- **Multidimensional horizontal contour shift (general dominated form).** If `f : (Fin d → ℂ) → ℂ`
is entire and uniformly dominated on `ℝ^d + i ∏ [0, η_j]` by an integrable function `B` whose
coordinate slices decay as `O((1 + s^2)⁻¹)`, then shifting `ℝ^d` to `ℝ^d + i η` preserves the
integral. -/
theorem integral_pi_shift_im {d : ℕ} {f : (Fin d → ℂ) → ℂ} {η : Fin d → ℝ}
    {B : (Fin d → ℝ) → ℝ} (hf : Differentiable ℂ f) (hB : Integrable B)
    (hbound : ∀ (t y : Fin d → ℝ), (∀ j, y j ∈ Set.uIcc 0 (η j)) →
      ‖f (fun j ↦ (t j : ℂ) + (y j : ℂ) * I)‖ ≤ B t)
    (hslice : ∀ (i : Fin d) (t : Fin d → ℝ), ∃ C : ℝ, ∀ s : ℝ,
      B (Function.update t i s) ≤ C / (1 + s ^ 2)) :
    ∫ t : Fin d → ℝ, f (fun j ↦ (t j : ℂ)) =
      ∫ t : Fin d → ℝ, f (fun j ↦ (t j : ℂ) + (η j : ℂ) * I) := by
  let yk : ℕ → Fin d → ℝ := fun k j ↦ if (j : ℕ) < k then η j else 0
  have hyk_mem : ∀ k j, yk k j ∈ Set.uIcc 0 (η j) := fun k j ↦ by
    dsimp [yk]; split_ifs <;> [exact right_mem_uIcc; exact left_mem_uIcc]
  have hstep : ∀ k ≤ d,
      ∫ t : Fin d → ℝ, f (fun j ↦ (t j : ℂ)) =
        ∫ t : Fin d → ℝ, f (fun j ↦ (t j : ℂ) + (yk k j : ℂ) * I) := fun k hk ↦ by
    induction k with
    | zero => simp [yk]
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      let i : Fin d := ⟨k, hk⟩
      have hupd : Function.update (yk k) i (η i) = yk (k + 1) := funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [yk, i]
        · rw [Function.update_of_ne hj]
          have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          dsimp [yk]; by_cases hlt : (j : ℕ) < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · simp [hlt, show ¬ (j : ℕ) < k + 1 by omega]
      rw [← hupd]
      exact integral_pi_shift_im_single hf hB hbound hslice i (hyk_mem k) (by simp [yk, i])
  have hyd : yk d = η := funext fun j ↦ by simp [yk, j.isLt]
  simpa [hyd] using hstep d le_rfl

private lemma norm_exp_two_pi_I_sum_mul_le {d : ℕ} (x η t : Fin d → ℝ) {y : Fin d → ℝ}
    (hy : ∀ j, y j ∈ Set.uIcc 0 (η j)) :
    ‖Complex.exp (2 * Real.pi * I * ∑ j : Fin d, (x j : ℂ) * ((t j : ℂ) + (y j : ℂ) * I))‖ ≤
      Real.exp (2 * Real.pi * ∑ j : Fin d, |x j| * |η j|) := by
  rw [Finset.mul_sum, Complex.exp_sum, norm_prod, Finset.mul_sum, Real.exp_sum]
  gcongr with j _
  simpa [mul_assoc] using norm_exp_two_pi_I_mul_le (x j) (η j) (t j) (hy j)

private lemma integral_pi_mul_exp_shift_im_of_dom {d : ℕ} {g : (Fin d → ℂ) → ℂ}
    {x η : Fin d → ℝ} {B : (Fin d → ℝ) → ℝ} (hg : Differentiable ℂ g) (hB : Integrable B)
    (hB0 : ∀ t, 0 ≤ B t)
    (hbound : ∀ (t y : Fin d → ℝ), (∀ j, y j ∈ Set.uIcc 0 (η j)) →
      ‖g (fun j ↦ (t j : ℂ) + (y j : ℂ) * I)‖ ≤ B t)
    (hslice : ∀ (i : Fin d) (t : Fin d → ℝ), ∃ C : ℝ, ∀ s : ℝ,
      B (Function.update t i s) ≤ C / (1 + s ^ 2)) :
    ∫ t : Fin d → ℝ, g (fun j ↦ (t j : ℂ)) *
        Complex.exp (2 * Real.pi * I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ)) =
      ∫ t : Fin d → ℝ, g (fun j ↦ (t j : ℂ) + (η j : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * ∑ j : Fin d, (x j : ℂ) * ((t j : ℂ) + (η j : ℂ) * I)) := by
  let M : ℝ := Real.exp (2 * Real.pi * ∑ j : Fin d, |x j| * |η j|)
  have hf : Differentiable ℂ fun z : Fin d → ℂ ↦
      g z * Complex.exp (2 * Real.pi * I * ∑ j : Fin d, (x j : ℂ) * z j) :=
    hg.mul (Differentiable.cexp ((differentiable_const _).mul
      (Differentiable.fun_sum fun j _ ↦ (differentiable_const _).mul (differentiable_apply j))))
  refine integral_pi_shift_im (η := η) (B := fun t ↦ M * B t) hf (hB.const_mul M)
    (fun t y hy ↦ ?_) (fun i t ↦ ?_)
  · rw [norm_mul, mul_comm M]
    exact mul_le_mul (hbound t y hy) (norm_exp_two_pi_I_sum_mul_le x η t hy)
      (norm_nonneg _) (hB0 t)
  · obtain ⟨C, hC⟩ := hslice i t
    exact ⟨M * C, fun s ↦ (mul_le_mul_of_nonneg_left (hC s) (Real.exp_nonneg _)).trans_eq (by ring)⟩

/-- **Multidimensional Fourier horizontal contour shift (product-decay form).** For entire
`g : (Fin d → ℂ) → ℂ` with `‖g (t + y * I)‖ ≤ C * ∏ j, (1 + (t j) ^ 2)⁻¹` on `ℝ^d + i ∏ [0, η_j]`,
shifting the contour in `∫ t, g(t) * exp(2πi ∑ j, x_j t_j)` to `ℝ^d + i η` preserves the
integral. -/
theorem integral_pi_mul_exp_shift_im {d : ℕ} {g : (Fin d → ℂ) → ℂ} {x η : Fin d → ℝ} {C : ℝ}
    (hg : Differentiable ℂ g)
    (hbound : ∀ (t y : Fin d → ℝ), (∀ j, y j ∈ Set.uIcc 0 (η j)) →
      ‖g (fun j ↦ (t j : ℂ) + (y j : ℂ) * I)‖ ≤ C * ∏ j : Fin d, (1 + (t j) ^ 2)⁻¹) :
    ∫ t : Fin d → ℝ, g (fun j ↦ (t j : ℂ)) *
        Complex.exp (2 * Real.pi * I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ)) =
      ∫ t : Fin d → ℝ, g (fun j ↦ (t j : ℂ) + (η j : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * ∑ j : Fin d, (x j : ℂ) * ((t j : ℂ) + (η j : ℂ) * I)) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hbound 0 0 fun _ ↦ left_mem_uIcc)
  refine integral_pi_mul_exp_shift_im_of_dom hg
    ((Integrable.fin_nat_prod fun (_ : Fin d) ↦ integrable_inv_one_add_sq).const_mul C)
    (fun _ ↦ mul_nonneg hC0 (Finset.prod_nonneg fun _ _ ↦ by positivity)) hbound fun i t ↦ ?_
  refine ⟨C * ∏ j ∈ Finset.univ.erase i, (1 + (t j) ^ 2)⁻¹, fun s ↦ ?_⟩
  have hprod : (∏ j : Fin d, (1 + (Function.update t i s j) ^ 2)⁻¹) =
      (1 + s ^ 2)⁻¹ * ∏ j ∈ Finset.univ.erase i, (1 + (t j) ^ 2)⁻¹ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, div_eq_mul_inv]; ring_nf; exact le_rfl

/-- **Multidimensional Fourier horizontal contour shift (polynomial-decay form).** For entire
`g : (Fin d → ℂ) → ℂ` with `‖g (t + y * I)‖ ≤ C / (1 + ∑ j, |t j|) ^ (d + 2)` on
`ℝ^d + i ∏ [0, η_j]`, shifting the contour in `∫ t, g(t) * exp(2πi ∑ j, x_j t_j)` to `ℝ^d + i η`
preserves the integral. -/
theorem integral_pi_mul_exp_shift_im_of_sum_abs_bound {d : ℕ} {g : (Fin d → ℂ) → ℂ}
    {x η : Fin d → ℝ} {C : ℝ} (hg : Differentiable ℂ g)
    (hbound : ∀ (t y : Fin d → ℝ), (∀ j, y j ∈ Set.uIcc 0 (η j)) →
      ‖g (fun j ↦ (t j : ℂ) + (y j : ℂ) * I)‖ ≤ C / (1 + ∑ j : Fin d, |t j|) ^ (d + 2)) :
    ∫ t : Fin d → ℝ, g (fun j ↦ (t j : ℂ)) *
        Complex.exp (2 * Real.pi * I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ)) =
      ∫ t : Fin d → ℝ, g (fun j ↦ (t j : ℂ) + (η j : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * ∑ j : Fin d, (x j : ℂ) * ((t j : ℂ) + (η j : ℂ) * I)) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hbound 0 0 fun _ ↦ left_mem_uIcc)
  let B : (Fin d → ℝ) → ℝ := fun t ↦ C / (1 + ∑ j : Fin d, |t j|) ^ (d + 2)
  have hS0 : ∀ t : Fin d → ℝ, 0 ≤ ∑ j : Fin d, |t j| :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB0 : ∀ t, 0 ≤ B t := fun t ↦ div_nonneg hC0 (pow_nonneg (by linarith [hS0 t]) _)
  have hB : Integrable B := by
    have hr : (Module.finrank ℝ (Fin d → ℝ) : ℝ) < (d + 2 : ℝ) := by
      rw [Module.finrank_fin_fun]; linarith
    have hcont : Continuous B :=
      continuous_const.div ((continuous_const.add (by fun_prop)).pow (d + 2)) fun t ↦
        pow_ne_zero _ (by linarith [hS0 t])
    refine ((integrable_one_add_norm hr).const_mul C).mono' hcont.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    have hnorm_le : ‖t‖ ≤ ∑ j : Fin d, |t j| :=
      (pi_norm_le_iff_of_nonneg (hS0 t)).mpr fun j ↦ by
        simpa [Real.norm_eq_abs] using Finset.single_le_sum (f := fun k : Fin d ↦ |t k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hBeq : B t = C * ((1 + ∑ j : Fin d, |t j|) ^ (d + 2))⁻¹ := by simp [B, div_eq_mul_inv]
    rw [Real.norm_of_nonneg (hB0 t), Real.rpow_neg (by positivity),
      show (d + 2 : ℝ) = ((d + 2 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, hBeq]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by gcongr)) hC0
  refine integral_pi_mul_exp_shift_im_of_dom hg hB hB0 hbound fun i t ↦ ⟨C, fun s ↦ ?_⟩
  have hsum : |s| ≤ ∑ j : Fin d, |Function.update t i s j| := by
    simpa using Finset.single_le_sum (f := fun j : Fin d ↦ |Function.update t i s j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hbase : 1 + s ^ 2 ≤ (1 + ∑ j : Fin d, |Function.update t i s j|) ^ (d + 2) :=
    (show 1 + s ^ 2 ≤ (1 + |s|) ^ 2 by nlinarith [abs_nonneg s, sq_abs s]).trans
      ((by gcongr : (1 + |s|) ^ 2 ≤ (1 + ∑ j : Fin d, |Function.update t i s j|) ^ 2).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg s]) (by omega)))
  exact div_le_div_of_nonneg_left hC0 (by positivity) hbase

end MultiDim

section Witnesses

private lemma norm_exp_neg_sq_add_mul_I_le (t η : ℝ) {y : ℝ} (hy : y ∈ Set.uIcc 0 η) :
    ‖Complex.exp (-(((t : ℂ) + (y : ℂ) * I) ^ 2))‖ ≤ Real.exp (η ^ 2) * (1 + t ^ 2)⁻¹ := by
  rw [Complex.norm_exp]
  have hre : (-(((t : ℂ) + (y : ℂ) * I) ^ 2)).re = y ^ 2 - t ^ 2 := by
    simp [sq, mul_add, add_mul]; ring
  have hy_sq : y ^ 2 ≤ η ^ 2 := by
    rcases Set.mem_uIcc.mp hy with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> nlinarith
  have htsq : Real.exp (-(t ^ 2)) ≤ (1 + t ^ 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t ^ 2)])
  rw [hre, sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr hy_sq) htsq (by positivity) (by positivity)

/-- Non-vacuity witness for `Complex.integral_mul_exp_shift_im`: the 1D Gaussian `z ↦ exp(-z^2)`
satisfies the horizontal contour-shift identity for every `x η : ℝ`. -/
theorem integral_gaussian_mul_exp_shift_im (x η : ℝ) :
    ∫ t : ℝ, Complex.exp (-((t : ℂ) ^ 2)) *
        Complex.exp (2 * Real.pi * I * (x : ℂ) * (t : ℂ)) =
      ∫ t : ℝ, Complex.exp (-(((t : ℂ) + (η : ℂ) * I) ^ 2)) *
        Complex.exp (2 * Real.pi * I * (x : ℂ) * ((t : ℂ) + (η : ℂ) * I)) :=
  integral_mul_exp_shift_im (g := fun z ↦ Complex.exp (-(z ^ 2))) (C := Real.exp (η ^ 2))
    (Differentiable.cexp (differentiable_pow 2).neg) fun t y hy ↦ by
      simpa [div_eq_mul_inv] using norm_exp_neg_sq_add_mul_I_le t η hy

/-- Non-vacuity witness for `Complex.integral_pi_mul_exp_shift_im`: the multidimensional Gaussian
`z ↦ exp(-∑ j, (z j)^2)` satisfies the contour-shift identity for all `d` and `x η : Fin d → ℝ`. -/
theorem integral_pi_gaussian_mul_exp_shift_im {d : ℕ} (x η : Fin d → ℝ) :
    ∫ t : Fin d → ℝ, Complex.exp (-∑ j : Fin d, (t j : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ)) =
      ∫ t : Fin d → ℝ, Complex.exp (-∑ j : Fin d, ((t j : ℂ) + (η j : ℂ) * I) ^ 2) *
        Complex.exp (2 * Real.pi * I * ∑ j : Fin d, (x j : ℂ) * ((t j : ℂ) + (η j : ℂ) * I)) := by
  refine integral_pi_mul_exp_shift_im (g := fun z : Fin d → ℂ ↦ Complex.exp (-∑ j, (z j) ^ 2))
    (C := Real.exp (∑ j : Fin d, (η j) ^ 2))
    (Differentiable.cexp (Differentiable.neg
      (Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).pow 2))) fun t y hy ↦ ?_
  rw [← Finset.sum_neg_distrib, Complex.exp_sum, norm_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
  gcongr with j _
  exact norm_exp_neg_sq_add_mul_I_le (t j) (η j) (hy j)

end Witnesses

end Complex

/-! ### Continuous Linear Section for Coordinate Multiplication on Schwartz Space -/

namespace SchwartzMap

section CoordSection

private def unitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def outerQuot (t : ℝ) : ℝ := (1 - unitBump t) / t

private lemma contDiff_outerQuot : ContDiff ℝ ∞ outerQuot := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : |t| < 1
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (by
      simpa [Metric.mem_ball, dist_zero_right] using ht : t ∈ Metric.ball (0 : ℝ) 1)] with s hs
    simp [outerQuot, unitBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)]
  · exact (contDiffAt_const.sub unitBump.contDiff.contDiffAt).div contDiffAt_id
      (fun h0 ↦ by subst h0; simp at ht)

private lemma hasTemperateGrowth_outerQuot : outerQuot.HasTemperateGrowth := by
  refine ⟨contDiff_outerQuot, fun n ↦ ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-3 : ℝ) 3)
    (contDiff_outerQuot.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousOn
  refine ⟨0, max M (Nat.factorial n : ℝ), fun t ↦ ?_⟩
  simp only [pow_zero, mul_one]
  by_cases ht : |t| ≤ 3
  · exact (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm |>.trans
      (hM t (abs_le.mp ht))).trans (le_max_left _ _)
  · push Not at ht
    have hs_open : IsOpen {s : ℝ | 2 < |s|} := isOpen_lt continuous_const continuous_abs
    have ht_mem : t ∈ {s : ℝ | 2 < |s|} := by change 2 < |t|; linarith
    have hev : outerQuot =ᶠ[𝓝 t] fun s : ℝ ↦ 1 / s := by
      filter_upwards [hs_open.mem_nhds ht_mem] with s hs
      simp [outerQuot, unitBump.zero_of_le_dist (by simpa [dist_zero_right, unitBump] using hs.le)]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hev.iteratedDeriv_eq n,
      ← iteratedDerivWithin_of_isOpen hs_open ht_mem, iteratedDerivWithin_one_div n hs_open ht_mem]
    refine (le_trans ?_ (le_max_right M _))
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Nat.cast_nonneg _), norm_zpow, Real.norm_eq_abs]
    have hz : |t| ^ (-1 - (n : ℤ)) ≤ 1 := by
      rw [show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.factorial n)]

private def coordScaleCLM {d : ℕ} (j : Fin d) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ _ +
    (s - 1) • ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single j (1 : ℝ)))

private lemma coordScaleCLM_apply {d : ℕ} (j : Fin d) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordScaleCLM j s x = x + (s - 1) • (x j • EuclideanSpace.single j (1 : ℝ)) := by
  simp [coordScaleCLM]

private lemma coordScaleCLM_apply_coord {d : ℕ} (j : Fin d) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordScaleCLM j s x i = if i = j then s * x j else x i := by
  rw [coordScaleCLM_apply]
  by_cases hi : i = j
  · subst hi; simp; ring
  · simp [hi]

private lemma norm_coordScaleCLM_le_one {d : ℕ} (j : Fin d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖coordScaleCLM j s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [coordScaleCLM_apply_coord]
    split_ifs with hi
    · subst hi; rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    · exact le_rfl

private lemma norm_le_norm_coordScaleCLM_add_two {d : ℕ} (j : Fin d) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {x : EuclideanSpace ℝ (Fin d)} (hx : |x j| ≤ 2) :
    ‖x‖ ≤ ‖coordScaleCLM j s x‖ + 2 := by
  have hdiff : x - coordScaleCLM j s x = ((1 - s) * x j) • EuclideanSpace.single j (1 : ℝ) := by
    rw [coordScaleCLM_apply, sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul, smul_smul]
    congr 1; ring
  have hnd : ‖x - coordScaleCLM j s x‖ ≤ 2 := by
    rw [hdiff, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg (x j)]
  linarith [norm_le_insert' x (coordScaleCLM j s x)]

private lemma continuous_iteratedFDeriv_coordScaleCLM {d : ℕ} (j : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun s : ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ φ (coordScaleCLM j s y)) x := by
  have heq : (fun s : ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ φ (coordScaleCLM j s y)) x) =
      fun s : ℝ ↦ (iteratedFDeriv ℝ k φ (coordScaleCLM j s x)).compContinuousLinearMap
        (fun _ ↦ coordScaleCLM j s) := funext fun s ↦
    (coordScaleCLM j s).iteratedFDeriv_comp_right (φ.smooth ⊤) x (by exact_mod_cast le_top)
  rw [heq]
  have hL : Continuous fun s : ℝ ↦ coordScaleCLM j s :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hM : Continuous fun s : ℝ ↦ iteratedFDeriv ℝ k φ (coordScaleCLM j s x) :=
    ((φ.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (hL.clm_apply continuous_const)
  exact ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))
    ℂ).cont.comp (continuous_pi fun _ ↦ hL)).clm_apply hM

private lemma iteratedFDeriv_hadamardAvg {d : ℕ} (j : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ s in (0 : ℝ)..1, φ (coordScaleCLM j s x)) =
      fun x ↦ ∫ s in (0 : ℝ)..1, iteratedFDeriv ℝ n (fun y ↦ φ (coordScaleCLM j s y)) x := by
  refine TauCeti.iteratedFDeriv_intervalIntegral (N := n)
    (.of_forall fun s ↦ (φ.smooth ⊤).comp (coordScaleCLM j s).contDiff |>.of_le (by simp))
    (fun k _ x ↦ (continuous_iteratedFDeriv_coordScaleCLM j φ k x).aestronglyMeasurable)
    (bound := fun k _ ↦ SchwartzMap.seminorm ℂ 0 k φ)
    (fun _ _ ↦ intervalIntegrable_const) (fun k _ ↦ ?_) le_rfl
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs x
  rw [Set.uIoc_of_le zero_le_one] at hs
  calc ‖iteratedFDeriv ℝ k (fun y ↦ φ (coordScaleCLM j s y)) x‖
      ≤ ‖iteratedFDeriv ℝ k φ (coordScaleCLM j s x)‖ * ‖coordScaleCLM j s‖ ^ k :=
        (coordScaleCLM j s).norm_iteratedFDeriv_comp_right_le (φ.smooth ⊤) x
          (by exact_mod_cast le_top)
    _ ≤ ‖iteratedFDeriv ℝ k φ (coordScaleCLM j s x)‖ * 1 := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) (norm_coordScaleCLM_le_one j hs.1.le hs.2)
    _ ≤ SchwartzMap.seminorm ℂ 0 k φ := by simpa using φ.le_seminorm ℂ 0 k (coordScaleCLM j s x)

private lemma contDiff_hadamardAvg {d : ℕ} (j : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ s in (0 : ℝ)..1, φ (coordScaleCLM j s x)) :=
  ((φ.smooth ⊤).comp (by
    have h2 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (p.2 - 1) • ((p.1 j) • EuclideanSpace.single j (1 : ℝ))) :=
      (contDiff_snd.sub contDiff_const).smul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst).smul contDiff_const)
    simpa [coordScaleCLM_apply] using contDiff_fst.add h2)).parametric_intervalIntegral

private lemma pow_add_two_le (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    (a + 2) ^ k ≤ 2 ^ k * (a ^ k + 2 ^ k) := by
  have hmax : a + 2 ≤ 2 * max a 2 := by linarith [le_max_left a 2, le_max_right a 2]
  calc (a + 2) ^ k ≤ (2 * max a 2) ^ k := by gcongr
    _ = 2 ^ k * (max a 2) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (a ^ k + 2 ^ k) := by
        gcongr; rcases le_total a 2 with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg ha k]
        · rw [max_eq_left h]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2) k]

private lemma exists_bound_iteratedFDeriv_unitBump_comp {d : ℕ} (j : Fin d) (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ i (fun y : EuclideanSpace ℝ (Fin d) ↦ unitBump (y j)) x‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-2 : ℝ) 2)
    (unitBump.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  have hproj : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  have hle1 : ‖iteratedFDeriv ℝ i (fun y : EuclideanSpace ℝ (Fin d) ↦ unitBump (y j)) x‖ ≤
      ‖iteratedFDeriv ℝ i unitBump (x j)‖ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).norm_iteratedFDeriv_comp_right_le
      unitBump.contDiff x (by exact_mod_cast le_top)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hproj))
  by_cases hx : |x j| ≤ 2
  · exact hle1.trans ((le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm |>.trans
      (hB (x j) (abs_le.mp hx))).trans (le_max_left _ _))
  · push Not at hx
    have hev : (unitBump : ℝ → ℝ) =ᶠ[𝓝 (x j)] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with t ht
      exact unitBump.zero_of_le_dist (by simpa [dist_zero_right, unitBump] using ht.le)
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero] at hle1
    exact hle1.trans (le_max_right _ _)

private def cutoffHadamardCLM {d : ℕ} (j : Fin d) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  mkCLM (fun φ x ↦ unitBump (x j) • ∫ s in (0 : ℝ)..1, φ (coordScaleCLM j s x))
    (fun φ₁ φ₂ x ↦ by
      have hint : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
          IntervalIntegrable (fun s : ℝ ↦ ψ (coordScaleCLM j s x)) volume 0 1 := fun ψ ↦
        (ψ.continuous.comp ((continuous_const.add
          ((continuous_id.sub continuous_const).smul continuous_const)).clm_apply
          continuous_const)).intervalIntegrable 0 1
      simp only [add_apply, intervalIntegral.integral_add (hint φ₁) (hint φ₂), smul_add])
    (fun c φ x ↦ by simp only [smul_apply, intervalIntegral.integral_smul]; rw [smul_comm]; rfl)
    (fun φ ↦ (unitBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).smul
      (contDiff_hadamardAvg j φ))
    (fun ⟨k, n⟩ ↦ by
      choose B hB0 hB using exists_bound_iteratedFDeriv_unitBump_comp (d := d) j
      let S : Finset (ℕ × ℕ) :=
        (Finset.range (n + 1)).biUnion fun i ↦ {(k, n - i), (0, n - i)}
      let C : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i * (2 ^ k * (1 + 2 ^ k))
      refine ⟨S, C, Finset.sum_nonneg fun i _ ↦ by have := hB0 i; positivity, fun φ x ↦ ?_⟩
      by_cases hx : |x j| ≤ 2
      · have hg_smooth : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin d) ↦ unitBump (y j) :=
          unitBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
        refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hg_smooth
          (contDiff_hadamardAvg j φ) x (by exact_mod_cast le_top)) (by positivity)).trans ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hsup : ∀ r ∈ ({k, 0} : Finset ℕ), SchwartzMap.seminorm ℂ r (n - i) φ ≤
            S.sup (schwartzSeminormFamily ℂ _ _) φ := fun r hr ↦ by
          have hmem : (r, n - i) ∈ S := Finset.mem_biUnion.mpr ⟨i, hi, by
            rcases Finset.mem_insert.mp hr with rfl | hr0
            · simp
            · rw [Finset.mem_singleton.mp hr0]; simp⟩
          simpa [schwartzSeminormFamily_apply] using
            Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ
              (EuclideanSpace ℝ (Fin d)) ℂ) hmem) φ
        have hH_le : ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i)
            (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ s in (0 : ℝ)..1, φ (coordScaleCLM j s y)) x‖ ≤
            2 ^ k * (1 + 2 ^ k) * S.sup (schwartzSeminormFamily ℂ _ _) φ := by
          rw [iteratedFDeriv_hadamardAvg j φ (n - i),
            ← norm_smul_of_nonneg (pow_nonneg (norm_nonneg x) k), ← intervalIntegral.integral_smul]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := 2 ^ k * (1 + 2 ^ k) * S.sup (schwartzSeminormFamily ℂ _ _) φ)
            fun s hs ↦ ?_).trans_eq (by simp)
          rw [Set.uIoc_of_le zero_le_one] at hs
          rw [norm_smul_of_nonneg (pow_nonneg (norm_nonneg x) k)]
          have hxd : ‖x‖ ^ k ≤ 2 ^ k * (‖coordScaleCLM j s x‖ ^ k + 2 ^ k) :=
            (pow_le_pow_left₀ (norm_nonneg _)
              (norm_le_norm_coordScaleCLM_add_two j hs.1.le hs.2 hx) k).trans
              (pow_add_two_le _ (norm_nonneg _) k)
          have hd : ‖iteratedFDeriv ℝ (n - i) (fun y ↦ φ (coordScaleCLM j s y)) x‖ ≤
              ‖iteratedFDeriv ℝ (n - i) φ (coordScaleCLM j s x)‖ :=
            ((coordScaleCLM j s).norm_iteratedFDeriv_comp_right_le (φ.smooth ⊤) x
              (WithTop.coe_le_coe.mpr le_top)).trans
              (mul_le_of_le_one_right (norm_nonneg _)
                (pow_le_one₀ (norm_nonneg _) (norm_coordScaleCLM_le_one j hs.1.le hs.2)))
          have hk_sup := hsup k (by simp); have h0_sup := hsup 0 (by simp)
          calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (fun y ↦ φ (coordScaleCLM j s y)) x‖
              ≤ 2 ^ k * (‖coordScaleCLM j s x‖ ^ k *
                  ‖iteratedFDeriv ℝ (n - i) φ (coordScaleCLM j s x)‖ +
                  2 ^ k * ‖iteratedFDeriv ℝ (n - i) φ (coordScaleCLM j s x)‖) := by
                have := mul_le_mul hxd hd (norm_nonneg _) (by positivity); linarith
            _ ≤ 2 ^ k * (SchwartzMap.seminorm ℂ k (n - i) φ +
                  2 ^ k * SchwartzMap.seminorm ℂ 0 (n - i) φ) := by
                gcongr
                · exact φ.le_seminorm ℂ k (n - i) (coordScaleCLM j s x)
                · simpa using φ.le_seminorm ℂ 0 (n - i) (coordScaleCLM j s x)
            _ ≤ 2 ^ k * (S.sup (schwartzSeminormFamily ℂ _ _) φ +
                  2 ^ k * S.sup (schwartzSeminormFamily ℂ _ _) φ) := by gcongr
            _ = 2 ^ k * (1 + 2 ^ k) * S.sup (schwartzSeminormFamily ℂ _ _) φ := by ring
        have hBi := hB i x; have hB0i := hB0 i
        calc ‖x‖ ^ k * ((n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun y : EuclideanSpace ℝ (Fin d) ↦ unitBump (y j)) x‖ *
              ‖iteratedFDeriv ℝ (n - i) (fun y : EuclideanSpace ℝ (Fin d) ↦
                ∫ s in (0 : ℝ)..1, φ (coordScaleCLM j s y)) x‖)
            = (n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun y : EuclideanSpace ℝ (Fin d) ↦ unitBump (y j)) x‖ *
                (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (fun y : EuclideanSpace ℝ (Fin d) ↦
                  ∫ s in (0 : ℝ)..1, φ (coordScaleCLM j s y)) x‖) := by ring
          _ ≤ (n.choose i : ℝ) * B i *
                (2 ^ k * (1 + 2 ^ k) * S.sup (schwartzSeminormFamily ℂ _ _) φ) := by gcongr
          _ = (n.choose i : ℝ) * B i * (2 ^ k * (1 + 2 ^ k)) *
                S.sup (schwartzSeminormFamily ℂ _ _) φ := by ring
      · push Not at hx
        have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦
            unitBump (y j) • ∫ s in (0 : ℝ)..1, φ (coordScaleCLM j s y)) =ᶠ[𝓝 x] 0 := by
          have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | 2 < |y j|} :=
            isOpen_lt continuous_const
              (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
          filter_upwards [hopen.mem_nhds hx] with y hy
          simp [unitBump.zero_of_le_dist (by simpa [dist_zero_right, unitBump] using hy.le)]
        rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
          norm_zero, mul_zero]
        exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ by have := hB0 i; positivity)
          (apply_nonneg _ _))

private lemma hasTemperateGrowth_coord_ofReal {d : ℕ} (j : Fin d) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ)).HasTemperateGrowth := by
  change (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) j :
    EuclideanSpace ℝ (Fin d) → ℂ).HasTemperateGrowth
  exact ContinuousLinearMap.hasTemperateGrowth _

/-- **Continuous linear section for coordinate multiplication on Schwartz space.** There exists a
continuous `ℂ`-linear map `Q` on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` that is a left inverse to
multiplication by the `j`-th coordinate `x ↦ (x j : ℂ)`. -/
theorem exists_leftInverse_smulLeftCLM_coord {d : ℕ} (j : Fin d) :
    ∃ Q : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        Q (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ)) φ) = φ := by
  let m : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (outerQuot (x j) : ℂ)
  have hm : m.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (hasTemperateGrowth_outerQuot.comp (EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth)
  refine ⟨cutoffHadamardCLM j ∘L LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
      (EuclideanSpace.single j (1 : ℝ)) + SchwartzMap.smulLeftCLM ℂ m, fun φ ↦ ?_⟩
  let xj : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (x j : ℂ)
  have hxj : xj.HasTemperateGrowth := hasTemperateGrowth_coord_ofReal j
  set ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.smulLeftCLM ℂ xj φ
  ext x
  have happ : (cutoffHadamardCLM j (∂_{EuclideanSpace.single j (1 : ℝ)} ψ)) x =
      unitBump (x j) • ∫ s in (0 : ℝ)..1,
        ∂_{EuclideanSpace.single j (1 : ℝ)} ψ (coordScaleCLM j s x) := rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply, happ,
    SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, m]
  have hhad : ∫ s in (0 : ℝ)..1, ∂_{EuclideanSpace.single j (1 : ℝ)} ψ (coordScaleCLM j s x) =
      φ x := by
    by_cases hx0 : x j = 0
    · have hL : ∀ s : ℝ, coordScaleCLM j s x = x := fun s ↦ by
        rw [coordScaleCLM_apply, hx0, zero_smul, smul_zero, add_zero]
      have hxjd : (fun y : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ xj y (EuclideanSpace.single j (1 : ℝ))) = fun _ ↦ 1 := funext fun y ↦ by
        change fderiv ℝ (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) j) y _ = 1
        rw [ContinuousLinearMap.fderiv]; simp
      have hderiv : ∂_{EuclideanSpace.single j (1 : ℝ)} ψ x = φ x := by
        have h0 := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ f x)
          (SchwartzMap.lineDerivOp_smulLeftCLM φ hxj (EuclideanSpace.single j (1 : ℝ)))
        rw [hxjd] at h0
        simpa [SchwartzMap.smulLeftCLM_apply_apply hxj,
          SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.const (1 : ℂ)),
          xj, hx0] using h0
      simp [hL, hderiv]
    · have hchain : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ψ (coordScaleCLM j u x))
          ((x j : ℂ) * ∂_{EuclideanSpace.single j (1 : ℝ)} ψ (coordScaleCLM j s x)) s := fun s ↦ by
        have hpath : HasDerivAt (fun u : ℝ ↦ coordScaleCLM j u x)
            (x j • EuclideanSpace.single j (1 : ℝ)) s := by
          rw [show (fun u : ℝ ↦ coordScaleCLM j u x) =
              fun u : ℝ ↦ x + (u - 1) • (x j • EuclideanSpace.single j (1 : ℝ)) from
            funext fun u ↦ coordScaleCLM_apply j u x]
          simpa using (((hasDerivAt_id s).sub_const 1).smul_const
            (x j • EuclideanSpace.single j (1 : ℝ))).const_add x
        have hcomp := (ψ.differentiableAt (x := coordScaleCLM j s x)).hasFDerivAt.comp_hasDerivAt
          s hpath
        rwa [map_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv, Complex.real_smul] at hcomp
      have hcont : Continuous fun s : ℝ ↦
          (x j : ℂ) * ∂_{EuclideanSpace.single j (1 : ℝ)} ψ (coordScaleCLM j s x) :=
        continuous_const.mul ((∂_{EuclideanSpace.single j (1 : ℝ)} ψ).continuous.comp
          ((continuous_const.add ((continuous_id.sub continuous_const).smul
            continuous_const)).clm_apply continuous_const))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hchain s)
        (hcont.intervalIntegrable 0 1)
      have hψ1 : ψ (coordScaleCLM j 1 x) = (x j : ℂ) * φ x := by
        simp [ψ, show coordScaleCLM j 1 x = x by rw [coordScaleCLM_apply]; simp,
          SchwartzMap.smulLeftCLM_apply_apply hxj, xj]
      have hψ0 : ψ (coordScaleCLM j 0 x) = 0 := by
        simp [ψ, SchwartzMap.smulLeftCLM_apply_apply hxj, xj,
          show coordScaleCLM j 0 x j = 0 by rw [coordScaleCLM_apply_coord]; simp]
      rw [intervalIntegral.integral_const_mul, hψ1, hψ0, sub_zero] at hftc
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx0) hftc
  have hψx : ψ x = (x j : ℂ) * φ x := by simp [ψ, SchwartzMap.smulLeftCLM_apply_apply hxj, xj]
  rw [hhad, Complex.real_smul, hψx]
  by_cases hx0 : x j = 0
  · have hmem : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) unitBump.rIn := by
      simp [Metric.mem_closedBall, unitBump]
    simp [hx0, unitBump.one_of_mem_closedBall hmem]
  · have houter : (outerQuot (x j) : ℂ) * (x j : ℂ) = 1 - (unitBump (x j) : ℂ) := by
      norm_cast; simp [outerQuot, div_mul_cancel₀ _ hx0]
    linear_combination φ x * houter

end CoordSection

end SchwartzMap

/-! ### Coordinate Partial Derivatives, Multiplication, Fourier Intertwining, and Surjectivity -/

namespace TemperedDistribution

section CoordinateOperators

variable {d : ℕ}

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma inner_single_ofReal_eq (j : Fin d) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (inner ℝ x (EuclideanSpace.single j (1 : ℝ)) : ℂ)) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ) :=
  funext fun x ↦ by simp [EuclideanSpace.inner_single_right]

/-- Coordinate partial derivative `∂_j` on tempered distributions over `EuclideanSpace ℝ (Fin d)`,
defined as the directional derivative along `EuclideanSpace.single j 1`. -/
def coordPartialDerivCLM (j : Fin d) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) (EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `TemperedDistribution.coordPartialDerivCLM`. -/
theorem coordPartialDerivCLM_def (j : Fin d) :
    coordPartialDerivCLM j =
      LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)
        (EuclideanSpace.single j (1 : ℝ)) := rfl

@[simp]
theorem coordPartialDerivCLM_apply (j : Fin d) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    coordPartialDerivCLM j T = ∂_{EuclideanSpace.single j (1 : ℝ)} T := rfl

theorem coordPartialDerivCLM_apply_apply (j : Fin d) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    coordPartialDerivCLM j T φ = T (-∂_{EuclideanSpace.single j (1 : ℝ)} φ) := rfl

/-- Multiplication by the `j`-th coordinate `x ↦ (x j : ℂ)` as a continuous `ℂ`-linear map on
tempered distributions over `EuclideanSpace ℝ (Fin d)`. -/
def coordMulCLM (j : Fin d) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ))

/-- Definitional unfolding of `TemperedDistribution.coordMulCLM`. -/
theorem coordMulCLM_def (j : Fin d) :
    coordMulCLM j =
      TemperedDistribution.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ)) := rfl

@[simp]
theorem coordMulCLM_apply (j : Fin d) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    coordMulCLM j T =
      TemperedDistribution.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ)) T := rfl

theorem coordMulCLM_apply_apply (j : Fin d) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    coordMulCLM j T φ =
      T (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ)) φ) := rfl

/-- **Fourier intertwining for coordinate differentiation and coordinate multiplication.** Under
Mathlib's Fourier normalization, `𝓕 (∂_j T) = (2πi) • (x_j • 𝓕 T)`. -/
theorem fourier_coordPartialDerivCLM_eq_smul_coordMulCLM (j : Fin d)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓕 (coordPartialDerivCLM j T) = (2 * Real.pi * Complex.I) • coordMulCLM j (𝓕 T) := by
  rw [coordPartialDerivCLM_apply, TemperedDistribution.fourier_lineDerivOp_eq]
  simp [coordMulCLM_apply, inner_single_ofReal_eq]

/-- **Inverse Fourier intertwining for coordinate multiplication.** Expresses `x_j • T` in terms of
`∂_j (𝓕 T)` via `x_j • T = (-(2πi))⁻¹ • 𝓕⁻ (∂_j (𝓕 T))`. -/
theorem coordMulCLM_eq_smul_fourierInv_coordPartialDerivCLM (j : Fin d)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    coordMulCLM j T = (-(2 * Real.pi * Complex.I))⁻¹ • 𝓕⁻ (coordPartialDerivCLM j (𝓕 T)) := by
  have hinv := TemperedDistribution.fourierInv_lineDerivOp_eq (𝓕 T)
    (EuclideanSpace.single j (1 : ℝ))
  simp only [FourierTransform.fourierInv_fourier_eq] at hinv
  rw [coordPartialDerivCLM_apply, hinv, smul_smul,
    inv_mul_cancel₀ (neg_ne_zero.mpr two_pi_I_ne_zero), one_smul]
  simp [coordMulCLM_apply, inner_single_ofReal_eq]

/-- **Surjectivity of coordinate multiplication on tempered distributions.** For every coordinate
`j : Fin d`, multiplication by `x ↦ (x j : ℂ)` is surjective on
`𝓢'(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem surjective_coordMulCLM (j : Fin d) :
    Function.Surjective (coordMulCLM (d := d) j) := by
  obtain ⟨Q, hQ⟩ := SchwartzMap.exists_leftInverse_smulLeftCLM_coord (d := d) j
  intro T
  refine ⟨PointwiseConvergenceCLM.precomp ℂ Q T, ?_⟩
  ext φ; rw [coordMulCLM_apply_apply]; exact congrArg T (hQ φ)

/-- **Surjectivity of coordinate partial differentiation on tempered distributions.** For every
coordinate `j : Fin d`, the partial derivative `∂_j` is surjective on
`𝓢'(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem surjective_coordPartialDerivCLM (j : Fin d) :
    Function.Surjective (coordPartialDerivCLM (d := d) j) := by
  intro T
  obtain ⟨V, hV⟩ := surjective_coordMulCLM (d := d) j ((2 * Real.pi * Complex.I)⁻¹ • 𝓕 T)
  refine ⟨𝓕⁻ V, (FourierTransform.fourierCLE ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)).injective ?_⟩
  simp only [FourierTransform.fourierCLE_apply]
  rw [fourier_coordPartialDerivCLM_eq_smul_coordMulCLM, FourierTransform.fourier_fourierInv_eq,
    hV, smul_smul, mul_inv_cancel₀ two_pi_I_ne_zero, one_smul]

end CoordinateOperators

section Witnesses

/-- Non-vacuity witness (`d = 1`): coordinate multiplication `coordMulCLM 0` is nontrivial on
`𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)`. -/
theorem coordMulCLM_delta_single_ne_zero :
    coordMulCLM (d := 1) 0 (delta (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ≠ 0 := by
  intro h
  let φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.gaussian (b := 1) (by simp)
  have h0 := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) ↦ T φ) h
  have hxj : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ)).HasTemperateGrowth :=
    SchwartzMap.hasTemperateGrowth_coord_ofReal 0
  simp [SchwartzMap.smulLeftCLM_apply_apply hxj, φ, SchwartzMap.gaussian_apply] at h0

/-- Non-vacuity witness (`d = 1`): coordinate partial differentiation `coordPartialDerivCLM 0` is
nontrivial on `𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)`. -/
theorem coordPartialDerivCLM_delta_zero_ne_zero :
    coordPartialDerivCLM (d := 1) 0 (delta (0 : EuclideanSpace ℝ (Fin 1))) ≠ 0 := by
  intro h
  let x0 : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (x 0 : ℂ)
  have hx0 : x0.HasTemperateGrowth := SchwartzMap.hasTemperateGrowth_coord_ofReal 0
  let g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.gaussian (b := 1) (by simp)
  have hx0d : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ x0 y (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) = fun _ ↦ 1 := funext fun y ↦ by
    change fderiv ℝ (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y _ = 1
    rw [ContinuousLinearMap.fderiv]; simp
  have hderiv : ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ x0 g) 0 =
      1 := by
    have he := congrArg (fun ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ↦ ψ 0)
      (SchwartzMap.lineDerivOp_smulLeftCLM g hx0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
    rw [hx0d] at he
    simpa [SchwartzMap.smulLeftCLM_apply_apply hx0,
      SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.const (1 : ℂ)),
      x0, g, SchwartzMap.gaussian_apply] using he
  have h0 := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) ↦
    T (SchwartzMap.smulLeftCLM ℂ x0 g)) h
  simp [hderiv] at h0

end Witnesses

end TemperedDistribution
