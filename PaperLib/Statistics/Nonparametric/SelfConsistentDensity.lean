module

public import PaperLib.Statistics.Asymptotic.EmpiricalCharFun
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Self-Consistent Fourier Density Estimator, Kernel Bounds, and Fourier Inversion

This module defines the Bernacchia–Pigolotti / O'Brien–Purkayastha–Song self-consistent
nonparametric density estimator (SCE) on `ℝ` via the empirical characteristic function
(`ProbabilityTheory.empiricalCharFun`) and inverse Fourier transform, establishes measurability,
integrability, continuity, and a deterministic uniform `L¹`-Fourier error bound, and proves
pointwise (at continuity points) and Lebesgue-almost-everywhere Fourier inversion for integrable
characteristic functions of Lebesgue probability densities.

## Main declarations

* `ProbabilityTheory.sceAcceptableSet`: symmetric low-pass acceptable-frequency filter
  `{t : ℝ | |t| ≤ T ∧ 1 < n ∧ 4 * (n - 1) ≤ ‖n * empiricalCharFun x n t‖ ^ 2}`.
* `ProbabilityTheory.sceKernelFourier`: optimal MISE Fourier-space kernel
  `κ̂_n(t) = (n / (2(n - 1))) * (1 + √(1 - 4(n - 1) / |n C_n(t)|^2)) 1_{A_n}(t)`.
* `ProbabilityTheory.sceCharFun`: filtered smoothed characteristic function `κ̂_n(t) C_n(t)`.
* `ProbabilityTheory.sceDensity`: real inverse-Fourier density estimator
  `(2π)⁻¹ Re ∫ exp(-itx) φ̂_n(t) dt`.
* `ProbabilityTheory.sceFourierInv`: real inverse-Fourier representation of a measure's
  characteristic function `(2π)⁻¹ Re ∫ exp(-itx) charFun μ t dt`.
* `ProbabilityTheory.abs_sceDensity_sub_fourierInv_le`: deterministic uniform error bound
  decomposing the Fourier `L¹` discrepancy into empirical characteristic function error,
  acceptable-set cutoff error `4 T / √(n - 1)`, and characteristic-function tail integral.
* `ProbabilityTheory.sceFourierInv_eq_of_continuousAt` and `ProbabilityTheory.ae_eq_sceFourierInv`:
  pointwise and almost-everywhere Fourier inversion for Lebesgue integrable densities with
  integrable characteristic functions.

## References

* Soumik Purkayastha, Peter X. -K. Song, *Quantification and cross-fitting inference of
  asymmetric relations under generative exposure mapping models*, arXiv:2311.04696 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology FourierTransform ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Acceptable frequency set, optimal Fourier kernel, and SCE density -/

section Definitions

/-- The symmetric low-pass acceptable-frequency set for sample `x : ℕ → ℝ`, sample size `n`, and
frequency cutoff `T : ℝ`: frequencies `t` with `|t| ≤ T`, `1 < n`, and
`4 * (n - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2`. -/
def sceAcceptableSet (T : ℝ) (x : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {t : ℝ | |t| ≤ T ∧ 1 < n ∧ 4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2}

/-- Definitional equality for `sceAcceptableSet`. -/
lemma sceAcceptableSet_def (T : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    sceAcceptableSet T x n =
      {t : ℝ | |t| ≤ T ∧ 1 < n ∧ 4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2} :=
  by rfl

/-- Membership characterization for `sceAcceptableSet`. -/
@[simp, grind =]
theorem mem_sceAcceptableSet_iff {T : ℝ} {x : ℕ → ℝ} {n : ℕ} {t : ℝ} :
    t ∈ sceAcceptableSet T x n ↔
      |t| ≤ T ∧ 1 < n ∧ 4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2 := by
  rfl

/-- Symmetry of the acceptable frequency set under negation `t ↦ -t`. -/
theorem mem_sceAcceptableSet_neg {T : ℝ} {x : ℕ → ℝ} {n : ℕ} {t : ℝ} :
    -t ∈ sceAcceptableSet T x n ↔ t ∈ sceAcceptableSet T x n := by
  have heq : ‖(n : ℂ) * empiricalCharFun x n (-t)‖ = ‖(n : ℂ) * empiricalCharFun x n t‖ := by
    rw [empiricalCharFun_neg, norm_mul, norm_mul, norm_star]
  simp only [mem_sceAcceptableSet_iff, abs_neg, heq]

/-- Zero frequency lies in `sceAcceptableSet T x n` whenever `0 ≤ T` and `1 < n`. -/
theorem zero_mem_sceAcceptableSet {T : ℝ} (hT : 0 ≤ T) (x : ℕ → ℝ) {n : ℕ} (hn : 1 < n) :
    0 ∈ sceAcceptableSet T x n := by
  rw [mem_sceAcceptableSet_iff, abs_zero, empiricalCharFun_zero_freq x (by omega), mul_one,
    Complex.norm_natCast]
  refine ⟨hT, hn, ?_⟩
  nlinarith [sq_nonneg ((n : ℝ) - 2)]

/-- `sceAcceptableSet T x n` is a subset of the closed symmetric interval `[-T, T]`. -/
theorem sceAcceptableSet_subset_Icc (T : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    sceAcceptableSet T x n ⊆ Icc (-T) T := fun _ ht ↦
  abs_le.mp (mem_sceAcceptableSet_iff.mp ht).1

/-- `sceAcceptableSet T x n` is Borel measurable. -/
theorem measurableSet_sceAcceptableSet (T : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (sceAcceptableSet T x n) := by
  have hcont : Continuous (fun t : ℝ ↦ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2) := by
    simp_rw [empiricalCharFun_def]
    fun_prop
  by_cases hn : 1 < n
  · rw [sceAcceptableSet_def]
    simp only [hn, true_and, Set.ofPred_and]
    exact (measurableSet_le continuous_abs.measurable measurable_const).inter
      (measurableSet_le measurable_const hcont.measurable)
  · simp [sceAcceptableSet_def, hn]

/-- Optimal MISE Fourier-domain kernel multiplier `κ̂_n(t)` on a filter set `A : Set ℝ`, guarded to
`0` outside `A` or when `n ≤ 1` or `‖n * C_n(t)‖^2 < 4 * (n - 1)`. -/
noncomputable def sceKernelFourier (A : Set ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (A ∩ {s : ℝ | 1 < n ∧ 4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n s‖ ^ 2}).indicator
    (fun s ↦ (n : ℝ) / (2 * ((n : ℝ) - 1)) *
      (1 + Real.sqrt (1 - 4 * ((n : ℝ) - 1) / ‖(n : ℂ) * empiricalCharFun x n s‖ ^ 2))) t

/-- Definitional unfolding of `sceKernelFourier`. -/
lemma sceKernelFourier_def (A : Set ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    sceKernelFourier A x n t =
      (A ∩ {s : ℝ | 1 < n ∧
          4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n s‖ ^ 2}).indicator
        (fun s ↦ (n : ℝ) / (2 * ((n : ℝ) - 1)) *
          (1 + Real.sqrt (1 - 4 * ((n : ℝ) - 1) / ‖(n : ℂ) * empiricalCharFun x n s‖ ^ 2))) t :=
  by rfl

/-- Evaluation of `sceKernelFourier` on acceptable frequencies when `1 < n`. -/
theorem sceKernelFourier_of_mem {A : Set ℝ} {x : ℕ → ℝ} {n : ℕ} {t : ℝ} (ht : t ∈ A)
    (hn : 1 < n) (hbd : 4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2) :
    sceKernelFourier A x n t =
      (n : ℝ) / (2 * ((n : ℝ) - 1)) *
        (1 + Real.sqrt (1 - 4 * ((n : ℝ) - 1) / ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2)) := by
  rw [sceKernelFourier_def]
  refine Set.indicator_of_mem ?_ _
  exact ⟨ht, hn, hbd⟩

/-- Vanishing of `sceKernelFourier` outside `A`. -/
theorem sceKernelFourier_of_notMem {A : Set ℝ} {x : ℕ → ℝ} {n : ℕ} {t : ℝ} (ht : t ∉ A) :
    sceKernelFourier A x n t = 0 := by
  rw [sceKernelFourier_def]
  refine Set.indicator_of_notMem ?_ _
  exact fun h ↦ ht h.1

/-- Vanishing of `sceKernelFourier` when `¬ (1 < n)` or `‖n * C_n(t)‖^2 < 4 * (n - 1)`. -/
theorem sceKernelFourier_of_not_acceptable {A : Set ℝ} {x : ℕ → ℝ} {n : ℕ} {t : ℝ}
    (ht : ¬ (1 < n ∧ 4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2)) :
    sceKernelFourier A x n t = 0 := by
  rw [sceKernelFourier_def]
  refine Set.indicator_of_notMem ?_ _
  exact fun h ↦ ht h.2

/-- Nonnegativity of `sceKernelFourier` everywhere. -/
theorem sceKernelFourier_nonneg (A : Set ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ sceKernelFourier A x n t := by
  rw [sceKernelFourier_def]
  apply Set.indicator_nonneg
  intro s hs
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hs.2.1
    linarith
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity))
    (add_nonneg zero_le_one (Real.sqrt_nonneg _))

/-- Universal upper bound `sceKernelFourier A x n t ≤ 2`. -/
theorem sceKernelFourier_le_two (A : Set ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    sceKernelFourier A x n t ≤ 2 := by
  rw [sceKernelFourier_def]
  by_cases hs : t ∈ A ∩ {s : ℝ | 1 < n ∧
      4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n s‖ ^ 2}
  · rw [Set.indicator_of_mem hs]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hs.2.1
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hs_nn : 0 ≤ 4 * ((n : ℝ) - 1) / ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2 := by positivity
    have hsqrt_le : Real.sqrt
        (1 - 4 * ((n : ℝ) - 1) / ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2) ≤ 1 :=
      (Real.sqrt_le_one).mpr (by linarith)
    have hfrac_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hn1_pos]; linarith
    calc (n : ℝ) / (2 * ((n : ℝ) - 1)) *
          (1 + Real.sqrt (1 - 4 * ((n : ℝ) - 1) / ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2))
        ≤ (n : ℝ) / (2 * ((n : ℝ) - 1)) * 2 := by gcongr; linarith
      _ = (n : ℝ) / ((n : ℝ) - 1) := by field_simp [hn1_pos.ne']
      _ ≤ 2 := hfrac_le
  · rw [Set.indicator_of_notMem hs]; norm_num

/-- Evenness of `sceKernelFourier` under symmetric filter sets `A`. -/
theorem sceKernelFourier_neg {A : Set ℝ} (hA : ∀ t, -t ∈ A ↔ t ∈ A) (x : ℕ → ℝ) (n : ℕ)
    (t : ℝ) : sceKernelFourier A x n (-t) = sceKernelFourier A x n t := by
  have heq : ‖(n : ℂ) * empiricalCharFun x n (-t)‖ = ‖(n : ℂ) * empiricalCharFun x n t‖ := by
    rw [empiricalCharFun_neg, norm_mul, norm_mul, norm_star]
  by_cases ht : t ∈ A ∧ 1 < n ∧ 4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2
  · rw [sceKernelFourier_of_mem ((hA t).mpr ht.1) ht.2.1 (by simpa only [heq] using ht.2.2),
      sceKernelFourier_of_mem ht.1 ht.2.1 ht.2.2, heq]
  · rw [sceKernelFourier_def, sceKernelFourier_def, Set.indicator_of_notMem,
      Set.indicator_of_notMem]
    · exact fun h ↦ ht ⟨h.1, h.2⟩
    · exact fun h ↦ ht ⟨(hA t).mp h.1, h.2.1, by simpa only [heq] using h.2.2⟩

/-- Self-consistent Fourier-domain characteristic function estimate `φ̂_n(t) = κ̂_n(t) C_n(t)`. -/
noncomputable def sceCharFun (A : Set ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (sceKernelFourier A x n t : ℂ) * empiricalCharFun x n t

/-- Definitional unfolding of `sceCharFun`. -/
lemma sceCharFun_def (A : Set ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    sceCharFun A x n t = (sceKernelFourier A x n t : ℂ) * empiricalCharFun x n t := by rfl

/-- Evaluation lemma for `sceCharFun`. -/
@[simp, grind =]
theorem sceCharFun_apply (A : Set ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    sceCharFun A x n t = (sceKernelFourier A x n t : ℂ) * empiricalCharFun x n t := by rfl

/-- Uniform pointwise norm bound `‖sceCharFun A x n t‖ ≤ 2`. -/
theorem norm_sceCharFun_le_two (A : Set ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    ‖sceCharFun A x n t‖ ≤ 2 := by
  rw [sceCharFun_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sceKernelFourier_nonneg A x n t)]
  calc sceKernelFourier A x n t * ‖empiricalCharFun x n t‖
      ≤ sceKernelFourier A x n t * 1 :=
        mul_le_mul_of_nonneg_left (norm_empiricalCharFun_le_one x n t)
          (sceKernelFourier_nonneg A x n t)
    _ ≤ 2 := by simpa using sceKernelFourier_le_two A x n t

/-- Conjugate symmetry of `sceCharFun` on symmetric filter sets `A`. -/
theorem sceCharFun_neg {A : Set ℝ} (hA : ∀ t, -t ∈ A ↔ t ∈ A) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    sceCharFun A x n (-t) = star (sceCharFun A x n t) := by
  rw [sceCharFun_apply, sceKernelFourier_neg hA, empiricalCharFun_neg, sceCharFun_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal]

/-- Self-consistent density estimator obtained by Fourier inversion of `sceCharFun`:
`f̂_n(z) = (2π)⁻¹ Re ∫ exp(-i t z) φ̂_n(t) dt`. -/
noncomputable def sceDensity (A : Set ℝ) (x : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ t : ℝ, Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * sceCharFun A x n t ∂volume).re

/-- Definitional unfolding of `sceDensity`. -/
lemma sceDensity_def (A : Set ℝ) (x : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    sceDensity A x n z =
      (2 * Real.pi)⁻¹ *
        (∫ t : ℝ, Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * sceCharFun A x n t ∂volume).re :=
  by rfl

/-- Real inverse-Fourier representation `(2π)⁻¹ Re ∫ exp(-i t z) charFun μ t dt` for a measure
`μ` on `ℝ`. -/
noncomputable def sceFourierInv (μ : Measure ℝ) (z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ t : ℝ, Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * charFun μ t ∂volume).re

/-- Definitional unfolding of `sceFourierInv`. -/
lemma sceFourierInv_def (μ : Measure ℝ) (z : ℝ) :
    sceFourierInv μ z =
      (2 * Real.pi)⁻¹ *
        (∫ t : ℝ, Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * charFun μ t ∂volume).re :=
  by rfl

end Definitions

/-! ### 2. Measurability, integrability, continuity, and deterministic error bound -/

section Deterministic

private lemma measurable_empiricalCharFun (x : ℕ → ℝ) (n : ℕ) :
    Measurable (empiricalCharFun x n) := by
  rw [show empiricalCharFun x n = fun (t : ℝ) ↦
      (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, Complex.exp (Complex.I * (t : ℂ) * (x k : ℂ)) from
    funext (empiricalCharFun_def x n)]
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
  fun_prop

/-- Measurability of `sceKernelFourier A x n` for measurable `A`. -/
theorem measurable_sceKernelFourier {A : Set ℝ} (hA : MeasurableSet A) (x : ℕ → ℝ) (n : ℕ) :
    Measurable (sceKernelFourier A x n) := by
  have hnorm : Measurable (fun t : ℝ ↦ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2) :=
    ((measurable_const.mul (measurable_empiricalCharFun x n)).norm).pow_const 2
  have hS : MeasurableSet (A ∩ {s : ℝ | 1 < n ∧
      4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n s‖ ^ 2}) := by
    by_cases hn : 1 < n
    · simpa [hn] using hA.inter (measurableSet_le measurable_const hnorm)
    · simp [hn]
  refine Measurable.indicator ?_ hS
  exact measurable_const.mul (measurable_const.add
    ((measurable_const.sub (measurable_const.div hnorm)).sqrt))

/-- Integrability of `sceCharFun A x n` when `A` is measurable and bounded in `[-T, T]`. -/
theorem integrable_sceCharFun_of_subset_Icc {A : Set ℝ} (hA : MeasurableSet A) {T : ℝ}
    (hAT : A ⊆ Icc (-T) T) (x : ℕ → ℝ) (n : ℕ) :
    Integrable (sceCharFun A x n) volume := by
  have hmeas : Measurable (sceCharFun A x n) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_sceKernelFourier hA x n)).mul
      (measurable_empiricalCharFun x n)
  have hbound : Integrable (Set.indicator (Icc (-T) T) (fun _ ↦ (2 : ℝ))) volume :=
    (integrableOn_const (C := (2 : ℝ)) (s := Icc (-T) T) (μ := volume)
      (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine hbound.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  by_cases htA : t ∈ A
  · rw [Set.indicator_of_mem (hAT htA)]
    exact norm_sceCharFun_le_two A x n t
  · rw [sceCharFun_apply, sceKernelFourier_of_notMem htA, Complex.ofReal_zero, zero_mul,
      norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) t

/-- Continuity of `sceDensity A x n` whenever `A` is measurable and bounded in `[-T, T]`. -/
theorem continuous_sceDensity_of_subset_Icc {A : Set ℝ} (hA : MeasurableSet A) {T : ℝ}
    (hAT : A ⊆ Icc (-T) T) (x : ℕ → ℝ) (n : ℕ) :
    Continuous (sceDensity A x n) := by
  have hint := integrable_sceCharFun_of_subset_Icc hA hAT x n
  have hint_param : Continuous
      (fun z : ℝ ↦ ∫ t : ℝ,
        Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * sceCharFun A x n t) := by
    refine continuous_of_dominated (F := fun (z t : ℝ) ↦
        Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * sceCharFun A x n t)
      (bound := fun (t : ℝ) ↦ ‖sceCharFun A x n t‖) ?_ ?_ hint.norm ?_
    · intro z
      exact ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I)).aestronglyMeasurable).mul
        hint.aestronglyMeasurable
    · intro z
      filter_upwards with t
      rw [norm_mul,
        show -(t : ℂ) * (z : ℂ) * Complex.I = (((-(t * z) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    · filter_upwards with t
      exact (by fun_prop : Continuous fun z : ℝ ↦
        Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * sceCharFun A x n t)
  exact continuous_const.mul (Complex.continuous_re.comp hint_param)

private lemma norm_sceKernelFourier_sub_one_mul_norm_le {A : Set ℝ} {x : ℕ → ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∈ A) (hn : 1 < n) (hbd : 4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2) :
    |sceKernelFourier A x n t - 1| * ‖empiricalCharFun x n t‖ ≤ 2 / Real.sqrt ((n : ℝ) - 1) := by
  set r : ℝ := (n : ℝ)
  set c : ℝ := ‖empiricalCharFun x n t‖
  set s : ℝ := ‖(n : ℂ) * empiricalCharFun x n t‖
  have hr2 : 2 ≤ r := Nat.ofNat_le_cast.mpr hn
  have hr1 : 1 ≤ r - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (r - 1) := Real.sqrt_pos.mpr (by linarith)
  have hs_eq : s = r * c := by
    dsimp only [s, r, c]
    rw [norm_mul, Complex.norm_natCast]
  have hs_ge : 2 * Real.sqrt (r - 1) ≤ s := by
    have hsq : (2 * Real.sqrt (r - 1)) ^ 2 ≤ s ^ 2 := by
      calc (2 * Real.sqrt (r - 1)) ^ 2 = 4 * (r - 1) := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
        _ ≤ s ^ 2 := hbd
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  have hc_pos : 0 < c := by
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
    rw [hs_eq] at hs_pos
    exact (mul_pos_iff_of_pos_left (by linarith)).mp hs_pos
  have hc_le : c ≤ 1 := norm_empiricalCharFun_le_one x n t
  set δ : ℝ := 4 * (r - 1) / s ^ 2
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hδ_le_one : δ ≤ 1 := div_le_one_of_le₀ hbd (sq_nonneg s)
  have h1_sub_sqrt : 1 - Real.sqrt (1 - δ) ≤ δ := by
    have hsq : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
    have hmul : (1 - Real.sqrt (1 - δ)) * (1 + Real.sqrt (1 - δ)) = δ := by linarith
    have hden : 1 ≤ 1 + Real.sqrt (1 - δ) := by linarith [Real.sqrt_nonneg (1 - δ)]
    have hnonneg : 0 ≤ 1 - Real.sqrt (1 - δ) := by
      linarith [Real.sqrt_le_one.mpr (by linarith : 1 - δ ≤ 1)]
    nlinarith
  have hk : sceKernelFourier A x n t =
      r / (2 * (r - 1)) * (1 + Real.sqrt (1 - δ)) :=
    sceKernelFourier_of_mem ht hn hbd
  have hk_sub : sceKernelFourier A x n t - 1 =
      1 / (r - 1) - r / (2 * (r - 1)) * (1 - Real.sqrt (1 - δ)) := by
    rw [hk]
    have hr1ne : r - 1 ≠ 0 := by linarith
    field_simp [hr1ne]
    ring
  have habs : |sceKernelFourier A x n t - 1| ≤
      1 / (r - 1) + r / (2 * (r - 1)) * δ := by
    rw [hk_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_of_nonneg (mul_nonneg (by positivity) (by
        linarith [Real.sqrt_le_one.mpr (by linarith : 1 - δ ≤ 1)]))]
      exact mul_le_mul_of_nonneg_left h1_sub_sqrt (by positivity)
  have hterm1 : c / (r - 1) ≤ 1 / Real.sqrt (r - 1) := by
    calc c / (r - 1) ≤ 1 / (r - 1) := div_le_div_of_nonneg_right hc_le (by linarith)
      _ ≤ 1 / Real.sqrt (r - 1) := by
          rw [one_div_le_one_div (by linarith) hsqrt_pos]
          calc Real.sqrt (r - 1) ≤ Real.sqrt ((r - 1) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith)
            _ = r - 1 := Real.sqrt_sq (by linarith)
  have hterm2 : r / (2 * (r - 1)) * δ * c ≤ 1 / Real.sqrt (r - 1) := by
    have hid : r / (2 * (r - 1)) * δ * c = 2 / s := by
      dsimp only [δ]
      rw [hs_eq]
      have hr1ne : r - 1 ≠ 0 := by linarith
      have hrne : r ≠ 0 := by linarith
      field_simp [hr1ne, hc_pos.ne', hrne]
      ring
    rw [hid]
    calc 2 / s ≤ 2 / (2 * Real.sqrt (r - 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_ge
      _ = 1 / Real.sqrt (r - 1) := by field_simp [hsqrt_pos.ne']
  calc |sceKernelFourier A x n t - 1| * c
      ≤ (1 / (r - 1) + r / (2 * (r - 1)) * δ) * c :=
        mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    _ = c / (r - 1) + r / (2 * (r - 1)) * δ * c := by ring
    _ ≤ 1 / Real.sqrt (r - 1) + 1 / Real.sqrt (r - 1) := add_le_add hterm1 hterm2
    _ = 2 / Real.sqrt (r - 1) := by ring

/-- Deterministic uniform error bound comparing `sceDensity (sceAcceptableSet T x n) x n z` to the
inverse Fourier integral of `φ = charFun μ` at any `z : ℝ` (`0 ≤ T`, `1 < n`). -/
theorem abs_sceDensity_sub_fourierInv_le {μ : Measure ℝ} (hμ : Integrable (charFun μ) volume)
    {T : ℝ} (hT : 0 ≤ T) (x : ℕ → ℝ) {n : ℕ} (hn : 1 < n) (z : ℝ) :
    |sceDensity (sceAcceptableSet T x n) x n z -
        (2 * Real.pi)⁻¹ *
          (∫ t : ℝ, Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * charFun μ t ∂volume).re| ≤
      (2 * Real.pi)⁻¹ *
        ((∫ t in Icc (-T) T, ‖empiricalCharFun x n t - charFun μ t‖ ∂volume) +
          4 * T / Real.sqrt ((n : ℝ) - 1) +
          ∫ t in (Icc (-T) T)ᶜ, ‖charFun μ t‖ ∂volume) := by
  set A := sceAcceptableSet T x n
  have hAm : MeasurableSet A := measurableSet_sceAcceptableSet T x n
  have hAT : A ⊆ Icc (-T) T := sceAcceptableSet_subset_Icc T x n
  have hint_sce : Integrable (sceCharFun A x n) volume :=
    integrable_sceCharFun_of_subset_Icc hAm hAT x n
  have hint1 : Integrable (fun t : ℝ ↦
      Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * sceCharFun A x n t) volume := by
    refine hint_sce.norm.mono' (((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I)).aestronglyMeasurable).mul
      hint_sce.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, show -(t : ℂ) * (z : ℂ) * Complex.I = (((-(t * z) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint2 : Integrable (fun t : ℝ ↦
      Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * charFun μ t) volume := by
    refine hμ.norm.mono' (((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I)).aestronglyMeasurable).mul
      hμ.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, show -(t : ℂ) * (z : ℂ) * Complex.I = (((-(t * z) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hdiff_int : Integrable (fun t : ℝ ↦ ‖sceCharFun A x n t - charFun μ t‖) volume :=
    (hint_sce.sub hμ).norm
  have hstep1 : |sceDensity A x n z -
      (2 * Real.pi)⁻¹ *
        (∫ t : ℝ, Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * charFun μ t ∂volume).re| ≤
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖sceCharFun A x n t - charFun μ t‖ ∂volume := by
    rw [sceDensity_def, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)),
      ← Complex.sub_re, ← integral_sub hint1 hint2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
    congr 1; funext t
    rw [← mul_sub, norm_mul,
      show -(t : ℂ) * (z : ℂ) * Complex.I = (((-(t * z) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit : ∫ t : ℝ, ‖sceCharFun A x n t - charFun μ t‖ ∂volume =
      (∫ t in Icc (-T) T, ‖sceCharFun A x n t - charFun μ t‖ ∂volume) +
      ∫ t in (Icc (-T) T)ᶜ, ‖sceCharFun A x n t - charFun μ t‖ ∂volume :=
    (integral_add_compl measurableSet_Icc hdiff_int).symm
  have hIcc_bound : ∀ t ∈ Icc (-T) T,
      ‖sceCharFun A x n t - charFun μ t‖ ≤
        ‖empiricalCharFun x n t - charFun μ t‖ + 2 / Real.sqrt ((n : ℝ) - 1) := by
    intro t ht
    have ht_abs : |t| ≤ T := abs_le.mpr ht
    by_cases htA : t ∈ A
    · have hmem := mem_sceAcceptableSet_iff.mp htA
      calc ‖sceCharFun A x n t - charFun μ t‖
          = ‖((sceKernelFourier A x n t - 1 : ℝ) : ℂ) * empiricalCharFun x n t +
              (empiricalCharFun x n t - charFun μ t)‖ := by
            rw [sceCharFun_apply]; congr 1; push_cast; ring
        _ ≤ ‖((sceKernelFourier A x n t - 1 : ℝ) : ℂ) * empiricalCharFun x n t‖ +
              ‖empiricalCharFun x n t - charFun μ t‖ := norm_add_le _ _
        _ ≤ 2 / Real.sqrt ((n : ℝ) - 1) + ‖empiricalCharFun x n t - charFun μ t‖ := by
            gcongr
            rw [norm_mul, Complex.norm_real]
            exact norm_sceKernelFourier_sub_one_mul_norm_le htA hmem.2.1 hmem.2.2
        _ = ‖empiricalCharFun x n t - charFun μ t‖ + 2 / Real.sqrt ((n : ℝ) - 1) := by ring
    · have hnot : ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2 < 4 * ((n : ℝ) - 1) := by
        by_contra hge
        exact htA (mem_sceAcceptableSet_iff.mpr ⟨ht_abs, hn, not_lt.mp hge⟩)
      have hr2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
      have hn_eq : (n : ℝ) * ‖empiricalCharFun x n t‖ = ‖(n : ℂ) * empiricalCharFun x n t‖ := by
        rw [norm_mul, Complex.norm_natCast]
      have hsc_lt : (n : ℝ) * ‖empiricalCharFun x n t‖ < 2 * Real.sqrt ((n : ℝ) - 1) := by
        rw [hn_eq]
        have hlt : ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2 <
            (2 * Real.sqrt ((n : ℝ) - 1)) ^ 2 := by
          calc ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2 < 4 * ((n : ℝ) - 1) := hnot
            _ = (2 * Real.sqrt ((n : ℝ) - 1)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
        nlinarith [norm_nonneg ((n : ℂ) * empiricalCharFun x n t), hsqrt_pos]
      have hc_le : ‖empiricalCharFun x n t‖ ≤ 2 / Real.sqrt ((n : ℝ) - 1) := by
        have hc1 : ‖empiricalCharFun x n t‖ ≤ 2 * Real.sqrt ((n : ℝ) - 1) / (n : ℝ) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        refine hc1.trans ?_
        rw [div_le_div_iff₀ (by linarith) hsqrt_pos]
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ (n : ℝ) - 1)]
      rw [sceCharFun_apply, sceKernelFourier_of_notMem htA, Complex.ofReal_zero, zero_mul,
        zero_sub, norm_neg]
      calc ‖charFun μ t‖
          = ‖(charFun μ t - empiricalCharFun x n t) + empiricalCharFun x n t‖ := by
            congr 1; ring
        _ ≤ ‖charFun μ t - empiricalCharFun x n t‖ + ‖empiricalCharFun x n t‖ := norm_add_le _ _
        _ = ‖empiricalCharFun x n t - charFun μ t‖ + ‖empiricalCharFun x n t‖ := by
            rw [norm_sub_rev]
        _ ≤ ‖empiricalCharFun x n t - charFun μ t‖ + 2 / Real.sqrt ((n : ℝ) - 1) := by
            gcongr
  have hint_ecf_sub : IntegrableOn (fun t : ℝ ↦ ‖empiricalCharFun x n t - charFun μ t‖)
      (Icc (-T) T) volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add
      hμ.norm.integrableOn).mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact ((measurable_empiricalCharFun x n).aestronglyMeasurable.sub
        hμ.aestronglyMeasurable).norm.restrict
    · rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
      exact (norm_sub_le _ _).trans (add_le_add (norm_empiricalCharFun_le_one x n t) le_rfl)
  have hint_Icc_bound : IntegrableOn
      (fun t : ℝ ↦ ‖empiricalCharFun x n t - charFun μ t‖ + 2 / Real.sqrt ((n : ℝ) - 1))
      (Icc (-T) T) volume :=
    hint_ecf_sub.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hIcc_int_le :
      (∫ t in Icc (-T) T, ‖sceCharFun A x n t - charFun μ t‖ ∂volume) ≤
        (∫ t in Icc (-T) T, ‖empiricalCharFun x n t - charFun μ t‖ ∂volume) +
          4 * T / Real.sqrt ((n : ℝ) - 1) := by
    calc (∫ t in Icc (-T) T, ‖sceCharFun A x n t - charFun μ t‖ ∂volume)
        ≤ ∫ t in Icc (-T) T,
            (‖empiricalCharFun x n t - charFun μ t‖ + 2 / Real.sqrt ((n : ℝ) - 1)) ∂volume :=
          setIntegral_mono_on hdiff_int.integrableOn hint_Icc_bound measurableSet_Icc hIcc_bound
      _ = (∫ t in Icc (-T) T, ‖empiricalCharFun x n t - charFun μ t‖ ∂volume) +
            ∫ _ in Icc (-T) T, (2 / Real.sqrt ((n : ℝ) - 1)) ∂volume :=
          integral_add hint_ecf_sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
      _ = (∫ t in Icc (-T) T, ‖empiricalCharFun x n t - charFun μ t‖ ∂volume) +
            4 * T / Real.sqrt ((n : ℝ) - 1) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
            show T - -T = 2 * T by ring]
          ring
  have hcompl_eq :
      (∫ t in (Icc (-T) T)ᶜ, ‖sceCharFun A x n t - charFun μ t‖ ∂volume) =
        ∫ t in (Icc (-T) T)ᶜ, ‖charFun μ t‖ ∂volume := by
    refine setIntegral_congr_fun measurableSet_Icc.compl fun t ht ↦ ?_
    have htA : t ∉ A := fun h ↦ ht (hAT h)
    rw [sceCharFun_apply, sceKernelFourier_of_notMem htA, Complex.ofReal_zero, zero_mul,
      zero_sub, norm_neg]
  refine hstep1.trans ?_
  gcongr
  rw [hsplit, hcompl_eq]
  linarith

end Deterministic

/-! ### 3. Fourier inversion for probability densities -/

section FourierInversion

private lemma charFun_withDensity_ofReal {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f volume) (t : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) t =
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * (f x : ℂ) ∂volume := by
  have hwd : (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (hf.aemeasurable.mk f x)) :=
    withDensity_congr_ae ((hf.aemeasurable.ae_eq_mk).fun_comp ENNReal.ofReal)
  rw [charFun_apply_real, hwd, integral_withDensity_eq_integral_toReal_smul
    hf.aemeasurable.measurable_mk.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hf.aemeasurable.ae_eq_mk.mono fun x hx ↦ ?_)
  dsimp only
  rw [← hx, ENNReal.toReal_ofReal (hf0 x), Complex.real_smul, mul_comm]

private lemma fourier_ofReal_eq_charFun {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f volume) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ =
      charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (-2 * Real.pi * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, charFun_withDensity_ofReal hf0 hf]
  congr 1; funext x
  rw [smul_eq_mul]
  congr 2; push_cast; ring

private lemma fourierInv_fourier_ofReal_eq_sceFourierInv {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f volume) (z : ℝ) :
    (𝓕⁻ (𝓕 (fun x : ℝ ↦ (f x : ℂ))) z).re =
      sceFourierInv (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) z := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hFg_eq : 𝓕 (fun x : ℝ ↦ (f x : ℂ)) = fun ξ : ℝ ↦ charFun μ (-2 * Real.pi * ξ) :=
    funext (fourier_ofReal_eq_charFun hf0 hf)
  rw [Real.fourierInv_eq']
  have hrew : (fun ξ : ℝ ↦
      Complex.exp ((↑(2 * Real.pi * ⟪ξ, z⟫)) * Complex.I) • 𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ) =
      fun ξ : ℝ ↦
        Complex.exp (-((-2 * Real.pi * ξ : ℝ) : ℂ) * (z : ℂ) * Complex.I) *
          charFun μ (-2 * Real.pi * ξ) := funext fun ξ ↦ by
    rw [hFg_eq, smul_eq_mul, Real.inner_apply]
    congr 2; push_cast; ring
  rw [hrew, Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) * charFun μ t) (-2 * Real.pi),
    show |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ by
      rw [abs_inv, abs_of_neg (by linarith [Real.pi_pos])]; ring,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp [sceFourierInv_def, Complex.mul_re]

/-- Pointwise Fourier inversion at continuity points for an integrable nonnegative density
whose characteristic function is Lebesgue integrable. -/
theorem sceFourierInv_eq_of_continuousAt {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f volume)
    (hφ : Integrable (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) volume)
    {z : ℝ} (hz : ContinuousAt f z) :
    sceFourierInv (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) z = f z := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let g : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hg_int : Integrable g volume := hf.ofReal
  have hFg_eq : 𝓕 g = fun ξ : ℝ ↦ charFun μ (-2 * Real.pi * ξ) :=
    funext (fourier_ofReal_eq_charFun hf0 hf)
  have hFg_int : Integrable (𝓕 g) volume := by
    rw [hFg_eq]
    exact hφ.comp_mul_left' (by positivity : (-2 * Real.pi) ≠ 0)
  have hinv := hg_int.fourierInv_fourier_eq hFg_int (Complex.continuous_ofReal.continuousAt.comp hz)
  have hre := congrArg Complex.re hinv
  rw [fourierInv_fourier_ofReal_eq_sceFourierInv hf0 hf z] at hre
  simpa [g] using hre

/-- Lebesgue almost everywhere Fourier inversion for an integrable nonnegative density whose
characteristic function is Lebesgue integrable. -/
theorem ae_eq_sceFourierInv {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hφ : Integrable (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) volume) :
    f =ᵐ[volume] sceFourierInv (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let g : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hg_int : Integrable g volume := hf.ofReal
  have hFg_eq : 𝓕 g = fun ξ : ℝ ↦ charFun μ (-2 * Real.pi * ξ) :=
    funext (fourier_ofReal_eq_charFun hf0 hf)
  have hFg_int : Integrable (𝓕 g) volume := by
    rw [hFg_eq]
    exact hφ.comp_mul_left' (by positivity : (-2 * Real.pi) ≠ 0)
  let u : Lp ℂ 1 (volume : Measure ℝ) := hg_int.toL1 g
  let v : Lp ℂ 1 (volume : Measure ℝ) := hFg_int.toL1 (𝓕 g)
  have huv : 𝓕 (u : TemperedDistribution ℝ ℂ) = (v : TemperedDistribution ℝ ℂ) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hg_int hg_int.coeFn_toL1 φ,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hFg_int.coeFn_toL1.mono fun _ hξ ↦ by dsimp only [v]; rw [hξ])
  have hinv : 𝓕⁻ (v : ℝ → ℂ) = 𝓕⁻ (𝓕 g) := by
    ext z; simp only [Real.fourierInv_eq]
    exact integral_congr_ae (hFg_int.coeFn_toL1.mono fun _ hξ ↦ by dsimp only [v]; rw [hξ])
  filter_upwards [hg_int.coeFn_toL1, Lp.ae_eq_fourierInv_of_fourier_eq huv] with z hz1 hz2
  have hre := congrArg Complex.re (by rw [← hz1, hz2, hinv] : g z = 𝓕⁻ (𝓕 g) z)
  rw [fourierInv_fourier_ofReal_eq_sceFourierInv hf0 hf z] at hre
  simpa [g] using hre

end FourierInversion

end ProbabilityTheory
