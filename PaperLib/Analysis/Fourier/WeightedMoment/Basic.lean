/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Dilation

import TauCeti.Analysis.Fourier.Decay

/-!
# Weighted $L^1$ Spaces, Angular-Frequency Fourier Transform, and Moment Remainders

This module develops the foundational weighted $L^1$ spaces $L^{1,\gamma}(E, F)$, the
angular-frequency Fourier transform $\mathcal{F}_{\mathrm{ang}}$ and its $L^2$ Plancherel extension,
and sharp first- and second-order Taylor remainder estimates for $\mathcal{F}_{\mathrm{ang}}$ in
terms of weighted $L^1$ norms:

1. **Weighted $L^1$ spaces $L^{1,\gamma}(E, F)$**:
   `MeasureTheory.MemWeightedL1 γ f μ` asserts that $x \mapsto (1 + \|x\|^\gamma) \|f(x)\|$ is
   $\mu$-integrable and $f$ is $\mu$-a.e. strongly measurable, with weighted norm
   `MeasureTheory.weightedL1Norm γ f μ := ∫ x, (1 + ‖x‖ ^ γ) * ‖f x‖ ∂μ`.
2. **Angular-frequency Fourier transform & Plancherel**:
   `MeasureTheory.angFourier f ξ := ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • f x`
   bridges to Mathlib's `𝓕 f ((2 * π)⁻¹ • ξ)`, satisfies continuity and the $L^1 \to L^\infty$
   bound, obeys the angular Plancherel identity
   `∫ ξ, ‖angFourier f ξ‖ ^ 2 = (2 * π) ^ (Module.finrank ℝ E) * ∫ x, ‖f x‖ ^ 2` on
   $L^1 \cap L^2$, and extends to `MeasureTheory.angFourierL2` on `Lp F 2 volume`.
3. **Fourier transform moment remainder expansions**:
   - Order $\gamma \in [0, 1]$: `‖angFourier f ξ - ∫ x, f x‖ ≤ 2 * ‖ξ‖ ^ γ * weightedL1Norm γ f`
     (sharpening to constant `1` at $\gamma = 1$).
   - Order $\gamma \in [1, 2]$ (Ikehata–Michihisa expansion): for real-valued $f \in L^{1,\gamma}$
     with total mass $P = \int f$ and first moment $P_1 = \int x f(x)$,
     `‖angFourier (fun x ↦ (f x : ℂ)) ξ - ((P : ℂ) - Complex.I * (⟪ξ, P₁⟫_ℝ : ℂ))‖` is bounded
     by `(2 / γ) * ‖ξ‖ ^ γ * weightedL1Norm γ f` (sharpening to `1 / 2` at $\gamma = 2$), with a
     vanishing-moments corollary on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `MeasureTheory.MemWeightedL1`, `MeasureTheory.memWeightedL1_def`,
  `MeasureTheory.memWeightedL1_iff`, `MeasureTheory.MemWeightedL1.integrable`,
  `MeasureTheory.MemWeightedL1.integrable_norm_rpow_mul`, `MeasureTheory.MemWeightedL1.zero`,
  `MeasureTheory.MemWeightedL1.add`, `MeasureTheory.MemWeightedL1.neg`,
  `MeasureTheory.MemWeightedL1.sub`, `MeasureTheory.MemWeightedL1.smul`,
  `MeasureTheory.MemWeightedL1.mono`.
* `MeasureTheory.weightedL1Norm`, `MeasureTheory.weightedL1Norm_def`,
  `MeasureTheory.weightedL1Norm_zero`, `MeasureTheory.weightedL1Norm_neg`,
  `MeasureTheory.weightedL1Norm_nonneg`, `MeasureTheory.l1Norm_le_weightedL1Norm`,
  `MeasureTheory.integral_norm_rpow_mul_le_weightedL1Norm`, `MeasureTheory.weightedL1Norm_add_le`,
  `MeasureTheory.weightedL1Norm_smul`, `MeasureTheory.weightedL1Norm_mono`.
* `MeasureTheory.angFourier`, `MeasureTheory.angFourier_def`, `MeasureTheory.angFourier_zero`,
  `MeasureTheory.angFourier_neg`, `MeasureTheory.angFourier_smul`,
  `MeasureTheory.angFourier_add`, `MeasureTheory.angFourier_sub`,
  `MeasureTheory.angFourier_zero_freq`, `MeasureTheory.angFourier_eq_fourier`,
  `MeasureTheory.norm_angFourier_le`, `MeasureTheory.continuous_angFourier`,
  `MeasureTheory.integral_norm_sq_angFourier_eq`.
* `MeasureTheory.angFourierL2`, `MeasureTheory.angFourierL2_def`,
  `MeasureTheory.angFourierL2_ae_eq`, `MeasureTheory.norm_sq_angFourierL2`,
  `MeasureTheory.angFourierL2_toLp_ae_eq`, `MeasureTheory.angFourierL2_zero`,
  `MeasureTheory.angFourierL2_neg`, `MeasureTheory.angFourierL2_add`,
  `MeasureTheory.angFourierL2_sub`, `MeasureTheory.angFourierL2_smul`,
  `MeasureTheory.integral_norm_sq_angFourierL2_eq`.
* `MeasureTheory.norm_angFourier_sub_integral_le`,
  `MeasureTheory.norm_angFourier_sub_integral_one_le`,
  `MeasureTheory.norm_angFourier_ofReal_sub_integral_le`,
  `MeasureTheory.norm_angFourier_ofReal_sub_integral_one_le`,
  `MeasureTheory.integrable_smul_id_of_memWeightedL1`,
  `MeasureTheory.norm_angFourier_sub_firstMoment_le`,
  `MeasureTheory.norm_angFourier_sub_firstMoment_two_le`,
  `MeasureTheory.norm_angFourier_ofReal_le_of_moments_zero`.

## References

* Ryo Ikehata, *L^{2}-blowup estimates of the plate equation*, arXiv:2112.07142 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Weighted $L^1$ Spaces $L^{1,\gamma}(E, F)$ -/

section WeightedL1

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [NormedAddCommGroup F]

/-- Membership in the weighted $L^1$ space $L^{1,\gamma}(E, F; \mu)$: `f` is $\mu$-a.e. strongly
measurable and `x ↦ (1 + ‖x‖ ^ γ) * ‖f x‖` is $\mu$-integrable. -/
def MemWeightedL1 (γ : ℝ) (f : E → F) (μ : Measure E := by volume_tac) : Prop :=
  Integrable (fun x ↦ (1 + ‖x‖ ^ γ) * ‖f x‖) μ ∧ AEStronglyMeasurable f μ

/-- Unfolding lemma for `MemWeightedL1`. -/
theorem memWeightedL1_def (γ : ℝ) (f : E → F) (μ : Measure E) :
    MemWeightedL1 γ f μ ↔
      Integrable (fun x ↦ (1 + ‖x‖ ^ γ) * ‖f x‖) μ ∧ AEStronglyMeasurable f μ :=
  Iff.rfl

/-- An `L^{1,γ}` function is integrable. -/
theorem MemWeightedL1.integrable {γ : ℝ} {f : E → F} {μ : Measure E}
    (hf : MemWeightedL1 γ f μ) : Integrable f μ := by
  refine hf.1.mono' hf.2 (ae_of_all _ fun x ↦ ?_)
  have h1 : 1 ≤ 1 + ‖x‖ ^ γ := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) γ)
  exact le_mul_of_one_le_left (norm_nonneg _) h1

/-- An `L^{1,γ}` function has integrable `γ`-th radial moment `x ↦ ‖x‖ ^ γ * ‖f x‖`. -/
theorem MemWeightedL1.integrable_norm_rpow_mul {γ : ℝ} {f : E → F} {μ : Measure E}
    (hf : MemWeightedL1 γ f μ) : Integrable (fun x ↦ ‖x‖ ^ γ * ‖f x‖) μ := by
  have hsub : (fun x ↦ ‖x‖ ^ γ * ‖f x‖) =
      fun x ↦ (1 + ‖x‖ ^ γ) * ‖f x‖ - ‖f x‖ := by
    ext x
    ring
  rw [hsub]
  exact hf.1.sub hf.integrable.norm

/-- Characterization of `MemWeightedL1 γ f μ` as simultaneous integrability of `f` and
`x ↦ ‖x‖ ^ γ * ‖f x‖`. -/
@[simp, grind =]
theorem memWeightedL1_iff {γ : ℝ} {f : E → F} {μ : Measure E} :
    MemWeightedL1 γ f μ ↔ Integrable f μ ∧ Integrable (fun x ↦ ‖x‖ ^ γ * ‖f x‖) μ := by
  refine ⟨fun hf ↦ ⟨hf.integrable, hf.integrable_norm_rpow_mul⟩, fun ⟨hf, hpow⟩ ↦ ?_⟩
  refine ⟨?_, hf.aestronglyMeasurable⟩
  have hadd : (fun x ↦ (1 + ‖x‖ ^ γ) * ‖f x‖) = fun x ↦ ‖f x‖ + ‖x‖ ^ γ * ‖f x‖ := by
    ext x
    ring
  rw [hadd]
  exact hf.norm.add hpow

/-- The zero function belongs to `MemWeightedL1 γ _ μ` for every `γ`. -/
theorem MemWeightedL1.zero (γ : ℝ) (μ : Measure E) :
    MemWeightedL1 γ (0 : E → F) μ := by
  rw [memWeightedL1_iff]
  exact ⟨integrable_zero E F μ, by simp⟩

/-- `MemWeightedL1` is closed under negation. -/
theorem MemWeightedL1.neg {γ : ℝ} {f : E → F} {μ : Measure E}
    (hf : MemWeightedL1 γ f μ) : MemWeightedL1 γ (-f) μ := by
  rw [memWeightedL1_iff] at hf ⊢
  simpa using hf

/-- `MemWeightedL1` is closed under addition. -/
theorem MemWeightedL1.add {γ : ℝ} {f g : E → F} {μ : Measure E}
    (hf : MemWeightedL1 γ f μ) (hg : MemWeightedL1 γ g μ) :
    MemWeightedL1 γ (f + g) μ := by
  refine ⟨?_, hf.2.add hg.2⟩
  -- Express `(1 + ‖x‖^γ) * ‖f x + g x‖` using only measurable pieces from `hf` and `hg` so
  -- `[OpensMeasurableSpace E]` is not needed here.
  have hmeas_sum : AEStronglyMeasurable
      (fun x ↦ ((1 + ‖x‖ ^ γ) * ‖f x‖ + (1 + ‖x‖ ^ γ) * ‖g x‖) *
        (‖f x‖ + ‖g x‖)⁻¹ * ‖f x + g x‖) μ :=
    (((hf.1.aestronglyMeasurable.add hg.1.aestronglyMeasurable).mul
      (hf.2.norm.add hg.2.norm).aemeasurable.inv.aestronglyMeasurable).mul
      (hf.2.add hg.2).norm)
  have hmeas : AEStronglyMeasurable (fun x ↦ (1 + ‖x‖ ^ γ) * ‖f x + g x‖) μ := by
    refine hmeas_sum.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hfg : ‖f x‖ + ‖g x‖ = 0
    · have hf0 : ‖f x‖ = 0 := by linarith [norm_nonneg (f x), norm_nonneg (g x)]
      have hg0 : ‖g x‖ = 0 := by linarith [norm_nonneg (f x), norm_nonneg (g x)]
      have hadd0 : ‖f x + g x‖ = 0 :=
        le_antisymm ((norm_add_le _ _).trans (by rw [hf0, hg0, add_zero])) (norm_nonneg _)
      simp [hadd0]
    · have hnum : (1 + ‖x‖ ^ γ) * ‖f x‖ + (1 + ‖x‖ ^ γ) * ‖g x‖ =
          (1 + ‖x‖ ^ γ) * (‖f x‖ + ‖g x‖) := by ring
      rw [hnum, mul_assoc _ (‖f x‖ + ‖g x‖), mul_inv_cancel₀ hfg, mul_one]
  refine (hf.1.add hg.1).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hw : 0 ≤ 1 + ‖x‖ ^ γ := by positivity
  rw [Pi.add_apply, Pi.add_apply, Real.norm_of_nonneg (mul_nonneg hw (norm_nonneg _)), ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw

/-- `MemWeightedL1` is closed under subtraction. -/
theorem MemWeightedL1.sub {γ : ℝ} {f g : E → F} {μ : Measure E}
    (hf : MemWeightedL1 γ f μ) (hg : MemWeightedL1 γ g μ) :
    MemWeightedL1 γ (f - g) μ := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- `MemWeightedL1` is closed under scalar multiplication. -/
theorem MemWeightedL1.smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    {γ : ℝ} (c : 𝕜) {f : E → F} {μ : Measure E} (hf : MemWeightedL1 γ f μ) :
    MemWeightedL1 γ (c • f) μ := by
  refine ⟨?_, hf.2.const_smul c⟩
  have heq : (fun x ↦ (1 + ‖x‖ ^ γ) * ‖(c • f) x‖) =
      fun x ↦ ‖c‖ * ((1 + ‖x‖ ^ γ) * ‖f x‖) := by
    ext x
    simp only [Pi.smul_apply, norm_smul]
    ring
  rw [heq]
  exact hf.1.const_mul ‖c‖

/-- Monotonicity of `MemWeightedL1`: for `0 ≤ γ₁ ≤ γ₂`, `MemWeightedL1 γ₂ f μ` implies
`MemWeightedL1 γ₁ f μ`. -/
theorem MemWeightedL1.mono [OpensMeasurableSpace E] {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hγ : γ₁ ≤ γ₂) {f : E → F} {μ : Measure E} (hf : MemWeightedL1 γ₂ f μ) :
    MemWeightedL1 γ₁ f μ := by
  refine ⟨?_, hf.2⟩
  have hmeas : AEStronglyMeasurable (fun x ↦ (1 + ‖x‖ ^ γ₁) * ‖f x‖) μ :=
    ((continuous_const.add
      (continuous_norm.rpow_const fun _ ↦ Or.inr hγ₁)).aestronglyMeasurable).mul hf.2.norm
  refine (hf.1.const_mul 2).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hle : 1 + ‖x‖ ^ γ₁ ≤ 2 * (1 + ‖x‖ ^ γ₂) := by
    rcases le_total ‖x‖ 1 with hx | hx
    · have h1 : ‖x‖ ^ γ₁ ≤ 1 := Real.rpow_le_one (norm_nonneg x) hx hγ₁
      have h2 : 0 ≤ ‖x‖ ^ γ₂ := Real.rpow_nonneg (norm_nonneg x) γ₂
      linarith
    · have h1 : ‖x‖ ^ γ₁ ≤ ‖x‖ ^ γ₂ := Real.rpow_le_rpow_of_exponent_le hx hγ
      have h2 : 0 ≤ ‖x‖ ^ γ₂ := Real.rpow_nonneg (norm_nonneg x) γ₂
      linarith
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  calc (1 + ‖x‖ ^ γ₁) * ‖f x‖
      ≤ (2 * (1 + ‖x‖ ^ γ₂)) * ‖f x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = 2 * ((1 + ‖x‖ ^ γ₂) * ‖f x‖) := by ring

/-- The weighted $L^1$ norm `weightedL1Norm γ f μ := ∫ x, (1 + ‖x‖ ^ γ) * ‖f x‖ ∂μ`. -/
def weightedL1Norm (γ : ℝ) (f : E → F) (μ : Measure E := by volume_tac) : ℝ :=
  ∫ x, (1 + ‖x‖ ^ γ) * ‖f x‖ ∂μ

/-- Definitional unfolding of `weightedL1Norm`. -/
theorem weightedL1Norm_def (γ : ℝ) (f : E → F) (μ : Measure E) :
    weightedL1Norm γ f μ = ∫ x, (1 + ‖x‖ ^ γ) * ‖f x‖ ∂μ :=
  rfl

/-- The weighted $L^1$ norm of the zero function vanishes. -/
@[simp, grind =]
theorem weightedL1Norm_zero (γ : ℝ) (μ : Measure E) :
    weightedL1Norm γ (0 : E → F) μ = 0 := by
  simp [weightedL1Norm_def]

/-- Negation preserves the weighted $L^1$ norm. -/
@[simp, grind =]
theorem weightedL1Norm_neg (γ : ℝ) (f : E → F) (μ : Measure E) :
    weightedL1Norm γ (-f) μ = weightedL1Norm γ f μ := by
  simp [weightedL1Norm_def]

/-- The weighted $L^1$ norm is always nonnegative. -/
theorem weightedL1Norm_nonneg (γ : ℝ) (f : E → F) (μ : Measure E) :
    0 ≤ weightedL1Norm γ f μ := by
  rw [weightedL1Norm_def]
  exact integral_nonneg fun x ↦ mul_nonneg (by positivity) (norm_nonneg _)

/-- The unweighted $L^1$ norm is bounded by the weighted $L^1$ norm for `f ∈ L^{1,γ}`. -/
theorem l1Norm_le_weightedL1Norm {γ : ℝ} {f : E → F} {μ : Measure E}
    (hf : MemWeightedL1 γ f μ) :
    ∫ x, ‖f x‖ ∂μ ≤ weightedL1Norm γ f μ := by
  rw [weightedL1Norm_def]
  refine integral_mono hf.integrable.norm hf.1 fun x ↦ ?_
  exact le_mul_of_one_le_left (norm_nonneg _)
    (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) γ))

/-- The `γ`-th radial moment integral `∫ x, ‖x‖ ^ γ * ‖f x‖ ∂μ` is bounded by
`weightedL1Norm γ f μ` for `f ∈ L^{1,γ}`. -/
theorem integral_norm_rpow_mul_le_weightedL1Norm {γ : ℝ} {f : E → F} {μ : Measure E}
    (hf : MemWeightedL1 γ f μ) :
    ∫ x, ‖x‖ ^ γ * ‖f x‖ ∂μ ≤ weightedL1Norm γ f μ := by
  rw [weightedL1Norm_def]
  refine integral_mono hf.integrable_norm_rpow_mul hf.1 fun x ↦ ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

/-- Subadditivity of `weightedL1Norm` on `MemWeightedL1`. -/
theorem weightedL1Norm_add_le {γ : ℝ} {f g : E → F} {μ : Measure E}
    (hf : MemWeightedL1 γ f μ) (hg : MemWeightedL1 γ g μ) :
    weightedL1Norm γ (f + g) μ ≤ weightedL1Norm γ f μ + weightedL1Norm γ g μ := by
  rw [weightedL1Norm_def, weightedL1Norm_def, weightedL1Norm_def, ← integral_add hf.1 hg.1]
  refine integral_mono (hf.add hg).1 (hf.1.add hg.1) fun x ↦ ?_
  dsimp only
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

/-- Homogeneity of `weightedL1Norm` under scalar multiplication. -/
theorem weightedL1Norm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (γ : ℝ) (c : 𝕜) (f : E → F) (μ : Measure E) :
    weightedL1Norm γ (c • f) μ = ‖c‖ * weightedL1Norm γ f μ := by
  rw [weightedL1Norm_def, weightedL1Norm_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, norm_smul]
  ring

/-- Quantitative weight monotonicity: for `0 ≤ γ₁ ≤ γ₂` and `f ∈ L^{1,γ₂}`,
`weightedL1Norm γ₁ f μ ≤ 2 * weightedL1Norm γ₂ f μ`. -/
theorem weightedL1Norm_mono [OpensMeasurableSpace E] {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hγ : γ₁ ≤ γ₂) {f : E → F} {μ : Measure E} (hf : MemWeightedL1 γ₂ f μ) :
    weightedL1Norm γ₁ f μ ≤ 2 * weightedL1Norm γ₂ f μ := by
  rw [weightedL1Norm_def, weightedL1Norm_def, ← integral_const_mul]
  refine integral_mono (hf.mono hγ₁ hγ).1 (hf.1.const_mul 2) fun x ↦ ?_
  have hle : 1 + ‖x‖ ^ γ₁ ≤ 2 * (1 + ‖x‖ ^ γ₂) := by
    rcases le_total ‖x‖ 1 with hx | hx
    · have h1 : ‖x‖ ^ γ₁ ≤ 1 := Real.rpow_le_one (norm_nonneg x) hx hγ₁
      have h2 : 0 ≤ ‖x‖ ^ γ₂ := Real.rpow_nonneg (norm_nonneg x) γ₂
      linarith
    · have h1 : ‖x‖ ^ γ₁ ≤ ‖x‖ ^ γ₂ := Real.rpow_le_rpow_of_exponent_le hx hγ
      have h2 : 0 ≤ ‖x‖ ^ γ₂ := Real.rpow_nonneg (norm_nonneg x) γ₂
      linarith
  calc (1 + ‖x‖ ^ γ₁) * ‖f x‖
      ≤ (2 * (1 + ‖x‖ ^ γ₂)) * ‖f x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = 2 * ((1 + ‖x‖ ^ γ₂) * ‖f x‖) := by ring

end WeightedL1

/-! ### Section 2: Angular-Frequency Fourier Transform and Plancherel -/

section AngFourier

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The angular-frequency Fourier transform on a finite-dimensional real inner product space `E`
valued in a complex normed space `F`:
`angFourier f ξ = ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • f x`. -/
def angFourier (f : E → F) (ξ : E) : F :=
  ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • f x

/-- Definitional unfolding of `angFourier`. -/
theorem angFourier_def (f : E → F) (ξ : E) :
    angFourier f ξ = ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • f x :=
  rfl

/-- `angFourier` vanishes on the zero function. -/
@[simp, grind =]
theorem angFourier_zero (ξ : E) : angFourier (0 : E → F) ξ = 0 := by
  simp [angFourier_def]

/-- Evaluation of `angFourier` at frequency `0` equals the total integral. -/
@[simp, grind =]
theorem angFourier_zero_freq (f : E → F) : angFourier f 0 = ∫ x, f x := by
  simp [angFourier_def]

/-- `angFourier` agrees with Mathlib's `𝓕` evaluated at the rescaled frequency `(2 * π)⁻¹ • ξ`. -/
theorem angFourier_eq_fourier (f : E → F) (ξ : E) :
    angFourier f ξ = 𝓕 f ((2 * π)⁻¹ • ξ) := by
  rw [angFourier_def, ← TauCeti.integral_exp_smul_eq_fourier]

/-- `angFourier` commutes with negation. -/
@[simp, grind =]
theorem angFourier_neg (f : E → F) (ξ : E) : angFourier (-f) ξ = -angFourier f ξ := by
  rw [angFourier_eq_fourier, angFourier_eq_fourier, Real.fourier_neg, Pi.neg_apply]

/-- `angFourier` commutes with complex scalar multiplication. -/
@[simp, grind =]
theorem angFourier_smul (c : ℂ) (f : E → F) (ξ : E) :
    angFourier (c • f) ξ = c • angFourier f ξ := by
  rw [angFourier_eq_fourier, angFourier_eq_fourier, Real.fourier_const_smul, Pi.smul_apply]

/-- `angFourier` is additive on integrable functions. -/
theorem angFourier_add {f g : E → F} (hf : Integrable f) (hg : Integrable g) (ξ : E) :
    angFourier (f + g) ξ = angFourier f ξ + angFourier g ξ := by
  rw [angFourier_eq_fourier, angFourier_eq_fourier, angFourier_eq_fourier, hf.fourier_add hg,
    Pi.add_apply]

/-- `angFourier` preserves subtraction on integrable functions. -/
theorem angFourier_sub {f g : E → F} (hf : Integrable f) (hg : Integrable g) (ξ : E) :
    angFourier (f - g) ξ = angFourier f ξ - angFourier g ξ := by
  rw [angFourier_eq_fourier, angFourier_eq_fourier, angFourier_eq_fourier, hf.fourier_sub hg,
    Pi.sub_apply]

/-- Pointwise $L^1 \to L^\infty$ bound for `angFourier`: `‖angFourier f ξ‖ ≤ ∫ x, ‖f x‖`. -/
theorem norm_angFourier_le (f : E → F) (ξ : E) :
    ‖angFourier f ξ‖ ≤ ∫ x, ‖f x‖ := by
  rw [angFourier_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [norm_smul, show -((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The angular-frequency Fourier transform of an integrable function is continuous. -/
theorem continuous_angFourier {f : E → F} (hf : Integrable f) : Continuous (angFourier f) := by
  have heq : angFourier f = fun ξ ↦ 𝓕 f ((2 * π)⁻¹ • ξ) := funext (angFourier_eq_fourier f)
  rw [heq]
  exact hf.continuous_fourier.comp (continuous_const_smul _)

end AngFourier

section AngFourierPlancherel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private lemma norm_sq_lp_eq_integral (g : Lp F 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

/-- **Angular-frequency Plancherel identity on $L^1 \cap L^2$**:
`∫ ξ, ‖angFourier f ξ‖ ^ 2 = (2 * π) ^ (Module.finrank ℝ E) * ∫ x, ‖f x‖ ^ 2`. -/
theorem integral_norm_sq_angFourier_eq {f : E → F} (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ ξ : E, ‖angFourier f ξ‖ ^ 2 =
      (2 * π) ^ (Module.finrank ℝ E) * ∫ x : E, ‖f x‖ ^ 2 := by
  have hres : ∫ ξ : E, ‖angFourier f ξ‖ ^ 2 =
      (2 * π) ^ (Module.finrank ℝ E) * ∫ η : E, ‖𝓕 f η‖ ^ 2 := by
    have hfun : (fun ξ : E ↦ ‖angFourier f ξ‖ ^ 2) = fun ξ : E ↦ ‖𝓕 f ((2 * π)⁻¹ • ξ)‖ ^ 2 := by
      ext ξ
      rw [angFourier_eq_fourier]
    rw [hfun, Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun η : E ↦ ‖𝓕 f η‖ ^ 2) (by positivity), smul_eq_mul]
  have hfourier_sq : ∫ η : E, ‖𝓕 f η‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
    have h1 : ‖𝓕 (hf₂.toLp f)‖ ^ 2 = ∫ η : E, ‖𝓕 f η‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral]
      exact integral_congr_ae ((hf.coeFn_fourier_toLp hf₂).mono fun η hη ↦ by dsimp only; rw [hη])
    have h2 : ‖hf₂.toLp f‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral]
      exact integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← h1, ← h2, Lp.norm_fourier_eq]
  rw [hres, hfourier_sq]

/-- The $L^2$ angular-frequency Fourier transform `angFourierL2 : Lp F 2 volume → Lp F 2 volume`,
defined as the rescaling of Mathlib's `L²` Fourier transform `𝓕 f` at `(2 * π)⁻¹ • ξ`. -/
def angFourierL2 (f : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E) :=
  Lp.compOfMapLeSmul ℂ (measurable_const_smul (2 * π)⁻¹).aemeasurable ENNReal.ofReal_ne_top
    (Measure.map_addHaar_smul volume (inv_ne_zero Real.two_pi_pos.ne')).le (𝓕 f)

/-- Definitional unfolding of `angFourierL2`. -/
theorem angFourierL2_def (f : Lp F 2 (volume : Measure E)) :
    angFourierL2 f =
      Lp.compOfMapLeSmul ℂ (measurable_const_smul (2 * π)⁻¹).aemeasurable ENNReal.ofReal_ne_top
        (Measure.map_addHaar_smul volume (inv_ne_zero Real.two_pi_pos.ne')).le (𝓕 f) :=
  rfl

/-- Almost-everywhere evaluation of `angFourierL2 f` as `ξ ↦ (𝓕 f) ((2 * π)⁻¹ • ξ)`. -/
theorem angFourierL2_ae_eq (f : Lp F 2 (volume : Measure E)) :
    (⇑(angFourierL2 f) : E → F) =ᵐ[volume] fun ξ ↦ (𝓕 f) ((2 * π)⁻¹ • ξ) := by
  rw [angFourierL2_def]
  exact Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul (2 * π)⁻¹).aemeasurable
    ENNReal.ofReal_ne_top
    (Measure.map_addHaar_smul volume (inv_ne_zero Real.two_pi_pos.ne')).le (𝓕 f)

/-- `angFourierL2` maps zero to zero. -/
@[simp, grind =]
theorem angFourierL2_zero :
    angFourierL2 (0 : Lp F 2 (volume : Measure E)) = 0 := by
  rw [angFourierL2_def]
  change (Lp.compOfMapLeSmul ℂ _ _ _) (Lp.fourierTransformₗᵢ E F 0) = 0
  rw [map_zero, map_zero]

/-- `angFourierL2` is additive. -/
theorem angFourierL2_add (f g : Lp F 2 (volume : Measure E)) :
    angFourierL2 (f + g) = angFourierL2 f + angFourierL2 g := by
  rw [angFourierL2_def, angFourierL2_def, angFourierL2_def]
  change (Lp.compOfMapLeSmul ℂ _ _ _) (Lp.fourierTransformₗᵢ E F (f + g)) =
    (Lp.compOfMapLeSmul ℂ _ _ _) (Lp.fourierTransformₗᵢ E F f) +
      (Lp.compOfMapLeSmul ℂ _ _ _) (Lp.fourierTransformₗᵢ E F g)
  rw [map_add, map_add]

/-- `angFourierL2` commutes with negation. -/
@[simp, grind =]
theorem angFourierL2_neg (f : Lp F 2 (volume : Measure E)) :
    angFourierL2 (-f) = -angFourierL2 f := by
  rw [angFourierL2_def, angFourierL2_def]
  change (Lp.compOfMapLeSmul ℂ _ _ _) (Lp.fourierTransformₗᵢ E F (-f)) =
    -((Lp.compOfMapLeSmul ℂ _ _ _) (Lp.fourierTransformₗᵢ E F f))
  rw [map_neg, map_neg]

/-- `angFourierL2` preserves subtraction. -/
theorem angFourierL2_sub (f g : Lp F 2 (volume : Measure E)) :
    angFourierL2 (f - g) = angFourierL2 f - angFourierL2 g := by
  rw [sub_eq_add_neg, angFourierL2_add, angFourierL2_neg, ← sub_eq_add_neg]

/-- `angFourierL2` commutes with complex scalar multiplication. -/
@[simp, grind =]
theorem angFourierL2_smul (c : ℂ) (f : Lp F 2 (volume : Measure E)) :
    angFourierL2 (c • f) = c • angFourierL2 f := by
  rw [angFourierL2_def, angFourierL2_def]
  change (Lp.compOfMapLeSmul ℂ _ _ _) (Lp.fourierTransformₗᵢ E F (c • f)) =
    c • (Lp.compOfMapLeSmul ℂ _ _ _) (Lp.fourierTransformₗᵢ E F f)
  rw [map_smul, map_smul]

/-- **Angular-frequency Plancherel norm identity on $L^2$**:
`‖angFourierL2 f‖ ^ 2 = (2 * π) ^ (Module.finrank ℝ E) * ‖f‖ ^ 2`. -/
theorem norm_sq_angFourierL2 (f : Lp F 2 (volume : Measure E)) :
    ‖angFourierL2 f‖ ^ 2 = (2 * π) ^ (Module.finrank ℝ E) * ‖f‖ ^ 2 := by
  have hel : eLpNorm (angFourierL2 f) 2 volume =
      ENNReal.ofReal ((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) * eLpNorm f 2 volume := by
    rw [eLpNorm_congr_ae (angFourierL2_ae_eq f),
      Measure.eLpNorm_comp_inv_smul volume (⇑(𝓕 f : Lp F 2 (volume : Measure E)))
        Real.two_pi_pos.ne' 2,
      abs_of_pos Real.two_pi_pos, ENNReal.toReal_ofNat]
    have hnorm : eLpNorm (⇑(𝓕 f : Lp F 2 (volume : Measure E))) 2 volume =
        eLpNorm (⇑f) 2 volume := by
      rw [← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
        ← Lp.norm_def, ← Lp.norm_def, Lp.norm_fourier_eq]
    rw [hnorm]
  have hnorm : ‖angFourierL2 f‖ = (2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) * ‖f‖ := by
    rw [Lp.norm_def, hel, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def]
  rw [hnorm, mul_pow, ← Real.rpow_natCast ((2 * π) ^ _), ← Real.rpow_mul (by positivity),
    Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]

/-- Integral form of the $L^2$ angular-frequency Plancherel identity. -/
theorem integral_norm_sq_angFourierL2_eq (f : Lp F 2 (volume : Measure E)) :
    ∫ ξ : E, ‖angFourierL2 f ξ‖ ^ 2 = (2 * π) ^ (Module.finrank ℝ E) * ∫ x : E, ‖f x‖ ^ 2 := by
  rw [← norm_sq_lp_eq_integral (angFourierL2 f), ← norm_sq_lp_eq_integral f, norm_sq_angFourierL2]

/-- On $L^1(E, F) \cap L^2(E, F)$, `angFourierL2 (hf₂.toLp f)` agrees almost everywhere with
`angFourier f`. -/
theorem angFourierL2_toLp_ae_eq {f : E → F} (hf : Integrable f) (hf₂ : MemLp f 2) :
    (⇑(angFourierL2 (hf₂.toLp f)) : E → F) =ᵐ[volume] angFourier f := by
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (2 * π)⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Real.two_pi_pos.ne')
  filter_upwards [angFourierL2_ae_eq (hf₂.toLp f),
    hqmp.ae_eq_comp (hf.coeFn_fourier_toLp hf₂)] with ξ hξ1 hξ2
  dsimp only [Function.comp_apply] at hξ2
  rw [hξ1, hξ2, angFourier_eq_fourier]

end AngFourierPlancherel

/-! ### Section 3: Fourier Transform Moment Remainder Expansions -/

section ExponentialBounds

private lemma norm_cexp_neg_mul_I_sub_one_le_two (t : ℝ) :
    ‖Complex.exp (-((t : ℂ) * Complex.I)) - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, norm_one]
  norm_num

private lemma norm_cexp_neg_mul_I_sub_one_le_abs (t : ℝ) :
    ‖Complex.exp (-((t : ℂ) * Complex.I)) - 1‖ ≤ |t| := by
  have hexp : Complex.exp (-((t : ℂ) * Complex.I)) - 1 =
      Complex.exp (-((t : ℂ) / 2 * Complex.I)) * (-2 * Complex.I * Real.sin (t / 2)) := by
    have hsin : ((Real.sin (t / 2) : ℝ) : ℂ) =
        (Complex.exp (-((t : ℂ) / 2 * Complex.I)) - Complex.exp ((t : ℂ) / 2 * Complex.I)) *
          Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin]
      push_cast
      rw [show -((t : ℂ) / 2) * Complex.I = -((t : ℂ) / 2 * Complex.I) by ring]
    rw [hsin]
    have hadd1 : -((t : ℂ) / 2 * Complex.I) + (t : ℂ) / 2 * Complex.I = 0 := by ring
    have hadd2 : -((t : ℂ) / 2 * Complex.I) + -((t : ℂ) / 2 * Complex.I) =
        -((t : ℂ) * Complex.I) := by ring
    have hI2 : (-2 * Complex.I) * (Complex.I / 2) = (1 : ℂ) := by
      calc (-2 * Complex.I) * (Complex.I / 2) = -(Complex.I ^ 2) := by ring
        _ = 1 := by rw [Complex.I_sq, neg_neg]
    have h_alg (z : ℂ) : z = -2 * Complex.I * (z * Complex.I / 2) := by
      calc z = z * ((-2 * Complex.I) * (Complex.I / 2)) := by rw [hI2, mul_one]
        _ = -2 * Complex.I * (z * Complex.I / 2) := by ring
    calc Complex.exp (-((t : ℂ) * Complex.I)) - 1
        = Complex.exp (-((t : ℂ) / 2 * Complex.I) + -((t : ℂ) / 2 * Complex.I)) -
            Complex.exp (-((t : ℂ) / 2 * Complex.I) + (t : ℂ) / 2 * Complex.I) := by
          rw [hadd1, hadd2, Complex.exp_zero]
      _ = Complex.exp (-((t : ℂ) / 2 * Complex.I)) *
            (Complex.exp (-((t : ℂ) / 2 * Complex.I)) - Complex.exp ((t : ℂ) / 2 * Complex.I)) := by
          rw [Complex.exp_add, Complex.exp_add]; ring
      _ = Complex.exp (-((t : ℂ) / 2 * Complex.I)) *
            (-2 * Complex.I * ((Complex.exp (-((t : ℂ) / 2 * Complex.I)) -
              Complex.exp ((t : ℂ) / 2 * Complex.I)) * Complex.I / 2)) := by
          rw [← h_alg]
  rw [hexp, norm_mul,
    show -((t : ℂ) / 2 * Complex.I) = ((-t / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc 2 * |Real.sin (t / 2)| ≤ 2 * |t / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = |t| := by rw [abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero]

private lemma norm_cexp_neg_mul_I_sub_one_le_rpow {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (t : ℝ) :
    ‖Complex.exp (-((t : ℂ) * Complex.I)) - 1‖ ≤ 2 * |t| ^ γ := by
  rcases le_total |t| 1 with ht | ht
  · refine (norm_cexp_neg_mul_I_sub_one_le_abs t).trans ?_
    rcases eq_or_lt_of_le (abs_nonneg t) with ht0 | ht0
    · rw [← ht0]
      have hnonneg : 0 ≤ 2 * (0 : ℝ) ^ γ := by positivity
      linarith
    · have hr : |t| ^ (1 : ℝ) ≤ |t| ^ γ :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht hγ1
      rw [Real.rpow_one] at hr
      linarith [Real.rpow_nonneg (abs_nonneg t) γ]
  · refine (norm_cexp_neg_mul_I_sub_one_le_two t).trans ?_
    have hr : 1 ≤ |t| ^ γ := Real.one_le_rpow ht hγ0
    linarith

private lemma hasDerivAt_cexp_neg_sub_one_add_mul_I (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ Complex.exp (-((v : ℂ) * Complex.I)) - 1 + (v : ℂ) * Complex.I)
      (Complex.I * (1 - Complex.exp (-((u : ℂ) * Complex.I)))) u := by
  have hexp : HasDerivAt (fun v : ℝ ↦ Complex.exp (-((v : ℂ) * Complex.I)))
      (Complex.exp (-((u : ℂ) * Complex.I)) * (-Complex.I)) u := by
    have hlin : HasDerivAt (fun v : ℝ ↦ -((v : ℂ) * Complex.I)) (-Complex.I) u := by
      refine (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-Complex.I)).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ ?_)).congr_deriv ?_
      · simp [Complex.ofRealCLM_apply]; ring
      · simp [Complex.ofRealCLM_apply]
    exact hlin.cexp
  have hlin2 : HasDerivAt (fun v : ℝ ↦ (v : ℂ) * Complex.I) Complex.I u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
  refine ((hexp.sub_const 1).add hlin2).congr_deriv ?_
  ring

private lemma norm_cexp_neg_mul_I_sub_one_add_mul_I_le_rpow {γ : ℝ} (hγ1 : 1 ≤ γ)
    (hγ2 : γ ≤ 2) (t : ℝ) :
    ‖Complex.exp (-((t : ℂ) * Complex.I)) - 1 + (t : ℂ) * Complex.I‖ ≤ (2 / γ) * |t| ^ γ := by
  have hneg : ∀ s : ℝ, 0 ≤ s →
      ‖Complex.exp (-((s : ℂ) * Complex.I)) - 1 + (s : ℂ) * Complex.I‖ ≤ (2 / γ) * s ^ γ := by
    intro s hs
    let g : ℝ → ℂ := fun u ↦ Complex.exp (-((u : ℂ) * Complex.I)) - 1 + (u : ℂ) * Complex.I
    let g' : ℝ → ℂ := fun u ↦ Complex.I * (1 - Complex.exp (-((u : ℂ) * Complex.I)))
    have hg0 : g 0 = 0 := by simp [g]
    have hg'_cont : Continuous g' := by
      dsimp only [g']
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_cexp_neg_sub_one_add_mul_I u) (hg'_cont.intervalIntegrable 0 s)
    change ∫ y in (0 : ℝ)..s, g' y = g s - g 0 at hftc
    rw [hg0, sub_zero] at hftc
    have hnorm : ‖g s‖ ≤ ∫ u in (0 : ℝ)..s, ‖g' u‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hs
    have hpt : ∀ u ∈ Icc 0 s, ‖g' u‖ ≤ 2 * u ^ (γ - 1) := fun u hu ↦ by
      dsimp only [g']
      rw [norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
      exact (norm_cexp_neg_mul_I_sub_one_le_rpow (γ := γ - 1) (by linarith) (by linarith)
        u).trans_eq (by rw [abs_of_nonneg hu.1])
    have hi1 : IntervalIntegrable (fun u ↦ ‖g' u‖) volume 0 s :=
      hg'_cont.norm.intervalIntegrable 0 s
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ 2 * u ^ (γ - 1)) volume 0 s :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) (by linarith)).const_mul 2
    have hle_int : (∫ u in (0 : ℝ)..s, ‖g' u‖) ≤ ∫ u in (0 : ℝ)..s, 2 * u ^ (γ - 1) :=
      intervalIntegral.integral_mono_on hs hi1 hi2 hpt
    have heval : ∫ u in (0 : ℝ)..s, (2 : ℝ) * u ^ (γ - 1) = (2 / γ) * s ^ γ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      rw [Real.zero_rpow (by linarith), sub_zero, show γ - 1 + 1 = γ by ring]
      ring
    exact hnorm.trans (hle_int.trans_eq heval)
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hneg t ht
  · rw [abs_of_neg ht]
    have hconj : Complex.exp (-((t : ℂ) * Complex.I)) - 1 + (t : ℂ) * Complex.I =
        starRingEnd ℂ (Complex.exp (-(((-t : ℝ) : ℂ) * Complex.I)) - 1 +
          ((-t : ℝ) : ℂ) * Complex.I) := by
      simp only [map_add, map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_conj, map_neg]
      push_cast
      rw [show -((-t : ℂ) * -Complex.I) = -((t : ℂ) * Complex.I) by ring]
      ring
    rw [hconj, Complex.norm_conj]
    exact hneg (-t) (by linarith)

private lemma norm_cexp_neg_mul_I_sub_one_add_mul_I_le_sq (t : ℝ) :
    ‖Complex.exp (-((t : ℂ) * Complex.I)) - 1 + (t : ℂ) * Complex.I‖ ≤ (1 / 2 : ℝ) * t ^ 2 := by
  have hneg : ∀ s : ℝ, 0 ≤ s →
      ‖Complex.exp (-((s : ℂ) * Complex.I)) - 1 + (s : ℂ) * Complex.I‖ ≤ (1 / 2 : ℝ) * s ^ 2 := by
    intro s hs
    let g : ℝ → ℂ := fun u ↦ Complex.exp (-((u : ℂ) * Complex.I)) - 1 + (u : ℂ) * Complex.I
    let g' : ℝ → ℂ := fun u ↦ Complex.I * (1 - Complex.exp (-((u : ℂ) * Complex.I)))
    have hg0 : g 0 = 0 := by simp [g]
    have hg'_cont : Continuous g' := by
      dsimp only [g']
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_cexp_neg_sub_one_add_mul_I u) (hg'_cont.intervalIntegrable 0 s)
    change ∫ y in (0 : ℝ)..s, g' y = g s - g 0 at hftc
    rw [hg0, sub_zero] at hftc
    have hnorm : ‖g s‖ ≤ ∫ u in (0 : ℝ)..s, ‖g' u‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hs
    have hpt : ∀ u ∈ Icc 0 s, ‖g' u‖ ≤ u := fun u hu ↦ by
      dsimp only [g']
      rw [norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
      exact (norm_cexp_neg_mul_I_sub_one_le_abs u).trans_eq (abs_of_nonneg hu.1)
    have hle_int : (∫ u in (0 : ℝ)..s, ‖g' u‖) ≤ ∫ u in (0 : ℝ)..s, u :=
      intervalIntegral.integral_mono_on hs (hg'_cont.norm.intervalIntegrable 0 s)
        (continuous_id.intervalIntegrable 0 s) hpt
    have heval : ∫ u in (0 : ℝ)..s, u = (1 / 2 : ℝ) * s ^ 2 := by
      rw [integral_id, zero_pow two_ne_zero, sub_zero]
      ring
    exact hnorm.trans (hle_int.trans_eq heval)
  rcases le_or_gt 0 t with ht | ht
  · exact hneg t ht
  · have hconj : Complex.exp (-((t : ℂ) * Complex.I)) - 1 + (t : ℂ) * Complex.I =
        starRingEnd ℂ (Complex.exp (-(((-t : ℝ) : ℂ) * Complex.I)) - 1 +
          ((-t : ℝ) : ℂ) * Complex.I) := by
      simp only [map_add, map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_conj, map_neg]
      push_cast
      rw [show -((-t : ℂ) * -Complex.I) = -((t : ℂ) * Complex.I) by ring]
      ring
    rw [hconj, Complex.norm_conj]
    simpa [neg_sq] using hneg (-t) (by linarith)

end ExponentialBounds

section MomentRemainders

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section GeneralCodomain

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **First-order moment remainder bound (`γ ∈ [0, 1]`)** for `angFourier` of a function valued in
a complex normed space `F`:
`‖angFourier f ξ - ∫ x, f x‖ ≤ 2 * ‖ξ‖ ^ γ * weightedL1Norm γ f`. -/
theorem norm_angFourier_sub_integral_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {f : E → F}
    (hf : MemWeightedL1 γ f) (ξ : E) :
    ‖angFourier f ξ - ∫ x, f x‖ ≤ 2 * ‖ξ‖ ^ γ * weightedL1Norm γ f := by
  have hint_exp : Integrable fun x ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • f x :=
    TauCeti.integrable_exp_neg_inner_smul hf.integrable ξ
  rw [angFourier_def, ← integral_sub hint_exp hf.integrable]
  have hsub : (fun x ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • f x - f x) =
      fun x ↦ (Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) • f x := by
    ext x
    rw [sub_smul, one_smul]
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ x : E, ‖(Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) • f x‖ ≤
      (2 * ‖ξ‖ ^ γ) * (‖x‖ ^ γ * ‖f x‖) := fun x ↦ by
    rw [norm_smul]
    have hexp := norm_cexp_neg_mul_I_sub_one_le_rpow hγ0 hγ1 ⟪x, ξ⟫_ℝ
    have hcs : |⟪x, ξ⟫_ℝ| ^ γ ≤ (‖x‖ * ‖ξ‖) ^ γ :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm x ξ) hγ0
    rw [Real.mul_rpow (norm_nonneg x) (norm_nonneg ξ)] at hcs
    calc ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1‖ * ‖f x‖
        ≤ (2 * |⟪x, ξ⟫_ℝ| ^ γ) * ‖f x‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ ≤ (2 * (‖x‖ ^ γ * ‖ξ‖ ^ γ)) * ‖f x‖ := by gcongr
      _ = (2 * ‖ξ‖ ^ γ) * (‖x‖ ^ γ * ‖f x‖) := by ring
  have hmono : ∫ x, ‖(Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) • f x‖ ≤
      ∫ x, (2 * ‖ξ‖ ^ γ) * (‖x‖ ^ γ * ‖f x‖) :=
    integral_mono ((hint_exp.sub hf.integrable).congr (ae_of_all _ fun x ↦ by
      rw [Pi.sub_apply, sub_smul, one_smul])).norm (hf.integrable_norm_rpow_mul.const_mul _) hpt
  refine hmono.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_rpow_mul_le_weightedL1Norm hf) (by positivity)

/-- **Sharp `γ = 1` first-order remainder bound** with constant `1`:
`‖angFourier f ξ - ∫ x, f x‖ ≤ ‖ξ‖ * weightedL1Norm 1 f`. -/
theorem norm_angFourier_sub_integral_one_le {f : E → F} (hf : MemWeightedL1 1 f) (ξ : E) :
    ‖angFourier f ξ - ∫ x, f x‖ ≤ ‖ξ‖ * weightedL1Norm 1 f := by
  have hint_exp : Integrable fun x ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • f x :=
    TauCeti.integrable_exp_neg_inner_smul hf.integrable ξ
  rw [angFourier_def, ← integral_sub hint_exp hf.integrable]
  have hsub : (fun x ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • f x - f x) =
      fun x ↦ (Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) • f x := by
    ext x
    rw [sub_smul, one_smul]
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ x : E, ‖(Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) • f x‖ ≤
      ‖ξ‖ * (‖x‖ ^ (1 : ℝ) * ‖f x‖) := fun x ↦ by
    rw [norm_smul]
    calc ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1‖ * ‖f x‖
        ≤ |⟪x, ξ⟫_ℝ| * ‖f x‖ :=
          mul_le_mul_of_nonneg_right (norm_cexp_neg_mul_I_sub_one_le_abs _) (norm_nonneg _)
      _ ≤ (‖x‖ * ‖ξ‖) * ‖f x‖ := by gcongr; exact abs_real_inner_le_norm x ξ
      _ = ‖ξ‖ * (‖x‖ ^ (1 : ℝ) * ‖f x‖) := by rw [Real.rpow_one]; ring
  have hmono : ∫ x, ‖(Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) • f x‖ ≤
      ∫ x, ‖ξ‖ * (‖x‖ ^ (1 : ℝ) * ‖f x‖) :=
    integral_mono ((hint_exp.sub hf.integrable).congr (ae_of_all _ fun x ↦ by
      rw [Pi.sub_apply, sub_smul, one_smul])).norm (hf.integrable_norm_rpow_mul.const_mul _) hpt
  refine hmono.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_rpow_mul_le_weightedL1Norm hf) (norm_nonneg _)

end GeneralCodomain

section RealValued

/-- Real-valued specialization of `norm_angFourier_sub_integral_le` for `γ ∈ [0, 1]`. -/
theorem norm_angFourier_ofReal_sub_integral_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : E → ℝ} (hf : MemWeightedL1 γ f) (ξ : E) :
    ‖angFourier (fun x ↦ (f x : ℂ)) ξ - ((∫ x, f x : ℝ) : ℂ)‖ ≤
      2 * ‖ξ‖ ^ γ * weightedL1Norm γ f := by
  have hfc : MemWeightedL1 γ (fun x ↦ (f x : ℂ)) := by
    rw [memWeightedL1_iff] at hf ⊢
    refine ⟨hf.1.ofReal, ?_⟩
    simpa [Complex.norm_real] using hf.2
  have hnorm : weightedL1Norm γ (fun x ↦ (f x : ℂ)) = weightedL1Norm γ f := by
    simp [weightedL1Norm_def]
  have hint_c : ((∫ x, f x : ℝ) : ℂ) = ∫ x, (f x : ℂ) := integral_ofReal.symm
  rw [hint_c, ← hnorm]
  exact norm_angFourier_sub_integral_le hγ0 hγ1 hfc ξ

/-- Real-valued specialization of `norm_angFourier_sub_integral_one_le` for `γ = 1`. -/
theorem norm_angFourier_ofReal_sub_integral_one_le {f : E → ℝ} (hf : MemWeightedL1 1 f)
    (ξ : E) :
    ‖angFourier (fun x ↦ (f x : ℂ)) ξ - ((∫ x, f x : ℝ) : ℂ)‖ ≤
      ‖ξ‖ * weightedL1Norm 1 f := by
  have hfc : MemWeightedL1 1 (fun x ↦ (f x : ℂ)) := by
    rw [memWeightedL1_iff] at hf ⊢
    refine ⟨hf.1.ofReal, ?_⟩
    simpa [Complex.norm_real] using hf.2
  have hnorm : weightedL1Norm 1 (fun x ↦ (f x : ℂ)) = weightedL1Norm 1 f := by
    simp [weightedL1Norm_def]
  have hint_c : ((∫ x, f x : ℝ) : ℂ) = ∫ x, (f x : ℂ) := integral_ofReal.symm
  rw [hint_c, ← hnorm]
  exact norm_angFourier_sub_integral_one_le hfc ξ

/-- If `f : E → ℝ` lies in `MemWeightedL1 γ f` with `1 ≤ γ`, then the vector-valued first-moment
integrand `x ↦ f x • x` is integrable. -/
theorem integrable_smul_id_of_memWeightedL1 {γ : ℝ} (hγ : 1 ≤ γ) {f : E → ℝ}
    (hf : MemWeightedL1 γ f) : Integrable (fun x ↦ f x • x) := by
  refine hf.1.mono' (hf.2.smul continuous_id.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hle : ‖x‖ ≤ 1 + ‖x‖ ^ γ := by
    rcases le_total ‖x‖ 1 with hx | hx
    · exact hx.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) γ))
    · exact (Real.rpow_one ‖x‖ ▸ Real.rpow_le_rpow_of_exponent_le hx hγ).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [norm_smul, Real.norm_eq_abs, mul_comm |f x| ‖x‖]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

private lemma angFourier_sub_firstMoment_eq_integral {γ : ℝ} (hγ1 : 1 ≤ γ) {f : E → ℝ}
    (hf : MemWeightedL1 γ f) (ξ : E) :
    angFourier (fun x ↦ (f x : ℂ)) ξ -
        (((∫ x, f x : ℝ) : ℂ) - Complex.I * (⟪ξ, ∫ x, f x • x⟫_ℝ : ℂ)) =
      ∫ x : E, (Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1 +
          (⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (f x : ℂ) ∧
      Integrable fun x : E ↦
        (Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1 +
          (⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (f x : ℂ) := by
  have hint_f : Integrable f := hf.integrable
  have hint_fx : Integrable fun x : E ↦ f x • x := integrable_smul_id_of_memWeightedL1 hγ1 hf
  have hint_inner : Integrable fun x : E ↦ f x * ⟪x, ξ⟫_ℝ := by
    have h := (innerSL ℝ ξ).integrable_comp hint_fx
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp [innerSL_apply_apply, real_inner_comm]
  have hP1 : ⟪ξ, ∫ x, f x • x⟫_ℝ = ∫ x, f x * ⟪x, ξ⟫_ℝ := by
    have h := ((innerSL ℝ ξ).integral_comp_comm hint_fx).symm
    refine h.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    simp [innerSL_apply_apply, real_inner_comm]
  have hint_c : Integrable fun x : E ↦ (f x : ℂ) := hint_f.ofReal
  have hint_ic : Integrable fun x : E ↦ Complex.I * ((f x * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) :=
    hint_inner.ofReal.const_mul Complex.I
  have hint_exp : Integrable fun x : E ↦
      Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • (f x : ℂ) :=
    TauCeti.integrable_exp_neg_inner_smul hint_c ξ
  have hint_ofReal_f : ((∫ x, f x : ℝ) : ℂ) = ∫ x, (f x : ℂ) := integral_ofReal.symm
  have hint_ofReal_fx : ((∫ x, f x * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) = ∫ x, ((f x * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) :=
    integral_ofReal.symm
  have hint_sub : Integrable
      (fun x : E ↦ (f x : ℂ) - Complex.I * ((f x * ⟪x, ξ⟫_ℝ : ℝ) : ℂ)) :=
    hint_c.sub hint_ic
  refine ⟨?_, ?_⟩
  · rw [angFourier_def, hP1, hint_ofReal_f, hint_ofReal_fx, ← integral_const_mul,
      ← integral_sub hint_c hint_ic, ← integral_sub hint_exp hint_sub]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, Complex.ofReal_mul]
    ring
  · refine (hint_exp.sub hint_sub).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply, smul_eq_mul, Complex.ofReal_mul]
    ring

/-- **Ikehata–Michihisa second-order Fourier moment remainder bound (`γ ∈ [1, 2]`)**:
for `f : E → ℝ` with `MemWeightedL1 γ f` and `1 ≤ γ ≤ 2`, setting `P := ∫ x, f x` and
`P₁ := ∫ x, f x • x`, we have for all `ξ : E`:
`‖angFourier (fun x ↦ (f x : ℂ)) ξ - ((P : ℂ) - Complex.I * (⟪ξ, P₁⟫_ℝ : ℂ))‖` is at most
`(2 / γ) * ‖ξ‖ ^ γ * weightedL1Norm γ f`. -/
theorem norm_angFourier_sub_firstMoment_le {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ 2)
    {f : E → ℝ} (hf : MemWeightedL1 γ f) (ξ : E) :
    ‖angFourier (fun x ↦ (f x : ℂ)) ξ -
        (((∫ x, f x : ℝ) : ℂ) - Complex.I * (⟪ξ, ∫ x, f x • x⟫_ℝ : ℂ))‖ ≤
      (2 / γ) * ‖ξ‖ ^ γ * weightedL1Norm γ f := by
  obtain ⟨hid, hint_lhs⟩ := angFourier_sub_firstMoment_eq_integral hγ1 hf ξ
  rw [hid]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ x : E,
      ‖(Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1 + (⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
          (f x : ℂ)‖ ≤
        ((2 / γ) * ‖ξ‖ ^ γ) * (‖x‖ ^ γ * ‖f x‖) := fun x ↦ by
    rw [norm_mul, Complex.norm_real]
    have hexp := norm_cexp_neg_mul_I_sub_one_add_mul_I_le_rpow hγ1 hγ2 ⟪x, ξ⟫_ℝ
    have hcs : |⟪x, ξ⟫_ℝ| ^ γ ≤ (‖x‖ * ‖ξ‖) ^ γ :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm x ξ) (by linarith)
    rw [Real.mul_rpow (norm_nonneg x) (norm_nonneg ξ)] at hcs
    calc ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1 + (⟪x, ξ⟫_ℝ : ℂ) * Complex.I‖ *
            ‖f x‖
        ≤ ((2 / γ) * |⟪x, ξ⟫_ℝ| ^ γ) * ‖f x‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ ≤ ((2 / γ) * (‖x‖ ^ γ * ‖ξ‖ ^ γ)) * ‖f x‖ := by gcongr
      _ = ((2 / γ) * ‖ξ‖ ^ γ) * (‖x‖ ^ γ * ‖f x‖) := by ring
  have hmono := integral_mono hint_lhs.norm (hf.integrable_norm_rpow_mul.const_mul _) hpt
  refine hmono.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_rpow_mul_le_weightedL1Norm hf) (by positivity)

/-- **Sharp `γ = 2` Ikehata–Michihisa remainder bound** with constant `1 / 2`:
`‖angFourier (fun x ↦ (f x : ℂ)) ξ - ((P : ℂ) - Complex.I * (⟪ξ, P₁⟫_ℝ : ℂ))‖` is at most
`(1 / 2) * ‖ξ‖ ^ 2 * weightedL1Norm 2 f`. -/
theorem norm_angFourier_sub_firstMoment_two_le {f : E → ℝ} (hf : MemWeightedL1 2 f) (ξ : E) :
    ‖angFourier (fun x ↦ (f x : ℂ)) ξ -
        (((∫ x, f x : ℝ) : ℂ) - Complex.I * (⟪ξ, ∫ x, f x • x⟫_ℝ : ℂ))‖ ≤
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * weightedL1Norm 2 f := by
  obtain ⟨hid, hint_lhs⟩ := angFourier_sub_firstMoment_eq_integral one_le_two hf ξ
  rw [hid]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ x : E,
      ‖(Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1 + (⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
          (f x : ℂ)‖ ≤
        ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) * (‖x‖ ^ (2 : ℝ) * ‖f x‖) := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.rpow_two]
    have hexp := norm_cexp_neg_mul_I_sub_one_add_mul_I_le_sq ⟪x, ξ⟫_ℝ
    have hcs : ⟪x, ξ⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [← sq_abs ⟪x, ξ⟫_ℝ, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2
    calc ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1 + (⟪x, ξ⟫_ℝ : ℂ) * Complex.I‖ *
            ‖f x‖
        ≤ ((1 / 2 : ℝ) * ⟪x, ξ⟫_ℝ ^ 2) * ‖f x‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ ≤ ((1 / 2 : ℝ) * (‖x‖ ^ 2 * ‖ξ‖ ^ 2)) * ‖f x‖ := by gcongr
      _ = ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) * (‖x‖ ^ 2 * ‖f x‖) := by ring
  have hmono := integral_mono hint_lhs.norm (hf.integrable_norm_rpow_mul.const_mul _) hpt
  refine hmono.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_rpow_mul_le_weightedL1Norm hf) (by positivity)

/-- **Vanishing-moments corollary** on `EuclideanSpace ℝ (Fin n)`: if `f ∈ L^{1,γ}` (`1 ≤ γ ≤ 2`)
has vanishing total mass `∫ x, f x = 0` and vanishing coordinate first moments
`∀ j : Fin n, ∫ x, x j * f x = 0`, then
`‖angFourier (fun x ↦ (f x : ℂ)) ξ‖ ≤ 2 * ‖ξ‖ ^ γ * weightedL1Norm γ f`. -/
theorem norm_angFourier_ofReal_le_of_moments_zero {n : ℕ} {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ 2)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemWeightedL1 γ f) (hP0 : ∫ x, f x = 0)
    (hP1 : ∀ j : Fin n, ∫ x, x j * f x = 0) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖angFourier (fun x ↦ (f x : ℂ)) ξ‖ ≤ 2 * ‖ξ‖ ^ γ * weightedL1Norm γ f := by
  have hint_fx : Integrable fun x : EuclideanSpace ℝ (Fin n) ↦ f x • x :=
    integrable_smul_id_of_memWeightedL1 hγ1 hf
  have hvec0 : (∫ x : EuclideanSpace ℝ (Fin n), f x • x) = 0 := by
    ext j
    have hproj : (∫ x : EuclideanSpace ℝ (Fin n), f x • x) j = ∫ x, x j * f x := by
      have hc := ((EuclideanSpace.proj j).integral_comp_comm hint_fx).symm
      refine hc.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      simp [EuclideanSpace.proj, smul_eq_mul, mul_comm]
    rw [hproj, hP1 j, PiLp.zero_apply]
  have hrem := norm_angFourier_sub_firstMoment_le hγ1 hγ2 hf ξ
  rw [hP0, hvec0, inner_zero_right, Complex.ofReal_zero, mul_zero, sub_zero, sub_zero] at hrem
  have h2γ : 2 / γ ≤ 2 := div_le_self zero_le_two hγ1
  exact hrem.trans (by
    gcongr
    exact weightedL1Norm_nonneg γ f volume)

end RealValued

end MomentRemainders

end MeasureTheory
