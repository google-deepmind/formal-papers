/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Anisotropic Distance and Riesz $\alpha$-Capacity on the Unit Sphere

This module develops potential-theoretic capacity with respect to the anisotropic (Korányi)
pseudodistance on the unit sphere $\mathbb{S}_E = \{z \in E : \|z\| = 1\}$ of a complex inner
product space $E$:

1. **Anisotropic pseudodistance**:
   `Complex.anisotropicDist ζ η = Real.sqrt ‖(1 : ℂ) - inner ℂ ζ η‖`, together with its
   nonnegativity, symmetry, invariance under complex linear isometries, diameter bound
   `‖1 - ⟪ζ, η⟫‖ ≤ 2` on the unit sphere, and Euclidean comparison
   `‖ζ - η‖ ^ 2 ≤ 2 * ‖1 - ⟪ζ, η⟫‖`.
2. **Riesz $\alpha$-kernel**:
   `Complex.rieszSphereKernel n α t`, equal to `t ^ (α - n)` for `0 < α < n`, `log(e / t)` at the
   critical index `α = n` (and for `α ≥ n`), and `⊤` for `t ≤ 0`, with antitonicity on `(0, ∞)`
   for `α ≤ n` and quasi-submultiplicative scaling bounds on `(0, 2]`.
3. **Riesz $\alpha$-energy and Riesz $\alpha$-capacity**:
   `Complex.rieszSphereEnergy n α μ` and `Complex.rieszSphereCap n α S`, including pushforward
   invariance under measurable maps, monotonicity, compactness characterization of positive
   capacity, and positivity transfer under lower anisotropic distortion
   `c * ‖1 - ⟪ζ, η⟫‖ ≤ ‖1 - ⟪f ζ, f η⟫‖` (`Complex.rieszSphereCap_pos_of_anisotropic_domination`).
4. **Singleton collapse and positive unit-circle witness**:
   `Complex.rieszSphereEnergy_dirac_of_norm_eq_one` and `Complex.rieszSphereCap_singleton_eq_zero`
   (point masses on the unit sphere have infinite energy and zero capacity), alongside
   `Complex.exists_rieszSphereEnergy_lt_top_sphere_complex` and
   `Complex.rieszSphereCap_sphere_complex_pos` exhibiting finite energy and strictly positive
   Riesz $\alpha$-capacity for $0 < \alpha < 1$ on the unit sphere in $\mathbb{C}$.

## Main declarations

* `Complex.anisotropicDist`, `Complex.anisotropicDist_def`, `Complex.anisotropicDist_nonneg`,
  `Complex.anisotropicDist_self_of_norm_eq_one`, `Complex.anisotropicDist_symm`,
  `Complex.anisotropicDist_comp_linearIsometryEquiv`, `Complex.anisotropicDist_sq_eq`,
  `Complex.norm_one_sub_inner_le_two`, `Complex.norm_sub_sq_le_two_mul_anisotropicDist_sq`,
  `Complex.norm_one_sub_inner_eq_zero_iff`, `Complex.anisotropicDist_eq_zero_iff`:
  anisotropic pseudodistance and unit-sphere metric inequalities.
* `Complex.rieszSphereKernel`, `Complex.rieszSphereKernel_def`,
  `Complex.rieszSphereKernel_of_nonpos`, `Complex.rieszSphereKernel_of_lt`,
  `Complex.rieszSphereKernel_of_eq`, `Complex.rieszSphereKernel_antitone_on_Ioi`,
  `Complex.rieszSphereKernel_mul_le`, `Complex.measurable_rieszSphereKernel`:
  Riesz $\alpha$-kernel on $(0, \infty)$ and scaling estimates on $(0, 2]$.
* `Complex.rieszSphereEnergy`, `Complex.rieszSphereEnergy_def`, `Complex.rieszSphereEnergy_map`:
  Riesz $\alpha$-energy of Borel measures and pushforward formula.
* `Complex.rieszSphereCap`, `Complex.rieszSphereCap_def`, `Complex.rieszSphereCap_mono`,
  `Complex.rieszSphereCap_empty`, `Complex.rieszSphereCap_pos_of_mem_compact`,
  `Complex.rieszSphereCap_pos_iff`, `Complex.rieszSphereCap_pos_of_anisotropic_domination`:
  Riesz $\alpha$-capacity and positivity preservation under lower anisotropic bounds.
* `Complex.rieszSphereEnergy_dirac_of_norm_eq_one`, `Complex.rieszSphereCap_singleton_eq_zero`,
  `Complex.exists_rieszSphereEnergy_lt_top_sphere_complex`,
  `Complex.rieszSphereCap_sphere_complex_pos`:
  negative singleton witnesses and positive unit-circle arc witness.

Structured outline in
Following W. S. Cohn and I. E. Verbitsky, *Nonlinear
potential theory on the unit ball of $\mathbb{C}^n$* (1995); D. Pestana and J. M. Rodríguez,
*Capacity distortion by inner functions in the unit ball of $\mathbb{C}^n$*, Michigan Math. J. 44
(1997), 125–137; and O. El-Fallah, K. Kellay, J. Mashreghi, and T. Ransford, *A Primer on the
Dirichlet Space*, Cambridge Univ. Press, 2014, Chapter 2.

## References

* Dimitrios Vavitsas, Konstantinos Zarvalis, *Non-cyclicity and polynomials in Dirichlet-type
  spaces of the unit ball*, arXiv:2405.03020 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### 1. Anisotropic Pseudodistance -/

section AnisotropicDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The anisotropic (Korányi) pseudodistance `d(ζ, η) = √‖1 - ⟪ζ, η⟫‖` on a complex inner
product space `E`. On the unit sphere `Metric.sphere (0 : E) 1`, `d` is a quasi-metric
controlling the Euclidean distance via `‖ζ - η‖ ^ 2 ≤ 2 * d(ζ, η) ^ 2`. -/
noncomputable def anisotropicDist (ζ η : E) : ℝ :=
  Real.sqrt ‖(1 : ℂ) - inner ℂ ζ η‖

/-- Definitional unfolding of `Complex.anisotropicDist`. -/
theorem anisotropicDist_def (ζ η : E) :
    anisotropicDist ζ η = Real.sqrt ‖(1 : ℂ) - inner ℂ ζ η‖ :=
  rfl

/-- Nonnegativity of `Complex.anisotropicDist`. -/
@[simp]
theorem anisotropicDist_nonneg (ζ η : E) : 0 ≤ anisotropicDist ζ η :=
  Real.sqrt_nonneg _

/-- On the unit sphere (`‖ζ‖ = 1`), the diagonal anisotropic distance `anisotropicDist ζ ζ`
vanishes. -/
@[simp]
theorem anisotropicDist_self_of_norm_eq_one {ζ : E} (hζ : ‖ζ‖ = 1) :
    anisotropicDist ζ ζ = 0 := by
  rw [anisotropicDist_def, inner_self_eq_norm_sq_to_K, hζ]
  simp

/-- Symmetry of `Complex.anisotropicDist`. -/
theorem anisotropicDist_symm (ζ η : E) : anisotropicDist ζ η = anisotropicDist η ζ := by
  have h : (1 : ℂ) - inner ℂ η ζ = starRingEnd ℂ ((1 : ℂ) - inner ℂ ζ η) := by
    simp [inner_conj_symm]
  rw [anisotropicDist_def, anisotropicDist_def, h, RCLike.norm_conj]

/-- Invariance of `Complex.anisotropicDist` under complex linear isometries. -/
@[simp]
theorem anisotropicDist_comp_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] (U : E ≃ₗᵢ[ℂ] E') (ζ η : E) :
    anisotropicDist (U ζ) (U η) = anisotropicDist ζ η := by
  simp [anisotropicDist_def, U.inner_map_map]

/-- Square of `Complex.anisotropicDist` equals `‖1 - ⟪ζ, η⟫‖`. -/
@[simp]
theorem anisotropicDist_sq_eq (ζ η : E) :
    anisotropicDist ζ η ^ 2 = ‖(1 : ℂ) - inner ℂ ζ η‖ :=
  Real.sq_sqrt (norm_nonneg _)

/-- Diameter bound on the unit sphere: `‖1 - ⟪ζ, η⟫‖ ≤ 2` whenever `‖ζ‖ = 1` and `‖η‖ = 1`. -/
theorem norm_one_sub_inner_le_two {ζ η : E} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ‖(1 : ℂ) - inner ℂ ζ η‖ ≤ 2 := by
  calc
    ‖(1 : ℂ) - inner ℂ ζ η‖ ≤ ‖(1 : ℂ)‖ + ‖inner ℂ ζ η‖ := norm_sub_le _ _
    _ ≤ 1 + ‖ζ‖ * ‖η‖ := by simpa using norm_inner_le_norm ζ η
    _ = 2 := by rw [hζ, hη]; norm_num

/-- Euclidean distance comparison on the unit sphere: for `‖ζ‖ = 1` and `‖η‖ = 1`,
`‖ζ - η‖ ^ 2 ≤ 2 * ‖1 - ⟪ζ, η⟫‖`. -/
theorem norm_sub_sq_le_two_mul_anisotropicDist_sq {ζ η : E} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ‖ζ - η‖ ^ 2 ≤ 2 * ‖(1 : ℂ) - inner ℂ ζ η‖ := by
  have h1 : (inner ℂ (ζ - η) (ζ - η)).re = ‖ζ - η‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : inner ℂ (ζ - η) (ζ - η) =
      inner ℂ ζ ζ - inner ℂ ζ η - inner ℂ η ζ + inner ℂ η η := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hζζ : (inner ℂ ζ ζ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hζ]
    norm_num
  have hηη : (inner ℂ η η).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hη]
    norm_num
  have hηζ : (inner ℂ η ζ).re = (inner ℂ ζ η).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have h3 : ‖ζ - η‖ ^ 2 = 2 * ((1 : ℂ) - inner ℂ ζ η).re := by
    rw [← h1, h2]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hζζ, hηη, hηζ]
    ring
  have h4 : ((1 : ℂ) - inner ℂ ζ η).re ≤ ‖(1 : ℂ) - inner ℂ ζ η‖ :=
    Complex.re_le_norm _
  linarith

/-- Separation on the unit sphere: for `‖ζ‖ = 1` and `‖η‖ = 1`, `‖1 - ⟪ζ, η⟫‖ = 0` iff
`ζ = η`. -/
theorem norm_one_sub_inner_eq_zero_iff {ζ η : E} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ‖(1 : ℂ) - inner ℂ ζ η‖ = 0 ↔ ζ = η := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ ?_⟩
  · have hsq : ‖ζ - η‖ ^ 2 ≤ 0 := by
      simpa [h0] using norm_sub_sq_le_two_mul_anisotropicDist_sq hζ hη
    have hnorm : ‖ζ - η‖ = 0 := by nlinarith [norm_nonneg (ζ - η)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · subst hEq
    have h0 := anisotropicDist_self_of_norm_eq_one hζ
    rw [← anisotropicDist_sq_eq, h0]
    norm_num

/-- Definiteness of `Complex.anisotropicDist` on the unit sphere: for `‖ζ‖ = 1` and `‖η‖ = 1`,
`anisotropicDist ζ η = 0 ↔ ζ = η`. -/
theorem anisotropicDist_eq_zero_iff {ζ η : E} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    anisotropicDist ζ η = 0 ↔ ζ = η := by
  rw [← sq_eq_zero_iff, anisotropicDist_sq_eq, norm_one_sub_inner_eq_zero_iff hζ hη]

end AnisotropicDist

/-! ### 2. Riesz $\alpha$-Kernel -/

section RieszKernel

/-- The Riesz `α`-kernel on the unit sphere in `ℂ^n`: for `t > 0`, `k_{n, α}(t) = t ^ (α - n)`
when `α < n` and `k_{n, α}(t) = log(e / t)` when `α ≥ n` (in particular at the critical index
`α = n`), extended by `⊤` for `t ≤ 0`. -/
noncomputable def rieszSphereKernel (n : ℕ) (α t : ℝ) : ℝ≥0∞ :=
  if t ≤ 0 then ⊤
  else if α < (n : ℝ) then ENNReal.ofReal (t ^ (α - (n : ℝ)))
  else ENNReal.ofReal (Real.log (Real.exp 1 / t))

/-- Definitional unfolding of `Complex.rieszSphereKernel`. -/
theorem rieszSphereKernel_def (n : ℕ) (α t : ℝ) :
    rieszSphereKernel n α t =
      if t ≤ 0 then ⊤
      else if α < (n : ℝ) then ENNReal.ofReal (t ^ (α - (n : ℝ)))
      else ENNReal.ofReal (Real.log (Real.exp 1 / t)) :=
  rfl

/-- Evaluation of `Complex.rieszSphereKernel` for nonpositive arguments `t ≤ 0`. -/
@[simp]
theorem rieszSphereKernel_of_nonpos {n : ℕ} {α t : ℝ} (ht : t ≤ 0) :
    rieszSphereKernel n α t = ⊤ := by
  simp [rieszSphereKernel_def, ht]

/-- Evaluation of `Complex.rieszSphereKernel` in the subcritical regime `0 < t` and `α < n`. -/
theorem rieszSphereKernel_of_lt {n : ℕ} {α t : ℝ} (ht : 0 < t) (hα : α < (n : ℝ)) :
    rieszSphereKernel n α t = ENNReal.ofReal (t ^ (α - (n : ℝ))) := by
  simp [rieszSphereKernel_def, not_le.mpr ht, hα]

/-- Evaluation of `Complex.rieszSphereKernel` at the critical logarithmic index `α = n`
for `0 < t`. -/
theorem rieszSphereKernel_of_eq {n : ℕ} {t : ℝ} (ht : 0 < t) :
    rieszSphereKernel n (n : ℝ) t = ENNReal.ofReal (Real.log (Real.exp 1 / t)) := by
  simp [rieszSphereKernel_def, not_le.mpr ht]

/-- Antitonicity of `Complex.rieszSphereKernel n α` on `(0, ∞)` whenever `α ≤ n`. -/
theorem rieszSphereKernel_antitone_on_Ioi {n : ℕ} {α : ℝ} (hα : α ≤ (n : ℝ)) :
    AntitoneOn (rieszSphereKernel n α) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have ht₁' : 0 < t₁ := ht₁
  have ht₂' : 0 < t₂ := ht₂
  by_cases hαlt : α < (n : ℝ)
  · rw [rieszSphereKernel_of_lt ht₁' hαlt, rieszSphereKernel_of_lt ht₂' hαlt]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos ht₁' ht₁₂ (sub_nonpos.mpr hα))
  · simp only [rieszSphereKernel_def, not_le.mpr ht₂', not_le.mpr ht₁', hαlt, ↓reduceIte]
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log (div_pos (Real.exp_pos 1) ht₂') ?_)
    exact div_le_div_of_nonneg_left (Real.exp_pos 1).le ht₁' ht₁₂

/-- Scaling estimate for `Complex.rieszSphereKernel` on `(0, 2]`: for `0 < α ≤ n` and
`0 < c ≤ 1`, there exists `C > 0` such that `k_{n, α}(c * t) ≤ C * k_{n, α}(t)` for all
`t ∈ (0, 2]`. -/
theorem rieszSphereKernel_mul_le {n : ℕ} {α c : ℝ} (hα₀ : 0 < α) (hαn : α ≤ (n : ℝ))
    (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 2,
        rieszSphereKernel n α (c * t) ≤ ENNReal.ofReal C * rieszSphereKernel n α t := by
  set L₀ : ℝ := Real.log (Real.exp 1 / 2)
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hL₀ : 0 < L₀ := Real.log_pos ((one_lt_div (by norm_num)).mpr hexp2)
  have hlogc : 0 ≤ Real.log (1 / c) := Real.log_nonneg ((one_le_div hc₀).mpr hc₁)
  have hcpow : c ^ (α - (n : ℝ)) ≤ c ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hc₀ hc₁ (by linarith)
  set C : ℝ := c ^ (-(n : ℝ)) + 1 + Real.log (1 / c) / L₀
  have hC : 0 < C := by
    have hp : 0 < c ^ (-(n : ℝ)) := Real.rpow_pos_of_pos hc₀ _
    have hq : 0 ≤ Real.log (1 / c) / L₀ := div_nonneg hlogc hL₀.le
    linarith
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rcases ht with ⟨ht₀, ht₂⟩
  have hct : 0 < c * t := mul_pos hc₀ ht₀
  by_cases hαlt : α < (n : ℝ)
  · rw [rieszSphereKernel_of_lt hct hαlt, rieszSphereKernel_of_lt ht₀ hαlt,
      ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow hc₀.le ht₀.le]
    have hC1 : c ^ (α - (n : ℝ)) ≤ C := by
      have : 0 ≤ Real.log (1 / c) / L₀ := div_nonneg hlogc hL₀.le
      linarith
    exact mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg ht₀.le _)
  · have hαeq : α = (n : ℝ) := le_antisymm hαn (not_lt.mp hαlt)
    subst hαeq
    rw [rieszSphereKernel_of_eq hct, rieszSphereKernel_of_eq ht₀, ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiv : Real.exp 1 / (c * t) = (1 / c) * (Real.exp 1 / t) := by ring
    rw [hdiv, Real.log_mul (one_div_pos.mpr hc₀).ne' (div_pos (Real.exp_pos 1) ht₀).ne']
    have hlogt : L₀ ≤ Real.log (Real.exp 1 / t) :=
      Real.log_le_log (div_pos (Real.exp_pos 1) (by norm_num))
        (div_le_div_of_nonneg_left (Real.exp_pos 1).le ht₀ ht₂)
    have h1 : Real.log (1 / c) ≤ (Real.log (1 / c) / L₀) * Real.log (Real.exp 1 / t) := by
      calc
        Real.log (1 / c) = (Real.log (1 / c) / L₀) * L₀ := by
          rw [div_mul_cancel₀ _ hL₀.ne']
        _ ≤ (Real.log (1 / c) / L₀) * Real.log (Real.exp 1 / t) :=
          mul_le_mul_of_nonneg_left hlogt (div_nonneg hlogc hL₀.le)
    have h2 : 1 + Real.log (1 / c) / L₀ ≤ C := by
      have : 0 < c ^ (-(n : ℝ)) := Real.rpow_pos_of_pos hc₀ _
      linarith
    have h3 : (1 + Real.log (1 / c) / L₀) * Real.log (Real.exp 1 / t) ≤
        C * Real.log (Real.exp 1 / t) :=
      mul_le_mul_of_nonneg_right h2 (le_trans hL₀.le hlogt)
    linarith

/-- Borel measurability of `Complex.rieszSphereKernel n α` as a function `ℝ → ℝ≥0∞`. -/
theorem measurable_rieszSphereKernel (n : ℕ) (α : ℝ) :
    Measurable (rieszSphereKernel n α) := by
  by_cases hα : α < (n : ℝ)
  · have hfn : rieszSphereKernel n α =
        fun t ↦ if t ≤ 0 then ⊤ else ENNReal.ofReal (t ^ (α - (n : ℝ))) := by
      ext t
      simp [rieszSphereKernel_def, hα]
    rw [hfn]
    exact Measurable.ite measurableSet_Iic measurable_const
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  · have hfn : rieszSphereKernel n α =
        fun t ↦ if t ≤ 0 then ⊤ else ENNReal.ofReal (Real.log (Real.exp 1 / t)) := by
      ext t
      simp [rieszSphereKernel_def, hα]
    rw [hfn]
    exact Measurable.ite measurableSet_Iic measurable_const
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_log.comp (measurable_const.div measurable_id)))

end RieszKernel

/-! ### 3. Riesz $\alpha$-Energy -/

section RieszEnergy

/-- The Riesz `α`-energy of a measure `μ` on a complex inner product space `E`, defined as
`I_{n, α}(μ) = ∬ k_{n, α}(‖1 - ⟪ζ, η⟫‖) dμ(ζ) dμ(η)`. -/
noncomputable def rieszSphereEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] (n : ℕ) (α : ℝ) (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻ p : E × E, rieszSphereKernel n α ‖(1 : ℂ) - inner ℂ p.1 p.2‖ ∂(μ.prod μ)

/-- Definitional unfolding of `Complex.rieszSphereEnergy`. -/
theorem rieszSphereEnergy_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] (n : ℕ) (α : ℝ) (μ : Measure E) :
    rieszSphereEnergy n α μ =
      ∫⁻ p : E × E, rieszSphereKernel n α ‖(1 : ℂ) - inner ℂ p.1 p.2‖ ∂(μ.prod μ) :=
  rfl

/-- Pushforward formula for `Complex.rieszSphereEnergy` along a measurable map `f : E₁ → E₂`. -/
theorem rieszSphereEnergy_map {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [MeasurableSpace E₂]
    [OpensMeasurableSpace E₂] [SecondCountableTopology E₂]
    (n : ℕ) (α : ℝ) {μ : Measure E₁} [SFinite μ] {f : E₁ → E₂} (hf : Measurable f) :
    rieszSphereEnergy n α (μ.map f) =
      ∫⁻ p : E₁ × E₁, rieszSphereKernel n α ‖(1 : ℂ) - inner ℂ (f p.1) (f p.2)‖ ∂(μ.prod μ) := by
  have hker : Measurable fun p : E₂ × E₂ ↦
      rieszSphereKernel n α ‖(1 : ℂ) - inner ℂ p.1 p.2‖ :=
    (measurable_rieszSphereKernel n α).comp
      (continuous_const.sub continuous_inner).norm.measurable
  rw [rieszSphereEnergy_def, Measure.map_prod_map μ μ hf hf,
    lintegral_map hker (hf.prodMap hf)]
  rfl

end RieszEnergy

/-! ### 4. Riesz $\alpha$-Capacity and Anisotropic Domination -/

section RieszCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]

/-- The Riesz `α`-capacity of a subset `S ⊆ E`, defined as the supremum of `I_{n, α}(μ)⁻¹` over
all probability measures `μ` concentrated on compact subsets `K ⊆ S`. -/
noncomputable def rieszSphereCap (n : ℕ) (α : ℝ) (S : Set E) : ℝ≥0∞ :=
  ⨆ (K : Set E) (_ : IsCompact K) (_ : K ⊆ S) (μ : Measure E)
    (_ : IsProbabilityMeasure μ) (_ : μ K = 1), (rieszSphereEnergy n α μ)⁻¹

/-- Definitional unfolding of `Complex.rieszSphereCap`. -/
theorem rieszSphereCap_def (n : ℕ) (α : ℝ) (S : Set E) :
    rieszSphereCap n α S =
      ⨆ (K : Set E) (_ : IsCompact K) (_ : K ⊆ S) (μ : Measure E)
        (_ : IsProbabilityMeasure μ) (_ : μ K = 1), (rieszSphereEnergy n α μ)⁻¹ :=
  rfl

/-- Set monotonicity of `Complex.rieszSphereCap`. -/
theorem rieszSphereCap_mono {n : ℕ} {α : ℝ} {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) :
    rieszSphereCap n α S₁ ≤ rieszSphereCap n α S₂ := by
  simp only [rieszSphereCap_def]
  refine iSup₂_le fun K hK ↦ iSup_le fun hKS₁ ↦ ?_
  exact le_iSup₂_of_le K hK (le_iSup_of_le (hKS₁.trans hS) le_rfl)

/-- The empty set has zero Riesz `α`-capacity. -/
@[simp]
theorem rieszSphereCap_empty (n : ℕ) (α : ℝ) :
    rieszSphereCap n α (∅ : Set E) = 0 := by
  rw [rieszSphereCap_def, ENNReal.iSup_eq_zero]
  intro K
  rw [ENNReal.iSup_eq_zero]
  intro _
  rw [ENNReal.iSup_eq_zero]
  intro hK
  rw [subset_empty_iff] at hK
  subst hK
  rw [ENNReal.iSup_eq_zero]
  intro μ
  rw [ENNReal.iSup_eq_zero]
  intro _
  rw [ENNReal.iSup_eq_zero]
  intro hμ
  simp at hμ

/-- Positivity of `Complex.rieszSphereCap` from a compact subset `K ⊆ S` supporting a probability
measure of finite Riesz `α`-energy. -/
theorem rieszSphereCap_pos_of_mem_compact {n : ℕ} {α : ℝ} {S K : Set E}
    (hK : IsCompact K) (hKS : K ⊆ S) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμK : μ K = 1) (hE : rieszSphereEnergy n α μ < ⊤) :
    0 < rieszSphereCap n α S := by
  refine lt_of_lt_of_le (ENNReal.inv_pos.mpr hE.ne) ?_
  rw [rieszSphereCap_def]
  exact le_iSup₂_of_le K hK (le_iSup_of_le hKS
    (le_iSup₂_of_le μ ‹IsProbabilityMeasure μ› (le_iSup_of_le hμK le_rfl)))

/-- Characterization of strictly positive Riesz `α`-capacity in terms of compactly supported
probability measures of finite energy. -/
theorem rieszSphereCap_pos_iff {n : ℕ} {α : ℝ} {S : Set E} :
    0 < rieszSphereCap n α S ↔
      ∃ K ⊆ S, IsCompact K ∧ ∃ μ : Measure E,
        IsProbabilityMeasure μ ∧ μ K = 1 ∧ rieszSphereEnergy n α μ < ⊤ := by
  constructor
  · intro hpos
    rw [rieszSphereCap_def] at hpos
    simp only [lt_iSup_iff] at hpos
    rcases hpos with ⟨K, hK, hKS, μ, hμ, hμK, hinv⟩
    exact ⟨K, hKS, hK, μ, hμ, hμK, lt_top_iff_ne_top.mpr (ENNReal.inv_pos.mp hinv)⟩
  · rintro ⟨K, hKS, hK, μ, hμ, hμK, hE⟩
    exact rieszSphereCap_pos_of_mem_compact hK hKS hμK hE

private lemma prod_compl_self_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {K : Set α} (hK : MeasurableSet K) (hμK : μ K = 1) :
    (μ.prod μ) (K ×ˢ K)ᶜ = 0 := by
  have hKc : μ Kᶜ = 0 := (prob_compl_eq_zero_iff hK).mpr hμK
  have hsub : (K ×ˢ K)ᶜ ⊆ (Kᶜ ×ˢ univ) ∪ (univ ×ˢ Kᶜ) := by
    rintro ⟨x, y⟩ hxy
    simp only [mem_compl_iff, mem_prod, not_and_or] at hxy
    rcases hxy with hx | hy
    · exact Or.inl ⟨hx, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, hy⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · simp [Measure.prod_prod, hKc]
  · simp [Measure.prod_prod, hKc]

private lemma aemeasurable_rieszSphereKernel_on_compact {E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [MeasurableSpace E₂]
    [OpensMeasurableSpace E₂] {n : ℕ} {α : ℝ} {ν : Measure E₂}
    [IsProbabilityMeasure ν] {K₂ : Set E₂} (hK₂ : IsCompact K₂) (hνK₂ : ν K₂ = 1) :
    AEMeasurable (fun p : E₂ × E₂ ↦ rieszSphereKernel n α ‖(1 : ℂ) - inner ℂ p.1 p.2‖)
      (ν.prod ν) := by
  have hK₂_meas : MeasurableSet K₂ := hK₂.isClosed.measurableSet
  let _ : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  let emb : K₂ × K₂ → E₂ × E₂ := fun q ↦ (q.1.val, q.2.val)
  have hemb : MeasurableEmbedding emb :=
    (MeasurableEmbedding.subtypeVal hK₂_meas).prodMap (MeasurableEmbedding.subtypeVal hK₂_meas)
  let g : K₂ × K₂ → ℝ≥0∞ := fun q ↦
    rieszSphereKernel n α ‖(1 : ℂ) - inner ℂ q.1.val q.2.val‖
  have hg_cont : Continuous fun q : K₂ × K₂ ↦
      ‖(1 : ℂ) - inner ℂ q.1.val q.2.val‖ :=
    (continuous_const.sub
      (continuous_inner.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)))).norm
  have hg : Measurable g :=
    (measurable_rieszSphereKernel n α).comp hg_cont.measurable
  have hext : Measurable (Function.extend emb g (fun _ ↦ (0 : ℝ≥0∞))) :=
    hemb.measurable_extend hg measurable_const
  refine hext.aemeasurable.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (prod_compl_self_eq_zero hK₂_meas hνK₂)] with p hp
  rw [compl_compl] at hp
  rcases hp with ⟨hp1, hp2⟩
  exact hemb.injective.extend_apply g _ (⟨⟨p.1, hp1⟩, ⟨p.2, hp2⟩⟩ : K₂ × K₂)

/-- Lower anisotropic distortion preserves finite energy and strictly positive Riesz `α`-capacity:
if `K₁ ⊆ sphere 0 1` is compact and supports a probability measure `μ` with finite Riesz
`α`-energy (`0 < α ≤ n`), and `f : E₁ → E₂` maps `K₁` into `S₂` continuously on `K₁` with
`c * ‖1 - ⟪ζ, η⟫‖ ≤ ‖1 - ⟪f ζ, f η⟫‖` for all `ζ, η ∈ K₁` (`0 < c ≤ 1`), then `μ.map f` has
finite energy and `0 < rieszSphereCap n α S₂`. -/
theorem rieszSphereCap_pos_of_anisotropic_domination {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [MeasurableSpace E₁]
    [OpensMeasurableSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [MeasurableSpace E₂]
    [OpensMeasurableSpace E₂]
    {n : ℕ} {α c : ℝ} (hα₀ : 0 < α) (hαn : α ≤ (n : ℝ)) (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    {K₁ : Set E₁} (hK₁ : IsCompact K₁) (hK₁_sphere : K₁ ⊆ sphere (0 : E₁) 1)
    {S₂ : Set E₂} {f : E₁ → E₂} (hf_meas : Measurable f) (hf_cont : ContinuousOn f K₁)
    (hf_maps : MapsTo f K₁ S₂)
    {μ : Measure E₁} [IsProbabilityMeasure μ] (hμK₁ : μ K₁ = 1)
    (hE : rieszSphereEnergy n α μ < ⊤)
    (hdom : ∀ ζ ∈ K₁, ∀ η ∈ K₁,
      c * ‖(1 : ℂ) - inner ℂ ζ η‖ ≤ ‖(1 : ℂ) - inner ℂ (f ζ) (f η)‖) :
    rieszSphereEnergy n α (μ.map f) < ⊤ ∧ 0 < rieszSphereCap n α S₂ := by
  let K₂ : Set E₂ := f '' K₁
  have hK₂ : IsCompact K₂ := hK₁.image_of_continuousOn hf_cont
  have hK₂_meas : MeasurableSet K₂ := hK₂.isClosed.measurableSet
  have hK₂S₂ : K₂ ⊆ S₂ := image_subset_iff.mpr hf_maps
  have hμK₂ : (μ.map f) K₂ = 1 := by
    rw [Measure.map_apply hf_meas hK₂_meas]
    refine le_antisymm prob_le_one ?_
    rw [← hμK₁]
    exact measure_mono (subset_preimage_image f K₁)
  have hφ_ae := aemeasurable_rieszSphereKernel_on_compact (n := n) (α := α) hK₂ hμK₂
  rw [Measure.map_prod_map μ μ hf_meas hf_meas] at hφ_ae
  have henergy_eq : rieszSphereEnergy n α (μ.map f) =
      ∫⁻ p : E₁ × E₁, rieszSphereKernel n α ‖(1 : ℂ) - inner ℂ (f p.1) (f p.2)‖ ∂(μ.prod μ) := by
    rw [rieszSphereEnergy_def, Measure.map_prod_map μ μ hf_meas hf_meas]
    exact lintegral_map' hφ_ae (hf_meas.prodMap hf_meas).aemeasurable
  obtain ⟨C, hC₀, hC⟩ := rieszSphereKernel_mul_le (n := n) hα₀ hαn hc₀ hc₁
  have hK₁_meas : MeasurableSet K₁ := hK₁.isClosed.measurableSet
  have hae_le : ∀ᵐ p : E₁ × E₁ ∂(μ.prod μ),
      rieszSphereKernel n α ‖(1 : ℂ) - inner ℂ (f p.1) (f p.2)‖ ≤
        ENNReal.ofReal C * rieszSphereKernel n α ‖(1 : ℂ) - inner ℂ p.1 p.2‖ := by
    filter_upwards [compl_mem_ae_iff.mpr (prod_compl_self_eq_zero hK₁_meas hμK₁)] with p hp
    rw [compl_compl] at hp
    rcases hp with ⟨h1, h2⟩
    have hζ : ‖p.1‖ = 1 := by simpa using hK₁_sphere h1
    have hη : ‖p.2‖ = 1 := by simpa using hK₁_sphere h2
    have hdom_p := hdom p.1 h1 p.2 h2
    set t : ℝ := ‖(1 : ℂ) - inner ℂ p.1 p.2‖
    set t' : ℝ := ‖(1 : ℂ) - inner ℂ (f p.1) (f p.2)‖
    by_cases ht0 : t = 0
    · rw [ht0, rieszSphereKernel_of_nonpos le_rfl,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₀).ne']
      exact le_top
    · have ht_pos : 0 < t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht0)
      have ht_le2 : t ≤ 2 := norm_one_sub_inner_le_two hζ hη
      have hct_pos : 0 < c * t := mul_pos hc₀ ht_pos
      have ht'_pos : 0 < t' := lt_of_lt_of_le hct_pos hdom_p
      calc
        rieszSphereKernel n α t' ≤ rieszSphereKernel n α (c * t) :=
          rieszSphereKernel_antitone_on_Ioi hαn hct_pos ht'_pos hdom_p
        _ ≤ ENNReal.ofReal C * rieszSphereKernel n α t :=
          hC t ⟨ht_pos, ht_le2⟩
  have hE_map_le : rieszSphereEnergy n α (μ.map f) ≤
      ENNReal.ofReal C * rieszSphereEnergy n α μ := by
    rw [henergy_eq, rieszSphereEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae hae_le
  have hE_map : rieszSphereEnergy n α (μ.map f) < ⊤ :=
    lt_of_le_of_lt hE_map_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
  exact ⟨hE_map, rieszSphereCap_pos_of_mem_compact hK₂ hK₂S₂ hμK₂ hE_map⟩

end RieszCap

/-! ### 5. Singleton Collapse and Positive Unit-Circle Witness -/

section Witnesses

/-- Every Dirac point mass at a unit vector (`‖e‖ = 1`) has infinite Riesz `α`-energy. -/
theorem rieszSphereEnergy_dirac_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (n : ℕ) (α : ℝ) {e : E} (he : ‖e‖ = 1) :
    rieszSphereEnergy n α (Measure.dirac e) = ⊤ := by
  rw [rieszSphereEnergy_def, Measure.dirac_prod_dirac, lintegral_dirac]
  have h0 : ‖(1 : ℂ) - inner ℂ e e‖ = 0 :=
    (norm_one_sub_inner_eq_zero_iff he he).mpr rfl
  rw [h0, rieszSphereKernel_of_nonpos le_rfl]

/-- Every singleton `{e}` on the unit sphere (`‖e‖ = 1`) has zero Riesz `α`-capacity. -/
theorem rieszSphereCap_singleton_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (n : ℕ) (α : ℝ) {e : E} (he : ‖e‖ = 1) :
    rieszSphereCap n α ({e} : Set E) = 0 := by
  rw [rieszSphereCap_def, ENNReal.iSup_eq_zero]
  intro K
  rw [ENNReal.iSup_eq_zero]
  intro _
  rw [ENNReal.iSup_eq_zero]
  intro hKe
  rw [ENNReal.iSup_eq_zero]
  intro μ
  rw [ENNReal.iSup_eq_zero]
  intro hμ
  rw [ENNReal.iSup_eq_zero]
  intro hμK
  rcases subset_singleton_iff_eq.mp hKe with rfl | rfl
  · simp at hμK
  · have hdirac : μ = Measure.dirac e := by
      ext s hs
      by_cases hes : e ∈ s
      · rw [Measure.dirac_apply_of_mem hes]
        exact le_antisymm prob_le_one (hμK ▸ measure_mono (singleton_subset_iff.mpr hes))
      · rw [Measure.dirac_apply' e hs, indicator_of_notMem hes]
        have hsc : μ sᶜ = 1 :=
          le_antisymm prob_le_one (hμK ▸ measure_mono (singleton_subset_iff.mpr hes))
        have hsum : μ s + μ sᶜ = 1 := by
          rw [measure_add_measure_compl hs, measure_univ]
        rw [hsc] at hsum
        simpa using hsum
    rw [hdirac, rieszSphereEnergy_dirac_of_norm_eq_one n α he, ENNReal.inv_top]

private lemma intervalIntegral_abs_sub_rpow_le {α : ℝ} (hα₀ : 0 < α)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (|t - s| ^ (α - 1)) ≤
      2 * ENNReal.ofReal (∫ x : ℝ in (0 : ℝ)..1, x ^ (α - 1)) := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (α - 1)) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (α - 1)) volume 0 (1 - s) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h01 : IntervalIntegrable (fun x : ℝ ↦ x ^ (α - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hsplit : Ioc (0 : ℝ) 1 =ᵐ[volume] Ioc 0 s ∪ Ioc s 1 := by
    rw [Ioc_union_Ioc_eq_Ioc hs.1.le hs.2]
  rw [setLIntegral_congr hsplit,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), two_mul]
  refine add_le_add ?_ ?_
  · have hleft : IntegrableOn (fun t : ℝ ↦ (s - t) ^ (α - 1)) (Ioc 0 s) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mp
        (by simpa using h1.comp_sub_left s |>.symm)
    have hae_eq : ∫⁻ t : ℝ in Ioc 0 s, ENNReal.ofReal (|t - s| ^ (α - 1)) =
        ∫⁻ t : ℝ in Ioc 0 s, ENNReal.ofReal ((s - t) ^ (α - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [show t - s = -(s - t) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [hae_eq, ← ofReal_integral_eq_lintegral_ofReal hleft
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact Real.rpow_nonneg (sub_nonneg.mpr ht.2) _),
      ← intervalIntegral.integral_of_le hs.1.le,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (α - 1)) s, sub_self, sub_zero]
    refine ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_interval le_rfl
      hs.1.le hs.2
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact Real.rpow_nonneg hx.1.le _) h01)
  · have hright : IntegrableOn (fun t : ℝ ↦ (t - s) ^ (α - 1)) (Ioc s 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mp
        (by simpa using h2.comp_sub_right s)
    have hae_eq : ∫⁻ t : ℝ in Ioc s 1, ENNReal.ofReal (|t - s| ^ (α - 1)) =
        ∫⁻ t : ℝ in Ioc s 1, ENNReal.ofReal ((t - s) ^ (α - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [abs_of_pos (sub_pos.mpr ht.1)]
    rw [hae_eq, ← ofReal_integral_eq_lintegral_ofReal hright
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _),
      ← intervalIntegral.integral_of_le hs.2,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (α - 1)) s, sub_self]
    refine ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_interval le_rfl
      (sub_nonneg.mpr hs.2) (by linarith [hs.1])
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact Real.rpow_nonneg hx.1.le _) h01)

/-- Explicit finite-energy probability measure on the unit sphere in `ℂ`: for `0 < α < 1`, the
pushforward of Lebesgue measure on `(0, 1]` along the unit-circle arc `t ↦ exp(i t)` is a Borel
probability measure concentrated on `Metric.sphere (0 : ℂ) 1` with `rieszSphereEnergy 1 α μ < ⊤`. -/
theorem exists_rieszSphereEnergy_lt_top_sphere_complex {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ (K : Set ℂ) (_ : IsCompact K) (_ : K ⊆ sphere (0 : ℂ) 1) (μ : Measure ℂ),
      IsProbabilityMeasure μ ∧ μ K = 1 ∧ rieszSphereEnergy 1 α μ < ⊤ := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hγ_cont : Continuous γ :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  let K : Set ℂ := γ '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image hγ_cont
  have hKS : K ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨t, _, rfl⟩
    simp [γ, Complex.norm_exp_ofReal_mul_I]
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let μ : Measure ℂ := ν.map γ
  have hμK : μ K = 1 := by
    rw [Measure.map_apply hγ_cont.measurable hK.isClosed.measurableSet]
    refine le_antisymm prob_le_one ?_
    have h1 : ν (Ioc 0 1) = 1 := by simp [ν, Real.volume_Ioc]
    rw [← h1]
    exact measure_mono (Ioc_subset_Icc_self.trans (subset_preimage_image γ (Icc 0 1)))
  have hbound : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      (2 / Real.pi) * |t - s| ≤ ‖(1 : ℂ) - inner ℂ (γ s) (γ t)‖ := by
    intro s hs t ht
    have hinner : inner ℂ (γ s) (γ t) = Complex.exp (((t - s : ℝ) : ℂ) * Complex.I) := by
      rw [RCLike.inner_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hinner]
    set θ : ℝ := t - s
    have hθ_abs : |θ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hcos : Real.cos θ ≤ 1 - 2 / Real.pi ^ 2 * θ ^ 2 :=
      Real.cos_le_one_sub_mul_cos_sq (le_trans hθ_abs (by linarith [Real.two_le_pi]))
    have hnorm_sq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
        2 - 2 * Real.cos θ := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hsq_ge : ((2 / Real.pi) * |θ|) ^ 2 ≤
        ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 := by
      rw [hnorm_sq, mul_pow, sq_abs]
      have hring : (2 / Real.pi) ^ 2 * θ ^ 2 = 2 * (2 / Real.pi ^ 2 * θ ^ 2) := by ring
      linarith
    have hnonneg_lhs : 0 ≤ (2 / Real.pi) * |θ| := by positivity
    nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I))]
  have hE_eq : rieszSphereEnergy 1 α μ =
      ∫⁻ p : ℝ × ℝ, rieszSphereKernel 1 α ‖(1 : ℂ) - inner ℂ (γ p.1) (γ p.2)‖ ∂(ν.prod ν) :=
    rieszSphereEnergy_map 1 α hγ_cont.measurable
  have hE_le : rieszSphereEnergy 1 α μ ≤
      ENNReal.ofReal ((2 / Real.pi) ^ (α - 1)) *
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (|p.2 - p.1| ^ (α - 1)) ∂(ν.prod ν) := by
    rw [hE_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hprod_mem : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    have hdiag : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.1 ≠ p.2 := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | ¬p.1 ≠ p.2} = diagonal ℝ := by ext p; simp
      rw [hset, Measure.prod_apply isClosed_diagonal.measurableSet]
      have hslice : ∀ x : ℝ, ν (Prod.mk x ⁻¹' diagonal ℝ) = 0 := fun x ↦ by
        have heq : (Prod.mk x ⁻¹' diagonal ℝ) = {x} := by ext y; simp [eq_comm]
        rw [heq, measure_singleton]
      simp [hslice]
    refine lintegral_mono_ae ?_
    filter_upwards [hprod_mem, hdiag] with p hp hp12
    have hα_lt1 : α < ((1 : ℕ) : ℝ) := by simpa using hα₁
    have habs_pos : 0 < |p.2 - p.1| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hp12))
    have hc_pos : 0 < 2 / Real.pi := by positivity
    have hmul_pos : 0 < (2 / Real.pi) * |p.2 - p.1| := mul_pos hc_pos habs_pos
    have hdom_p := hbound p.1 hp.1 p.2 hp.2
    have hnorm_pos : 0 < ‖(1 : ℂ) - inner ℂ (γ p.1) (γ p.2)‖ :=
      lt_of_lt_of_le hmul_pos hdom_p
    calc
      rieszSphereKernel 1 α ‖(1 : ℂ) - inner ℂ (γ p.1) (γ p.2)‖
          ≤ rieszSphereKernel 1 α ((2 / Real.pi) * |p.2 - p.1|) :=
            rieszSphereKernel_antitone_on_Ioi hα_lt1.le hmul_pos hnorm_pos hdom_p
      _ = ENNReal.ofReal (((2 / Real.pi) * |p.2 - p.1|) ^ (α - 1)) := by
            simpa using rieszSphereKernel_of_lt hmul_pos hα_lt1
      _ = ENNReal.ofReal ((2 / Real.pi) ^ (α - 1)) * ENNReal.ofReal (|p.2 - p.1| ^ (α - 1)) := by
            rw [Real.mul_rpow hc_pos.le habs_pos.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _)]
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (∫ x : ℝ in (0 : ℝ)..1, x ^ (α - 1))
  have hmeas_ker : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (|p.2 - p.1| ^ (α - 1)) :=
    ENNReal.measurable_ofReal.comp ((continuous_snd.sub continuous_fst).abs.measurable.pow_const _)
  have hdouble_le :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (|p.2 - p.1| ^ (α - 1)) ∂(ν.prod ν)) ≤ 2 * C₀ := by
    rw [lintegral_prod _ hmeas_ker.aemeasurable]
    have hae_s : ∀ᵐ s : ℝ ∂ν,
        (∫⁻ t : ℝ, ENNReal.ofReal (|t - s| ^ (α - 1)) ∂ν) ≤ 2 * C₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact intervalIntegral_abs_sub_rpow_le hα₀ hs
    calc
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|t - s| ^ (α - 1)) ∂ν ∂ν
          ≤ ∫⁻ _ : ℝ, 2 * C₀ ∂ν := lintegral_mono_ae hae_s
      _ = 2 * C₀ := by simp [lintegral_const, measure_univ]
  have hE_lt : rieszSphereEnergy 1 α μ < ⊤ :=
    lt_of_le_of_lt hE_le (lt_of_le_of_lt (mul_le_mul_right hdouble_le _)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)))
  exact ⟨K, hK, hKS, μ, inferInstance, hμK, hE_lt⟩

/-- Strict positivity of the Riesz `α`-capacity of the unit sphere in `ℂ` for `0 < α < 1`. -/
theorem rieszSphereCap_sphere_complex_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < rieszSphereCap 1 α (sphere (0 : ℂ) 1) := by
  rcases exists_rieszSphereEnergy_lt_top_sphere_complex hα₀ hα₁ with
    ⟨K, hK, hKS, μ, hμ, hμK, hE⟩
  exact rieszSphereCap_pos_of_mem_compact hK hKS hμK hE

end Witnesses

end Complex

end
