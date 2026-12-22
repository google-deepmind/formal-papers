/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Asymptotics
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import PaperLib.Analysis.Spectral.NeumannSpectrum.ConvexCounting
import PaperLib.Analysis.Spectral.NeumannSpectrum.Product
import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Kröger's Upper Bound for Neumann Eigenvalues and Riesz Means

This module proves Rellich–Kondrachov compactness on bounded Euclidean Lipschitz domains,
Kröger's semiclassical lower bound for the first Riesz mean of the variational Neumann Laplacian,
and Kröger's universal geometric upper bound for individual Neumann eigenvalues under standard
Lean axioms:

* **Rellich–Kondrachov compactness on bounded Lipschitz domains**
  (`Spectral.isCompactOperator_valueL_of_isLipschitzDomain`): for `1 ≤ n`, every bounded open set
  `Ω ⊆ ℝ^n` satisfying `Set.IsLipschitzDomain (EuclideanSpace ℝ (Fin (n - 1)))` has compact
  Sobolev embedding `W^{1,2}(Ω) ↪ L²(Ω)`.
* **Kröger's Riesz-1 inequality** (`Spectral.kroeger_rieszMean_one_le`): for `1 ≤ n`, any
  nonempty bounded open set `Ω ⊆ ℝ^n` with compact embedding `W^{1,2}(Ω) ↪ L²(Ω)`, and any
  `λ ≥ 0`,
  `L_{1, n} |Ω| λ^{1 + n/2} ≤ R_1(Ω, λ) = ∑_{μ_k(Ω) < λ} (λ - μ_k(Ω))`.
* **Kröger's Neumann eigenvalue upper bound** (`Spectral.kroeger_neumannEigenvalue_le`, together
  with Lipschitz-domain and convex-domain specializations
  `Spectral.kroeger_neumannEigenvalue_le_of_isLipschitzDomain` and
  `Spectral.kroeger_neumannEigenvalue_le_of_convex`): for every `k ∈ ℕ`,
  `μ_k(Ω) ≤ (2π)² ((n + 2) / 2)^{2/n} (k / (ω_n |Ω|))^{2/n}`.

## Main declarations

* `Spectral.isCompactOperator_valueL_of_isLipschitzDomain`
* `Spectral.kroeger_rieszMean_one_le`
* `Spectral.kroeger_neumannEigenvalue_le`
* `Spectral.kroeger_neumannEigenvalue_le_of_isLipschitzDomain`
* `Spectral.kroeger_neumannEigenvalue_le_of_convex`

## References

* P. Kröger, *Upper bounds for the Neumann eigenvalues on a bounded domain in Euclidean space*,
  J. Funct. Anal. 106 (1992), no. 2, 353–357.
* Kei Funano, *A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean
  convex domain*, arXiv:2603.16135 (2026) (source licensed under CC BY 4.0).
-/

open scoped Topology InnerProductSpace NNReal ENNReal FourierTransform
open Filter MeasureTheory Metric Set TopologicalSpace Bornology TauCeti TauCeti.PDE

namespace Spectral

public section

/-! ### Section 1: Rellich–Kondrachov Compactness on Bounded Lipschitz Domains -/

section LipschitzRellich

/-- **Rellich–Kondrachov compactness on bounded Euclidean Lipschitz domains**: for `1 ≤ n`, every
bounded open set `Ω ⊆ ℝ^n` that is a Lipschitz domain modeled on `ℝ^{n - 1}` admits a compact
Sobolev embedding `W^{1,2}(Ω) ↪ L²(Ω)`. -/
theorem isCompactOperator_valueL_of_isLipschitzDomain {n : ℕ} (_hn : 1 ≤ n)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hlip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCompactOperator (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ω) (p := 2)) :=
  TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain hlip hb

end LipschitzRellich

/-! ### Section 2: Kröger's First Riesz Mean Inequality -/

section KroegerRieszMean

variable {n : ℕ}

private theorem lp_two_norm_sq_eq_integral {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact real_inner_self_eq_norm_sq (f x)

private noncomputable def w1pOfSmooth (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hderiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg_cont : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf2 : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg2 : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    W1p volume Ω 2 :=
  W1p.mk (hf2.toLp f) (hg2.toLp g) (by
    have hweak0 : HasWeakFDerivOn volume Ω f (fun x ↦ innerSL ℝ (g x)) := by
      have hfd_eq : Set.EqOn (fderiv ℝ f) (fun x ↦ innerSL ℝ (g x))
          (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        fun x hx ↦ (hderiv x hx).fderiv
      have hloc : LocallyIntegrableOn (fderiv ℝ f)
          (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
        have hcont : ContinuousOn (fun x ↦ innerSL ℝ (g x))
            (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
          (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn hg_cont
        exact (hcont.locallyIntegrableOn Ω.isOpen.measurableSet).congr
          ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr
            (Filter.Eventually.of_forall hfd_eq.symm))
      have hw := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Ω) hloc
        (fun x hx ↦ (hderiv x hx).differentiableAt)
      exact hw.congr_ae_deriv ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr
        (Filter.Eventually.of_forall hfd_eq))
    have h1 := hweak0.congr_ae hf2.coeFn_toLp.symm
    refine h1.congr_ae_deriv ?_
    filter_upwards [hg2.coeFn_toLp] with x hx
    rw [hx])

private theorem value_w1pOfSmooth_ae (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hderiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg_cont : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf2 : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg2 : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (w1pOfSmooth Ω f g hderiv hg_cont hf2 hg2) x = f x := by
  dsimp only [w1pOfSmooth]
  rw [W1p.value_mk]
  exact hf2.coeFn_toLp

private theorem gradient_w1pOfSmooth_ae (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hderiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg_cont : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf2 : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg2 : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W1p.gradient (w1pOfSmooth Ω f g hderiv hg_cont hf2 hg2) x = g x := by
  dsimp only [w1pOfSmooth]
  rw [W1p.gradient_mk]
  exact hg2.coeFn_toLp

private noncomputable def cosWaveW1p (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (ξ : EuclideanSpace ℝ (Fin n)) : W1p volume Ω 2 :=
  w1pOfSmooth Ω
    (fun x ↦ Real.cos ⟪ξ, x⟫_ℝ)
    (fun x ↦ (-Real.sin ⟪ξ, x⟫_ℝ) • ξ)
    (fun x _ ↦ by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪ξ, y⟫_ℝ)
          (innerSL ℝ ξ) x := (innerSL ℝ ξ).hasFDerivAt
      have hcos : HasDerivAt Real.cos (-Real.sin ⟪ξ, x⟫_ℝ) ⟪ξ, x⟫_ℝ :=
        Real.hasDerivAt_cos _
      have hcomp := hcos.comp_hasFDerivAt x hlin
      have hmap : innerSL ℝ ((-Real.sin ⟪ξ, x⟫_ℝ) • ξ) = (-Real.sin ⟪ξ, x⟫_ℝ) • innerSL ℝ ξ :=
        map_smul (innerSL ℝ) (-Real.sin ⟪ξ, x⟫_ℝ) ξ
      rw [hmap]
      exact hcomp)
    (((Real.continuous_sin.neg.comp (innerSL ℝ ξ).continuous).smul continuous_const).continuousOn)
    (by
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        isFiniteMeasure_restrict.mpr hfin.ne
      exact MemLp.of_bound
        ((Real.continuous_cos.comp (innerSL ℝ ξ).continuous).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact Real.abs_cos_le_one ⟪ξ, x⟫_ℝ))
    (by
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        isFiniteMeasure_restrict.mpr hfin.ne
      exact MemLp.of_bound
        (((Real.continuous_sin.neg.comp (innerSL ℝ ξ).continuous).smul
          continuous_const).aestronglyMeasurable) ‖ξ‖
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_neg]
          calc |Real.sin ⟪ξ, x⟫_ℝ| * ‖ξ‖ ≤ 1 * ‖ξ‖ :=
                mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)
            _ = ‖ξ‖ := one_mul _))

private noncomputable def sinWaveW1p (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (ξ : EuclideanSpace ℝ (Fin n)) : W1p volume Ω 2 :=
  w1pOfSmooth Ω
    (fun x ↦ Real.sin ⟪ξ, x⟫_ℝ)
    (fun x ↦ (Real.cos ⟪ξ, x⟫_ℝ) • ξ)
    (fun x _ ↦ by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪ξ, y⟫_ℝ)
          (innerSL ℝ ξ) x := (innerSL ℝ ξ).hasFDerivAt
      have hsin : HasDerivAt Real.sin (Real.cos ⟪ξ, x⟫_ℝ) ⟪ξ, x⟫_ℝ :=
        Real.hasDerivAt_sin _
      have hcomp := hsin.comp_hasFDerivAt x hlin
      have hmap : innerSL ℝ ((Real.cos ⟪ξ, x⟫_ℝ) • ξ) = (Real.cos ⟪ξ, x⟫_ℝ) • innerSL ℝ ξ :=
        map_smul (innerSL ℝ) (Real.cos ⟪ξ, x⟫_ℝ) ξ
      rw [hmap]
      exact hcomp)
    (((Real.continuous_cos.comp (innerSL ℝ ξ).continuous).smul continuous_const).continuousOn)
    (by
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        isFiniteMeasure_restrict.mpr hfin.ne
      exact MemLp.of_bound
        ((Real.continuous_sin.comp (innerSL ℝ ξ).continuous).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact Real.abs_sin_le_one ⟪ξ, x⟫_ℝ))
    (by
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        isFiniteMeasure_restrict.mpr hfin.ne
      exact MemLp.of_bound
        (((Real.continuous_cos.comp (innerSL ℝ ξ).continuous).smul
          continuous_const).aestronglyMeasurable) ‖ξ‖
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          calc |Real.cos ⟪ξ, x⟫_ℝ| * ‖ξ‖ ≤ 1 * ‖ξ‖ :=
                mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
            _ = ‖ξ‖ := one_mul _))

private theorem value_cosWaveW1p_ae (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    W1p.value (cosWaveW1p Ω hfin ξ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ Real.cos ⟪ξ, x⟫_ℝ :=
  value_w1pOfSmooth_ae ..

private theorem value_sinWaveW1p_ae (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    W1p.value (sinWaveW1p Ω hfin ξ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ Real.sin ⟪ξ, x⟫_ℝ :=
  value_w1pOfSmooth_ae ..

private theorem gradient_cosWaveW1p_ae (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    W1p.gradient (cosWaveW1p Ω hfin ξ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (-Real.sin ⟪ξ, x⟫_ℝ) • ξ :=
  gradient_w1pOfSmooth_ae ..

private theorem gradient_sinWaveW1p_ae (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    W1p.gradient (sinWaveW1p Ω hfin ξ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (Real.cos ⟪ξ, x⟫_ℝ) • ξ :=
  gradient_w1pOfSmooth_ae ..

private theorem norm_value_cos_sq_add_sin_sq (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖W1p.value (cosWaveW1p Ω hfin ξ)‖ ^ 2 + ‖W1p.value (sinWaveW1p Ω hfin ξ)‖ ^ 2 =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  rw [lp_two_norm_sq_eq_integral, lp_two_norm_sq_eq_integral]
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.value (cosWaveW1p Ω hfin ξ) x‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (Real.cos ⟪ξ, x⟫_ℝ) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [value_cosWaveW1p_ae Ω hfin ξ] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.value (sinWaveW1p Ω hfin ξ) x‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (Real.sin ⟪ξ, x⟫_ℝ) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [value_sinWaveW1p_ae Ω hfin ξ] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [h1, h2, ← integral_add]
  · simp_rw [Real.cos_sq_add_sin_sq]
    rw [setIntegral_const, smul_eq_mul, mul_one]
  · exact (Integrable.of_bound
      ((Real.continuous_cos.comp (innerSL ℝ ξ).continuous).pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Real.cos_sq_le_one _))
  · exact (Integrable.of_bound
      ((Real.continuous_sin.comp (innerSL ℝ ξ).continuous).pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Real.sin_sq_le_one _))

private theorem norm_grad_cos_sq_add_sin_sq (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖W1p.gradient (cosWaveW1p Ω hfin ξ)‖ ^ 2 + ‖W1p.gradient (sinWaveW1p Ω hfin ξ)‖ ^ 2 =
      ‖ξ‖ ^ 2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  rw [lp_two_norm_sq_eq_integral, lp_two_norm_sq_eq_integral]
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (cosWaveW1p Ω hfin ξ) x‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (Real.sin ⟪ξ, x⟫_ℝ) ^ 2 * ‖ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_cosWaveW1p_ae Ω hfin ξ] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (sinWaveW1p Ω hfin ξ) x‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (Real.cos ⟪ξ, x⟫_ℝ) ^ 2 * ‖ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_sinWaveW1p_ae Ω hfin ξ] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1, h2, ← integral_add]
  · have hsum : ∀ x : EuclideanSpace ℝ (Fin n),
        (Real.sin ⟪ξ, x⟫_ℝ) ^ 2 * ‖ξ‖ ^ 2 + (Real.cos ⟪ξ, x⟫_ℝ) ^ 2 * ‖ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
      intro x
      rw [← add_mul, Real.sin_sq_add_cos_sq, one_mul]
    simp_rw [hsum]
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  · exact (Integrable.of_bound
      (((Real.continuous_sin.comp (innerSL ℝ ξ).continuous).pow 2).mul
        continuous_const).aestronglyMeasurable (‖ξ‖ ^ 2)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (sq_nonneg _) (Real.sin_sq_le_one _)))
  · exact (Integrable.of_bound
      (((Real.continuous_cos.comp (innerSL ℝ ξ).continuous).pow 2).mul
        continuous_const).aestronglyMeasurable (‖ξ‖ ^ 2)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (sq_nonneg _) (Real.cos_sq_le_one _)))

private theorem kroeger_pointwise_bound (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {eigvec : ℕ → W1p volume Ω 2}
    (hmono : Monotone (neumannEigenvalue Ω))
    (hval : ∀ k, W1p.value (eigvec k) = basis k)
    (heig : ∀ k (v : W1p volume Ω 2),
      neumannDirichletBilin Ω (eigvec k) v =
        neumannEigenvalue Ω k * neumannL2Bilin Ω (eigvec k) v)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {lam : ℝ} (ξ : EuclideanSpace ℝ (Fin n)) :
    (lam - ‖ξ‖ ^ 2) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤
      ∑ k ∈ (finite_setOf_neumannEigenvalue_lt hn hne hK lam).toFinset,
        (lam - neumannEigenvalue Ω k) *
          (⟪basis k, W1p.value (cosWaveW1p Ω hfin ξ)⟫_ℝ ^ 2 +
            ⟪basis k, W1p.value (sinWaveW1p Ω hfin ξ)⟫_ℝ ^ 2) := by
  set S : Finset ℕ := (finite_setOf_neumannEigenvalue_lt hn hne hK lam).toFinset
  have hsingle : ∀ u : W1p volume Ω 2,
      lam * ‖W1p.value u‖ ^ 2 - ‖W1p.gradient u‖ ^ 2 ≤
        ∑ k ∈ S, (lam - neumannEigenvalue Ω k) * ⟪basis k, W1p.value u⟫_ℝ ^ 2 := by
    intro u
    let c : ℕ → ℝ := fun k ↦ ⟪basis k, W1p.value u⟫_ℝ
    let p : W1p volume Ω 2 := ∑ k ∈ S, c k • eigvec k
    let r : W1p volume Ω 2 := u - p
    have hpr : W1p.value p = ∑ j ∈ S, c j • basis j := by
      dsimp only [p]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hval j]
    have hortho_sum : ∀ k ∈ S, ∑ j ∈ S, ⟪basis k, c j • basis j⟫_ℝ = c k := by
      intro k hk
      rw [Finset.sum_eq_single k]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, basis.orthonormal.1 k, one_pow, mul_one]
      · intro j _ hjk
        rw [inner_smul_right, basis.orthonormal.2 hjk.symm, mul_zero]
      · intro hk'; exact absurd hk hk'
    have hortho_r : ∀ k ∈ S, ⟪basis k, W1p.value r⟫_ℝ = 0 := by
      intro k hk
      have hvr : W1p.value r = W1p.value u - W1p.value p := map_sub W1p.value u p
      rw [hvr, hpr, inner_sub_right, inner_sum, hortho_sum k hk, sub_self]
    have hnorm_u : ‖W1p.value u‖ ^ 2 = (∑ k ∈ S, c k ^ 2) + ‖W1p.value r‖ ^ 2 := by
      have hu_eq : W1p.value u = W1p.value p + W1p.value r := by
        have hvr : W1p.value r = W1p.value u - W1p.value p := map_sub W1p.value u p
        rw [hvr, add_sub_cancel]
      have hortho_pr : ⟪W1p.value p, W1p.value r⟫_ℝ = 0 := by
        rw [hpr, sum_inner]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [inner_smul_left, hortho_r k hk, mul_zero]
      have hnorm_p : ‖W1p.value p‖ ^ 2 = ∑ k ∈ S, c k ^ 2 := by
        rw [hpr, ← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [inner_smul_left, inner_sum, hortho_sum k hk, RCLike.conj_to_real, sq]
      rw [hu_eq, norm_add_sq_real, hortho_pr, mul_zero, add_zero, hnorm_p]
    have hgrad_u : ‖W1p.gradient u‖ ^ 2 =
        (∑ k ∈ S, neumannEigenvalue Ω k * c k ^ 2) + ‖W1p.gradient r‖ ^ 2 := by
      have hu_eq : W1p.gradient u = W1p.gradient p + W1p.gradient r := by
        have hgr : W1p.gradient r = W1p.gradient u - W1p.gradient p := map_sub W1p.gradient u p
        rw [hgr, add_sub_cancel]
      have hbilin_p : ∀ v : W1p volume Ω 2,
          neumannDirichletBilin Ω p v =
            ∑ k ∈ S, c k * neumannDirichletBilin Ω (eigvec k) v := by
        intro v
        dsimp only [p]
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hortho_gpr : ⟪W1p.gradient p, W1p.gradient r⟫_ℝ = 0 := by
        change neumannDirichletBilin Ω p r = 0
        rw [hbilin_p r]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [heig k r, neumannL2Bilin_apply, hval k, hortho_r k hk, mul_zero, mul_zero]
      have hgrad_p : ‖W1p.gradient p‖ ^ 2 = ∑ k ∈ S, neumannEigenvalue Ω k * c k ^ 2 := by
        rw [← neumannDirichletBilin_self Ω p, hbilin_p p]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [heig k p, neumannL2Bilin_apply, hval k, hpr, inner_sum, hortho_sum k hk]
        ring
      rw [hu_eq, norm_add_sq_real, hortho_gpr, mul_zero, add_zero, hgrad_p]
    have hrem : lam * ‖W1p.value r‖ ^ 2 ≤ ‖W1p.gradient r‖ ^ 2 := by
      set N : ℕ := neumannCounting Ω lam
      have hS_eq : ∀ k : ℕ, k ∈ S ↔ k < N := by
        intro k
        rw [Set.Finite.mem_toFinset]
        change neumannEigenvalue Ω k < lam ↔ k < neumannCounting Ω lam
        rw [neumannEigenvalue_lt_iff hn hne hK k lam]
        omega
      have hN_ge : lam ≤ neumannEigenvalue Ω N := by
        by_contra hlt
        have hlt' : neumannEigenvalue Ω N < lam := not_le.mp hlt
        have := (neumannEigenvalue_lt_iff hn hne hK N lam).mp hlt'
        omega
      have hray := mul_norm_value_sq_le_norm_gradient_sq_of_ortho hmono hval heig
        N r (fun j hj ↦ hortho_r j ((hS_eq j).mpr hj))
      calc lam * ‖W1p.value r‖ ^ 2
          ≤ neumannEigenvalue Ω N * ‖W1p.value r‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hN_ge (sq_nonneg _)
        _ ≤ ‖W1p.gradient r‖ ^ 2 := hray
    rw [hnorm_u, hgrad_u]
    have hsum_eq : ∑ k ∈ S, (lam - neumannEigenvalue Ω k) * c k ^ 2 =
        lam * (∑ k ∈ S, c k ^ 2) - ∑ k ∈ S, neumannEigenvalue Ω k * c k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]
    linarith
  have hcos := hsingle (cosWaveW1p Ω hfin ξ)
  have hsin := hsingle (sinWaveW1p Ω hfin ξ)
  have hadd := add_le_add hcos hsin
  have hLHS : (lam - ‖ξ‖ ^ 2) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) =
      (lam * ‖W1p.value (cosWaveW1p Ω hfin ξ)‖ ^ 2 -
        ‖W1p.gradient (cosWaveW1p Ω hfin ξ)‖ ^ 2) +
      (lam * ‖W1p.value (sinWaveW1p Ω hfin ξ)‖ ^ 2 -
        ‖W1p.gradient (sinWaveW1p Ω hfin ξ)‖ ^ 2) := by
    have hv := norm_value_cos_sq_add_sin_sq Ω hfin ξ
    have hg := norm_grad_cos_sq_add_sin_sq Ω hfin ξ
    calc (lam - ‖ξ‖ ^ 2) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
        = lam * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) -
            ‖ξ‖ ^ 2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by ring
      _ = lam * (‖W1p.value (cosWaveW1p Ω hfin ξ)‖ ^ 2 +
            ‖W1p.value (sinWaveW1p Ω hfin ξ)‖ ^ 2) -
            (‖W1p.gradient (cosWaveW1p Ω hfin ξ)‖ ^ 2 +
            ‖W1p.gradient (sinWaveW1p Ω hfin ξ)‖ ^ 2) := by rw [hv, hg]
      _ = _ := by ring
  rw [hLHS]
  calc _ ≤ (∑ k ∈ S, (lam - neumannEigenvalue Ω k) *
              ⟪basis k, W1p.value (cosWaveW1p Ω hfin ξ)⟫_ℝ ^ 2) +
            (∑ k ∈ S, (lam - neumannEigenvalue Ω k) *
              ⟪basis k, W1p.value (sinWaveW1p Ω hfin ξ)⟫_ℝ ^ 2) := hadd
    _ = ∑ k ∈ S, (lam - neumannEigenvalue Ω k) *
          (⟪basis k, W1p.value (cosWaveW1p Ω hfin ξ)⟫_ℝ ^ 2 +
            ⟪basis k, W1p.value (sinWaveW1p Ω hfin ξ)⟫_ℝ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem sq_inner_cos_add_sq_inner_sin_eq_norm_fourier_sq
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪f, W1p.value (cosWaveW1p Ω hfin ξ)⟫_ℝ ^ 2 +
        ⟪f, W1p.value (sinWaveW1p Ω hfin ξ)⟫_ℝ ^ 2 =
      ‖𝓕 (Set.indicator (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ ((f x : ℝ) : ℂ))) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hf_int : IntegrableOn (fun x ↦ f x) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    (Lp.memLp f).integrable one_le_two
  set g : EuclideanSpace ℝ (Fin n) → ℂ :=
    Set.indicator (Ω : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ ((f x : ℝ) : ℂ))
  have hF : 𝓕 g ((2 * Real.pi)⁻¹ • ξ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Complex.exp (-(Complex.I * ((⟪ξ, x⟫_ℝ : ℝ) : ℂ))) * ((f x : ℝ) : ℂ) := by
    rw [Real.fourier_eq]
    have hsupp : ∀ x : EuclideanSpace ℝ (Fin n),
        Real.fourierChar (-(⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ : ℝ)) • g x =
          Set.indicator (Ω : Set (EuclideanSpace ℝ (Fin n)))
            (fun x ↦ Complex.exp (-(Complex.I * ((⟪ξ, x⟫_ℝ : ℝ) : ℂ))) * ((f x : ℝ) : ℂ)) x := by
      intro x
      by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      · simp only [g, Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul,
          Real.fourierChar_apply]
        congr 1
        have hangle : (-(2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ) : ℝ) = -⟪ξ, x⟫_ℝ := by
          rw [real_inner_smul_right, real_inner_comm]
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          field_simp
        rw [show (2 * Real.pi * (-(⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ)) : ℝ) = -⟪ξ, x⟫_ℝ by
          linarith [hangle]]
        push_cast
        ring_nf
      · simp [g, Set.indicator_of_notMem hx]
    simp_rw [hsupp]
    exact integral_indicator Ω.isOpen.measurableSet
  have hint_exp : IntegrableOn (fun x ↦ Complex.exp (-(Complex.I * ((⟪ξ, x⟫_ℝ : ℝ) : ℂ))) *
      ((f x : ℝ) : ℂ)) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ Complex.exp (-(Complex.I * ((⟪ξ, x⟫_ℝ : ℝ) : ℂ))) * ((f x : ℝ) : ℂ))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine AEStronglyMeasurable.mul ?_ (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f))
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (innerSL ℝ ξ).continuous)).neg).aestronglyMeasurable
    refine Integrable.mono' hf_int.norm hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real]
    have hnorm1 : ‖Complex.exp (-(Complex.I * ((⟪ξ, x⟫_ℝ : ℝ) : ℂ)))‖ = 1 := by
      have : -(Complex.I * ((⟪ξ, x⟫_ℝ : ℝ) : ℂ)) = ((-⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm1, one_mul]
  have hre : (𝓕 g ((2 * Real.pi)⁻¹ • ξ)).re = ⟪f, W1p.value (cosWaveW1p Ω hfin ξ)⟫_ℝ := by
    rw [hF, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_exp]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [value_cosWaveW1p_ae Ω hfin ξ] with x hx
    rw [hx]
    simp only [Complex.reCLM_apply, RCLike.inner_apply, conj_trivial]
    have : -(Complex.I * ((⟪ξ, x⟫_ℝ : ℝ) : ℂ)) = ((-⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I]
    simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, mul_comm]
  have him : (𝓕 g ((2 * Real.pi)⁻¹ • ξ)).im = -⟪f, W1p.value (sinWaveW1p Ω hfin ξ)⟫_ℝ := by
    rw [hF, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_exp]
    rw [L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [value_sinWaveW1p_ae Ω hfin ξ] with x hx
    rw [hx]
    simp only [Complex.imCLM_apply, RCLike.inner_apply, conj_trivial]
    have : -(Complex.I * ((⟪ξ, x⟫_ℝ : ℝ) : ℂ)) = ((-⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I]
    simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, mul_comm]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  ring

private theorem integral_sq_inner_cos_add_sin_eq
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ⟪f, W1p.value (cosWaveW1p Ω hfin ξ)⟫_ℝ ^ 2 +
        ⟪f, W1p.value (sinWaveW1p Ω hfin ξ)⟫_ℝ ^ 2) volume ∧
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      (⟪f, W1p.value (cosWaveW1p Ω hfin ξ)⟫_ℝ ^ 2 +
        ⟪f, W1p.value (sinWaveW1p Ω hfin ξ)⟫_ℝ ^ 2) =
      (2 * Real.pi) ^ n * ‖f‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  set g : EuclideanSpace ℝ (Fin n) → ℂ :=
    Set.indicator (Ω : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ ((f x : ℝ) : ℂ))
  have hg_memLp : MemLp g 2 volume := by
    have hf2 : MemLp (fun x ↦ ((f x : ℝ) : ℂ)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      Complex.ofRealCLM.comp_memLp f
    exact (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hf2
  have hg_int : Integrable g volume := by
    have hf1 : IntegrableOn (fun x ↦ ((f x : ℝ) : ℂ))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
      Complex.ofRealCLM.integrable_comp ((Lp.memLp f).integrable one_le_two)
    exact (integrable_indicator_iff Ω.isOpen.measurableSet).mpr hf1
  have hFg_memLp : MemLp (𝓕 g) 2 volume := hg_int.memLp_fourier_two hg_memLp
  have hFg_sq_int : Integrable (fun η : EuclideanSpace ℝ (Fin n) ↦ ‖𝓕 g η‖ ^ 2) volume :=
    hFg_memLp.norm.integrable_sq
  have hplanch : ∫ η : EuclideanSpace ℝ (Fin n), ‖𝓕 g η‖ ^ 2 = ‖f‖ ^ 2 := by
    have heq := hg_int.eLpNorm_fourier_two_eq hg_memLp
    have hnorm_sq_eq : ∀ {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : MemLp h 2 volume),
        ∫ x, ‖h x‖ ^ 2 = (eLpNorm h 2 volume).toReal ^ 2 := by
      intro h hh
      have hnorm := Lp.norm_def (f := hh.toLp h)
      rw [eLpNorm_congr_ae hh.coeFn_toLp] at hnorm
      rw [← hnorm, ← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
      have hint_in : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          ⟪hh.toLp h x, hh.toLp h x⟫_ℂ) volume := by
        have hcomp : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖h x‖ ^ 2 : ℝ) : ℂ))
            volume :=
          Complex.ofRealCLM.integrable_comp hh.norm.integrable_sq
        refine hcomp.congr ?_
        filter_upwards [hh.coeFn_toLp] with x hx
        rw [hx, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      rw [RCLike.re_to_complex, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm _ hint_in]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with x hx
      rw [Complex.reCLM_apply, hx, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h1 : ∫ η : EuclideanSpace ℝ (Fin n), ‖𝓕 g η‖ ^ 2 =
        (eLpNorm (𝓕 g) 2 volume).toReal ^ 2 := hnorm_sq_eq hFg_memLp
    have h2 : (eLpNorm g 2 volume).toReal ^ 2 = ‖f‖ ^ 2 := by
      rw [← hnorm_sq_eq hg_memLp, lp_two_norm_sq_eq_integral f]
      have hsq : ∀ x : EuclideanSpace ℝ (Fin n), ‖g x‖ ^ 2 =
          Set.indicator (Ω : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ ‖f x‖ ^ 2) x := by
        intro x
        by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
        · simp [g, Set.indicator_of_mem hx, Complex.norm_real]
        · simp [g, Set.indicator_of_notMem hx]
      simp_rw [hsq]
      exact integral_indicator Ω.isOpen.measurableSet
    rw [h1, heq, h2]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcongr : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ⟪f, W1p.value (cosWaveW1p Ω hfin ξ)⟫_ℝ ^ 2 +
        ⟪f, W1p.value (sinWaveW1p Ω hfin ξ)⟫_ℝ ^ 2) =
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖𝓕 g ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) := by
    ext ξ
    exact sq_inner_cos_add_sq_inner_sin_eq_norm_fourier_sq Ω hfin f ξ
  rw [hcongr]
  have hint_sc : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖𝓕 g ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) volume :=
    hFg_sq_int.comp_smul (inv_ne_zero h2pi_pos.ne')
  refine ⟨hint_sc, ?_⟩
  rw [Measure.integral_comp_smul volume (fun η ↦ ‖𝓕 g η‖ ^ 2) (2 * Real.pi)⁻¹]
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos h2pi_pos n),
    smul_eq_mul, hplanch]

private theorem semiclassicalConst_one_eq_div (n : ℕ) :
    semiclassicalConst 1 n = semiclassicalConst 0 n / (1 + (n : ℝ) / 2) := by
  rw [semiclassicalConst_def, semiclassicalConst_def]
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hstep : (1 : ℝ) + 1 + (n : ℝ) / 2 = (1 + (n : ℝ) / 2) + 1 := by ring
  rw [zero_add, Real.Gamma_one, hG2, hstep, Real.Gamma_add_one (by positivity)]
  have h4pi : (4 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hG : Real.Gamma (1 + (n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h1n : (1 + (n : ℝ) / 2) ≠ 0 := by positivity
  field_simp

private theorem integral_ball_sub_norm_sq (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt lam), (lam - ‖ξ‖ ^ 2) =
      (2 * Real.pi) ^ n * semiclassicalConst 1 n * lam ^ (1 + (n : ℝ) / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set R : ℝ := Real.sqrt lam
  have hR : 0 < R := Real.sqrt_pos.mpr hlam
  have hlayer : ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) R, (lam - ‖ξ‖ ^ 2) =
      ∫ t in (0 : ℝ)..lam, volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt t)) := by
    have hFub : ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) R, (lam - ‖ξ‖ ^ 2) =
        ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ∫ t in Set.Ioc (0 : ℝ) lam,
            Set.indicator {p : EuclideanSpace ℝ (Fin n) × ℝ | ‖p.1‖ ^ 2 < p.2}
              (fun _ ↦ (1 : ℝ)) (ξ, t) := by
      refine setIntegral_congr_fun measurableSet_ball fun ξ hξ ↦ ?_
      have hlt : ‖ξ‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hξ
      have hsq_lt : ‖ξ‖ ^ 2 < lam := by
        calc ‖ξ‖ ^ 2 < R ^ 2 := sq_lt_sq.mpr
              (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hR]; exact hlt)
          _ = lam := Real.sq_sqrt hlam.le
      have hset : {t : ℝ | ‖ξ‖ ^ 2 < t} ∩ Set.Ioc 0 lam = Set.Ioc (‖ξ‖ ^ 2) lam := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_lt (sq_nonneg _) h1, h2⟩⟩
      have hrew : (fun t ↦ Set.indicator {p : EuclideanSpace ℝ (Fin n) × ℝ | ‖p.1‖ ^ 2 < p.2}
          (fun _ ↦ (1 : ℝ)) (ξ, t)) =
          Set.indicator {t : ℝ | ‖ξ‖ ^ 2 < t} (fun _ ↦ (1 : ℝ)) := by
        ext t; simp [Set.indicator]
      rw [hrew]
      change lam - ‖ξ‖ ^ 2 = ∫ t in Set.Ioc (0 : ℝ) lam,
        Set.indicator {t : ℝ | ‖ξ‖ ^ 2 < t} (fun _ ↦ (1 : ℝ)) t
      have hmeas_lt : MeasurableSet {t : ℝ | ‖ξ‖ ^ 2 < t} :=
        (isOpen_lt continuous_const continuous_id).measurableSet
      rw [setIntegral_indicator hmeas_lt,
        Set.inter_comm, hset, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hsq_lt.le)]
    rw [hFub, integral_integral_swap]
    · rw [intervalIntegral.integral_of_le hlam.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hrew : (fun ξ ↦ Set.indicator {p : EuclideanSpace ℝ (Fin n) × ℝ | ‖p.1‖ ^ 2 < p.2}
          (fun _ ↦ (1 : ℝ)) (ξ, t)) =
          Set.indicator (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt t))
            (fun _ ↦ (1 : ℝ)) := by
        ext ξ
        have hiff : ‖ξ‖ ^ 2 < t ↔ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt t) := by
          rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
        simp [Set.indicator, hiff]
      rw [hrew]
      change ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        Set.indicator (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt t)) (fun _ ↦ (1 : ℝ)) ξ =
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt t))
      rw [setIntegral_indicator measurableSet_ball,
        Set.inter_eq_right.mpr (Metric.ball_subset_ball (Real.sqrt_le_sqrt ht.2)),
        setIntegral_const, smul_eq_mul, mul_one]
    · have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) lam)) :=
        isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      have hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℝ | ‖p.1‖ ^ 2 < p.2} :=
        measurableSet_lt ((continuous_norm.comp continuous_fst).pow 2).measurable
          continuous_snd.measurable
      exact (integrable_const (1 : ℝ)).indicator hmeas
  rw [hlayer]
  have hvol_ball : ∀ t ∈ Set.Ioc (0 : ℝ) lam,
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt t)) =
        (2 * Real.pi) ^ n * semiclassicalConst 0 n * t ^ ((n : ℝ) / 2) := by
    intro t ht
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg t),
      ENNReal.toReal_ofReal (by positivity)]
    have hunit := volume_real_unitBall_eq_semiclassicalConst n
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)] at hunit
    rw [hunit]
    have hpow : Real.sqrt t ^ n = t ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
      congr 1; ring
    rw [hpow]
    ring
  rw [intervalIntegral.integral_of_le hlam.le, setIntegral_congr_fun measurableSet_Ioc hvol_ball,
    ← intervalIntegral.integral_of_le hlam.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity])),
    Real.zero_rpow (by positivity), sub_zero]
  have hexp : (n : ℝ) / 2 + 1 = 1 + (n : ℝ) / 2 := by ring
  rw [hexp, semiclassicalConst_one_eq_div]
  ring

/-- **Kröger's first Riesz mean inequality**: for `1 ≤ n`, every nonempty bounded open set
`Ω ⊆ ℝ^n` with compact Sobolev embedding `W^{1,2}(Ω) ↪ L²(Ω)` and every `λ ≥ 0` satisfy
`L_{1, n} |Ω| λ^{1 + n/2} ≤ R_1(Ω, λ) = ∑_{μ_k(Ω) < λ} (λ - μ_k(Ω))`. -/
theorem kroeger_rieszMean_one_le {n : ℕ} (hn : 1 ≤ n)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hK : IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ω) (p := 2)))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.PDE.semiclassicalConst 1 n *
      MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
      lam ^ (1 + (n : ℝ) / 2) ≤
    TauCeti.PDE.neumannRieszMean Ω 1 lam := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [Real.zero_rpow (by positivity), mul_zero, neumannRieszMean_def]
    have hzero : ∀ k : ℕ,
        (if neumannEigenvalue Ω k < 0 then (0 - neumannEigenvalue Ω k) ^ (1 : ℝ) else 0) = 0 := by
      intro k
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (neumannEigenvalue_nonneg Ω k))
    simp_rw [hzero, tsum_zero, le_rfl]
  · have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤ := hb.measure_lt_top
    obtain ⟨basis, μ, eigvec, _, _, _, hval, heig_μ, hμ⟩ :=
      exists_neumann_hilbertBasis hn hne hK
    have hmono : Monotone (neumannEigenvalue Ω) := monotone_neumannEigenvalue hn hne hK
    have heig : ∀ k (v : W1p volume Ω 2),
        neumannDirichletBilin Ω (eigvec k) v =
          neumannEigenvalue Ω k * neumannL2Bilin Ω (eigvec k) v := fun k v ↦ by
      rw [← hμ k]; exact heig_μ k v
    set S : Finset ℕ := (finite_setOf_neumannEigenvalue_lt hn hne hK lam).toFinset
    set B : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (Real.sqrt lam)
    let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ξ ↦
      ⟪basis k, W1p.value (cosWaveW1p Ω hfin ξ)⟫_ℝ ^ 2 +
        ⟪basis k, W1p.value (sinWaveW1p Ω hfin ξ)⟫_ℝ ^ 2
    have hg_int : ∀ k, Integrable (g k) volume := fun k ↦
      (integral_sq_inner_cos_add_sin_eq Ω hfin (basis k)).1
    have hg_tot : ∀ k, ∫ ξ, g k ξ = (2 * Real.pi) ^ n := by
      intro k
      have h := (integral_sq_inner_cos_add_sin_eq Ω hfin (basis k)).2
      rw [basis.orthonormal.1 k, one_pow, mul_one] at h
      exact h
    have hint_B : ∫ ξ in B, (lam - ‖ξ‖ ^ 2) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤
        ∑ k ∈ S, (lam - neumannEigenvalue Ω k) * ∫ ξ in B, g k ξ := by
      have hsum_int : ∫ ξ in B, ∑ k ∈ S, (lam - neumannEigenvalue Ω k) * g k ξ =
          ∑ k ∈ S, (lam - neumannEigenvalue Ω k) * ∫ ξ in B, g k ξ := by
        rw [MeasureTheory.integral_finsetSum S fun k _ ↦ ((hg_int k).const_mul _).integrableOn]
        refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      rw [← hsum_int]
      refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun ξ _ ↦
        kroeger_pointwise_bound hn hne hfin hmono hval heig hK ξ
      · exact ((continuous_const.sub (continuous_norm.pow 2)).mul
          continuous_const).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt lam)) |>.mono_set
          Metric.ball_subset_closedBall
      · exact MeasureTheory.integrable_finsetSum S fun k _ ↦ ((hg_int k).const_mul _).integrableOn
    have hle_sum : ∑ k ∈ S, (lam - neumannEigenvalue Ω k) * ∫ ξ in B, g k ξ ≤
        ∑ k ∈ S, (lam - neumannEigenvalue Ω k) * (2 * Real.pi) ^ n := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hpos : 0 ≤ lam - neumannEigenvalue Ω k :=
        (sub_pos.mpr ((Set.Finite.mem_toFinset _).mp hk)).le
      have hle_k : ∫ ξ in B, g k ξ ≤ (2 * Real.pi) ^ n := by
        rw [← hg_tot k]
        exact setIntegral_le_integral (hg_int k) (Filter.Eventually.of_forall fun ξ ↦ by
          dsimp only [g]; positivity)
      exact mul_le_mul_of_nonneg_left hle_k hpos
    have hLHS_eval :
        ∫ ξ in B, (lam - ‖ξ‖ ^ 2) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) =
          (2 * Real.pi) ^ n * (semiclassicalConst 1 n *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * lam ^ (1 + (n : ℝ) / 2)) := by
      rw [integral_mul_const, integral_ball_sub_norm_sq hn hlam_pos]
      ring
    have hRHS_eval : ∑ k ∈ S, (lam - neumannEigenvalue Ω k) * (2 * Real.pi) ^ n =
        (2 * Real.pi) ^ n * neumannRieszMean Ω 1 lam := by
      rw [neumannRieszMean_eq_sum hn hne hK 1 lam, ← Finset.sum_mul, mul_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.rpow_one]
    have hchain : (2 * Real.pi) ^ n * (semiclassicalConst 1 n *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * lam ^ (1 + (n : ℝ) / 2)) ≤
        (2 * Real.pi) ^ n * neumannRieszMean Ω 1 lam := by
      rw [← hLHS_eval, ← hRHS_eval]
      exact hint_B.trans hle_sum
    exact le_of_mul_le_mul_left hchain (pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) n)

end KroegerRieszMean

/-! ### Section 3: Kröger's Neumann Eigenvalue Upper Bound -/

section KroegerEigenvalueBound

/-- **Kröger's Neumann eigenvalue upper bound**: for `1 ≤ n`, every nonempty bounded open set
`Ω ⊆ ℝ^n` with compact Sobolev embedding `W^{1,2}(Ω) ↪ L²(Ω)` and every index `k ∈ ℕ` satisfy
`μ_k(Ω) ≤ (2π)² ((n + 2) / 2)^{2/n} (k / (ω_n |Ω|))^{2/n}`, where `ω_n` is the Euclidean volume
of the unit ball in `ℝ^n`. -/
theorem kroeger_neumannEigenvalue_le {n : ℕ} (hn : 1 ≤ n)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hK : IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ω) (p := 2)))
    (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue Ω k ≤
      (2 * Real.pi) ^ 2 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) *
        ((k : ℝ) / (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^
          ((2 : ℝ) / (n : ℝ)) := by
  set lam : ℝ := neumannEigenvalue Ω k
  have hnn : 0 ≤ lam := neumannEigenvalue_nonneg Ω k
  rcases eq_or_lt_of_le hnn with h0 | hlam
  · rw [← h0]
    positivity
  · have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤ := hb.measure_lt_top
    have hkr := kroeger_rieszMean_one_le hn hne hb hK hlam.le
    have hriesz_le : neumannRieszMean Ω 1 lam ≤ (k : ℝ) * lam := by
      rw [neumannRieszMean_eq_sum hn hne hK 1 lam]
      set S : Finset ℕ := (finite_setOf_neumannEigenvalue_lt hn hne hK lam).toFinset
      have hmono := monotone_neumannEigenvalue hn hne hK
      have hsub : S ⊆ Finset.range k := by
        intro j hj
        rw [Finset.mem_range]
        have hlt : neumannEigenvalue Ω j < neumannEigenvalue Ω k :=
          (Set.Finite.mem_toFinset _).mp hj
        by_contra hge
        exact absurd (hmono (not_lt.mp hge)) (not_le.mpr hlt)
      have hcard : S.card ≤ k := (Finset.card_le_card hsub).trans (by simp)
      calc ∑ j ∈ S, (lam - neumannEigenvalue Ω j) ^ (1 : ℝ)
          ≤ ∑ _j ∈ S, lam := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.rpow_one]
            linarith [neumannEigenvalue_nonneg Ω j]
        _ = (S.card : ℝ) * lam := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * lam :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hlam.le
    have hpow_split : lam ^ (1 + (n : ℝ) / 2) = lam * lam ^ ((n : ℝ) / 2) := by
      rw [Real.rpow_add hlam, Real.rpow_one]
    have hstep1 : semiclassicalConst 1 n *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * lam ^ ((n : ℝ) / 2) ≤ (k : ℝ) := by
      have hmul : (semiclassicalConst 1 n *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * lam ^ ((n : ℝ) / 2)) * lam ≤
          (k : ℝ) * lam := by
        calc (semiclassicalConst 1 n *
              volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * lam ^ ((n : ℝ) / 2)) * lam
            = semiclassicalConst 1 n *
                volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
                lam ^ (1 + (n : ℝ) / 2) := by rw [hpow_split]; ring
          _ ≤ neumannRieszMean Ω 1 lam := hkr
          _ ≤ (k : ℝ) * lam := hriesz_le
      exact le_of_mul_le_mul_right hmul hlam
    set ωn : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    set volΩ : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
    have hω_pos : 0 < ωn := by
      dsimp only [ωn]
      rw [volume_real_unitBall_eq_semiclassicalConst n]
      exact mul_pos (semiclassicalConst_pos le_rfl n)
        (pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) n)
    have hvol_pos : 0 < volΩ :=
      ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set A : ℝ := ((n : ℝ) + 2) / 2
    set B : ℝ := (k : ℝ) / (ωn * volΩ)
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hB_nonneg : 0 ≤ B := div_nonneg (Nat.cast_nonneg k) (mul_pos hω_pos hvol_pos).le
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hsemi_eq : semiclassicalConst 1 n * volΩ =
        (ωn * volΩ) / ((2 * Real.pi) ^ n * A) := by
      rw [semiclassicalConst_one_eq_div, semiclassicalConst_zero_eq_volume_ball_div]
      change ((ωn / (2 * Real.pi) ^ n) / (1 + (n : ℝ) / 2)) * volΩ =
        (ωn * volΩ) / ((2 * Real.pi) ^ n * A)
      have h1n : (1 : ℝ) + (n : ℝ) / 2 = A := by dsimp only [A]; ring
      rw [h1n, div_div]
      ring
    have hstep2 : lam ^ ((n : ℝ) / 2) ≤ (2 * Real.pi) ^ n * A * B := by
      rw [hsemi_eq] at hstep1
      have hden_pos : 0 < (2 * Real.pi) ^ n * A := mul_pos (pow_pos h2pi_pos n) hA_pos
      have hnum_pos : 0 < ωn * volΩ := mul_pos hω_pos hvol_pos
      have hmul2 : (ωn * volΩ) * lam ^ ((n : ℝ) / 2) ≤
          (k : ℝ) * ((2 * Real.pi) ^ n * A) := by
        rwa [div_mul_eq_mul_div, div_le_iff₀ hden_pos] at hstep1
      rw [show (2 * Real.pi) ^ n * A * B =
          ((k : ℝ) * ((2 * Real.pi) ^ n * A)) / (ωn * volΩ) by
        dsimp only [B]; ring]
      exact (le_div_iff₀' hnum_pos).mpr hmul2
    have hexp_nonneg : (0 : ℝ) ≤ (2 : ℝ) / (n : ℝ) := by positivity
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hlam.le _) hstep2 hexp_nonneg
    have hLHS_rpow : (lam ^ ((n : ℝ) / 2)) ^ ((2 : ℝ) / (n : ℝ)) = lam := by
      rw [← Real.rpow_mul hlam.le]
      have hexp_one : ((n : ℝ) / 2) * ((2 : ℝ) / (n : ℝ)) = 1 := by
        field_simp [hn_pos.ne']
      rw [hexp_one, Real.rpow_one]
    have hRHS_rpow : ((2 * Real.pi) ^ n * A * B) ^ ((2 : ℝ) / (n : ℝ)) =
        (2 * Real.pi) ^ 2 * A ^ ((2 : ℝ) / (n : ℝ)) * B ^ ((2 : ℝ) / (n : ℝ)) := by
      rw [Real.mul_rpow (mul_nonneg (pow_nonneg h2pi_pos.le n) hA_pos.le) hB_nonneg,
        Real.mul_rpow (pow_nonneg h2pi_pos.le n) hA_pos.le]
      congr 2
      rw [← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_mul h2pi_pos.le]
      have hexp_two : (n : ℝ) * ((2 : ℝ) / (n : ℝ)) = (2 : ℕ) := by
        push_cast
        field_simp [hn_pos.ne']
      rw [hexp_two, Real.rpow_natCast]
    rwa [hLHS_rpow, hRHS_rpow] at hrpow

/-- **Kröger's Neumann eigenvalue upper bound on bounded Euclidean Lipschitz domains**:
specialization of `kroeger_neumannEigenvalue_le` via
`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain`. -/
theorem kroeger_neumannEigenvalue_le_of_isLipschitzDomain {n : ℕ} (hn : 1 ≤ n)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hlip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue Ω k ≤
      (2 * Real.pi) ^ 2 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) *
        ((k : ℝ) / (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^
          ((2 : ℝ) / (n : ℝ)) :=
  kroeger_neumannEigenvalue_le hn hne hb
    (TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain hlip hb) k

/-- **Kröger's Neumann eigenvalue upper bound on bounded convex open sets**:
specialization of `kroeger_neumannEigenvalue_le` via
`TauCeti.PDE.isCompactOperator_valueL_of_convex`. -/
theorem kroeger_neumannEigenvalue_le_of_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue Ω k ≤
      (2 * Real.pi) ^ 2 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) *
        ((k : ℝ) / (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^
          ((2 : ℝ) / (n : ℝ)) :=
  kroeger_neumannEigenvalue_le hn hne hb (isCompactOperator_valueL_of_convex hn hconv hb) k

end KroegerEigenvalueBound

end

end Spectral
