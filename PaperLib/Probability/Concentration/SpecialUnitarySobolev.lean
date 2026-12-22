/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.Concentration.SpecialUnitaryGamma2
public import PaperLib.Probability.Concentration.SpecialUnitaryLie
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Log-Sobolev Inequality on the Special Unitary Group

This module proves the Bakry–Émery logarithmic Sobolev inequality for Haar measure on
`Matrix.specialUnitaryGroup (Fin m) ℂ` applied to positive real-valued matrix polynomials:
$$
\int_{\mathsf{SU}(m)} p \log p \, \mathrm{d}\mu
  - \left(\int_{\mathsf{SU}(m)} p \, \mathrm{d}\mu\right)
    \log\left(\int_{\mathsf{SU}(m)} p \, \mathrm{d}\mu\right)
  \le \frac{1}{m} \int_{\mathsf{SU}(m)} \frac{\Gamma(p, p)}{p} \, \mathrm{d}\mu.
$$
Because the finite-dimensional space `PaperLib.Probability.matPoly m k` of degree-$\le k$ matrix
polynomials is invariant under the Casimir Laplacian `PaperLib.Probability.suLaplacian`, the heat
semigroup $P_s = e^{s L}$ is constructed explicitly in an $L^2(\mu)$-orthonormal eigenbasis without
PDE or manifold machinery. Positivity of $P_s p$ follows from a global minimum principle on
$[0, T] \times \mathsf{SU}(m)$, and Bakry–Émery entropy-dissipation differentiation via
`PaperLib.Probability.suGamma2_ge_half_card_mul_suGamma` yields the exact constant $1 / m$.

## Main results

* `PaperLib.Probability.specialUnitaryHaar_logSobolev_matPoly`: the logarithmic Sobolev inequality
  with constant $1 / m$ for positive polynomials on $\mathsf{SU}(m)$ ($m \ge 1$).

## References

* D. Bakry and M. Émery (1985), *Diffusions hypercontractives*, Séminaire de probabilités XIX,
  Lecture Notes in Mathematics 1123, Springer, pp. 177–206, doi:10.1007/BFb0075847.
* E. S. Meckes (2019), *The Random Matrix Theory of the Classical Compact Groups*, Cambridge Tracts
  in Mathematics 218, Cambridge University Press, Chapter 5, doi:10.1017/9781108303453.
* Shima Bab Hadiashar, Ashwin Nayak, *On the Entanglement Cost of One-Shot Compression*,
  arXiv:1905.02110 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Probability

open Matrix MeasureTheory
open scoped ComplexOrder ENNReal

/-! ### Auxiliary Calculus and Bakry–Émery Entropy-Dissipation Identities -/

private lemma continuous_sum_local {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_local {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma deriv_nonpos_of_isMinOn_Icc {f : ℝ → ℝ} {T s₀ d : ℝ}
    (hs₀_pos : 0 < s₀) (hs₀_le : s₀ ≤ T) (hmin : IsMinOn f (Set.Icc 0 T) s₀)
    (hderiv : HasDerivAt f d s₀) : d ≤ 0 := by
  have hslope : Filter.Tendsto (fun t : ℝ ↦ (f t - f s₀) / (t - s₀)) (nhdsWithin s₀ (Set.Iio s₀))
      (nhds d) := by
    have h1 : Filter.Tendsto (fun t ↦ slope f s₀ t) (nhdsWithin s₀ (Set.Iio s₀)) (nhds d) :=
      (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
        (nhdsWithin_mono s₀ (fun t (ht : t ∈ Set.Iio s₀) ↦
          Set.mem_compl_singleton_iff.2 (ne_of_lt ht)))
    refine h1.congr fun t ↦ ?_
    rw [slope_def_field, div_eq_inv_mul]
  have hnonpos : ∀ᶠ t in nhdsWithin s₀ (Set.Iio s₀), (f t - f s₀) / (t - s₀) ≤ 0 := by
    have hmem : Set.Ioo 0 s₀ ∈ nhdsWithin s₀ (Set.Iio s₀) := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Ioi 0, isOpen_Ioi, hs₀_pos, fun t ⟨ht0, hts⟩ ↦ ⟨ht0, hts⟩⟩
    exact Filter.Eventually.mono hmem fun t ⟨ht0, hts⟩ ↦
      div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmin ⟨le_of_lt ht0, le_trans (le_of_lt hts)
        hs₀_le⟩)) (sub_nonpos.2 (le_of_lt hts))
  exact le_of_tendsto hslope hnonpos

private lemma suLaplacian_log_identity {m : ℕ}
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    {g : Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) (g ∘ (suFrobEquiv m).symm))
    (hg_pos : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      0 < g (U : Matrix (Fin m) (Fin m) ℂ)) :
    (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suGamma g g (U : Matrix (Fin m) (Fin m) ℂ) / g (U : Matrix (Fin m) (Fin m) ℂ) ∂μ =
      - ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) *
          Real.log (g (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) ∧
    (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        (suLaplacian (suLaplacian g) (U : Matrix (Fin m) (Fin m) ℂ) *
          Real.log (g (U : Matrix (Fin m) (Fin m) ℂ)) +
          (suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ)) ^ 2 /
            g (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ =
      2 * ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        g (U : Matrix (Fin m) (Fin m) ℂ) *
          suGamma2 (fun V ↦ Real.log (g V)) (U : Matrix (Fin m) (Fin m) ℂ) ∂μ) := by
  let Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool)) :=
    (g ∘ (suFrobEquiv m).symm) ⁻¹' Set.Ioi 0
  have hΩ : IsOpen Ω := isOpen_Ioi.preimage hg.continuous
  have hSU : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ) ∈ Ω := fun U ↦ by
    simpa [Ω] using hg_pos U
  have hgΩ : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ (suFrobEquiv m).symm) Ω := hg.contDiffOn
  let f : Matrix (Fin m) (Fin m) ℂ → ℝ := fun V ↦ Real.log (g V)
  have hfΩ : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) Ω :=
    hgΩ.log fun v hv ↦ ne_of_gt hv
  have hdg_eq : ∀ v ∈ Ω, ∀ X,
      suDirDeriv X g ((suFrobEquiv m).symm v) =
        g ((suFrobEquiv m).symm v) * suDirDeriv X f ((suFrobEquiv m).symm v) := by
    intro v hv X
    have hpos : g ((suFrobEquiv m).symm v) ≠ 0 := ne_of_gt hv
    have hd := suDirDeriv_log X (g := g) (U := (suFrobEquiv m).symm v)
      (by simpa using hg.contDiffAt.differentiableAt (by simp)) hpos
    have hd' : suDirDeriv X f ((suFrobEquiv m).symm v) =
        suDirDeriv X g ((suFrobEquiv m).symm v) / g ((suFrobEquiv m).symm v) := hd
    rw [hd', mul_div_cancel₀ _ hpos]
  have hgamma_eq : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ, ∀ h,
      suGamma g h (U : Matrix (Fin m) (Fin m) ℂ) =
        g (U : Matrix (Fin m) (Fin m) ℂ) * suGamma f h (U : Matrix (Fin m) (Fin m) ℂ) := by
    intro U h
    simp only [suGamma_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 := hdg_eq (suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ)) (hSU U) (suE m a)
    simp only [LinearEquiv.symm_apply_apply] at h1
    rw [h1]; ring
  have hgamma_gg : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suGamma g g (U : Matrix (Fin m) (Fin m) ℂ) / g (U : Matrix (Fin m) (Fin m) ℂ) =
        suGamma g f (U : Matrix (Fin m) (Fin m) ℂ) := by
    intro U
    have hpos : g (U : Matrix (Fin m) (Fin m) ℂ) ≠ 0 := ne_of_gt (hg_pos U)
    simp only [suGamma_apply]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 := hdg_eq (suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ)) (hSU U) (suE m a)
    simp only [LinearEquiv.symm_apply_apply] at h1
    rw [h1]
    field_simp [hpos]
  have hpart1 :
      ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          suGamma g g (U : Matrix (Fin m) (Fin m) ℂ) / g (U : Matrix (Fin m) (Fin m) ℂ) ∂μ =
        - ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) *
            Real.log (g (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ := by
    simp_rw [hgamma_gg]
    have hibp := integral_suLaplacian_mul m μ hΩ hSU hgΩ hfΩ
    linarith
  refine ⟨hpart1, ?_⟩
  have hLg_eq : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) =
        g (U : Matrix (Fin m) (Fin m) ℂ) *
          (suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) +
            suLaplacian f (U : Matrix (Fin m) (Fin m) ℂ)) := by
    intro U
    simp only [suLaplacian_apply, suGamma_apply]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hev : (suDirDeriv (suE m a) g ∘ (suFrobEquiv m).symm) =ᶠ[
        nhds (suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ))]
        ((fun V ↦ g V * suDirDeriv (suE m a) f V) ∘ (suFrobEquiv m).symm) :=
      Filter.Eventually.mono (hΩ.mem_nhds (hSU U)) fun v hv ↦ hdg_eq v hv (suE m a)
    rw [suDirDeriv_apply, hev.fderiv_eq (𝕜 := ℝ)]
    have hmul := suDirDeriv_mul (suE m a)
      (f := g) (g := suDirDeriv (suE m a) f)
      (U := (U : Matrix (Fin m) (Fin m) ℂ))
      ((hgΩ.contDiffAt (hΩ.mem_nhds (hSU U))).differentiableAt (by simp))
      (((contDiffOn_suDirDeriv (X := suE m a) hΩ hfΩ).contDiffAt
        (hΩ.mem_nhds (hSU U))).differentiableAt (by simp))
    rw [suDirDeriv_apply] at hmul
    rw [hmul]
    have h1 := hdg_eq (suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ)) (hSU U) (suE m a)
    simp only [LinearEquiv.symm_apply_apply] at h1
    rw [h1]; ring
  have hLg_sq_div : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      (suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ)) ^ 2 / g (U : Matrix (Fin m) (Fin m) ℂ) =
        suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) *
          suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) +
        suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) *
          suLaplacian f (U : Matrix (Fin m) (Fin m) ℂ) := by
    intro U
    have hpos : g (U : Matrix (Fin m) (Fin m) ℂ) ≠ 0 := ne_of_gt (hg_pos U)
    have hL := hLg_eq U
    rw [sq, hL]
    field_simp [hpos]
  have hcont_g : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      g (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hgΩ.continuousOn.comp_continuous ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_f : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      f (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hfΩ.continuousOn.comp_continuous ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hLgΩ : ContDiffOn ℝ (⊤ : ℕ∞) (suLaplacian g ∘ (suFrobEquiv m).symm) Ω :=
    contDiffOn_suLaplacian hΩ hgΩ
  have hLLgΩ : ContDiffOn ℝ (⊤ : ℕ∞) (suLaplacian (suLaplacian g) ∘ (suFrobEquiv m).symm) Ω :=
    contDiffOn_suLaplacian hΩ hLgΩ
  have hLfΩ : ContDiffOn ℝ (⊤ : ℕ∞) (suLaplacian f ∘ (suFrobEquiv m).symm) Ω :=
    contDiffOn_suLaplacian hΩ hfΩ
  have hGfΩ : ContDiffOn ℝ (⊤ : ℕ∞) ((fun V ↦ suGamma f f V) ∘ (suFrobEquiv m).symm) Ω := by
    have hfn : ((fun V ↦ suGamma f f V) ∘ (suFrobEquiv m).symm) =
        fun v ↦ ∑ a, (suDirDeriv (suE m a) f ∘ (suFrobEquiv m).symm) v *
          (suDirDeriv (suE m a) f ∘ (suFrobEquiv m).symm) v := by
      funext v; exact suGamma_apply f f ((suFrobEquiv m).symm v)
    rw [hfn]
    exact ContDiffOn.sum fun a _ ↦
      (contDiffOn_suDirDeriv (X := suE m a) hΩ hfΩ).mul
        (contDiffOn_suDirDeriv (X := suE m a) hΩ hfΩ)
  have hLGfΩ : ContDiffOn ℝ (⊤ : ℕ∞)
      (suLaplacian (fun V ↦ suGamma f f V) ∘ (suFrobEquiv m).symm) Ω :=
    contDiffOn_suLaplacian hΩ hGfΩ
  have hcont_Lg : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hLgΩ.continuousOn.comp_continuous ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_LLg : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian (suLaplacian g) (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hLLgΩ.continuousOn.comp_continuous
        ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_Lf : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian f (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hLfΩ.continuousOn.comp_continuous ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_Gf : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suGamma f f (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hGfΩ.continuousOn.comp_continuous ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_LGf : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian (fun V ↦ suGamma f f V) (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hLGfΩ.continuousOn.comp_continuous
        ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_G_f_Lf : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suGamma f (suLaplacian f) (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simp_rw [suGamma_apply]
    refine continuous_sum_local _ _ fun a _ ↦ Continuous.mul ?_ ?_
    · simpa [Function.comp_def] using
        (contDiffOn_suDirDeriv (X := suE m a) hΩ hfΩ).continuousOn.comp_continuous
          ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
    · simpa [Function.comp_def] using
        (contDiffOn_suDirDeriv (X := suE m a) hΩ hLfΩ).continuousOn.comp_continuous
          ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hsym1 := integral_suLaplacian_symm m μ hΩ hSU hLgΩ hfΩ
  have hsym2 := integral_suLaplacian_symm m μ hΩ hSU hgΩ hGfΩ
  have hibp3 := integral_suLaplacian_mul m μ hΩ hSU hgΩ hLfΩ
  have hgamma_g_Lf : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suGamma g (suLaplacian f) (U : Matrix (Fin m) (Fin m) ℂ) =
        g (U : Matrix (Fin m) (Fin m) ℂ) *
          suGamma f (suLaplacian f) (U : Matrix (Fin m) (Fin m) ℂ) := fun U ↦
    hgamma_eq U (suLaplacian f)
  simp_rw [hgamma_g_Lf] at hibp3
  have hint_LLg_f : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian (suLaplacian g) (U : Matrix (Fin m) (Fin m) ℂ) *
        f (U : Matrix (Fin m) (Fin m) ℂ)) μ :=
    (hcont_LLg.mul hcont_f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Lg_Gf : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) *
        suGamma f f (U : Matrix (Fin m) (Fin m) ℂ)) μ :=
    (hcont_Lg.mul hcont_Gf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Lg_Lf : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) *
        suLaplacian f (U : Matrix (Fin m) (Fin m) ℂ)) μ :=
    (hcont_Lg.mul hcont_Lf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g_LGf : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      g (U : Matrix (Fin m) (Fin m) ℂ) *
        suLaplacian (fun V ↦ suGamma f f V) (U : Matrix (Fin m) (Fin m) ℂ)) μ :=
    (hcont_g.mul hcont_LGf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g_GfLf : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      g (U : Matrix (Fin m) (Fin m) ℂ) *
        suGamma f (suLaplacian f) (U : Matrix (Fin m) (Fin m) ℂ)) μ :=
    (hcont_g.mul hcont_G_f_Lf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hLg_sq_div]
  change ∫ U, (suLaplacian (suLaplacian g) (U : Matrix (Fin m) (Fin m) ℂ) *
      f (U : Matrix (Fin m) (Fin m) ℂ) +
      (suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) *
        suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) +
      suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) *
        suLaplacian f (U : Matrix (Fin m) (Fin m) ℂ))) ∂μ =
    2 * ∫ U, g (U : Matrix (Fin m) (Fin m) ℂ) *
      suGamma2 f (U : Matrix (Fin m) (Fin m) ℂ) ∂μ
  have hint_Lg_sum : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) *
        suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) +
      suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) *
        suLaplacian f (U : Matrix (Fin m) (Fin m) ℂ)) μ := hint_Lg_Gf.add hint_Lg_Lf
  rw [MeasureTheory.integral_add hint_LLg_f hint_Lg_sum,
    MeasureTheory.integral_add hint_Lg_Gf hint_Lg_Lf, hsym1, hsym2, hibp3]
  have hrhs_pt : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      2 * (g (U : Matrix (Fin m) (Fin m) ℂ) * suGamma2 f (U : Matrix (Fin m) (Fin m) ℂ)) =
        g (U : Matrix (Fin m) (Fin m) ℂ) *
          suLaplacian (fun V ↦ suGamma f f V) (U : Matrix (Fin m) (Fin m) ℂ) -
        2 * (g (U : Matrix (Fin m) (Fin m) ℂ) *
          suGamma f (suLaplacian f) (U : Matrix (Fin m) (Fin m) ℂ)) := fun U ↦ by
    rw [suGamma2_apply]; ring
  rw [← MeasureTheory.integral_const_mul]
  simp_rw [hrhs_pt]
  have hint_2 : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      2 * (g (U : Matrix (Fin m) (Fin m) ℂ) *
        suGamma f (suLaplacian f) (U : Matrix (Fin m) (Fin m) ℂ))) μ :=
    hint_g_GfLf.const_mul 2
  rw [MeasureTheory.integral_sub hint_g_LGf hint_2, MeasureTheory.integral_const_mul]
  ring

/-! ### Abstract Global Minimum Principle and Bakry–Émery Interpolation -/

private lemma heat_minimum_principle {m : ℕ}
    {p : Matrix (Fin m) (Fin m) ℂ → ℝ}
    {heat : ℝ → Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hp_cont : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      p (U : Matrix (Fin m) (Fin m) ℂ)))
    (hp_pos : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      0 < p (U : Matrix (Fin m) (Fin m) ℂ))
    (hheat_cd : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (heat s ∘ (suFrobEquiv m).symm))
    (hheat_zero : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      heat 0 (U : Matrix (Fin m) (Fin m) ℂ) = p (U : Matrix (Fin m) (Fin m) ℂ))
    (hheat_deriv : ∀ s (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      HasDerivAt (fun t ↦ heat t (U : Matrix (Fin m) (Fin m) ℂ))
        (suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ)) s)
    (hcont_heat_prod : Continuous (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      heat q.1 (q.2 : Matrix (Fin m) (Fin m) ℂ))) :
    ∃ m_min : ℝ, 0 < m_min ∧
      (∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ, m_min ≤ p (U : Matrix (Fin m) (Fin m) ℂ)) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        m_min ≤ heat s (U : Matrix (Fin m) (Fin m) ℂ)) := by
  obtain ⟨U_min, _, hU_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hp_cont.continuousOn
  refine ⟨p (U_min : Matrix (Fin m) (Fin m) ℂ), hp_pos U_min,
    fun U ↦ hU_min (Set.mem_univ U), ?_⟩
  intro T hT U
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [hheat_zero U]; exact hU_min (Set.mem_univ U)
  · by_contra hlt
    push Not at hlt
    set m_min := p (U_min : Matrix (Fin m) (Fin m) ℂ)
    set ε := (m_min - heat T (U : Matrix (Fin m) (Fin m) ℂ)) / (2 * T)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    let Φ : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ → ℝ :=
      fun q ↦ heat q.1 (q.2 : Matrix (Fin m) (Fin m) ℂ) + ε * q.1
    have hcont_Φ : Continuous Φ := hcont_heat_prod.add (continuous_const.mul continuous_fst)
    have hcomp_prod : IsCompact
        (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Matrix.specialUnitaryGroup (Fin m) ℂ))) :=
      isCompact_Icc.prod isCompact_univ
    have hne_prod :
        (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Matrix.specialUnitaryGroup (Fin m) ℂ))).Nonempty :=
      ⟨(0, 1), ⟨le_refl 0, le_of_lt hT_pos⟩, Set.mem_univ 1⟩
    obtain ⟨⟨s₀, U₀⟩, ⟨hs₀_mem, _⟩, hmin_Φ⟩ :=
      hcomp_prod.exists_isMinOn hne_prod hcont_Φ.continuousOn
    have hs₀_zero : s₀ = 0 := by
      by_contra hs₀_ne
      have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne)
      have htime_min : IsMinOn (fun t ↦ heat t (U₀ : Matrix (Fin m) (Fin m) ℂ) + ε * t)
          (Set.Icc 0 T) s₀ := fun t ht ↦ hmin_Φ (a := (t, U₀)) ⟨ht, Set.mem_univ U₀⟩
      have htime_deriv : HasDerivAt (fun t ↦ heat t (U₀ : Matrix (Fin m) (Fin m) ℂ) + ε * t)
          (suLaplacian (heat s₀) (U₀ : Matrix (Fin m) (Fin m) ℂ) + ε) s₀ := by
        simpa using (hheat_deriv s₀ U₀).fun_add ((hasDerivAt_id' s₀).const_mul ε)
      have hL_le : suLaplacian (heat s₀) (U₀ : Matrix (Fin m) (Fin m) ℂ) + ε ≤ 0 :=
        deriv_nonpos_of_isMinOn_Icc hs₀_pos hs₀_mem.2 htime_min htime_deriv
      have hL_nonneg : 0 ≤ suLaplacian (heat s₀) (U₀ : Matrix (Fin m) (Fin m) ℂ) := by
        rw [suLaplacian_apply]
        refine Finset.sum_nonneg fun a _ ↦ ?_
        let γ : ℝ → ℝ := fun t ↦ heat s₀ ((U₀ : Matrix (Fin m) (Fin m) ℂ) *
          (suExp (t • suE m a) (isSUAlg_smul t (isSUAlg_suE m a)) : Matrix (Fin m) (Fin m) ℂ))
        have hγ_min : IsLocalMin γ 0 := Filter.Eventually.of_forall fun t ↦ by
          have h1 : Φ (s₀, U₀) ≤ Φ (s₀, U₀ * suExp (t • suE m a)
              (isSUAlg_smul t (isSUAlg_suE m a))) :=
            hmin_Φ (a := (s₀, U₀ * suExp (t • suE m a)
              (isSUAlg_smul t (isSUAlg_suE m a)))) ⟨hs₀_mem, Set.mem_univ _⟩
          have h0 : (suExp ((0 : ℝ) • suE m a) (isSUAlg_smul 0 (isSUAlg_suE m a)) :
              Matrix (Fin m) (Fin m) ℂ) = 1 := by
            rw [suExp_zero (suE m a) (isSUAlg_suE m a)]; rfl
          have hγ0 : γ 0 = heat s₀ (U₀ : Matrix (Fin m) (Fin m) ℂ) := by
            dsimp only [γ]; rw [h0, Matrix.mul_one]
          have hγt : γ t = heat s₀ ((U₀ * suExp (t • suE m a)
              (isSUAlg_smul t (isSUAlg_suE m a)) : Matrix.specialUnitaryGroup (Fin m) ℂ) :
                Matrix (Fin m) (Fin m) ℂ) := rfl
          dsimp only [Φ] at h1
          linarith
        have hγ_d1 : ∀ t, HasDerivAt γ (suDirDeriv (suE m a) (heat s₀)
            ((U₀ : Matrix (Fin m) (Fin m) ℂ) *
              (suExp (t • suE m a) (isSUAlg_smul t (isSUAlg_suE m a)) :
                Matrix (Fin m) (Fin m) ℂ))) t := fun t ↦
          hasDerivAt_comp_suExp (isSUAlg_suE m a)
            ((hheat_cd s₀).contDiffAt.differentiableAt (by simp))
        have hγ_deriv_eq : deriv γ = fun t ↦ suDirDeriv (suE m a) (heat s₀)
            ((U₀ : Matrix (Fin m) (Fin m) ℂ) *
              (suExp (t • suE m a) (isSUAlg_smul t (isSUAlg_suE m a)) :
                Matrix (Fin m) (Fin m) ℂ)) := by
          funext t; exact (hγ_d1 t).deriv
        have hγ_d2 : HasDerivAt (deriv γ)
            (suDirDeriv (suE m a) (suDirDeriv (suE m a) (heat s₀))
              (U₀ : Matrix (Fin m) (Fin m) ℂ)) 0 := by
          rw [hγ_deriv_eq]
          exact hasDerivAt_comp_suExp_zero (isSUAlg_suE m a)
            (((contDiffOn_suDirDeriv (X := suE m a) isOpen_univ
              (hheat_cd s₀).contDiffOn).contDiffAt (isOpen_univ.mem_nhds
                (Set.mem_univ _))).differentiableAt (by simp))
        have hnonneg := TauCeti.deriv_deriv_nonneg_of_isLocalMin
          (hγ_d1 0).continuousAt hγ_min
        rwa [hγ_d2.deriv] at hnonneg
      linarith
    have hmin_le : Φ (s₀, U₀) ≤ Φ (T, U) :=
      hmin_Φ (a := (T, U)) ⟨⟨le_of_lt hT_pos, le_refl T⟩, Set.mem_univ U⟩
    simp only [Φ, hs₀_zero, mul_zero, add_zero, hheat_zero U₀] at hmin_le
    have hU0_ge : m_min ≤ p (U₀ : Matrix (Fin m) (Fin m) ℂ) := hU_min (Set.mem_univ U₀)
    have hεT : ε * T = (m_min - heat T (U : Matrix (Fin m) (Fin m) ℂ)) / 2 := by
      dsimp only [ε]; field_simp [ne_of_gt hT_pos]
    linarith

private lemma bakry_emery_lsi_of_heat {m : ℕ} (hm : 0 < m)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    {p : Matrix (Fin m) (Fin m) ℂ → ℝ}
    {heat : ℝ → Matrix (Fin m) (Fin m) ℂ → ℝ}
    {m_min M : ℝ} (hm_min_pos : 0 < m_min)
    (hp_cd : ContDiff ℝ (⊤ : ℕ∞) (p ∘ (suFrobEquiv m).symm))
    (hp_ge_min : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      m_min ≤ p (U : Matrix (Fin m) (Fin m) ℂ))
    (hheat_cd : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (heat s ∘ (suFrobEquiv m).symm))
    (hheat_zero : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      heat 0 (U : Matrix (Fin m) (Fin m) ℂ) = p (U : Matrix (Fin m) (Fin m) ℂ))
    (hheat_ge_min : ∀ s : ℝ, 0 ≤ s → ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      m_min ≤ heat s (U : Matrix (Fin m) (Fin m) ℂ))
    (hheat_le_M : ∀ s : ℝ, 0 ≤ s → ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      heat s (U : Matrix (Fin m) (Fin m) ℂ) ≤ M)
    (hheat_deriv : ∀ s (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      HasDerivAt (fun t ↦ heat t (U : Matrix (Fin m) (Fin m) ℂ))
        (suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ)) s)
    (hL_heat_deriv : ∀ s (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      HasDerivAt (fun t ↦ suLaplacian (heat t) (U : Matrix (Fin m) (Fin m) ℂ))
        (suLaplacian (suLaplacian (heat s)) (U : Matrix (Fin m) (Fin m) ℂ)) s)
    (hcont_heat_prod : Continuous (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      heat q.1 (q.2 : Matrix (Fin m) (Fin m) ℂ)))
    (hcont_Lheat_prod : Continuous (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian (heat q.1) (q.2 : Matrix (Fin m) (Fin m) ℂ)))
    (hcont_LLheat_prod : Continuous (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian (suLaplacian (heat q.1)) (q.2 : Matrix (Fin m) (Fin m) ℂ)))
    (hheat_tendsto : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      Filter.Tendsto (fun s ↦ heat s (U : Matrix (Fin m) (Fin m) ℂ)) Filter.atTop
        (nhds (∫ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
          p (W : Matrix (Fin m) (Fin m) ℂ) ∂μ))) :
    (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        p (U : Matrix (Fin m) (Fin m) ℂ) * Real.log (p (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) -
      (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ, p (U : Matrix (Fin m) (Fin m) ℂ) ∂μ) *
        Real.log (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          p (U : Matrix (Fin m) (Fin m) ℂ) ∂μ) ≤
      (1 / (m : ℝ)) * ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suGamma p p (U : Matrix (Fin m) (Fin m) ℂ) / p (U : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
  have hheat_pos : ∀ s : ℝ, 0 ≤ s → ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      0 < heat s (U : Matrix (Fin m) (Fin m) ℂ) :=
    fun s hs U ↦ lt_of_lt_of_le hm_min_pos (hheat_ge_min s hs U)
  let ψ : ℝ → ℝ := fun s ↦
    ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      heat s (U : Matrix (Fin m) (Fin m) ℂ) *
        Real.log (heat s (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ
  let I : ℝ → ℝ := fun s ↦
    - ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ) *
        Real.log (heat s (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) := by
    intro s hs
    have hcomp_s : IsCompact
        (Set.Icc (0 : ℝ) (s + 1) ×ˢ (Set.univ : Set (Matrix.specialUnitaryGroup (Fin m) ℂ))) :=
      isCompact_Icc.prod isCompact_univ
    have hcont_int : ContinuousOn (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        heat q.1 (q.2 : Matrix (Fin m) (Fin m) ℂ) *
          Real.log (heat q.1 (q.2 : Matrix (Fin m) (Fin m) ℂ)))
        (Set.Icc 0 (s + 1) ×ˢ Set.univ) :=
      hcont_heat_prod.continuousOn.mul
        (hcont_heat_prod.continuousOn.log fun q hq ↦ ne_of_gt (hheat_pos q.1 hq.1.1 q.2))
    obtain ⟨C, hC⟩ := hcomp_s.exists_bound_of_continuousOn hcont_int
    have hcont_Icc : ContinuousOn ψ (Set.Icc 0 (s + 1)) :=
      MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C)
        (fun t ht ↦ (hcont_int.comp_continuous (continuous_const.prodMk continuous_id)
          fun U ↦ ⟨ht, Set.mem_univ U⟩).aestronglyMeasurable)
        (fun t ht ↦ Filter.Eventually.of_forall fun U ↦ hC (t, U) ⟨ht, Set.mem_univ U⟩)
        (integrable_const C)
        (Filter.Eventually.of_forall fun U ↦
          hcont_int.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, Set.mem_univ U⟩)
    exact (hcont_Icc.continuousWithinAt ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin (by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio (s + 1), isOpen_Iio, Set.mem_Iio.2 (by linarith),
        fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, le_of_lt ht1⟩⟩)
  have hI_cont : ContinuousOn I (Set.Ici 0) := by
    refine ContinuousOn.neg ?_
    intro s hs
    have hcomp_s : IsCompact
        (Set.Icc (0 : ℝ) (s + 1) ×ˢ (Set.univ : Set (Matrix.specialUnitaryGroup (Fin m) ℂ))) :=
      isCompact_Icc.prod isCompact_univ
    have hcont_int : ContinuousOn (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suLaplacian (heat q.1) (q.2 : Matrix (Fin m) (Fin m) ℂ) *
          Real.log (heat q.1 (q.2 : Matrix (Fin m) (Fin m) ℂ)))
        (Set.Icc 0 (s + 1) ×ˢ Set.univ) :=
      hcont_Lheat_prod.continuousOn.mul
        (hcont_heat_prod.continuousOn.log fun q hq ↦ ne_of_gt (hheat_pos q.1 hq.1.1 q.2))
    obtain ⟨C, hC⟩ := hcomp_s.exists_bound_of_continuousOn hcont_int
    have hcont_Icc : ContinuousOn (fun t ↦ ∫ U,
        suLaplacian (heat t) (U : Matrix (Fin m) (Fin m) ℂ) *
          Real.log (heat t (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) (Set.Icc 0 (s + 1)) :=
      MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C)
        (fun t ht ↦ (hcont_int.comp_continuous (continuous_const.prodMk continuous_id)
          fun U ↦ ⟨ht, Set.mem_univ U⟩).aestronglyMeasurable)
        (fun t ht ↦ Filter.Eventually.of_forall fun U ↦ hC (t, U) ⟨ht, Set.mem_univ U⟩)
        (integrable_const C)
        (Filter.Eventually.of_forall fun U ↦
          hcont_int.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, Set.mem_univ U⟩)
    exact (hcont_Icc.continuousWithinAt ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin (by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio (s + 1), isOpen_Iio, Set.mem_Iio.2 (by linarith),
        fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, le_of_lt ht1⟩⟩)
  have hψ_deriv : ∀ s : ℝ, 0 < s → HasDerivAt ψ (-I s) s := by
    intro s hs
    have hcomp_s : IsCompact
        (Set.Icc (s / 2) (s + 1) ×ˢ (Set.univ : Set (Matrix.specialUnitaryGroup (Fin m) ℂ))) :=
      isCompact_Icc.prod isCompact_univ
    have hcont_F' : ContinuousOn (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suLaplacian (heat q.1) (q.2 : Matrix (Fin m) (Fin m) ℂ) *
          (Real.log (heat q.1 (q.2 : Matrix (Fin m) (Fin m) ℂ)) + 1))
        (Set.Icc (s / 2) (s + 1) ×ˢ Set.univ) :=
      hcont_Lheat_prod.continuousOn.mul
        ((hcont_heat_prod.continuousOn.log fun q hq ↦
          ne_of_gt (hheat_pos q.1 (by linarith [hq.1.1]) q.2)).add continuousOn_const)
    obtain ⟨C, hC⟩ := hcomp_s.exists_bound_of_continuousOn hcont_F'
    have hcont_F : ∀ t ∈ Set.Icc (s / 2) (s + 1), Continuous
        (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          heat t (U : Matrix (Fin m) (Fin m) ℂ) *
            Real.log (heat t (U : Matrix (Fin m) (Fin m) ℂ))) := fun t ht ↦
      (hcont_heat_prod.comp (continuous_const.prodMk continuous_id)).mul
        ((hcont_heat_prod.comp (continuous_const.prodMk continuous_id)).log fun U ↦
          ne_of_gt (hheat_pos t (by linarith [ht.1]) U))
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (s := Set.Icc (s / 2) (s + 1))
      (Icc_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.mono (Icc_mem_nhds (by linarith) (by linarith)) fun t ht ↦
        (hcont_F t ht).aestronglyMeasurable)
      ((hcont_F s ⟨by linarith, by linarith⟩).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hcont_F'.comp_continuous (continuous_const.prodMk continuous_id)
        fun U ↦ ⟨⟨by linarith, by linarith⟩, Set.mem_univ U⟩).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun U t ht ↦ hC (t, U) ⟨ht, Set.mem_univ U⟩)
      (integrable_const C)
      (Filter.Eventually.of_forall fun U t ht ↦ by
        have hpos := hheat_pos t (by linarith [ht.1]) U
        have hd := (hheat_deriv t U).mul ((hheat_deriv t U).log (ne_of_gt hpos))
        convert hd using 1
        field_simp [ne_of_gt hpos])).2
    have hL_int_zero : ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ) ∂μ = 0 := by
      have h1 := integral_suLaplacian_mul m μ isOpen_univ (fun _ ↦ Set.mem_univ _)
        (hheat_cd s).contDiffOn (g := fun _ ↦ (1 : ℝ)) (contDiffOn_const (c := (1 : ℝ)))
      have hgam0 : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          suGamma (heat s) (fun _ ↦ 1) (U : Matrix (Fin m) (Fin m) ℂ) = 0 := fun U ↦ by
        rw [suGamma_apply]
        exact Finset.sum_eq_zero fun a _ ↦ by rw [suDirDeriv_const, mul_zero]
      simp_rw [mul_one, hgam0, MeasureTheory.integral_zero, neg_zero] at h1
      exact h1
    have hint1 : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ) *
          Real.log (heat s (U : Matrix (Fin m) (Fin m) ℂ))) μ :=
      ((hcont_Lheat_prod.comp (continuous_const.prodMk continuous_id)).mul
        ((hcont_heat_prod.comp (continuous_const.prodMk continuous_id)).log fun U ↦
          ne_of_gt (hheat_pos s (le_of_lt hs) U))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ)) μ :=
      (hcont_Lheat_prod.comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heq_int : ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ) *
          (Real.log (heat s (U : Matrix (Fin m) (Fin m) ℂ)) + 1) ∂μ = -I s := by
      have hpt : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ) *
            (Real.log (heat s (U : Matrix (Fin m) (Fin m) ℂ)) + 1) =
          suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ) *
            Real.log (heat s (U : Matrix (Fin m) (Fin m) ℂ)) +
          suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ) := fun _ ↦ by ring
      simp_rw [hpt]
      rw [MeasureTheory.integral_add hint1 hint2, hL_int_zero, add_zero]
      simp [I]
    rwa [heq_int] at hderiv
  have hI_deriv_le : ∀ s : ℝ, 0 < s → ∃ dI, HasDerivAt I dI s ∧ dI ≤ -(m : ℝ) * I s := by
    intro s hs
    have hcomp_s : IsCompact
        (Set.Icc (s / 2) (s + 1) ×ˢ (Set.univ : Set (Matrix.specialUnitaryGroup (Fin m) ℂ))) :=
      isCompact_Icc.prod isCompact_univ
    have hcont_F' : ContinuousOn (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suLaplacian (suLaplacian (heat q.1)) (q.2 : Matrix (Fin m) (Fin m) ℂ) *
          Real.log (heat q.1 (q.2 : Matrix (Fin m) (Fin m) ℂ)) +
        (suLaplacian (heat q.1) (q.2 : Matrix (Fin m) (Fin m) ℂ)) ^ 2 /
          heat q.1 (q.2 : Matrix (Fin m) (Fin m) ℂ))
        (Set.Icc (s / 2) (s + 1) ×ˢ Set.univ) :=
      (hcont_LLheat_prod.continuousOn.mul
        (hcont_heat_prod.continuousOn.log fun q hq ↦
          ne_of_gt (hheat_pos q.1 (by linarith [hq.1.1]) q.2))).add
        ((hcont_Lheat_prod.continuousOn.pow 2).div hcont_heat_prod.continuousOn fun q hq ↦
          ne_of_gt (hheat_pos q.1 (by linarith [hq.1.1]) q.2))
    obtain ⟨C, hC⟩ := hcomp_s.exists_bound_of_continuousOn hcont_F'
    have hcont_F : ∀ t ∈ Set.Icc (s / 2) (s + 1), Continuous
        (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          suLaplacian (heat t) (U : Matrix (Fin m) (Fin m) ℂ) *
            Real.log (heat t (U : Matrix (Fin m) (Fin m) ℂ))) := fun t ht ↦
      (hcont_Lheat_prod.comp (continuous_const.prodMk continuous_id)).mul
        ((hcont_heat_prod.comp (continuous_const.prodMk continuous_id)).log fun U ↦
          ne_of_gt (hheat_pos t (by linarith [ht.1]) U))
    have hderiv_pos := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (s := Set.Icc (s / 2) (s + 1))
      (Icc_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.mono (Icc_mem_nhds (by linarith) (by linarith)) fun t ht ↦
        (hcont_F t ht).aestronglyMeasurable)
      ((hcont_F s ⟨by linarith, by linarith⟩).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hcont_F'.comp_continuous (continuous_const.prodMk continuous_id)
        fun U ↦ ⟨⟨by linarith, by linarith⟩, Set.mem_univ U⟩).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun U t ht ↦ hC (t, U) ⟨ht, Set.mem_univ U⟩)
      (integrable_const C)
      (Filter.Eventually.of_forall fun U t ht ↦ by
        have hpos := hheat_pos t (by linarith [ht.1]) U
        have hd := (hL_heat_deriv t U).mul ((hheat_deriv t U).log (ne_of_gt hpos))
        convert hd using 1
        ring)).2
    have hderiv : HasDerivAt I
        (- ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          (suLaplacian (suLaplacian (heat s)) (U : Matrix (Fin m) (Fin m) ℂ) *
            Real.log (heat s (U : Matrix (Fin m) (Fin m) ℂ)) +
          (suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ)) ^ 2 /
            heat s (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) s := hderiv_pos.neg
    obtain ⟨hid1, hid2⟩ := suLaplacian_log_identity μ (hheat_cd s) (hheat_pos s (le_of_lt hs))
    refine ⟨_, hderiv, ?_⟩
    rw [hid2]
    let f_s : Matrix (Fin m) (Fin m) ℂ → ℝ := fun V ↦ Real.log (heat s V)
    let Ωs : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool)) :=
      (heat s ∘ (suFrobEquiv m).symm) ⁻¹' Set.Ioi 0
    have hΩs : IsOpen Ωs := isOpen_Ioi.preimage (hheat_cd s).continuous
    have hSUs : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ) ∈ Ωs := fun U ↦ by
      simpa [Ωs] using hheat_pos s (le_of_lt hs) U
    have hfsΩ : ContDiffOn ℝ (⊤ : ℕ∞) (f_s ∘ (suFrobEquiv m).symm) Ωs :=
      (hheat_cd s).contDiffOn.log fun v hv ↦ ne_of_gt hv
    have hpt_le : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        ((m : ℝ) / 2) *
          (suGamma (heat s) (heat s) (U : Matrix (Fin m) (Fin m) ℂ) /
            heat s (U : Matrix (Fin m) (Fin m) ℂ)) ≤
        heat s (U : Matrix (Fin m) (Fin m) ℂ) *
          suGamma2 f_s (U : Matrix (Fin m) (Fin m) ℂ) := by
      intro U
      have hpos := hheat_pos s (le_of_lt hs) U
      have hcd3 : ContDiffAt ℝ 3 (f_s ∘ (suFrobEquiv m).symm)
          (suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ)) :=
        (hfsΩ.contDiffAt (hΩs.mem_nhds (hSUs U))).of_le (by simp)
      have hbe := suGamma2_ge_half_card_mul_suGamma hcd3
      have hgam_eq : suGamma (heat s) (heat s) (U : Matrix (Fin m) (Fin m) ℂ) /
          heat s (U : Matrix (Fin m) (Fin m) ℂ) =
          heat s (U : Matrix (Fin m) (Fin m) ℂ) *
            suGamma f_s f_s (U : Matrix (Fin m) (Fin m) ℂ) := by
        simp only [suGamma_apply]
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hd := suDirDeriv_log (suE m a) (g := heat s) (U := (U : Matrix (Fin m) (Fin m) ℂ))
          ((hheat_cd s).contDiffAt.differentiableAt (by simp)) (ne_of_gt hpos)
        change suDirDeriv (suE m a) (heat s) (U : Matrix (Fin m) (Fin m) ℂ) *
            suDirDeriv (suE m a) (heat s) (U : Matrix (Fin m) (Fin m) ℂ) /
            heat s (U : Matrix (Fin m) (Fin m) ℂ) =
          heat s (U : Matrix (Fin m) (Fin m) ℂ) *
            (suDirDeriv (suE m a) f_s (U : Matrix (Fin m) (Fin m) ℂ) *
              suDirDeriv (suE m a) f_s (U : Matrix (Fin m) (Fin m) ℂ))
        have hd' : suDirDeriv (suE m a) f_s (U : Matrix (Fin m) (Fin m) ℂ) =
            suDirDeriv (suE m a) (heat s) (U : Matrix (Fin m) (Fin m) ℂ) /
              heat s (U : Matrix (Fin m) (Fin m) ℂ) := hd
        rw [hd']; field_simp [ne_of_gt hpos]
      rw [hgam_eq]
      nlinarith
    have hcont_lhs : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suGamma (heat s) (heat s) (U : Matrix (Fin m) (Fin m) ℂ) /
          heat s (U : Matrix (Fin m) (Fin m) ℂ)) := by
      have h1 : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          suGamma (heat s) (heat s) (U : Matrix (Fin m) (Fin m) ℂ)) := by
        simp_rw [suGamma_apply]
        refine continuous_sum_local _ _ fun a _ ↦ Continuous.mul ?_ ?_
        · simpa [Function.comp_def] using
            (contDiffOn_suDirDeriv (X := suE m a) isOpen_univ
              (hheat_cd s).contDiffOn).continuousOn.comp_continuous
              ((continuous_suFrobEquiv m).comp continuous_subtypeVal) (fun _ ↦ Set.mem_univ _)
        · simpa [Function.comp_def] using
            (contDiffOn_suDirDeriv (X := suE m a) isOpen_univ
              (hheat_cd s).contDiffOn).continuousOn.comp_continuous
              ((continuous_suFrobEquiv m).comp continuous_subtypeVal) (fun _ ↦ Set.mem_univ _)
      exact h1.div (hcont_heat_prod.comp (continuous_const.prodMk continuous_id))
        fun U ↦ ne_of_gt (hheat_pos s (le_of_lt hs) U)
    have hcont_rhs : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        heat s (U : Matrix (Fin m) (Fin m) ℂ) *
          suGamma2 f_s (U : Matrix (Fin m) (Fin m) ℂ)) := by
      have hGf_cd : ContDiffOn ℝ (⊤ : ℕ∞) ((fun V ↦ suGamma f_s f_s V) ∘ (suFrobEquiv m).symm)
          Ωs := by
        have hfn : ((fun V ↦ suGamma f_s f_s V) ∘ (suFrobEquiv m).symm) =
            fun v ↦ ∑ a, (suDirDeriv (suE m a) f_s ∘ (suFrobEquiv m).symm) v *
              (suDirDeriv (suE m a) f_s ∘ (suFrobEquiv m).symm) v := by
          funext v; exact suGamma_apply f_s f_s ((suFrobEquiv m).symm v)
        rw [hfn]
        exact ContDiffOn.sum fun a _ ↦
          (contDiffOn_suDirDeriv (X := suE m a) hΩs hfsΩ).mul
            (contDiffOn_suDirDeriv (X := suE m a) hΩs hfsΩ)
      have hLGf_cont : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          suLaplacian (fun V ↦ suGamma f_s f_s V) (U : Matrix (Fin m) (Fin m) ℂ)) := by
        simpa [Function.comp_def] using
          (contDiffOn_suLaplacian hΩs hGf_cd).continuousOn.comp_continuous
            ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSUs
      have hGLf_cont : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          suGamma f_s (suLaplacian f_s) (U : Matrix (Fin m) (Fin m) ℂ)) := by
        simp_rw [suGamma_apply]
        refine continuous_sum_local _ _ fun a _ ↦ Continuous.mul ?_ ?_
        · simpa [Function.comp_def] using
            (contDiffOn_suDirDeriv (X := suE m a) hΩs hfsΩ).continuousOn.comp_continuous
              ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSUs
        · simpa [Function.comp_def] using
            (contDiffOn_suDirDeriv (X := suE m a) hΩs
              (contDiffOn_suLaplacian hΩs hfsΩ)).continuousOn.comp_continuous
              ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSUs
      simp_rw [suGamma2_apply]
      exact (hcont_heat_prod.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_const.mul hLGf_cont).sub hGLf_cont)
    have hint_le := MeasureTheory.integral_mono (μ := μ)
      ((continuous_const.mul hcont_lhs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hpt_le
    dsimp only [Pi.mul_apply] at hint_le
    rw [MeasureTheory.integral_const_mul, hid1] at hint_le
    dsimp only [I]
    linarith
  have hI_decay : ∀ s : ℝ, 0 ≤ s → I s ≤ Real.exp (-(m : ℝ) * s) * I 0 := by
    intro s hs
    let φ : ℝ → ℝ := fun t ↦ Real.exp ((m : ℝ) * t) * I t
    have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hI_cont)
        ?_ ?_
      · intro t ht
        have ht_pos : 0 < t := by simpa [interior_Ici] using ht
        obtain ⟨dI, hdI, _⟩ := hI_deriv_le t ht_pos
        exact (((hasDerivAt_id' t).const_mul (m : ℝ)).exp.fun_mul
          hdI).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_pos : 0 < t := by simpa [interior_Ici] using ht
        obtain ⟨dI, hdI, hdI_le⟩ := hI_deriv_le t ht_pos
        have hderiv : HasDerivAt φ
            (Real.exp ((m : ℝ) * t) * ((m : ℝ) * 1) * I t + Real.exp ((m : ℝ) * t) * dI) t :=
          (((hasDerivAt_id' t).const_mul (m : ℝ)).exp).fun_mul hdI
        rw [hderiv.deriv]
        have hexp_pos : 0 < Real.exp ((m : ℝ) * t) := Real.exp_pos _
        nlinarith
    have hle := hφ_anti Set.self_mem_Ici hs hs
    dsimp only [φ] at hle
    simp only [mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-(m : ℝ) * s)))
    have hcancel : Real.exp (-(m : ℝ) * s) * (Real.exp ((m : ℝ) * s) * I s) = I s := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    rwa [hcancel] at hmul
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hψ_bound : ∀ T : ℝ, 0 ≤ T →
      ψ 0 - (1 / (m : ℝ)) * I 0 ≤ ψ T - (Real.exp (-(m : ℝ) * T) / (m : ℝ)) * I 0 := by
    intro T hT
    let χ : ℝ → ℝ := fun t ↦ ψ t - (Real.exp (-(m : ℝ) * t) / (m : ℝ)) * I 0
    have hχ_mono : MonotoneOn χ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (hψ_cont.sub (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).div_const (m : ℝ)).mul
          continuous_const).continuousOn)
        ?_ ?_
      · intro t ht
        have ht_pos : 0 < t := by simpa [interior_Ici] using ht
        have hd1 := hψ_deriv t ht_pos
        have hd2 : HasDerivAt (fun x ↦ (Real.exp (-(m : ℝ) * x) / (m : ℝ)) * I 0)
            (-Real.exp (-(m : ℝ) * t) * I 0) t := by
          have h1 := (((hasDerivAt_id' t).const_mul (-(m : ℝ))).exp.div_const (m : ℝ)).mul_const
            (I 0)
          convert h1 using 1
          field_simp [ne_of_gt hm_real_pos]
        exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_pos : 0 < t := by simpa [interior_Ici] using ht
        have hd1 := hψ_deriv t ht_pos
        have hd2 : HasDerivAt (fun x ↦ (Real.exp (-(m : ℝ) * x) / (m : ℝ)) * I 0)
            (-Real.exp (-(m : ℝ) * t) * I 0) t := by
          have h1 := (((hasDerivAt_id' t).const_mul (-(m : ℝ))).exp.div_const (m : ℝ)).mul_const
            (I 0)
          convert h1 using 1
          field_simp [ne_of_gt hm_real_pos]
        have hderiv : HasDerivAt χ (-I t - (-Real.exp (-(m : ℝ) * t) * I 0)) t :=
          hd1.fun_sub hd2
        rw [hderiv.deriv]
        linarith [hI_decay t (le_of_lt ht_pos)]
    have hle := hχ_mono Set.self_mem_Ici hT hT
    simpa [χ] using hle
  set μp := ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ, p (U : Matrix (Fin m) (Fin m) ℂ) ∂μ
  have hcont_p : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      p (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hp_cd.continuous.comp ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
  have hμp_pos : 0 < μp := by
    have hge : m_min ≤ μp := by
      calc m_min = ∫ _ : Matrix.specialUnitaryGroup (Fin m) ℂ, m_min ∂μ := by simp
        _ ≤ μp := MeasureTheory.integral_mono (integrable_const m_min)
            (hcont_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            hp_ge_min
    exact lt_of_lt_of_le hm_min_pos hge
  have hψ_tendsto : Filter.Tendsto ψ Filter.atTop (nhds (μp * Real.log μp)) := by
    have hcomp_Icc : IsCompact (Set.Icc m_min (max M m_min)) := isCompact_Icc
    have hcont_xlogx : ContinuousOn (fun x : ℝ ↦ x * Real.log x) (Set.Icc m_min (max M m_min)) :=
      continuousOn_id.mul (continuousOn_id.log fun x hx ↦ ne_of_gt (lt_of_lt_of_le hm_min_pos hx.1))
    obtain ⟨C, hC⟩ := hcomp_Icc.exists_bound_of_continuousOn hcont_xlogx
    have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := fun s (U : Matrix.specialUnitaryGroup (Fin m) ℂ) ↦
        heat s (U : Matrix (Fin m) (Fin m) ℂ) *
          Real.log (heat s (U : Matrix (Fin m) (Fin m) ℂ)))
      (f := fun _ ↦ μp * Real.log μp)
      (bound := fun _ ↦ C)
      (Filter.Eventually.mono (Filter.Ici_mem_atTop 0) fun s hs ↦
        ((hcont_heat_prod.comp (continuous_const.prodMk continuous_id)).mul
          ((hcont_heat_prod.comp (continuous_const.prodMk continuous_id)).log fun U ↦
            ne_of_gt (hheat_pos s hs U))).aestronglyMeasurable)
      (Filter.Eventually.mono (Filter.Ici_mem_atTop 0) fun s hs ↦
        Filter.Eventually.of_forall fun U ↦
          hC (heat s (U : Matrix (Fin m) (Fin m) ℂ))
            ⟨hheat_ge_min s hs U, le_trans (hheat_le_M s hs U) (le_max_left _ _)⟩)
      (integrable_const C)
      (Filter.Eventually.of_forall fun U ↦
        (hheat_tendsto U).mul ((hheat_tendsto U).log (ne_of_gt hμp_pos)))
    simpa [ψ] using hlim
  have hrhs_tendsto : Filter.Tendsto (fun T : ℝ ↦ ψ T - (Real.exp (-(m : ℝ) * T) / (m : ℝ)) * I 0)
      Filter.atTop (nhds (μp * Real.log μp)) := by
    have hexp0 : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-(m : ℝ) * T)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hm_real_pos) Filter.tendsto_id)
    simpa using hψ_tendsto.sub ((hexp0.div_const (m : ℝ)).mul_const (I 0))
  have hfinal_le : ψ 0 - (1 / (m : ℝ)) * I 0 ≤ μp * Real.log μp :=
    ge_of_tendsto hrhs_tendsto
      (Filter.Eventually.mono (Filter.Ici_mem_atTop 0) fun T hT ↦ hψ_bound T hT)
  have hψ0_eq : ψ 0 = ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      p (U : Matrix (Fin m) (Fin m) ℂ) * Real.log (p (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      dsimp only; rw [hheat_zero U])
  have hI0_eq : I 0 = ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suGamma p p (U : Matrix (Fin m) (Fin m) ℂ) / p (U : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
    have hid1 := (suLaplacian_log_identity μ (hheat_cd 0) (hheat_pos 0 (le_refl 0))).1
    change - ∫ U, suLaplacian (heat 0) (U : Matrix (Fin m) (Fin m) ℂ) *
      Real.log (heat 0 (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ = _
    rw [← hid1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [hheat_zero U]
    congr 1
    simp only [suGamma_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hd := suDirDeriv_eq_of_eq_on_su (isSUAlg_suE m a) U
      ((hheat_cd 0).contDiffAt.differentiableAt (by simp))
      (hp_cd.contDiffAt.differentiableAt (by simp))
      (fun V ↦ hheat_zero V)
    rw [hd]
  rw [hψ0_eq, hI0_eq] at hfinal_le
  linarith

/-! ### Finite-Dimensional Eigenbasis Heat Semigroup and Log-Sobolev Inequality -/

private noncomputable def matPolyRes (m k : ℕ) :
    matPoly m k →ₗ[ℝ] (Matrix.specialUnitaryGroup (Fin m) ℂ → ℝ) where
  toFun f U := f.val (U : Matrix (Fin m) (Fin m) ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private structure PolySU (m k : ℕ) where
  val : LinearMap.range (matPolyRes m k)

private theorem PolySU.ext {m k : ℕ} {x y : PolySU m k} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private noncomputable instance instZeroPolySU (m k : ℕ) : Zero (PolySU m k) := ⟨⟨0⟩⟩

private noncomputable instance instAddPolySU (m k : ℕ) : Add (PolySU m k) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private noncomputable instance instNegPolySU (m k : ℕ) : Neg (PolySU m k) := ⟨fun x ↦ ⟨-x.val⟩⟩

private noncomputable instance instSubPolySU (m k : ℕ) : Sub (PolySU m k) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private noncomputable instance instSMulPolySU (m k : ℕ) : SMul ℝ (PolySU m k) :=
  ⟨fun c x ↦ ⟨c • x.val⟩⟩

private noncomputable instance instAddCommGroupPolySU (m k : ℕ) : AddCommGroup (PolySU m k) where
  add_assoc a b c := PolySU.ext (add_assoc a.val b.val c.val)
  zero_add a := PolySU.ext (zero_add a.val)
  add_zero a := PolySU.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := PolySU.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := PolySU.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := PolySU.ext (add_comm a.val b.val)

private noncomputable instance instModulePolySU (m k : ℕ) : Module ℝ (PolySU m k) where
  one_smul a := PolySU.ext (one_smul ℝ a.val)
  mul_smul r s a := PolySU.ext (mul_smul r s a.val)
  smul_zero r := PolySU.ext (smul_zero r)
  smul_add r a b := PolySU.ext (smul_add r a.val b.val)
  add_smul r s a := PolySU.ext (add_smul r s a.val)
  zero_smul a := PolySU.ext (zero_smul ℝ a.val)

private noncomputable def polySULinearEquiv (m k : ℕ) :
    PolySU m k ≃ₗ[ℝ] LinearMap.range (matPolyRes m k) where
  toFun := PolySU.val
  invFun := PolySU.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Logarithmic Sobolev Inequality for Polynomials on `SU(m)`**:
For `m ≥ 1`, Haar probability measure `μ` on `SU(m)`, and any `p ∈ matPoly m k` strictly positive
on `SU(m)`,
$$\int p \log p \, \mathrm{d}\mu - \left(\int p \, \mathrm{d}\mu\right)
  \log\left(\int p \, \mathrm{d}\mu\right)
  \le \frac{1}{m} \int \frac{\Gamma(p, p)}{p} \, \mathrm{d}\mu.$$ -/
theorem specialUnitaryHaar_logSobolev_matPoly {m k : ℕ} (hm : 0 < m)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    {p : Matrix (Fin m) (Fin m) ℂ → ℝ} (hp : p ∈ matPoly m k)
    (hp_pos : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      0 < p (U : Matrix (Fin m) (Fin m) ℂ)) :
    (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        p (U : Matrix (Fin m) (Fin m) ℂ) * Real.log (p (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) -
      (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ, p (U : Matrix (Fin m) (Fin m) ℂ) ∂μ) *
        Real.log (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          p (U : Matrix (Fin m) (Fin m) ℂ) ∂μ) ≤
      (1 / (m : ℝ)) * ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suGamma p p (U : Matrix (Fin m) (Fin m) ℂ) / p (U : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
  have : μ.IsOpenPosMeasure :=
    MeasureTheory.isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ
      (by simp)
  have : FiniteDimensional ℝ (matPoly m k) := finiteDimensional_matPoly m k
  have : FiniteDimensional ℝ (LinearMap.range (matPolyRes m k)) :=
    LinearMap.finiteDimensional_range (matPolyRes m k)
  have : FiniteDimensional ℝ (PolySU m k) := (polySULinearEquiv m k).symm.finiteDimensional
  let resSurj : matPoly m k →ₗ[ℝ] PolySU m k :=
    (polySULinearEquiv m k).symm.toLinearMap.comp (LinearMap.rangeRestrict (matPolyRes m k))
  have hres_val : ∀ (f : matPoly m k) (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      (resSurj f).val.val U = f.val (U : Matrix (Fin m) (Fin m) ℂ) := fun _ _ ↦ rfl
  have hres_surj : LinearMap.range resSurj = ⊤ := by
    rw [LinearMap.range_comp, LinearMap.range_rangeRestrict, Submodule.map_top,
      LinearEquiv.range]
  obtain ⟨lift, hlift⟩ := LinearMap.exists_rightInverse_of_surjective resSurj hres_surj
  have hlift_eq : ∀ (u : PolySU m k) (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      (lift u).val (U : Matrix (Fin m) (Fin m) ℂ) = u.val.val U := by
    intro u U
    rw [← hres_val (lift u) U]
    exact congrArg (fun x : PolySU m k ↦ x.val.val U) (LinearMap.congr_fun hlift u)
  have hcont_u : ∀ u : PolySU m k, Continuous u.val.val := by
    intro u
    have hcont : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        (lift u).val (U : Matrix (Fin m) (Fin m) ℂ)) := by
      have hsub : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ)) :=
        (continuous_suFrobEquiv m).comp continuous_subtypeVal
      simpa [Function.comp_def] using
        (contDiff_of_mem_matPoly (lift u).property).continuous.comp hsub
    exact hcont.congr fun U ↦ hlift_eq u U
  let core : InnerProductSpace.Core ℝ (PolySU m k) :=
    { inner := fun u v ↦ ∫ U, u.val.val U * v.val.val U ∂μ
      conj_inner_symm := fun u v ↦ by
        simp only [conj_trivial]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ mul_comm _ _)
      re_inner_nonneg := fun u ↦
        MeasureTheory.integral_nonneg fun U ↦ mul_self_nonneg (u.val.val U)
      add_left := fun u v w ↦ by
        have h1 : Integrable (fun U ↦ u.val.val U * w.val.val U) μ :=
          ((hcont_u u).mul (hcont_u w)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h2 : Integrable (fun U ↦ v.val.val U * w.val.val U) μ :=
          ((hcont_u v).mul (hcont_u w)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hpt : (fun U ↦ (u + v).val.val U * w.val.val U) =
            fun U ↦ u.val.val U * w.val.val U + v.val.val U * w.val.val U := by
          funext U; exact add_mul _ _ _
        rw [hpt, MeasureTheory.integral_add h1 h2]
      smul_left := fun u v r ↦ by
        simp only [conj_trivial]
        have hpt : (fun U ↦ (r • u).val.val U * v.val.val U) =
            fun U ↦ r * (u.val.val U * v.val.val U) := by
          funext U; exact mul_assoc _ _ _
        rw [hpt, MeasureTheory.integral_const_mul]
      definite := fun u hu ↦ by
        have hint : Integrable (fun U ↦ u.val.val U * u.val.val U) μ :=
          ((hcont_u u).mul (hcont_u u)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hae : (fun U ↦ u.val.val U * u.val.val U) =ᵐ[μ] 0 :=
          (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun U ↦ mul_self_nonneg _) hint).1 hu
        have heq : (fun U ↦ u.val.val U * u.val.val U) = 0 :=
          MeasureTheory.Measure.eq_of_ae_eq hae ((hcont_u u).mul (hcont_u u)) continuous_const
        apply PolySU.ext
        apply Subtype.ext
        funext U
        have hU : u.val.val U * u.val.val U = 0 := congrFun heq U
        exact mul_self_eq_zero.1 hU }
  let _ : NormedAddCommGroup (PolySU m k) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (PolySU m k) :=
    { inner := core.inner
      norm_smul_le := fun r x ↦ by
        change √(core.inner (r • x) (r • x)) ≤ ‖r‖ * √(core.inner x x)
        have h1 : core.inner (r • x) (r • x) = r ^ 2 * core.inner x x := by
          rw [core.smul_left, ← core.conj_inner_symm x (r • x), core.smul_left]
          simp [sq, mul_assoc]
        rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
      norm_sq_eq_re_inner := fun x ↦ by
        change (√(core.inner x x)) ^ 2 = core.inner x x
        exact Real.sq_sqrt (core.re_inner_nonneg x)
      conj_inner_symm := core.conj_inner_symm
      add_left := core.add_left
      smul_left := core.smul_left }
  have hinner_def : ∀ u v : PolySU m k, inner ℝ u v = ∫ U, u.val.val U * v.val.val U ∂μ :=
    fun _ _ ↦ rfl
  let L_mat : matPoly m k →ₗ[ℝ] matPoly m k :=
    { toFun := fun f ↦ ⟨suLaplacian f.val, suLaplacian_mem_matPoly f.property⟩
      map_add' := fun f g ↦ by
        apply Subtype.ext; funext M
        exact suLaplacian_add isOpen_univ (contDiff_of_mem_matPoly f.property).contDiffOn
          (contDiff_of_mem_matPoly g.property).contDiffOn (Set.mem_univ _)
      map_smul' := fun c f ↦ by
        apply Subtype.ext; funext M
        exact suLaplacian_smul c isOpen_univ (contDiff_of_mem_matPoly f.property).contDiffOn
          (Set.mem_univ _) }
  let L_op : PolySU m k →ₗ[ℝ] PolySU m k := resSurj.comp (L_mat.comp lift)
  have hL_op_apply : ∀ (u : PolySU m k) (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      (L_op u).val.val U = suLaplacian (lift u).val (U : Matrix (Fin m) (Fin m) ℂ) := fun u U ↦
    hres_val (L_mat (lift u)) U
  have hL_symm : L_op.IsSymmetric := by
    intro u v
    rw [hinner_def, hinner_def]
    have hpt1 : (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          (L_op u).val.val U * v.val.val U) =
        fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          suLaplacian (lift u).val (U : Matrix (Fin m) (Fin m) ℂ) *
            (lift v).val (U : Matrix (Fin m) (Fin m) ℂ) := by
      funext U; rw [hL_op_apply, hlift_eq]
    have hpt2 : (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          u.val.val U * (L_op v).val.val U) =
        fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          (lift u).val (U : Matrix (Fin m) (Fin m) ℂ) *
            suLaplacian (lift v).val (U : Matrix (Fin m) (Fin m) ℂ) := by
      funext U; rw [hL_op_apply, hlift_eq]
    rw [hpt1, hpt2]
    exact integral_suLaplacian_symm m μ isOpen_univ (fun _ ↦ Set.mem_univ _)
      (contDiff_of_mem_matPoly (lift u).property).contDiffOn
      (contDiff_of_mem_matPoly (lift v).property).contDiffOn
  set d := Module.finrank ℝ (PolySU m k)
  let b := hL_symm.eigenvectorBasis (n := d) rfl
  let lam := hL_symm.eigenvalues (n := d) rfl
  have hlam_apply : ∀ i, L_op (b i) = (lam i) • b i :=
    fun i ↦ hL_symm.apply_eigenvectorBasis rfl i
  have hlam_nonpos : ∀ i, lam i ≤ 0 := by
    intro i
    have h1 : inner ℝ (L_op (b i)) (b i) = lam i := by
      rw [hlam_apply i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      ring
    have h2 : inner ℝ (L_op (b i)) (b i) =
        - ∫ U, suGamma (lift (b i)).val (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
      rw [hinner_def]
      have hpt : (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            (L_op (b i)).val.val U * (b i).val.val U) =
          fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            suLaplacian (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) *
              (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) := by
        funext U; rw [hL_op_apply, hlift_eq]
      rw [hpt]
      exact integral_suLaplacian_mul m μ isOpen_univ (fun _ ↦ Set.mem_univ _)
        (contDiff_of_mem_matPoly (lift (b i)).property).contDiffOn
        (contDiff_of_mem_matPoly (lift (b i)).property).contDiffOn
    have h3 : 0 ≤ ∫ U,
        suGamma (lift (b i)).val (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) ∂μ :=
      MeasureTheory.integral_nonneg fun U ↦ suGamma_nonneg _ _
    linarith
  have hlam_zero_const : ∀ i, lam i = 0 → ∀ U V : Matrix.specialUnitaryGroup (Fin m) ℂ,
      (b i).val.val U = (b i).val.val V := by
    intro i hi
    have h2 : ∫ U,
        suGamma (lift (b i)).val (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) ∂μ = 0 := by
      have h1 : inner ℝ (L_op (b i)) (b i) = 0 := by
        rw [hlam_apply i, hi, zero_smul, inner_zero_left]
      rw [hinner_def] at h1
      have hpt : (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            (L_op (b i)).val.val U * (b i).val.val U) =
          fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            suLaplacian (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) *
              (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) := by
        funext U; rw [hL_op_apply, hlift_eq]
      rw [hpt, integral_suLaplacian_mul m μ isOpen_univ (fun _ ↦ Set.mem_univ _)
        (contDiff_of_mem_matPoly (lift (b i)).property).contDiffOn
        (contDiff_of_mem_matPoly (lift (b i)).property).contDiffOn] at h1
      linarith
    have hcont_G : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suGamma (lift (b i)).val (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ)) := by
      simp_rw [suGamma_apply]
      refine continuous_sum_local _ _ fun a _ ↦ Continuous.mul ?_ ?_
      · simpa [Function.comp_def] using
          (contDiffOn_suDirDeriv (X := suE m a) isOpen_univ
            (contDiff_of_mem_matPoly
              (lift (b i)).property).contDiffOn).continuousOn.comp_continuous
            ((continuous_suFrobEquiv m).comp continuous_subtypeVal) (fun _ ↦ Set.mem_univ _)
      · simpa [Function.comp_def] using
          (contDiffOn_suDirDeriv (X := suE m a) isOpen_univ
            (contDiff_of_mem_matPoly
              (lift (b i)).property).contDiffOn).continuousOn.comp_continuous
            ((continuous_suFrobEquiv m).comp continuous_subtypeVal) (fun _ ↦ Set.mem_univ _)
    have hG0 : ∀ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suGamma (lift (b i)).val (lift (b i)).val (W : Matrix (Fin m) (Fin m) ℂ) = 0 := by
      have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun W ↦ suGamma_nonneg _ _)
        (hcont_G.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h2
      have heq := MeasureTheory.Measure.eq_of_ae_eq hae hcont_G continuous_const
      intro W; exact congrFun heq W
    have hD0 : ∀ W : Matrix.specialUnitaryGroup (Fin m) ℂ, ∀ X, IsSUAlg X →
        suDirDeriv X (lift (b i)).val (W : Matrix (Fin m) (Fin m) ℂ) = 0 := by
      intro W X hX
      have ha0 : ∀ a,
          suDirDeriv (suE m a) (lift (b i)).val (W : Matrix (Fin m) (Fin m) ℂ) = 0 := by
        intro a
        have hsum : ∑ a',
            suDirDeriv (suE m a') (lift (b i)).val (W : Matrix (Fin m) (Fin m) ℂ) *
              suDirDeriv (suE m a') (lift (b i)).val (W : Matrix (Fin m) (Fin m) ℂ) = 0 := by
          rw [← suGamma_apply]; exact hG0 W
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg
          (fun a' _ ↦ mul_self_nonneg _)).1 hsum a (Finset.mem_univ a)
        exact mul_self_eq_zero.1 hsq
      conv_lhs => rw [suE_expansion hX]
      rw [suDirDeriv_sum_X]
      exact Finset.sum_eq_zero fun a _ ↦ by rw [ha0 a, mul_zero]
    have hconst1 : ∀ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
        (b i).val.val W = (b i).val.val 1 := by
      intro W
      obtain ⟨X, hX, hXW⟩ := exists_suExp_eq hm W
      let φ : ℝ → ℝ := fun t ↦ (lift (b i)).val
        ((1 : Matrix (Fin m) (Fin m) ℂ) *
          (suExp (t • X) (isSUAlg_smul t hX) : Matrix (Fin m) (Fin m) ℂ))
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ 0 t := by
        intro t
        have hd := hasDerivAt_comp_suExp (f := (lift (b i)).val) (U := 1) hX (t := t)
          ((contDiff_of_mem_matPoly (lift (b i)).property).contDiffAt.differentiableAt (by simp))
        have hval : suDirDeriv X (lift (b i)).val
            ((1 : Matrix (Fin m) (Fin m) ℂ) *
              (suExp (t • X) (isSUAlg_smul t hX) : Matrix (Fin m) (Fin m) ℂ)) = 0 := by
          rw [Matrix.one_mul]
          exact hD0 (suExp (t • X) (isSUAlg_smul t hX)) X hX
        rwa [hval] at hd
      have h10 : φ 1 = φ 0 := is_const_of_deriv_eq_zero
        (fun t ↦ (hφ_deriv t).differentiableAt) (fun t ↦ (hφ_deriv t).deriv) 1 0
      have hφ1 : φ 1 = (b i).val.val W := by
        have h1X : suExp ((1 : ℝ) • X) (isSUAlg_smul 1 hX) = W := by
          convert hXW using 1; simp
        simp only [φ, Matrix.one_mul, h1X, hlift_eq]
      have hφ0 : φ 0 = (b i).val.val 1 := by
        have h0X : (suExp ((0 : ℝ) • X) (isSUAlg_smul 0 hX) : Matrix (Fin m) (Fin m) ℂ) = 1 := by
          rw [suExp_zero X hX]; rfl
        dsimp only [φ]
        rw [h0X, Matrix.one_mul]
        exact hlift_eq (b i) 1
      rw [← hφ1, ← hφ0, h10]
    intro U V; rw [hconst1 U, hconst1 V]
  let oneV : PolySU m k := resSurj ⟨fun _ ↦ 1, one_mem_matPoly m k⟩
  have honeV_val : ∀ U, oneV.val.val U = 1 := fun _ ↦ rfl
  have hL_oneV : L_op oneV = 0 := by
    apply PolySU.ext; apply Subtype.ext; funext U
    rw [hL_op_apply]
    have h1 := suLaplacian_eq_of_eq_on_su (g := fun _ ↦ (1 : ℝ)) isOpen_univ
      (fun _ ↦ Set.mem_univ _) (contDiff_of_mem_matPoly (lift oneV).property).contDiffOn
      contDiffOn_const (fun V ↦ hlift_eq oneV V) U
    rw [h1, suLaplacian_const]; rfl
  have hinner_one_zero : ∀ i, lam i ≠ 0 → inner ℝ (b i) oneV = 0 := by
    intro i hi
    have h1 : lam i * inner ℝ (b i) oneV = 0 := by
      calc lam i * inner ℝ (b i) oneV
          = inner ℝ ((lam i) • b i) oneV := by rw [real_inner_smul_left]
        _ = inner ℝ (L_op (b i)) oneV := by rw [hlam_apply i]
        _ = inner ℝ (b i) (L_op oneV) := hL_symm (b i) oneV
        _ = 0 := by rw [hL_oneV, inner_zero_right]
    exact (mul_eq_zero.1 h1).resolve_left hi
  let u₀ : PolySU m k := resSurj ⟨p, hp⟩
  have hu₀_val : ∀ U, u₀.val.val U = p (U : Matrix (Fin m) (Fin m) ℂ) := fun _ ↦ rfl
  let heat : ℝ → Matrix (Fin m) (Fin m) ℂ → ℝ := fun s M ↦
    ∑ i : Fin d, (Real.exp (s * lam i) * inner ℝ (b i) u₀) * (lift (b i)).val M
  have hheat_mem : ∀ s, heat s ∈ matPoly m k := by
    intro s
    have hfn : heat s = ∑ i : Fin d,
        (Real.exp (s * lam i) * inner ℝ (b i) u₀) • (lift (b i)).val := by
      funext M; simp [heat, Finset.sum_apply]
    rw [hfn]
    exact Submodule.sum_mem (matPoly m k) fun i _ ↦
      (matPoly m k).smul_mem _ (lift (b i)).property
  have hheat_cd : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (heat s ∘ (suFrobEquiv m).symm) := fun s ↦
    contDiff_of_mem_matPoly (hheat_mem s)
  have hheat_zero : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      heat 0 (U : Matrix (Fin m) (Fin m) ℂ) = p (U : Matrix (Fin m) (Fin m) ℂ) := by
    intro U
    have hsum : (∑ i : Fin d, inner ℝ (b i) u₀ • b i).val.val U = u₀.val.val U := by
      rw [b.sum_repr' u₀]
    have hsum_eval : (∑ i : Fin d, inner ℝ (b i) u₀ • b i).val.val U =
        ∑ i : Fin d, inner ℝ (b i) u₀ * (b i).val.val U := by
      have hmap : (polySULinearEquiv m k) (∑ i : Fin d, inner ℝ (b i) u₀ • b i) =
          ∑ i : Fin d, inner ℝ (b i) u₀ • (polySULinearEquiv m k) (b i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      have h1 : (∑ i : Fin d, inner ℝ (b i) u₀ • b i).val.val U =
          (∑ i : Fin d, inner ℝ (b i) u₀ • (b i).val).val U :=
        congrArg (fun x : LinearMap.range (matPolyRes m k) ↦ x.val U) hmap
      rw [h1, Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [← hu₀_val U, ← hsum, hsum_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hlift_eq]
  have hL_heat_eq : ∀ s (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ) =
        ∑ i : Fin d, (lam i * Real.exp (s * lam i) * inner ℝ (b i) u₀) *
          (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) := by
    intro s U
    have hlin := suLaplacian_sum Finset.univ
      (fun i M ↦ (Real.exp (s * lam i) * inner ℝ (b i) u₀) * (lift (b i)).val M)
      isOpen_univ
      (fun i _ ↦
        (contDiff_const.mul (contDiff_of_mem_matPoly (lift (b i)).property)).contDiffOn)
      (U := (U : Matrix (Fin m) (Fin m) ℂ)) (Set.mem_univ _)
    rw [hlin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [suLaplacian_smul _ isOpen_univ
      (contDiff_of_mem_matPoly (lift (b i)).property).contDiffOn (Set.mem_univ _)]
    have heig : suLaplacian (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) =
        lam i * (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) := by
      rw [← hL_op_apply (b i) U, hlam_apply i, hlift_eq]
      rfl
    rw [heig]; ring
  have hLL_heat_eq : ∀ s (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      suLaplacian (suLaplacian (heat s)) (U : Matrix (Fin m) (Fin m) ℂ) =
        ∑ i : Fin d, (lam i ^ 2 * Real.exp (s * lam i) * inner ℝ (b i) u₀) *
          (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) := by
    intro s U
    let g_aux : Matrix (Fin m) (Fin m) ℂ → ℝ := fun M ↦
      ∑ i : Fin d, (lam i * Real.exp (s * lam i) * inner ℝ (b i) u₀) * (lift (b i)).val M
    have hg_aux_mem : g_aux ∈ matPoly m k := by
      have hfn : g_aux = ∑ i : Fin d,
          (lam i * Real.exp (s * lam i) * inner ℝ (b i) u₀) • (lift (b i)).val := by
        funext M; simp [g_aux, Finset.sum_apply]
      rw [hfn]
      exact Submodule.sum_mem (matPoly m k) fun i _ ↦
        (matPoly m k).smul_mem _ (lift (b i)).property
    have hg_aux_cd : ContDiff ℝ (⊤ : ℕ∞) (g_aux ∘ (suFrobEquiv m).symm) :=
      contDiff_of_mem_matPoly hg_aux_mem
    have h1 := suLaplacian_eq_of_eq_on_su isOpen_univ (fun _ ↦ Set.mem_univ _)
      (contDiffOn_suLaplacian isOpen_univ (hheat_cd s).contDiffOn) hg_aux_cd.contDiffOn
      (fun V ↦ hL_heat_eq s V) U
    rw [h1]
    have hlin := suLaplacian_sum Finset.univ
      (fun i M ↦ (lam i * Real.exp (s * lam i) * inner ℝ (b i) u₀) * (lift (b i)).val M)
      isOpen_univ
      (fun i _ ↦
        (contDiff_const.mul (contDiff_of_mem_matPoly (lift (b i)).property)).contDiffOn)
      (U := (U : Matrix (Fin m) (Fin m) ℂ)) (Set.mem_univ _)
    rw [hlin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [suLaplacian_smul _ isOpen_univ
      (contDiff_of_mem_matPoly (lift (b i)).property).contDiffOn (Set.mem_univ _)]
    have heig : suLaplacian (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) =
        lam i * (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) := by
      rw [← hL_op_apply (b i) U, hlam_apply i, hlift_eq]
      rfl
    rw [heig]; ring
  have hheat_deriv : ∀ s (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      HasDerivAt (fun t ↦ heat t (U : Matrix (Fin m) (Fin m) ℂ))
        (suLaplacian (heat s) (U : Matrix (Fin m) (Fin m) ℂ)) s := by
    intro s U
    rw [hL_heat_eq s U]
    exact HasDerivAt.fun_sum (u := Finset.univ) (x := s) fun i _ ↦ by
      have h1 : HasDerivAt (fun t ↦ Real.exp (t * lam i)) (Real.exp (s * lam i) * lam i) s := by
        simpa using ((hasDerivAt_id s).mul_const (lam i)).exp
      have h2 := (h1.mul_const (inner ℝ (b i) u₀)).mul_const
        ((lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ))
      convert h2 using 1; ring
  have hL_heat_deriv : ∀ s (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      HasDerivAt (fun t ↦ suLaplacian (heat t) (U : Matrix (Fin m) (Fin m) ℂ))
        (suLaplacian (suLaplacian (heat s)) (U : Matrix (Fin m) (Fin m) ℂ)) s := by
    intro s U
    have hfn : (fun t ↦ suLaplacian (heat t) (U : Matrix (Fin m) (Fin m) ℂ)) =
        fun t ↦ ∑ i : Fin d, (lam i * Real.exp (t * lam i) * inner ℝ (b i) u₀) *
          (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) := by
      funext t; exact hL_heat_eq t U
    rw [hfn, hLL_heat_eq s U]
    exact HasDerivAt.fun_sum (u := Finset.univ) (x := s) fun i _ ↦ by
      have h1 : HasDerivAt (fun t ↦ Real.exp (t * lam i)) (Real.exp (s * lam i) * lam i) s := by
        simpa using ((hasDerivAt_id s).mul_const (lam i)).exp
      have h2 := ((h1.const_mul (lam i)).mul_const (inner ℝ (b i) u₀)).mul_const
        ((lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ))
      convert h2 using 1; ring
  have hcont_lift_snd : ∀ i : Fin d,
      Continuous (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        (lift (b i)).val (q.2 : Matrix (Fin m) (Fin m) ℂ)) := fun i ↦
    ((hcont_u (b i)).comp continuous_snd).congr fun q ↦ (hlift_eq (b i) q.2).symm
  have hcont_heat_prod : Continuous (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      heat q.1 (q.2 : Matrix (Fin m) (Fin m) ℂ)) := by
    refine continuous_sum_local _ _ fun i _ ↦ Continuous.mul ?_ (hcont_lift_snd i)
    exact ((Real.continuous_exp.comp (continuous_fst.mul continuous_const)).mul continuous_const)
  have hcont_Lheat_prod : Continuous (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian (heat q.1) (q.2 : Matrix (Fin m) (Fin m) ℂ)) := by
    have hfn : (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suLaplacian (heat q.1) (q.2 : Matrix (Fin m) (Fin m) ℂ)) =
        fun q ↦ ∑ i : Fin d, (lam i * Real.exp (q.1 * lam i) * inner ℝ (b i) u₀) *
          (lift (b i)).val (q.2 : Matrix (Fin m) (Fin m) ℂ) := by
      funext q; exact hL_heat_eq q.1 q.2
    rw [hfn]
    refine continuous_sum_local _ _ fun i _ ↦ Continuous.mul ?_ (hcont_lift_snd i)
    exact ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_fst.mul continuous_const))).mul continuous_const)
  have hcont_LLheat_prod : Continuous (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suLaplacian (suLaplacian (heat q.1)) (q.2 : Matrix (Fin m) (Fin m) ℂ)) := by
    have hfn : (fun q : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suLaplacian (suLaplacian (heat q.1)) (q.2 : Matrix (Fin m) (Fin m) ℂ)) =
        fun q ↦ ∑ i : Fin d, (lam i ^ 2 * Real.exp (q.1 * lam i) * inner ℝ (b i) u₀) *
          (lift (b i)).val (q.2 : Matrix (Fin m) (Fin m) ℂ) := by
      funext q; exact hLL_heat_eq q.1 q.2
    rw [hfn]
    refine continuous_sum_local _ _ fun i _ ↦ Continuous.mul ?_ (hcont_lift_snd i)
    exact ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_fst.mul continuous_const))).mul continuous_const)
  have hcont_p : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      p (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      (contDiff_of_mem_matPoly hp).continuous.comp
        ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
  obtain ⟨m_min, hm_min_pos, hp_ge_min, hheat_ge_min⟩ :=
    heat_minimum_principle hcont_p hp_pos hheat_cd hheat_zero hheat_deriv hcont_heat_prod
  have hM_exists : ∃ M : ℝ, ∀ s : ℝ, 0 ≤ s → ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      heat s (U : Matrix (Fin m) (Fin m) ℂ) ≤ M := by
    have hbi_bdd : ∀ i : Fin d, ∃ B : ℝ, ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        ‖(lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ)‖ ≤ B := by
      intro i
      have hcont_bi : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ)) := by
        simpa [Function.comp_def] using
          (contDiff_of_mem_matPoly (lift (b i)).property).continuous.comp
            ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_bi.continuousOn
      exact ⟨B, fun U ↦ hB U (Set.mem_univ U)⟩
    choose B hB using hbi_bdd
    refine ⟨∑ i : Fin d, |inner ℝ (b i) u₀| * max (B i) 0, fun s hs U ↦ ?_⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hexp_le : Real.exp (s * lam i) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hs (hlam_nonpos i))
    have hprod_le : |(Real.exp (s * lam i) * inner ℝ (b i) u₀) *
        (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ)| ≤
        |inner ℝ (b i) u₀| * max (B i) 0 := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (s * lam i) * |inner ℝ (b i) u₀| *
            |(lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ)|
          ≤ 1 * |inner ℝ (b i) u₀| * max (B i) 0 := by
            gcongr
            exact le_trans (by simpa [Real.norm_eq_abs] using hB i U) (le_max_left _ _)
        _ = |inner ℝ (b i) u₀| * max (B i) 0 := by rw [one_mul]
    exact le_trans (le_abs_self _) hprod_le
  obtain ⟨M, hheat_le_M⟩ := hM_exists
  have hheat_tendsto : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      Filter.Tendsto (fun s ↦ heat s (U : Matrix (Fin m) (Fin m) ℂ)) Filter.atTop
        (nhds (∫ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
          p (W : Matrix (Fin m) (Fin m) ℂ) ∂μ)) := by
    intro U
    have hparseval : ∑ i : Fin d, inner ℝ (b i) u₀ * inner ℝ (b i) oneV =
        ∫ W : Matrix.specialUnitaryGroup (Fin m) ℂ, p (W : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
      have h1 : inner ℝ u₀ oneV =
          ∫ W : Matrix.specialUnitaryGroup (Fin m) ℂ, p (W : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
        rw [hinner_def]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
        dsimp only
        rw [hu₀_val, honeV_val, mul_one]
      rw [← h1]
      conv_rhs => rw [← b.sum_repr' u₀, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    rw [← hparseval]
    refine tendsto_sum_local Finset.univ _ _ fun i _ ↦ ?_
    by_cases hli : lam i = 0
    · have hbi_const : ∀ W, (b i).val.val W = (b i).val.val U := fun W ↦
        hlam_zero_const i hli W U
      have hbi_eq : inner ℝ (b i) oneV = (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ) := by
        rw [hinner_def, hlift_eq]
        have hpt : (fun W ↦ (b i).val.val W * oneV.val.val W) = fun _ ↦ (b i).val.val U := by
          funext W; rw [hbi_const W, honeV_val, mul_one]
        rw [hpt]; simp
      have hfn : (fun s : ℝ ↦ (Real.exp (s * lam i) * inner ℝ (b i) u₀) *
          (lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ)) =
          fun _ ↦ inner ℝ (b i) u₀ * inner ℝ (b i) oneV := by
        funext s; simp [hli, hbi_eq]
      rw [hfn]
      exact tendsto_const_nhds
    · have hli_neg : lam i < 0 := lt_of_le_of_ne (hlam_nonpos i) hli
      have hzero : inner ℝ (b i) u₀ * inner ℝ (b i) oneV = 0 := by
        rw [hinner_one_zero i hli, mul_zero]
      rw [hzero]
      have hexp0 : Filter.Tendsto (fun s : ℝ ↦ Real.exp (s * lam i)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.atTop_mul_const_of_neg hli_neg Filter.tendsto_id)
      simpa using (hexp0.mul_const (inner ℝ (b i) u₀)).mul_const
        ((lift (b i)).val (U : Matrix (Fin m) (Fin m) ℂ))
  exact bakry_emery_lsi_of_heat hm μ hm_min_pos (contDiff_of_mem_matPoly hp) hp_ge_min
    hheat_cd hheat_zero hheat_ge_min hheat_le_M hheat_deriv hL_heat_deriv
    hcont_heat_prod hcont_Lheat_prod hcont_LLheat_prod hheat_tendsto

end PaperLib.Probability
