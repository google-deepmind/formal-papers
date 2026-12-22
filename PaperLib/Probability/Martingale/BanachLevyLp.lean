/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.Martingale.BanachLevyUpward
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Martingale.Convergence

/-!
# Banach-Valued $L^p$ Lévy Upward Convergence and Bilinear Conditional-Covariance Limits

$L^p$ ($0 \le p < \infty$) Lévy upward martingale convergence for Bochner conditional expectations
taking values in arbitrary real Banach spaces on a finite measure space, together with almost-sure
and $L^r$ ($1 \le r < \infty$) convergence of continuous bilinear conditional-covariance expressions
$\mathbb{E}_\mu[B(X, Y) \mid \mathcal{F}_n] - B(\mathbb{E}_\mu[X \mid \mathcal{F}_n],
\mathbb{E}_\mu[Y \mid \mathcal{F}_n])$ and concrete non-vacuity and $L^\infty$-sharpness
witnesses.

## Main declarations

* `MeasureTheory.MemLp.tendsto_eLpNorm_condExp_of_ne_top`: $L^p$ Lévy upward convergence for
  real-Banach-valued $f \in L^p(\mu; E)$ across all finite exponents $0 \le p < \infty$.
* `MeasureTheory.tendsto_eLpNorm_condExp_banach`: unconditional $L^1$ Lévy upward convergence
  for arbitrary real-Banach-valued functions on a finite measure space.
* `ContinuousLinearMap.memLp_bilin_of_two_mul`: $L^r$ membership of $B(X, Y)$ from
  $X \in L^{2r}(\mu; E_1)$ and $Y \in L^{2r}(\mu; E_2)$.
* `MeasureTheory.tendsto_ae_condExp_bilin_sub`,
  `MeasureTheory.MemLp.tendsto_eLpNorm_condExp_bilin_sub`: almost-sure and $L^r$
  ($1 \le r < \infty$) convergence of continuous bilinear conditional-covariance differences along
  an increasing filtration.
* `MeasureTheory.exists_nontrivial_banach_levy_upward`: non-vacuity witness on
  $\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ with non-terminating filtration.
* `MeasureTheory.exists_not_tendsto_eLpNorm_top_condExp`: $L^\infty$-sharpness witness on
  $\mathbb{N}$ with geometric probability measure showing failure of $L^\infty$ convergence for
  bounded observables.

## References

* Jack M. Buckingham, Sebastian Rojas Gonzalez, Juergen Branke, *Knowledge Gradient for
  Multi-Objective Bayesian Optimization with Decoupled Evaluations*, arXiv:2302.01310 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-! ### 1. Banach-valued $L^p$ ($0 \le p < \infty$) Lévy upward convergence -/

section BanachLevyLp

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma tendsto_eLpNorm_condExp_banach_of_one_le [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n ↦ eLpNorm (μ[f | ℱ n] - μ[f | ⨆ n, ℱ n]) p μ) atTop (𝓝 0) := by
  have hsimple : ∀ g : SimpleFunc Ω E,
      Tendsto (fun n ↦ eLpNorm (μ[⇑g | ℱ n] - μ[⇑g | ⨆ n, ℱ n]) p μ) atTop (𝓝 0) := by
    intro g
    induction g using SimpleFunc.induction with
    | @const y s hs =>
      let φ : Ω → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
      have hφ_mem : MemLp φ p μ := (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
      have hφ_int : Integrable φ μ := hφ_mem.integrable hp1
      let T : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight y
      have hT_eq : (SimpleFunc.piecewise s hs (SimpleFunc.const Ω y) (SimpleFunc.const Ω 0) :
          Ω → E) = T ∘ φ := by
        ext ω; by_cases hω : ω ∈ s <;> simp [φ, T, hω]
      have h_le : ∀ n, eLpNorm (μ[T ∘ φ | ℱ n] - μ[T ∘ φ | ⨆ n, ℱ n]) p μ ≤
          ‖y‖ₑ * eLpNorm (μ[φ | ℱ n] - μ[φ | ⨆ n, ℱ n]) p μ := fun n ↦ by
        have hdiff : μ[T ∘ φ | ℱ n] - μ[T ∘ φ | ⨆ n, ℱ n] =ᵐ[μ]
            fun ω ↦ (μ[φ | ℱ n] - μ[φ | ⨆ n, ℱ n]) ω • y := by
          filter_upwards [T.comp_condExp_comm (m := ℱ n) hφ_int,
            T.comp_condExp_comm (m := ⨆ n, ℱ n) hφ_int] with ω ha hb
          simp only [Pi.sub_apply, Function.comp_apply, T, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.id_apply] at ha hb ⊢
          rw [← ha, ← hb, sub_smul]
        rw [eLpNorm_congr_ae hdiff]
        have hsm : AEStronglyMeasurable (μ[φ | ℱ n] - μ[φ | ⨆ n, ℱ n]) μ :=
          (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
        refine le_of_eq ?_
        calc eLpNorm (fun ω ↦ (μ[φ | ℱ n] - μ[φ | ⨆ n, ℱ n]) ω • y) p μ
            = eLpNorm (‖y‖ • (μ[φ | ℱ n] - μ[φ | ⨆ n, ℱ n])) p μ :=
              eLpNorm_congr_norm_ae (hsm.smul_const y) (hsm.const_smul ‖y‖)
                (ae_of_all _ fun ω ↦ by
                  simp only [Pi.smul_apply, norm_smul, norm_norm, mul_comm])
          _ = ‖y‖ₑ * eLpNorm (μ[φ | ℱ n] - μ[φ | ⨆ n, ℱ n]) p μ := by
              rw [eLpNorm_const_smul, eNorm_norm]
      have hlim := ENNReal.Tendsto.const_mul (hφ_mem.tendsto_eLpNorm_condExp (ℱ := ℱ) hp)
        (Or.inr (eNorm_ne_top (x := y)))
      rw [mul_zero] at hlim
      rw [hT_eq]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) h_le
    | @add g₁ g₂ _ ih₁ ih₂ =>
      have hg₁ : Integrable g₁ μ := (g₁.memLp_of_isFiniteMeasure p μ).integrable hp1
      have hg₂ : Integrable g₂ μ := (g₂.memLp_of_isFiniteMeasure p μ).integrable hp1
      have h_le : ∀ n, eLpNorm (μ[⇑(g₁ + g₂) | ℱ n] - μ[⇑(g₁ + g₂) | ⨆ n, ℱ n]) p μ ≤
          eLpNorm (μ[⇑g₁ | ℱ n] - μ[⇑g₁ | ⨆ n, ℱ n]) p μ +
            eLpNorm (μ[⇑g₂ | ℱ n] - μ[⇑g₂ | ⨆ n, ℱ n]) p μ := fun n ↦ by
        have hsplit : μ[⇑(g₁ + g₂) | ℱ n] - μ[⇑(g₁ + g₂) | ⨆ n, ℱ n] =ᵐ[μ]
            (μ[⇑g₁ | ℱ n] - μ[⇑g₁ | ⨆ n, ℱ n]) + (μ[⇑g₂ | ℱ n] - μ[⇑g₂ | ⨆ n, ℱ n]) := by
          filter_upwards [condExp_add hg₁ hg₂ (ℱ n), condExp_add hg₁ hg₂ (⨆ n, ℱ n)] with ω h1 h2
          simp only [FunLike.coe_add, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
          rw [h1, h2]
          abel
        rw [eLpNorm_congr_ae hsplit]
        exact eLpNorm_add_le hp1
      have hlim := ih₁.add ih₂
      rw [add_zero] at hlim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) h_le
  have hfi : Integrable f μ := hf.integrable hp1
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨g, hfg, hg⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hp hε3.ne'
  have hgi : Integrable g μ := hg.integrable hp1
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hsimple g) (ε / 3) hε3] with n hn
  have hsplit : μ[f | ℱ n] - μ[f | ⨆ n, ℱ n] =ᵐ[μ]
      (μ[⇑g | ℱ n] - μ[⇑g | ⨆ n, ℱ n]) + (μ[f - ⇑g | ℱ n] - μ[f - ⇑g | ⨆ n, ℱ n]) := by
    filter_upwards [condExp_sub hfi hgi (ℱ n), condExp_sub hfi hgi (⨆ n, ℱ n)] with ω h1 h2
    simp only [Pi.add_apply, Pi.sub_apply, h1, h2]
    abel
  have h_fg : ∀ m' : MeasurableSpace Ω, eLpNorm (μ[f - ⇑g | m']) p μ ≤ ε / 3 := fun m' ↦
    (eLpNorm_condExp_le_eLpNorm _ hp1).trans hfg.le
  calc eLpNorm (μ[f | ℱ n] - μ[f | ⨆ n, ℱ n]) p μ
      ≤ eLpNorm (μ[⇑g | ℱ n] - μ[⇑g | ⨆ n, ℱ n]) p μ +
          (eLpNorm (μ[f - ⇑g | ℱ n]) p μ + eLpNorm (μ[f - ⇑g | ⨆ n, ℱ n]) p μ) := by
        rw [eLpNorm_congr_ae hsplit]
        exact (eLpNorm_add_le hp1).trans (add_le_add_right (eLpNorm_sub_le hp1) _)
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr <;> apply h_fg
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- **Banach-valued $L^1$ Lévy upward theorem**: on a finite measure space, for every filtration
`ℱ : Filtration ℕ mΩ` and every function `f : Ω → E` taking values in a real Banach space,
`μ[f | ℱ n]` converges to `μ[f | ⨆ n, ℱ n]` in `L^1(μ; E)`. -/
theorem tendsto_eLpNorm_condExp_banach [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (f : Ω → E) :
    Tendsto (fun n ↦ eLpNorm (μ[f | ℱ n] - μ[f | ⨆ n, ℱ n]) 1 μ) atTop (𝓝 0) := by
  by_cases hfi : Integrable f μ
  · exact tendsto_eLpNorm_condExp_banach_of_one_le le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hfi)
  · simp [condExp_of_not_integrable hfi]

/-- **Banach-valued $L^p$ Lévy upward theorem**: on a finite measure space, for every filtration
`ℱ : Filtration ℕ mΩ`, every finite exponent `p ≠ ∞` (`0 ≤ p < ∞`), and every `f ∈ L^p(μ; E)`,
`μ[f | ℱ n]` converges to `μ[f | ⨆ n, ℱ n]` in `L^p(μ; E)`. -/
theorem MemLp.tendsto_eLpNorm_condExp_of_ne_top [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n ↦ eLpNorm (μ[f | ℱ n] - μ[f | ⨆ n, ℱ n]) p μ) atTop (𝓝 0) := by
  rcases le_total p 1 with hp1 | hp1
  · rcases eq_or_ne p 0 with rfl | hp0
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      have hsm : AEStronglyMeasurable (μ[f | ℱ n] - μ[f | ⨆ n, ℱ n]) μ :=
        (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
      exact (eLpNorm_exponent_zero hsm).symm
    · have hexp : 0 ≤ 1 / p.toReal - 1 / (1 : ℝ≥0∞).toReal := by
        rw [ENNReal.toReal_one, div_one, sub_nonneg]
        exact one_le_one_div (ENNReal.toReal_pos hp0 hp)
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1)
      have hconst_ne_top : μ Set.univ ^ (1 / p.toReal - 1 / (1 : ℝ≥0∞).toReal) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ Set.univ)
      have hlim := ENNReal.Tendsto.mul_const (tendsto_eLpNorm_condExp_banach (μ := μ) ℱ f)
        (Or.inr hconst_ne_top)
      rw [zero_mul] at hlim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ zero_le) fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1
          (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
  · exact tendsto_eLpNorm_condExp_banach_of_one_le hp1 hp hf

end BanachLevyLp

/-! ### 2. Bilinear and conditional-covariance convergence -/

section BilinearHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma holderTriple_two_mul (r : ℝ≥0∞) : ENNReal.HolderTriple (2 * r) (2 * r) r where
  inv_add_inv_eq_inv := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    rcases eq_or_ne r ∞ with rfl | hr
    · simp
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private lemma eLpNorm_sub_sub_le {F : Type*} [NormedAddCommGroup F]
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (u₁ v₁ u₂ v₂ : Ω → F) :
    eLpNorm ((u₁ - v₁) - (u₂ - v₂)) r μ ≤ eLpNorm (u₁ - u₂) r μ + eLpNorm (v₁ - v₂) r μ := by
  have hrew : (u₁ - v₁) - (u₂ - v₂) = (u₁ - u₂) - (v₁ - v₂) := by abel
  rw [hrew]
  exact eLpNorm_sub_le hr1

private lemma eLpNorm_bilin_sub_le
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {r : ℝ≥0∞} (hr1 : 1 ≤ r)
    [ENNReal.HolderTriple (2 * r) (2 * r) r]
    {X₁ X₂ : Ω → E₁} {Y₁ Y₂ : Ω → E₂}
    (hX₁ : AEStronglyMeasurable X₁ μ) (hY₂ : AEStronglyMeasurable Y₂ μ)
    (hX_diff : AEStronglyMeasurable (X₁ - X₂) μ) (hY_diff : AEStronglyMeasurable (Y₁ - Y₂) μ) :
    eLpNorm ((fun ω ↦ B (X₁ ω) (Y₁ ω)) - (fun ω ↦ B (X₂ ω) (Y₂ ω))) r μ ≤
      ‖B‖ₑ * eLpNorm X₁ (2 * r) μ * eLpNorm (Y₁ - Y₂) (2 * r) μ +
      ‖B‖ₑ * eLpNorm Y₂ (2 * r) μ * eLpNorm (X₁ - X₂) (2 * r) μ := by
  have h_id : ((fun ω ↦ B (X₁ ω) (Y₁ ω)) - (fun ω ↦ B (X₂ ω) (Y₂ ω))) =
      (fun ω ↦ B (X₁ ω) ((Y₁ - Y₂) ω)) + (fun ω ↦ B ((X₁ - X₂) ω) (Y₂ ω)) := by
    ext ω
    simp only [Pi.sub_apply, Pi.add_apply, map_sub, FunLike.coe_sub]
    abel
  have h1 : eLpNorm (fun ω ↦ B (X₁ ω) ((Y₁ - Y₂) ω)) r μ ≤
      ‖B‖ₑ * eLpNorm X₁ (2 * r) μ * eLpNorm (Y₁ - Y₂) (2 * r) μ :=
    eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm B hX₁ hY_diff
  have h2 : eLpNorm (fun ω ↦ B ((X₁ - X₂) ω) (Y₂ ω)) r μ ≤
      ‖B‖ₑ * eLpNorm Y₂ (2 * r) μ * eLpNorm (X₁ - X₂) (2 * r) μ := by
    calc eLpNorm (fun ω ↦ B ((X₁ - X₂) ω) (Y₂ ω)) r μ
        ≤ ‖B‖ₑ * eLpNorm (X₁ - X₂) (2 * r) μ * eLpNorm Y₂ (2 * r) μ :=
          eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm B hX_diff hY₂
      _ = ‖B‖ₑ * eLpNorm Y₂ (2 * r) μ * eLpNorm (X₁ - X₂) (2 * r) μ := by
          rw [mul_assoc, mul_comm (eLpNorm (X₁ - X₂) (2 * r) μ), ← mul_assoc]
  rw [h_id]
  exact (eLpNorm_add_le hr1).trans (add_le_add h1 h2)

end BilinearHelpers

end MeasureTheory

namespace ContinuousLinearMap

open MeasureTheory

/-- If `X ∈ L^{2r}(μ; E₁)` and `Y ∈ L^{2r}(μ; E₂)`, then for any continuous bilinear map
`B : E₁ →L[ℝ] E₂ →L[ℝ] F`, the composite `ω ↦ B (X ω) (Y ω)` belongs to `L^r(μ; F)`. -/
theorem memLp_bilin_of_two_mul
    {Ω E₁ E₂ F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {r : ℝ≥0∞}
    {X : Ω → E₁} {Y : Ω → E₂} (hX : MemLp X (2 * r) μ) (hY : MemLp Y (2 * r) μ) :
    MemLp (fun ω ↦ B (X ω) (Y ω)) r μ := by
  have _ : ENNReal.HolderTriple (2 * r) (2 * r) r := MeasureTheory.holderTriple_two_mul r
  exact B.memLp_of_bilin r hX hY

end ContinuousLinearMap

namespace MeasureTheory

section BilinearLevy

variable {Ω E₁ E₂ F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Almost-sure bilinear conditional-covariance Lévy upward convergence**: on a finite measure
space, if `X`, `Y`, and `ω ↦ B (X ω) (Y ω)` are integrable for a continuous bilinear map `B`, then
`μ[B(X, Y) | ℱ n] - B(μ[X | ℱ n], μ[Y | ℱ n])` converges `μ`-almost everywhere to
`μ[B(X, Y) | ⨆ n, ℱ n] - B(μ[X | ⨆ n, ℱ n], μ[Y | ⨆ n, ℱ n])`. -/
theorem tendsto_ae_condExp_bilin_sub [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) (B : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {X : Ω → E₁} {Y : Ω → E₂} (_hX : Integrable X μ) (_hY : Integrable Y μ)
    (_hBXY : Integrable (fun ω ↦ B (X ω) (Y ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ μ[fun ω ↦ B (X ω) (Y ω) | ℱ n] ω - B (μ[X | ℱ n] ω) (μ[Y | ℱ n] ω))
      atTop (𝓝 (μ[fun ω ↦ B (X ω) (Y ω) | ⨆ n, ℱ n] ω -
        B (μ[X | ⨆ n, ℱ n] ω) (μ[Y | ⨆ n, ℱ n] ω))) := by
  filter_upwards [tendsto_ae_condExp_banach (ℱ := ℱ) (fun ω ↦ B (X ω) (Y ω)),
    tendsto_ae_condExp_banach (ℱ := ℱ) X,
    tendsto_ae_condExp_banach (ℱ := ℱ) Y] with ω hω_B hω_X hω_Y
  exact hω_B.sub ((B.continuous₂.tendsto _).comp (hω_X.prodMk_nhds hω_Y))

/-- **$L^r$ bilinear conditional-covariance Lévy upward convergence**: on a finite measure space,
if `1 ≤ r < ∞`, `X ∈ L^{2r}(μ; E₁)`, and `Y ∈ L^{2r}(μ; E₂)`, then for any continuous bilinear map
`B : E₁ →L[ℝ] E₂ →L[ℝ] F`, `μ[B(X, Y) | ℱ n] - B(μ[X | ℱ n], μ[Y | ℱ n])` converges in
`L^r(μ; F)` to `μ[B(X, Y) | ⨆ n, ℱ n] - B(μ[X | ⨆ n, ℱ n], μ[Y | ⨆ n, ℱ n])`. -/
theorem MemLp.tendsto_eLpNorm_condExp_bilin_sub [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} (B : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r ≠ ∞)
    {X : Ω → E₁} {Y : Ω → E₂} (hX : MemLp X (2 * r) μ) (hY : MemLp Y (2 * r) μ) :
    Tendsto (fun n ↦ eLpNorm
      ((μ[fun ω ↦ B (X ω) (Y ω) | ℱ n] - fun ω ↦ B (μ[X | ℱ n] ω) (μ[Y | ℱ n] ω)) -
        (μ[fun ω ↦ B (X ω) (Y ω) | ⨆ n, ℱ n] -
          fun ω ↦ B (μ[X | ⨆ n, ℱ n] ω) (μ[Y | ⨆ n, ℱ n] ω))) r μ) atTop (𝓝 0) := by
  have _ : ENNReal.HolderTriple (2 * r) (2 * r) r := holderTriple_two_mul r
  have hBXY : MemLp (fun ω ↦ B (X ω) (Y ω)) r μ := B.memLp_bilin_of_two_mul hX hY
  have h2r_ne_top : 2 * r ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hr
  have h1_le_2r : 1 ≤ 2 * r := by
    calc (1 : ℝ≥0∞) ≤ 2 := by norm_num
      _ = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * r := by gcongr
  have h_lim1 : Tendsto
      (fun n ↦ eLpNorm (μ[fun ω ↦ B (X ω) (Y ω) | ℱ n] -
        μ[fun ω ↦ B (X ω) (Y ω) | ⨆ n, ℱ n]) r μ) atTop (𝓝 0) :=
    hBXY.tendsto_eLpNorm_condExp_of_ne_top hr
  have h_limX : Tendsto (fun n ↦ eLpNorm (μ[X | ℱ n] - μ[X | ⨆ n, ℱ n]) (2 * r) μ) atTop (𝓝 0) :=
    hX.tendsto_eLpNorm_condExp_of_ne_top h2r_ne_top
  have h_limY : Tendsto (fun n ↦ eLpNorm (μ[Y | ℱ n] - μ[Y | ⨆ n, ℱ n]) (2 * r) μ) atTop (𝓝 0) :=
    hY.tendsto_eLpNorm_condExp_of_ne_top h2r_ne_top
  let CX : ℝ≥0∞ := ‖B‖ₑ * eLpNorm X (2 * r) μ
  let CY : ℝ≥0∞ := ‖B‖ₑ * eLpNorm Y (2 * r) μ
  have hCX : CX ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hX.eLpNorm_ne_top
  have hCY : CY ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hY.eLpNorm_ne_top
  have h_lim2 : Tendsto
      (fun n ↦ CX * eLpNorm (μ[Y | ℱ n] - μ[Y | ⨆ n, ℱ n]) (2 * r) μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h_limY (Or.inr hCX)
  have h_lim3 : Tendsto
      (fun n ↦ CY * eLpNorm (μ[X | ℱ n] - μ[X | ⨆ n, ℱ n]) (2 * r) μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h_limX (Or.inr hCY)
  have h_lim_sum : Tendsto (fun n ↦
      eLpNorm (μ[fun ω ↦ B (X ω) (Y ω) | ℱ n] - μ[fun ω ↦ B (X ω) (Y ω) | ⨆ n, ℱ n]) r μ +
      (CX * eLpNorm (μ[Y | ℱ n] - μ[Y | ⨆ n, ℱ n]) (2 * r) μ +
       CY * eLpNorm (μ[X | ℱ n] - μ[X | ⨆ n, ℱ n]) (2 * r) μ)) atTop (𝓝 0) := by
    simpa only [add_zero] using h_lim1.add (h_lim2.add h_lim3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim_sum
    (fun _ ↦ zero_le) fun n ↦ ?_
  have h_outer := eLpNorm_sub_sub_le (μ := μ) hr1
    (μ[fun ω ↦ B (X ω) (Y ω) | ℱ n]) (fun ω ↦ B (μ[X | ℱ n] ω) (μ[Y | ℱ n] ω))
    (μ[fun ω ↦ B (X ω) (Y ω) | ⨆ n, ℱ n]) (fun ω ↦ B (μ[X | ⨆ n, ℱ n] ω) (μ[Y | ⨆ n, ℱ n] ω))
  have h_bilin := eLpNorm_bilin_sub_le (μ := μ) B hr1
    (X₁ := μ[X | ℱ n]) (X₂ := μ[X | ⨆ n, ℱ n])
    (Y₁ := μ[Y | ℱ n]) (Y₂ := μ[Y | ⨆ n, ℱ n])
    integrable_condExp.aestronglyMeasurable
    integrable_condExp.aestronglyMeasurable
    (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
    (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
  have h_ceX : eLpNorm (μ[X | ℱ n]) (2 * r) μ ≤ eLpNorm X (2 * r) μ :=
    eLpNorm_condExp_le_eLpNorm X h1_le_2r
  have h_ceY : eLpNorm (μ[Y | ⨆ n, ℱ n]) (2 * r) μ ≤ eLpNorm Y (2 * r) μ :=
    eLpNorm_condExp_le_eLpNorm Y h1_le_2r
  refine h_outer.trans (add_le_add_right (h_bilin.trans ?_) _)
  dsimp only [CX, CY]
  gcongr

end BilinearLevy

/-! ### 3. Non-vacuity and $L^\infty$-sharpness witnesses -/

section Witnesses

private noncomputable def pHalfUnit : unitInterval :=
  ⟨1 / 2, by constructor <;> norm_num⟩

private lemma pHalfUnit_ne_zero : pHalfUnit ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  norm_num [pHalfUnit] at this

private lemma pHalfUnit_ne_one : pHalfUnit ≠ 1 := by
  intro h
  have := congrArg Subtype.val h
  norm_num [pHalfUnit] at this

private noncomputable def geomHalfMeasure : Measure ℕ :=
  ProbabilityTheory.geometricMeasure pHalfUnit

private instance : IsProbabilityMeasure geomHalfMeasure :=
  ProbabilityTheory.isProbabilityMeasure_geometricMeasure

private lemma geomHalfMeasure_singleton_ne_zero (k : ℕ) : geomHalfMeasure {k} ≠ 0 := by
  intro h0
  have hpos := ProbabilityTheory.geometricMeasure_real_singleton_pos
    pHalfUnit_ne_zero pHalfUnit_ne_one k
  change 0 < geomHalfMeasure.real {k} at hpos
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

private noncomputable def truncNatFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq n := MeasurableSpace.comap (fun k : ℕ ↦ min k n) ⊤
  mono' m n hmn := by
    dsimp only
    have hcomp : (fun k : ℕ ↦ min k m) = (fun x : ℕ ↦ min x m) ∘ (fun k : ℕ ↦ min k n) := by
      ext k; simp [min_assoc, min_eq_right hmn]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ := le_top

private lemma iSup_truncNatFiltration : (⨆ n, truncNatFiltration n) = ⊤ := by
  refine le_antisymm le_top fun s _ ↦ ?_
  have hs_eq : s = ⋃ k : s, ({k.val} : Set ℕ) := by ext m; simp
  rw [hs_eq]
  refine MeasurableSet.iUnion fun k ↦ ?_
  refine le_iSup (fun n ↦ truncNatFiltration n) (k.val + 1) _ ⟨{k.val}, trivial, ?_⟩
  ext m
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  omega

private lemma truncNatFiltration_zero : truncNatFiltration 0 = ⊥ := by
  refine le_antisymm (fun s hs ↦ ?_) bot_le
  rcases hs with ⟨T, _, rfl⟩
  by_cases h0 : (0 : ℕ) ∈ T
  · have h_univ : (fun k : ℕ ↦ min k 0) ⁻¹' T = Set.univ := by ext k; simp [h0]
    rw [h_univ]; exact @MeasurableSet.univ ℕ ⊥
  · have h_empty : (fun k : ℕ ↦ min k 0) ⁻¹' T = ∅ := by ext k; simp [h0]
    rw [h_empty]; exact @MeasurableSet.empty ℕ ⊥

private lemma enorm_apply_le_eLpNorm_top {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (k : ℕ) : ‖u k‖ₑ ≤ eLpNorm u ∞ geomHalfMeasure := by
  rw [eLpNorm_exponent_top AEStronglyMeasurable.of_discrete]
  by_contra hlt
  push Not at hlt
  have hsub : ({k} : Set ℕ) ⊆ {m | ¬ (‖u m‖ₑ ≤ eLpNormEssSup u geomHalfMeasure)} := by
    intro m hm
    rw [Set.mem_singleton_iff] at hm
    subst hm
    exact not_le.mpr hlt
  have hae : geomHalfMeasure {m | ¬ (‖u m‖ₑ ≤ eLpNormEssSup u geomHalfMeasure)} = 0 :=
    ae_iff.mp (eNorm_ae_le_eLpNormEssSup u geomHalfMeasure)
  exact geomHalfMeasure_singleton_ne_zero k (le_antisymm ((measure_mono hsub).trans hae.le) bot_le)

/-- **Non-vacuity witness for Banach-valued Lévy upward convergence**: on `ℕ` with geometric
probability measure `P({k}) = (1/2)^(k+1)` and truncation filtration `ℱ n = comap (min · n) ⊤`,
there is a square-integrable `EuclideanSpace ℝ (Fin 2)`-valued observable `f` whose conditional
expectation martingale converges a.e. and in `L²` to `P[f | ⨆ n, ℱ n] ≠ P[f | ℱ 0]`. -/
theorem exists_nontrivial_banach_levy_upward :
    ∃ (P : Measure ℕ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (f : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      MemLp f 2 P ∧
      Martingale (fun n ↦ P[f | ℱ n]) ℱ P ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ P[f | ℱ n] ω) atTop (𝓝 (P[f | ⨆ n, ℱ n] ω))) ∧
      Tendsto (fun n ↦ eLpNorm (P[f | ℱ n] - P[f | ⨆ n, ℱ n]) 2 P) atTop (𝓝 0) ∧
      P[f | ⨆ n, ℱ n] ≠ P[f | ℱ 0] := by
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    if Even k then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 1 (1 : ℝ)
  have hf : MemLp f 2 geomHalfMeasure := by
    refine MemLp.of_bound AEStronglyMeasurable.of_discrete 1 (.of_forall fun k ↦ ?_)
    dsimp only [f]
    split_ifs <;> simp
  have hsup_eq : geomHalfMeasure[f | ⨆ n, truncNatFiltration n] = f := by
    rw [iSup_truncNatFiltration]
    exact condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete
      (hf.integrable one_le_two)
  have hzero_eq : geomHalfMeasure[f | truncNatFiltration 0] =
      fun _ ↦ ∫ k, f k ∂geomHalfMeasure := by
    rw [truncNatFiltration_zero]
    exact condExp_bot f
  have hne : geomHalfMeasure[f | ⨆ n, truncNatFiltration n] ≠
      geomHalfMeasure[f | truncNatFiltration 0] := by
    intro heq
    rw [hsup_eq, hzero_eq] at heq
    have h01 : f 0 = f 1 := (congrFun heq 0).trans (congrFun heq 1).symm
    have hcoord : (f 0).ofLp 0 = (f 1).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) h01
    have hev0 : Even (0 : ℕ) := by decide
    have hev1 : ¬ Even (1 : ℕ) := by decide
    simp [f, hev0, hev1] at hcoord
  exact ⟨geomHalfMeasure, truncNatFiltration, f, inferInstance, hf,
    martingale_condExp f truncNatFiltration geomHalfMeasure,
    tendsto_ae_condExp_banach (ℱ := truncNatFiltration) f,
    hf.tendsto_eLpNorm_condExp_of_ne_top ENNReal.ofNat_ne_top,
    hne⟩

/-- **Sharpness witness at `p = ∞`**: on `ℕ` with geometric probability measure
`P({k}) = (1/2)^(k+1)` and truncation filtration `ℱ n = comap (min · n) ⊤`, the bounded
observable `f k = (-1)^k` satisfies `MemLp f ∞ P` while
`eLpNorm (P[f | ℱ n] - P[f | ⨆ m, ℱ m]) ∞ P ≥ 1` for every `n : ℕ`, so `L^∞` convergence fails. -/
theorem exists_not_tendsto_eLpNorm_top_condExp :
    ∃ (P : Measure ℕ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ)) (f : ℕ → ℝ),
      IsProbabilityMeasure P ∧
      MemLp f ∞ P ∧
      (∀ n, (1 : ℝ≥0∞) ≤ eLpNorm (P[f | ℱ n] - P[f | ⨆ m, ℱ m]) ∞ P) ∧
      ¬ Tendsto (fun n ↦ eLpNorm (P[f | ℱ n] - P[f | ⨆ m, ℱ m]) ∞ P) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k
  have hf : MemLp f ∞ geomHalfMeasure := by
    refine MemLp.of_bound AEStronglyMeasurable.of_discrete 1 (.of_forall fun k ↦ ?_)
    simp [f]
  have hsup_eq : geomHalfMeasure[f | ⨆ m, truncNatFiltration m] = f := by
    rw [iSup_truncNatFiltration]
    exact condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete
      (hf.integrable le_top)
  have h_lb : ∀ n, (1 : ℝ≥0∞) ≤
      eLpNorm (geomHalfMeasure[f | truncNatFiltration n] -
        geomHalfMeasure[f | ⨆ m, truncNatFiltration m]) ∞ geomHalfMeasure := by
    intro n
    rw [hsup_eq]
    let g : ℕ → ℝ := geomHalfMeasure[f | truncNatFiltration n]
    have hg_meas : @Measurable ℕ ℝ (truncNatFiltration n) inferInstance g :=
      stronglyMeasurable_condExp.measurable
    have hpre_meas : MeasurableSet[truncNatFiltration n] (g ⁻¹' {g n}) :=
      hg_meas (measurableSet_singleton (g n))
    rcases hpre_meas with ⟨T, _, hT⟩
    have hn_mem : min n n ∈ T := by
      have : n ∈ (fun k : ℕ ↦ min k n) ⁻¹' T := by rw [hT]; rfl
      exact this
    have hn1_mem : min (n + 1) n ∈ T := by
      have hmin : min (n + 1) n = min n n := by omega
      rwa [hmin]
    have hg_eq : g (n + 1) = g n := by
      have : n + 1 ∈ (fun k : ℕ ↦ min k n) ⁻¹' T := hn1_mem
      rw [hT] at this
      exact this
    have hdiff : (g - f) (n + 1) - (g - f) n = (-1 : ℝ) ^ n * 2 := by
      simp only [Pi.sub_apply, hg_eq, f, pow_succ]
      ring
    have hsum_ge : 2 ≤ ‖(g - f) (n + 1)‖ + ‖(g - f) n‖ := by
      calc (2 : ℝ) = ‖(-1 : ℝ) ^ n * 2‖ := by
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              Real.norm_of_nonneg (by norm_num)]
        _ = ‖(g - f) (n + 1) - (g - f) n‖ := by rw [hdiff]
        _ ≤ ‖(g - f) (n + 1)‖ + ‖(g - f) n‖ := norm_sub_le _ _
    have h_or : 1 ≤ ‖(g - f) n‖ ∨ 1 ≤ ‖(g - f) (n + 1)‖ := by
      by_contra hnot
      push Not at hnot
      linarith
    rcases h_or with hn0 | hn1
    · calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal ‖(g - f) n‖ := ENNReal.ofReal_le_ofReal hn0
        _ = ‖(g - f) n‖ₑ := ofReal_norm _
        _ ≤ eLpNorm (g - f) ∞ geomHalfMeasure := enorm_apply_le_eLpNorm_top (g - f) n
    · calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal ‖(g - f) (n + 1)‖ := ENNReal.ofReal_le_ofReal hn1
        _ = ‖(g - f) (n + 1)‖ₑ := ofReal_norm _
        _ ≤ eLpNorm (g - f) ∞ geomHalfMeasure := enorm_apply_le_eLpNorm_top (g - f) (n + 1)
  refine ⟨geomHalfMeasure, truncNatFiltration, f, inferInstance, hf, h_lb, fun htend ↦ ?_⟩
  have hle0 := ge_of_tendsto' htend h_lb
  exact not_le_of_gt zero_lt_one hle0

end Witnesses

end MeasureTheory
