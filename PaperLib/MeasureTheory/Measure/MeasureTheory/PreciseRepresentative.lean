module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Precise Representatives, Open-Ball Lebesgue Points, and $L^1$ Kernel Convergence

This module develops the open-ball precise representative $h^\star$, open-ball Lebesgue points,
the Lebesgue differentiation theorem and algebraic closure of Lebesgue points for essentially
bounded functions on finite-dimensional real normed spaces, and approximate-identity convergence at
Lebesgue points against arbitrary nonnegative $L^1$ kernels.

## Main declarations

* `PaperLib.MeasureTheory.preciseRep`, `PaperLib.MeasureTheory.preciseRep_def`,
  `PaperLib.MeasureTheory.preciseRep_eq_of_tendsto`,
  `PaperLib.MeasureTheory.preciseRep_of_not_exists_tendsto`,
  `PaperLib.MeasureTheory.preciseRep_congr_ae_nhds`,
  `PaperLib.MeasureTheory.preciseRep_congr_ae`,
  `PaperLib.MeasureTheory.preciseRep_const`, `PaperLib.MeasureTheory.preciseRep_zero`,
  `PaperLib.MeasureTheory.preciseRep_neg`, `PaperLib.MeasureTheory.preciseRep_smul`,
  `PaperLib.MeasureTheory.preciseRep_of_continuousAt`,
  `PaperLib.MeasureTheory.abs_preciseRep_le_of_ae_le`.
* `PaperLib.MeasureTheory.IsLebesguePoint`, `PaperLib.MeasureTheory.isLebesguePoint_def`,
  `PaperLib.MeasureTheory.isLebesguePoint_iff`,
  `PaperLib.MeasureTheory.IsLebesguePoint.tendsto_setAverage`,
  `PaperLib.MeasureTheory.isLebesguePoint_of_tendsto_average_abs_sub`,
  `PaperLib.MeasureTheory.isLebesguePoint_congr_ae_nhds`,
  `PaperLib.MeasureTheory.isLebesguePoint_congr_ae`,
  `PaperLib.MeasureTheory.isLebesguePoint_of_continuousAt`,
  `PaperLib.MeasureTheory.ae_isLebesguePoint`, `PaperLib.MeasureTheory.preciseRep_ae_eq`,
  `PaperLib.MeasureTheory.IsLebesguePoint.mul`,
  `PaperLib.MeasureTheory.preciseRep_mul_of_isLebesguePoint`,
  `PaperLib.MeasureTheory.IsLebesguePoint.sq`,
  `PaperLib.MeasureTheory.preciseRep_sq_of_isLebesguePoint`.
* `PaperLib.MeasureTheory.tendsto_integral_abs_sub_mul_kernel_of_isLebesguePoint`,
  `PaperLib.MeasureTheory.tendsto_integral_abs_sub_mul_dilate_of_isLebesguePoint`.
* `PaperLib.MeasureTheory.preciseRep_id_zero_real`,
  `PaperLib.MeasureTheory.isLebesguePoint_id_zero_real`,
  `PaperLib.MeasureTheory.preciseRep_indicator_Ici_zero_real`,
  `PaperLib.MeasureTheory.not_isLebesguePoint_indicator_Ici_zero_real`,
  `PaperLib.MeasureTheory.exists_isLebesguePoint_and_not_real`.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, CRC Press, 2015, `doi:10.1201/b18333`.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1971, `doi:10.1515/9781400883882`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511623813`.
* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  `doi:10.1007/978-1-4613-0131-8`.
* Gunther Uhlmann, Philipp Zimmermann, *Fractional Calderón problem with
  $L^{\infty}$-conductivities*, arXiv:2610.17524 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric _root_.MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Open-Ball Precise Representative (`def:mt-precise-rep`, `prop:mt-precise-rep-basic`) -/

section PreciseRep

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The open-ball *precise representative* $h^\star(x)$ of $h \colon E \to \mathbb{R}$ with respect
to $\mu$: the limit of open-ball averages $\fint_{B(x, r)} h \, d\mu$ as $r \to 0^+$ when this
limit exists in $\mathbb{R}$, and $0$ otherwise. -/
@[expose]
def preciseRep (μ : Measure E) (h : E → ℝ) (x : E) : ℝ := by
  classical
  exact if ∃ l : ℝ, Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h y ∂μ) (𝓝[>] 0) (𝓝 l)
    then limUnder (𝓝[>] (0 : ℝ)) (fun r ↦ ⨍ y in Metric.ball x r, h y ∂μ)
    else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.preciseRep`. -/
theorem preciseRep_def (μ : Measure E) (h : E → ℝ) (x : E) :
    preciseRep μ h x = by
      classical
      exact if ∃ l : ℝ, Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h y ∂μ) (𝓝[>] 0) (𝓝 l)
        then limUnder (𝓝[>] (0 : ℝ)) (fun r ↦ ⨍ y in Metric.ball x r, h y ∂μ)
        else 0 := rfl

/-- When the open-ball averages of `h` around `x` converge to `l` as `r → 0⁺`, `preciseRep μ h x`
equals `l`. -/
theorem preciseRep_eq_of_tendsto {μ : Measure E} {h : E → ℝ} {x : E} {l : ℝ}
    (hl : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h y ∂μ) (𝓝[>] 0) (𝓝 l)) :
    preciseRep μ h x = l := by
  classical
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  rw [preciseRep_def, ite_eq_left_iff.mpr fun hne ↦ (hne ⟨l, hl⟩).elim, hl.limUnder_eq]

/-- When the open-ball averages of `h` around `x` do not converge as `r → 0⁺`, `preciseRep μ h x`
takes the fallback value `0`. -/
theorem preciseRep_of_not_exists_tendsto {μ : Measure E} {h : E → ℝ} {x : E}
    (hne : ¬ ∃ l : ℝ, Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h y ∂μ) (𝓝[>] 0) (𝓝 l)) :
    preciseRep μ h x = 0 := by
  classical
  exact preciseRep_def μ h x ▸ ite_eq_right_iff.mpr fun hex ↦ (hne hex).elim

/-- Local almost-everywhere congruence of `preciseRep`: if `h₁` and `h₂` agree `μ`-almost everywhere
on a neighborhood `V` of `x`, then `preciseRep μ h₁ x = preciseRep μ h₂ x`. -/
theorem preciseRep_congr_ae_nhds {μ : Measure E} {h₁ h₂ : E → ℝ} {x : E} {V : Set E}
    (hV : V ∈ 𝓝 x) (h : h₁ =ᵐ[μ.restrict V] h₂) :
    preciseRep μ h₁ x = preciseRep μ h₂ x := by
  classical
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_ball.mem_iff.mp hV
  have hev : (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h₁ y ∂μ) =ᶠ[𝓝[>] 0]
      (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h₂ y ∂μ) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact average_congr (ae_restrict_of_ae_restrict_of_subset
      ((ball_subset_ball hr.2.le).trans hsub) h)
  by_cases h₁_lim : ∃ l : ℝ, Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h₁ y ∂μ) (𝓝[>] 0) (𝓝 l)
  · rcases h₁_lim with ⟨l, hl⟩
    rw [preciseRep_eq_of_tendsto hl, preciseRep_eq_of_tendsto (hl.congr' hev)]
  · rw [preciseRep_of_not_exists_tendsto h₁_lim, preciseRep_of_not_exists_tendsto]
    rintro ⟨l, hl⟩
    exact h₁_lim ⟨l, hl.congr' hev.symm⟩

/-- Pointwise everywhere congruence of `preciseRep` under global `μ`-almost-everywhere equality:
if `h₁ =ᵐ[μ] h₂`, then `preciseRep μ h₁ = preciseRep μ h₂` everywhere on `E`. -/
theorem preciseRep_congr_ae {μ : Measure E} {h₁ h₂ : E → ℝ} (h : h₁ =ᵐ[μ] h₂) :
    preciseRep μ h₁ = preciseRep μ h₂ :=
  funext fun _ ↦ preciseRep_congr_ae_nhds univ_mem (by rwa [Measure.restrict_univ])

/-- The precise representative of `0` is `0` everywhere. -/
@[simp, grind =]
theorem preciseRep_zero (μ : Measure E) : preciseRep μ (0 : E → ℝ) = 0 := by
  ext x
  exact preciseRep_eq_of_tendsto
    (by simpa only [Pi.zero_apply, average_zero] using tendsto_const_nhds)

/-- On a locally finite open-positive measure space, the precise representative of a constant
function `fun _ ↦ c` is `fun _ ↦ c`. -/
@[simp]
theorem preciseRep_const (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (c : ℝ) :
    preciseRep μ (fun _ : E ↦ c) = fun _ ↦ c := by
  ext x
  rcases μ.finiteAt_nhds x with ⟨s, hs_nhds, hs_lt⟩
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_ball.mem_iff.mp hs_nhds
  refine preciseRep_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  exact (setAverage_const (Metric.measure_ball_pos μ x hr.1).ne'
    ((measure_mono ((ball_subset_ball hr.2.le).trans hsub)).trans_lt hs_lt).ne c).symm

/-- Negation commutes pointwise with `preciseRep`. -/
@[simp, grind =]
theorem preciseRep_neg (μ : Measure E) (h : E → ℝ) :
    preciseRep μ (-h) = -preciseRep μ h := by
  classical
  ext x
  simp only [Pi.neg_apply]
  have havg : (fun r : ℝ ↦ ⨍ y in Metric.ball x r, (-h) y ∂μ) =
      fun r : ℝ ↦ -⨍ y in Metric.ball x r, h y ∂μ :=
    funext fun r ↦ average_neg (μ.restrict (Metric.ball x r)) h
  by_cases hlim : ∃ l : ℝ, Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h y ∂μ) (𝓝[>] 0) (𝓝 l)
  · rcases hlim with ⟨l, hl⟩
    rw [preciseRep_eq_of_tendsto hl, preciseRep_eq_of_tendsto (havg ▸ hl.neg)]
  · rw [preciseRep_of_not_exists_tendsto hlim, neg_zero, preciseRep_of_not_exists_tendsto]
    rintro ⟨l, hl⟩
    exact hlim ⟨-l, by simpa [havg] using hl.neg⟩

/-- Real scalar multiplication commutes pointwise with `preciseRep`. -/
@[simp, grind =]
theorem preciseRep_smul (μ : Measure E) (c : ℝ) (h : E → ℝ) :
    preciseRep μ (c • h) = c • preciseRep μ h := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul]
  ext x
  simp only [Pi.smul_apply, smul_eq_mul]
  have havg : (fun r : ℝ ↦ ⨍ y in Metric.ball x r, (c • h) y ∂μ) =
      fun r : ℝ ↦ c * ⨍ y in Metric.ball x r, h y ∂μ := funext fun r ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      average_const_mul (μ := μ.restrict (Metric.ball x r)) c h
  by_cases hlim : ∃ l : ℝ, Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h y ∂μ) (𝓝[>] 0) (𝓝 l)
  · rcases hlim with ⟨l, hl⟩
    rw [preciseRep_eq_of_tendsto hl, preciseRep_eq_of_tendsto (havg ▸ hl.const_mul c)]
  · rw [preciseRep_of_not_exists_tendsto hlim, mul_zero, preciseRep_of_not_exists_tendsto]
    rintro ⟨l, hl⟩
    refine hlim ⟨c⁻¹ * l, ?_⟩
    have hinv : (fun r : ℝ ↦ c⁻¹ * ⨍ y in Metric.ball x r, (c • h) y ∂μ) =
        fun r : ℝ ↦ ⨍ y in Metric.ball x r, h y ∂μ := by
      ext r; rw [congrFun havg r, inv_mul_cancel_left₀ hc]
    exact hinv ▸ hl.const_mul c⁻¹

/-- If `h` is continuous at `x` and measurable on small balls around `x`, then
`preciseRep μ h x = h x`. -/
theorem preciseRep_of_continuousAt [OpensMeasurableSpace E] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {h : E → ℝ} {x : E}
    (hcont : ContinuousAt h x)
    (hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable h (μ.restrict (Metric.ball x r))) :
    preciseRep μ h x = h x := by
  rcases μ.finiteAt_nhds x with ⟨s, hs_nhds, hs_lt⟩
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := nhds_basis_ball.mem_iff.mp hs_nhds
  refine preciseRep_eq_of_tendsto ?_
  rw [tendsto_iff_edist_tendsto_0]
  have hlim : Tendsto (fun r : ℝ ↦ ⨍⁻ z in Metric.ball x r, ‖h z - h x‖ₑ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]; intro ε hε
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := nhds_basis_ball.mem_iff.mp
      ((continuous_eNorm.continuousAt.comp (hcont.sub (continuousAt_const (y := h x)))).eventually
        (Iio_mem_nhds (by simpa using hε)))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ hδ₁)] with r hr
    exact (laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦
      (hsub₁ (ball_subset_ball (hr.2.trans_le (min_le_right _ _)).le hz)).le)).trans_eq
      (setLAverage_const (Metric.measure_ball_pos μ x hr.1).ne'
        ((measure_mono ((ball_subset_ball (hr.2.trans_le (min_le_left _ _)).le).trans
          hsub₀)).trans_lt hs_lt).ne ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀, hmeas] with r hr hmr
  rw [eDist_eq_eNorm_sub]
  exact TauCeti.enorm_setAverage_sub_le_setLAverage hmr (Metric.measure_ball_pos μ x hr.1).ne'
    ((measure_mono ((ball_subset_ball hr.2.le).trans hsub₀)).trans_lt hs_lt).ne (h x)

/-- Essential-supremum bound for `preciseRep`: if `|h y| ≤ C` `μ`-almost everywhere on `E`, then
`|preciseRep μ h x| ≤ C` at every point `x : E`. -/
theorem abs_preciseRep_le_of_ae_le {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {h : E → ℝ} {C : ℝ} (hbdd : ∀ᵐ y ∂μ, |h y| ≤ C) (x : E) :
    |preciseRep μ h x| ≤ C := by
  classical
  have hne : (ae (μ.restrict (Metric.ball x 1))).NeBot := by
    rw [ae_neBot]
    intro h0
    exact (Metric.measure_ball_pos μ x zero_lt_one).ne'
      (by simpa using congrArg (fun m : Measure E ↦ m univ) h0)
  obtain ⟨y₀, hy₀⟩ :=
    (ae_restrict_of_ae hbdd : ∀ᵐ y ∂μ.restrict (Metric.ball x 1), |h y| ≤ C).exists
  have hC0 : 0 ≤ C := (abs_nonneg (h y₀)).trans hy₀
  by_cases hlim : ∃ l : ℝ, Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h y ∂μ) (𝓝[>] 0) (𝓝 l)
  · rcases hlim with ⟨l, hl⟩
    rw [preciseRep_eq_of_tendsto hl]
    rcases μ.finiteAt_nhds x with ⟨s, hs_nhds, hs_lt⟩
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_ball.mem_iff.mp hs_nhds
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hl) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    change |⨍ y in Metric.ball x r, h y ∂μ| ≤ C
    have hr₀ : μ (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos μ x hr.1).ne'
    have hr_top : μ (Metric.ball x r) ≠ ⊤ :=
      ((measure_mono ((ball_subset_ball hr.2.le).trans hsub)).trans_lt hs_lt).ne
    by_cases hint : IntegrableOn h (Metric.ball x r) μ
    · have hmem : ⨍ y in Metric.ball x r, h y ∂μ ∈ Metric.closedBall (0 : ℝ) C := by
        refine (convex_closedBall (0 : ℝ) C).set_average_mem isClosed_closedBall hr₀ hr_top ?_ hint
        filter_upwards [ae_restrict_of_ae hbdd] with y hy
        simpa [Real.dist_eq] using hy
      simpa [Real.dist_eq] using mem_closedBall.mp hmem
    · rw [setAverage_eq, integral_undef hint, smul_zero, abs_zero]
      exact hC0
  · rw [preciseRep_of_not_exists_tendsto hlim, abs_zero]
    exact hC0

end PreciseRep

/-! ### 2. Open-Ball Lebesgue Points, Differentiation, and Algebraic Closure
  (`def:mt-precise-rep-lebesgue-point`, `thm:mt-precise-rep-differentiation`,
  `prop:mt-precise-rep-algebra`) -/

section LebesguePoints

section PseudoMetric

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- A point `x : E` is an open-ball *Lebesgue point* of `h : E → ℝ` with respect to `μ` if
the open-ball mean oscillation $\fint_{B(x, r)} |h(y) - h^\star(x)| \, d\mu(y)$ tends to $0$ as
$r \to 0^+$. -/
@[expose]
def IsLebesguePoint (μ : Measure E) (h : E → ℝ) (x : E) : Prop :=
  Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |h y - preciseRep μ h x| ∂μ) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsLebesguePoint`. -/
theorem isLebesguePoint_def (μ : Measure E) (h : E → ℝ) (x : E) :
    IsLebesguePoint μ h x =
      Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |h y - preciseRep μ h x| ∂μ) (𝓝[>] 0) (𝓝 0) :=
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsLebesguePoint`. -/
@[grind =]
theorem isLebesguePoint_iff {μ : Measure E} {h : E → ℝ} {x : E} :
    IsLebesguePoint μ h x ↔
      Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |h y - preciseRep μ h x| ∂μ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- Local almost-everywhere congruence of `IsLebesguePoint`: if `h₁` and `h₂` agree `μ`-almost
everywhere on a neighborhood `V` of `x`, then `IsLebesguePoint μ h₁ x ↔ IsLebesguePoint μ h₂ x`. -/
theorem isLebesguePoint_congr_ae_nhds {μ : Measure E} {h₁ h₂ : E → ℝ} {x : E} {V : Set E}
    (hV : V ∈ 𝓝 x) (h : h₁ =ᵐ[μ.restrict V] h₂) :
    IsLebesguePoint μ h₁ x ↔ IsLebesguePoint μ h₂ x := by
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_ball.mem_iff.mp hV
  have hpr : preciseRep μ h₁ x = preciseRep μ h₂ x := preciseRep_congr_ae_nhds hV h
  rw [isLebesguePoint_iff, isLebesguePoint_iff, hpr]
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  exact average_congr ((ae_restrict_of_ae_restrict_of_subset
    ((ball_subset_ball hr.2.le).trans hsub) h).mono fun y hy ↦
      congrArg (fun v ↦ |v - preciseRep μ h₂ x|) hy)

/-- Global almost-everywhere congruence of `IsLebesguePoint`: if `h₁ =ᵐ[μ] h₂`, then
`IsLebesguePoint μ h₁ x ↔ IsLebesguePoint μ h₂ x` at every point `x : E`. -/
theorem isLebesguePoint_congr_ae {μ : Measure E} {h₁ h₂ : E → ℝ} (h : h₁ =ᵐ[μ] h₂) (x : E) :
    IsLebesguePoint μ h₁ x ↔ IsLebesguePoint μ h₂ x :=
  isLebesguePoint_congr_ae_nhds univ_mem (by rwa [Measure.restrict_univ])

/-- Helper: if `⨍_{B(x, r)} |h y - c| → 0` as `r → 0⁺` and `h` is locally integrable near `x`,
then the open-ball averages `⨍_{B(x, r)} h y` converge to `c`. -/
private lemma tendsto_setAverage_ball_of_tendsto_average_abs_sub {μ : Measure E}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {h : E → ℝ} {x : E} {c : ℝ}
    (hint : IntegrableAtFilter h (𝓝 x) μ)
    (hlim : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |h y - c| ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h y ∂μ) (𝓝[>] 0) (𝓝 c) := by
  rcases μ.finiteAt_nhds x with ⟨s, hs_nhds, hs_lt⟩
  rcases hint with ⟨t, ht_nhds, ht_int⟩
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_ball.mem_iff.mp (inter_mem hs_nhds ht_nhds)
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hr₀ : μ (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos μ x hr.1).ne'
  have hr_top : μ (Metric.ball x r) ≠ ⊤ :=
    ((measure_mono ((ball_subset_ball hr.2.le).trans (hsub.trans inter_subset_left))).trans_lt
      hs_lt).ne
  have hr_int : IntegrableOn h (Metric.ball x r) μ :=
    ht_int.mono_set ((ball_subset_ball hr.2.le).trans (hsub.trans inter_subset_right))
  calc dist (⨍ y in Metric.ball x r, h y ∂μ) c
      = ‖(⨍ y in Metric.ball x r, h y ∂μ) - c‖ := dist_eq_norm _ _
    _ = ‖⨍ y in Metric.ball x r, (h y - c) ∂μ‖ := by
        have hsub_eq : ⨍ y in Metric.ball x r, (h y - c) ∂μ =
            (⨍ y in Metric.ball x r, h y ∂μ) - ⨍ _ in Metric.ball x r, c ∂μ :=
          setAverage_sub hr_int (integrableOn_const hr_top)
        rw [hsub_eq, setAverage_const hr₀ hr_top c]
    _ ≤ ⨍ y in Metric.ball x r, ‖h y - c‖ ∂μ := by
        rw [average_eq', average_eq']
        exact norm_integral_le_integral_norm _
    _ = ⨍ y in Metric.ball x r, |h y - c| ∂μ := by simp_rw [Real.norm_eq_abs]

/-- **Characterization of Lebesgue points and precise values**: if `h` is integrable near `x` and
$\fint_{B(x, r)} |h(y) - c| \, d\mu(y) \to 0$ as $r \to 0^+$, then $h^\star(x) = c$ and $x$ is a
Lebesgue point of $h$. -/
theorem isLebesguePoint_of_tendsto_average_abs_sub {μ : Measure E} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {h : E → ℝ} {x : E} {c : ℝ}
    (hint : IntegrableAtFilter h (𝓝 x) μ)
    (hlim : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |h y - c| ∂μ) (𝓝[>] 0) (𝓝 0)) :
    preciseRep μ h x = c ∧ IsLebesguePoint μ h x := by
  have hpr : preciseRep μ h x = c :=
    preciseRep_eq_of_tendsto (tendsto_setAverage_ball_of_tendsto_average_abs_sub hint hlim)
  exact ⟨hpr, isLebesguePoint_iff.mpr (hpr ▸ hlim)⟩

/-- At any Lebesgue point `x` where `h` is integrable near `x`, the open-ball averages
`⨍_{B(x, r)} h` converge to `preciseRep μ h x`. -/
theorem IsLebesguePoint.tendsto_setAverage {μ : Measure E} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {h : E → ℝ} {x : E} (hx : IsLebesguePoint μ h x)
    (hint : IntegrableAtFilter h (𝓝 x) μ) :
    Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, h y ∂μ) (𝓝[>] 0) (𝓝 (preciseRep μ h x)) :=
  tendsto_setAverage_ball_of_tendsto_average_abs_sub hint hx

/-- Every continuity point `x` of a locally integrable (near `x`) function `h` is an open-ball
Lebesgue point of `h`. -/
theorem isLebesguePoint_of_continuousAt [OpensMeasurableSpace E] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {h : E → ℝ} {x : E}
    (hcont : ContinuousAt h x) (hint : IntegrableAtFilter h (𝓝 x) μ) :
    IsLebesguePoint μ h x := by
  rcases μ.finiteAt_nhds x with ⟨s, hs_nhds, hs_lt⟩
  rcases hint with ⟨t, ht_nhds, ht_int⟩
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := nhds_basis_ball.mem_iff.mp (inter_mem hs_nhds ht_nhds)
  have hlim : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |h y - h x| ∂μ) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := nhds_basis_ball.mem_iff.mp
      (hcont.eventually (ball_mem_nhds (h x) (half_pos hε)))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ hδ₁)] with r hr
    have hr₀ : μ (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos μ x hr.1).ne'
    have hr_top : μ (Metric.ball x r) ≠ ⊤ :=
      ((measure_mono ((ball_subset_ball (hr.2.trans_le (min_le_left _ _)).le).trans
        (hsub₀.trans inter_subset_left))).trans_lt hs_lt).ne
    have hr_int : IntegrableOn (fun y ↦ |h y - h x|) (Metric.ball x r) μ :=
      ((ht_int.mono_set ((ball_subset_ball (hr.2.trans_le (min_le_left _ _)).le).trans
        (hsub₀.trans inter_subset_right))).sub (integrableOn_const hr_top)).abs
    have hnonneg : 0 ≤ ⨍ y in Metric.ball x r, |h y - h x| ∂μ :=
      average_nonneg fun _ ↦ abs_nonneg _
    have hle : ⨍ y in Metric.ball x r, |h y - h x| ∂μ ≤ ε / 2 := by
      have hmem : ⨍ y in Metric.ball x r, |h y - h x| ∂μ ∈ Metric.closedBall (0 : ℝ) (ε / 2) := by
        refine (convex_closedBall (0 : ℝ) (ε / 2)).set_average_mem isClosed_closedBall hr₀ hr_top ?_
          hr_int
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        have hy_lt : |h y - h x| < ε / 2 := by
          simpa [Real.dist_eq] using
            hsub₁ (ball_subset_ball (hr.2.trans_le (min_le_right _ _)).le hy)
        simpa [Real.dist_eq, abs_abs] using hy_lt.le
      exact (le_abs_self _).trans (by simpa [Real.dist_eq] using mem_closedBall.mp hmem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hle.trans_lt (half_lt_self hε)
  exact (isLebesguePoint_of_tendsto_average_abs_sub ⟨t, ht_nhds, ht_int⟩ hlim).2

/-- Helper for product of two essentially bounded locally integrable functions at a common
Lebesgue point. -/
private lemma tendsto_average_abs_mul_sub_of_isLebesguePoint {μ : Measure E}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {h₁ h₂ : E → ℝ} {x : E}
    (hx₁ : IsLebesguePoint μ h₁ x) (hx₂ : IsLebesguePoint μ h₂ x)
    (hint₁ : IntegrableAtFilter h₁ (𝓝 x) μ) (hint₂ : IntegrableAtFilter h₂ (𝓝 x) μ)
    (hbdd₁ : ∃ C₁, ∀ᵐ y ∂μ, |h₁ y| ≤ C₁) (hbdd₂ : ∃ C₂, ∀ᵐ y ∂μ, |h₂ y| ≤ C₂) :
    Tendsto (fun r : ℝ ↦
      ⨍ y in Metric.ball x r, |h₁ y * h₂ y - preciseRep μ h₁ x * preciseRep μ h₂ x| ∂μ)
      (𝓝[>] 0) (𝓝 0) ∧ IntegrableAtFilter (h₁ * h₂) (𝓝 x) μ := by
  rcases hbdd₁ with ⟨C₁, hC₁⟩
  rcases hbdd₂ with ⟨C₂, hC₂⟩
  have hpr₂_le : |preciseRep μ h₂ x| ≤ C₂ := abs_preciseRep_le_of_ae_le hC₂ x
  rcases μ.finiteAt_nhds x with ⟨s, hs_nhds, hs_lt⟩
  rcases hint₁ with ⟨t₁, ht₁_nhds, ht₁_int⟩
  rcases hint₂ with ⟨t₂, ht₂_nhds, ht₂_int⟩
  obtain ⟨δ, hδ, hsub⟩ :=
    nhds_basis_ball.mem_iff.mp (inter_mem hs_nhds (inter_mem ht₁_nhds ht₂_nhds))
  have hmul_int_ball : ∀ r ∈ Ioo 0 δ, IntegrableOn (h₁ * h₂) (Metric.ball x r) μ := fun r hr ↦ by
    have hsub_r : Metric.ball x r ⊆ s ∩ (t₁ ∩ t₂) := (ball_subset_ball hr.2.le).trans hsub
    have hr_int₂ : IntegrableOn h₂ (Metric.ball x r) μ :=
      ht₂_int.mono_set (hsub_r.trans (inter_subset_right.trans inter_subset_right))
    have hr_meas₁ : AEStronglyMeasurable h₁ (μ.restrict (Metric.ball x r)) :=
      (ht₁_int.mono_set
        (hsub_r.trans (inter_subset_right.trans inter_subset_left))).aestronglyMeasurable
    exact Integrable.bdd_mul hr_int₂ hr_meas₁ (ae_restrict_of_ae (hC₁.mono fun y hy ↦ by
      rwa [Real.norm_eq_abs]))
  refine ⟨?_, ⟨Metric.ball x (δ / 2), ball_mem_nhds x (half_pos hδ),
    hmul_int_ball (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩⟩⟩
  have hmaj_tend : Tendsto (fun r : ℝ ↦
      C₂ * (⨍ y in Metric.ball x r, |h₁ y - preciseRep μ h₁ x| ∂μ) +
        C₁ * (⨍ y in Metric.ball x r, |h₂ y - preciseRep μ h₂ x| ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hx₁.const_mul C₂).add (hx₂.const_mul C₁)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_tend
    (.of_forall fun _ ↦ average_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hsub_r : Metric.ball x r ⊆ s ∩ (t₁ ∩ t₂) := (ball_subset_ball hr.2.le).trans hsub
  have hr_top : μ (Metric.ball x r) ≠ ⊤ :=
    ((measure_mono (hsub_r.trans inter_subset_left)).trans_lt hs_lt).ne
  have hr_int₁ : IntegrableOn (fun y ↦ |h₁ y - preciseRep μ h₁ x|) (Metric.ball x r) μ :=
    ((ht₁_int.mono_set (hsub_r.trans (inter_subset_right.trans inter_subset_left))).sub
      (integrableOn_const hr_top)).abs
  have hr_int₂ : IntegrableOn (fun y ↦ |h₂ y - preciseRep μ h₂ x|) (Metric.ball x r) μ :=
    ((ht₂_int.mono_set (hsub_r.trans (inter_subset_right.trans inter_subset_right))).sub
      (integrableOn_const hr_top)).abs
  have hr_int_prod : IntegrableOn
      (fun y ↦ |h₁ y * h₂ y - preciseRep μ h₁ x * preciseRep μ h₂ x|) (Metric.ball x r) μ :=
    ((hmul_int_ball r hr).sub (integrableOn_const hr_top)).abs
  rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hinv_nn : 0 ≤ (μ.real (Metric.ball x r))⁻¹ := inv_nonneg.mpr measureReal_nonneg
  calc (μ.real (Metric.ball x r))⁻¹ *
        ∫ y in Metric.ball x r, |h₁ y * h₂ y - preciseRep μ h₁ x * preciseRep μ h₂ x| ∂μ
      ≤ (μ.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r,
          (C₂ * |h₁ y - preciseRep μ h₁ x| + C₁ * |h₂ y - preciseRep μ h₂ x|) ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae hr_int_prod
          ((hr_int₁.const_mul C₂).add (hr_int₂.const_mul C₁)) ?_) hinv_nn
        filter_upwards [ae_restrict_of_ae hC₁] with y hy₁
        calc |h₁ y * h₂ y - preciseRep μ h₁ x * preciseRep μ h₂ x|
            = |(h₁ y - preciseRep μ h₁ x) * preciseRep μ h₂ x +
                h₁ y * (h₂ y - preciseRep μ h₂ x)| := by ring_nf
          _ ≤ |(h₁ y - preciseRep μ h₁ x) * preciseRep μ h₂ x| +
                |h₁ y * (h₂ y - preciseRep μ h₂ x)| := abs_add_le _ _
          _ = |preciseRep μ h₂ x| * |h₁ y - preciseRep μ h₁ x| +
                |h₁ y| * |h₂ y - preciseRep μ h₂ x| := by
                rw [abs_mul, mul_comm, abs_mul]
          _ ≤ C₂ * |h₁ y - preciseRep μ h₁ x| + C₁ * |h₂ y - preciseRep μ h₂ x| :=
                add_le_add (mul_le_mul_of_nonneg_right hpr₂_le (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right hy₁ (abs_nonneg _))
    _ = C₂ * ((μ.real (Metric.ball x r))⁻¹ *
          ∫ y in Metric.ball x r, |h₁ y - preciseRep μ h₁ x| ∂μ) +
        C₁ * ((μ.real (Metric.ball x r))⁻¹ *
          ∫ y in Metric.ball x r, |h₂ y - preciseRep μ h₂ x| ∂μ) := by
        rw [integral_add (hr_int₁.const_mul C₂) (hr_int₂.const_mul C₁),
          integral_const_mul, integral_const_mul]
        ring

/-- **Product of Lebesgue points**: if `h₁` and `h₂` are locally integrable and essentially bounded,
every common Lebesgue point `x` of `h₁` and `h₂` is a Lebesgue point of `h₁ * h₂`. -/
theorem IsLebesguePoint.mul {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {h₁ h₂ : E → ℝ} {x : E} (hx₁ : IsLebesguePoint μ h₁ x) (hx₂ : IsLebesguePoint μ h₂ x)
    (hint₁ : LocallyIntegrable h₁ μ) (hint₂ : LocallyIntegrable h₂ μ)
    (hbdd₁ : ∃ C₁, ∀ᵐ y ∂μ, |h₁ y| ≤ C₁) (hbdd₂ : ∃ C₂, ∀ᵐ y ∂μ, |h₂ y| ≤ C₂) :
    IsLebesguePoint μ (h₁ * h₂) x := by
  obtain ⟨hlim, hmul_int⟩ :=
    tendsto_average_abs_mul_sub_of_isLebesguePoint hx₁ hx₂ (hint₁ x) (hint₂ x) hbdd₁ hbdd₂
  exact (isLebesguePoint_of_tendsto_average_abs_sub hmul_int hlim).2

/-- **Precise representative of a product at a common Lebesgue point**: for locally integrable
essentially bounded `h₁, h₂`, `(h₁ * h₂)^\star(x) = h₁^\star(x) * h₂^\star(x)` at every common
Lebesgue point `x`. -/
theorem preciseRep_mul_of_isLebesguePoint {μ : Measure E} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {h₁ h₂ : E → ℝ} {x : E} (hx₁ : IsLebesguePoint μ h₁ x)
    (hx₂ : IsLebesguePoint μ h₂ x) (hint₁ : LocallyIntegrable h₁ μ)
    (hint₂ : LocallyIntegrable h₂ μ) (hbdd₁ : ∃ C₁, ∀ᵐ y ∂μ, |h₁ y| ≤ C₁)
    (hbdd₂ : ∃ C₂, ∀ᵐ y ∂μ, |h₂ y| ≤ C₂) :
    preciseRep μ (h₁ * h₂) x = preciseRep μ h₁ x * preciseRep μ h₂ x := by
  obtain ⟨hlim, hmul_int⟩ :=
    tendsto_average_abs_mul_sub_of_isLebesguePoint hx₁ hx₂ (hint₁ x) (hint₂ x) hbdd₁ hbdd₂
  exact (isLebesguePoint_of_tendsto_average_abs_sub hmul_int hlim).1

/-- **Square at a Lebesgue point**: if `h` is locally integrable and essentially bounded, every
Lebesgue point `x` of `h` is a Lebesgue point of `fun y ↦ h y ^ 2`. -/
theorem IsLebesguePoint.sq {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {h : E → ℝ} {x : E} (hx : IsLebesguePoint μ h x) (hint : LocallyIntegrable h μ)
    (hbdd : ∃ C, ∀ᵐ y ∂μ, |h y| ≤ C) :
    IsLebesguePoint μ (fun y ↦ h y ^ 2) x := by
  have heq : (fun y ↦ h y ^ 2) = h * h := funext fun y ↦ pow_two (h y)
  exact heq ▸ hx.mul hx hint hint hbdd hbdd

/-- **Precise representative of a square at a Lebesgue point**: if `h` is locally integrable and
essentially bounded, then `(h^2)^\star(x) = (h^\star(x))^2` at every Lebesgue point `x` of `h`. -/
theorem preciseRep_sq_of_isLebesguePoint {μ : Measure E} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {h : E → ℝ} {x : E} (hx : IsLebesguePoint μ h x)
    (hint : LocallyIntegrable h μ) (hbdd : ∃ C, ∀ᵐ y ∂μ, |h y| ≤ C) :
    preciseRep μ (fun y ↦ h y ^ 2) x = (preciseRep μ h x) ^ 2 := by
  have heq : (fun y ↦ h y ^ 2) = h * h := funext fun y ↦ pow_two (h y)
  rw [heq, preciseRep_mul_of_isLebesguePoint hx hx hint hint hbdd hbdd, pow_two]

end PseudoMetric

section AddHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lebesgue differentiation theorem (Lebesgue points)**: on a finite-dimensional real normed
space `E` equipped with an additive Haar measure `μ`, `μ`-almost every point is an open-ball
Lebesgue point of any locally integrable function `h : E → ℝ`. -/
theorem ae_isLebesguePoint (μ : Measure E) [μ.IsAddHaarMeasure] {h : E → ℝ}
    (hh : LocallyIntegrable h μ) :
    ∀ᵐ x ∂μ, IsLebesguePoint μ h x := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub μ hh] with x hx
  have hlim : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |h y - h x| ∂μ) (𝓝[>] 0) (𝓝 0) := by
    refine hx.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp_rw [Real.norm_eq_abs]
    exact setAverage_congr (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r (ne_of_gt hr))
  exact (isLebesguePoint_of_tendsto_average_abs_sub (hh x) hlim).2

/-- **Lebesgue differentiation theorem (precise representative)**: on a finite-dimensional real
normed space `E` equipped with an additive Haar measure `μ`, the precise representative
`preciseRep μ h` agrees `μ`-almost everywhere with any locally integrable function `h : E → ℝ`. -/
theorem preciseRep_ae_eq (μ : Measure E) [μ.IsAddHaarMeasure] {h : E → ℝ}
    (hh : LocallyIntegrable h μ) :
    preciseRep μ h =ᵐ[μ] h := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub μ hh] with x hx
  have hlim : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |h y - h x| ∂μ) (𝓝[>] 0) (𝓝 0) := by
    refine hx.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp_rw [Real.norm_eq_abs]
    exact setAverage_congr (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r (ne_of_gt hr))
  exact (isLebesguePoint_of_tendsto_average_abs_sub (hh x) hlim).1

end AddHaar

end LebesguePoints

/-! ### 3. Approximate-Identity Convergence at Lebesgue Points (`thm:mt-precise-rep-kernel`) -/

section KernelConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Rescaled ball-integral identity: for `R > 0` and `N > 0`, the integral of `g (x₀ + N⁻¹ • Z)`
over `ball 0 R` equals `μ.real (ball 0 R) * ⨍ z in ball x₀ (R / N), g z ∂μ`. -/
private lemma setIntegral_ball_add_inv_smul_eq_measureReal_mul_setAverage
    (μ : Measure E) [μ.IsAddHaarMeasure] (g : E → ℝ) (x₀ : E) {R N : ℝ}
    (hR : 0 < R) (hN : 0 < N) :
    ∫ Z in Metric.ball (0 : E) R, g (x₀ + N⁻¹ • Z) ∂μ =
      μ.real (Metric.ball (0 : E) R) * ⨍ z in Metric.ball x₀ (R / N), g z ∂μ := by
  have hN_inv : 0 < N⁻¹ := inv_pos.mpr hN
  have hsmul : ∫ Z in Metric.ball (0 : E) R, g (x₀ + N⁻¹ • Z) ∂μ =
      N ^ Module.finrank ℝ E * ∫ w in N⁻¹ • Metric.ball (0 : E) R, g (x₀ + w) ∂μ := by
    rw [Measure.setIntegral_comp_smul_of_pos μ (fun w ↦ g (x₀ + w)) (Metric.ball (0 : E) R) hN_inv,
      inv_pow, inv_inv, smul_eq_mul]
  have hball_smul : N⁻¹ • Metric.ball (0 : E) R = Metric.ball (0 : E) (R / N) := by
    rw [_root_.smul_ball hN_inv.ne' (0 : E) R, smul_zero, Real.norm_of_nonneg hN_inv.le,
      inv_mul_eq_div]
  have hpre : (x₀ + ·) ⁻¹' Metric.ball x₀ (R / N) = Metric.ball (0 : E) (R / N) := by
    ext w; simp [dist_eq_norm]
  have hshift : ∫ w in Metric.ball (0 : E) (R / N), g (x₀ + w) ∂μ =
      ∫ z in Metric.ball x₀ (R / N), g z ∂μ := by
    rw [← hpre, (measurePreserving_add_left μ x₀).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft x₀).measurableEmbedding]
  have hvol_ratio : (N ^ Module.finrank ℝ E : ℝ) =
      μ.real (Metric.ball (0 : E) R) * (μ.real (Metric.ball x₀ (R / N)))⁻¹ := by
    have hpos_RN : 0 < R / N := div_pos hR hN
    have hω : 0 < μ.real (Metric.ball (0 : E) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
    rw [μ.addHaar_real_ball_of_pos 0 hR, μ.addHaar_real_ball_of_pos x₀ hpos_RN, div_pow]
    field_simp [hR.ne', hN.ne', hω.ne']
  rw [hsmul, hball_smul, hshift, hvol_ratio, mul_assoc, setAverage_eq, smul_eq_mul]

/-- **Approximate-identity convergence at Lebesgue points (rescaled variable)**: let `E` be a
finite-dimensional real normed space equipped with an additive Haar measure `μ`, let `a : E → ℝ` be
`μ`-almost everywhere strongly measurable and essentially bounded, let `x₀` be an open-ball
Lebesgue point of `a`, and let `K : E → ℝ` be `μ`-integrable and `μ`-almost everywhere nonnegative.
Then
\[
  \int_E |a(x_0 + N^{-1} Z) - a^\star(x_0)| \, K(Z) \, d\mu(Z) \longrightarrow 0
  \qquad \text{as } N \to \infty.
\] -/
theorem tendsto_integral_abs_sub_mul_kernel_of_isLebesguePoint
    (μ : Measure E) [μ.IsAddHaarMeasure] {a K : E → ℝ} {x₀ : E}
    (ha_meas : AEStronglyMeasurable a μ) (ha_bdd : ∃ C, ∀ᵐ z ∂μ, |a z| ≤ C)
    (hx₀ : IsLebesguePoint μ a x₀) (hK_int : Integrable K μ) (hK_nn : 0 ≤ᵐ[μ] K) :
    Tendsto (fun N : ℝ ↦ ∫ Z : E, |a (x₀ + N⁻¹ • Z) - preciseRep μ a x₀| * K Z ∂μ)
      atTop (𝓝 0) := by
  rcases ha_bdd with ⟨C, hC⟩
  set a₀ : ℝ := preciseRep μ a x₀
  set g : E → ℝ := fun z ↦ |a z - a₀|
  have ha₀_le : |a₀| ≤ C := abs_preciseRep_le_of_ae_le hC x₀
  have hC0 : 0 ≤ C := (abs_nonneg a₀).trans ha₀_le
  have hg_meas : AEStronglyMeasurable g μ := (ha_meas.sub aestronglyMeasurable_const).norm
  have hg_bdd : ∀ᵐ z ∂μ, |g z| ≤ 2 * C := by
    filter_upwards [hC] with z hz
    dsimp [g]
    rw [abs_abs]
    calc |a z - a₀| ≤ |a z| + |a₀| := abs_sub _ _
      _ ≤ C + C := add_le_add hz ha₀_le
      _ = 2 * C := (two_mul C).symm
  -- Step 1: Choose radius `R > 0` making the exterior tail `2 C ∫_{(ball 0 R)ᶜ} K` small,
  -- and truncation height `M > 0` making `2 C ∫_{ball 0 R} (K - min K M)` small.
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Tail vanish as k → ∞ along radii `k + 1 : ℝ`.
  have htail_tend : Tendsto (fun k : ℕ ↦ ∫ Z in (Metric.ball (0 : E) (k + 1 : ℝ))ᶜ, K Z ∂μ)
      atTop (𝓝 0) := by
    have h_empty : (⋂ k : ℕ, (Metric.ball (0 : E) (k + 1 : ℝ))ᶜ) = ∅ := by
      ext Z
      simp only [mem_iInter, mem_compl_iff, mem_ball_zero_iff, not_lt, mem_empty_iff_false,
        iff_false, not_forall, not_le]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖Z‖
      exact ⟨k, hk.trans (lt_add_one (k : ℝ))⟩
    have h_anti : Antitone (fun k : ℕ ↦ (Metric.ball (0 : E) (k + 1 : ℝ))ᶜ) := fun i j hij ↦
      compl_subset_compl.mpr (ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1))
    simpa [h_empty] using tendsto_setIntegral_of_antitone
      (fun _ ↦ measurableSet_ball.compl) h_anti ⟨0, hK_int.integrableOn⟩
  have hC_pos : 0 < 2 * C + 1 := by positivity
  obtain ⟨k₀, hk₀⟩ := (htail_tend.eventually
    (Metric.ball_mem_nhds 0 (div_pos (div_pos hε three_pos) hC_pos))).exists
  set R : ℝ := (k₀ : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hfin_ball : Fact (μ (Metric.ball (0 : E) R) < ∞) := ⟨measure_ball_lt_top⟩
  have htail_small : (2 * C) * ∫ Z in (Metric.ball (0 : E) R)ᶜ, K Z ∂μ < ε / 3 := by
    have hnn_tail : 0 ≤ ∫ Z in (Metric.ball (0 : E) R)ᶜ, K Z ∂μ :=
      integral_nonneg_of_ae (ae_restrict_of_ae hK_nn)
    have hlt : ∫ Z in (Metric.ball (0 : E) R)ᶜ, K Z ∂μ < (ε / 3) / (2 * C + 1) := by
      simpa [R, Real.dist_eq, abs_of_nonneg hnn_tail] using hk₀
    calc (2 * C) * ∫ Z in (Metric.ball (0 : E) R)ᶜ, K Z ∂μ
        ≤ (2 * C + 1) * ∫ Z in (Metric.ball (0 : E) R)ᶜ, K Z ∂μ :=
          mul_le_mul_of_nonneg_right (by linarith) hnn_tail
      _ < (2 * C + 1) * ((ε / 3) / (2 * C + 1)) :=
          mul_lt_mul_of_pos_left hlt hC_pos
      _ = ε / 3 := mul_div_cancel₀ _ hC_pos.ne'
  -- Step 2: Truncation `min K (m + 1)` on `ball 0 R` via Dominated Convergence.
  have htrunc_tend : Tendsto
      (fun m : ℕ ↦ ∫ Z in Metric.ball (0 : E) R, (K Z - min (K Z) (m + 1 : ℝ)) ∂μ)
      atTop (𝓝 0) := by
    have hlim_zero : ∫ _ in Metric.ball (0 : E) R, (0 : ℝ) ∂μ = 0 := integral_zero _ _
    rw [← hlim_zero]
    refine tendsto_integral_of_dominated_convergence (fun Z ↦ |K Z|)
      (fun m ↦ (hK_int.integrableOn.aestronglyMeasurable.sub
        (hK_int.integrableOn.aestronglyMeasurable.inf aestronglyMeasurable_const)))
      hK_int.integrableOn.abs
      (fun m ↦ (ae_restrict_of_ae hK_nn).mono fun Z hKZ ↦ ?_)
      (.of_forall fun Z ↦ ?_)
    · have hm_pos : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hsub_nn : 0 ≤ K Z - min (K Z) ((m : ℝ) + 1) := sub_nonneg.mpr (min_le_left _ _)
      have hmin_nn : 0 ≤ min (K Z) ((m : ℝ) + 1) := le_min hKZ hm_pos
      rw [Real.norm_of_nonneg hsub_nn, abs_of_nonneg hKZ]
      linarith
    · obtain ⟨m₀, hm₀⟩ := exists_nat_gt (K Z)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hle : K Z ≤ (m : ℝ) + 1 := by
        have : (m₀ : ℝ) ≤ m := Nat.cast_le.mpr hm
        linarith
      rw [min_eq_left hle, sub_self]
  obtain ⟨m₀, hm₀⟩ := (htrunc_tend.eventually
    (Metric.ball_mem_nhds 0 (div_pos (div_pos hε three_pos) hC_pos))).exists
  set M : ℝ := (m₀ : ℝ) + 1
  have htrunc_small :
      (2 * C) * ∫ Z in Metric.ball (0 : E) R, (K Z - min (K Z) M) ∂μ < ε / 3 := by
    have hnn_trunc : 0 ≤ ∫ Z in Metric.ball (0 : E) R, (K Z - min (K Z) M) ∂μ :=
      integral_nonneg fun Z ↦ sub_nonneg.mpr (min_le_left _ _)
    have hlt : ∫ Z in Metric.ball (0 : E) R, (K Z - min (K Z) M) ∂μ <
        (ε / 3) / (2 * C + 1) := by
      simpa [M, Real.dist_eq, abs_of_nonneg hnn_trunc] using hm₀
    calc (2 * C) * ∫ Z in Metric.ball (0 : E) R, (K Z - min (K Z) M) ∂μ
        ≤ (2 * C + 1) * ∫ Z in Metric.ball (0 : E) R, (K Z - min (K Z) M) ∂μ :=
          mul_le_mul_of_nonneg_right (by linarith) hnn_trunc
      _ < (2 * C + 1) * ((ε / 3) / (2 * C + 1)) :=
          mul_lt_mul_of_pos_left hlt hC_pos
      _ = ε / 3 := mul_div_cancel₀ _ hC_pos.ne'
  -- Step 3: Near bounded part tends to 0 as N → ∞ via Lebesgue point property at x₀.
  have hscale_tend : Tendsto (fun N : ℝ ↦ R / N) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop (0 : ℝ)).mono fun N hN ↦ div_pos hR_pos hN⟩
  have hnear_tend : Tendsto
      (fun N : ℝ ↦ M * (μ.real (Metric.ball (0 : E) R) * ⨍ z in Metric.ball x₀ (R / N), g z ∂μ))
      atTop (𝓝 0) := by
    simpa using ((hx₀.comp hscale_tend).const_mul (μ.real (Metric.ball (0 : E) R))).const_mul M
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hnear_tend.eventually (Iio_mem_nhds (div_pos hε three_pos))] with N hN hnear_lt
  have hN_inv_ne : N⁻¹ ≠ 0 := inv_ne_zero hN.ne'
  have hqmp : QuasiMeasurePreserving (fun Z : E ↦ x₀ + N⁻¹ • Z) μ μ :=
    μ.quasiMeasurePreserving_add_smul x₀ hN_inv_ne
  have hgN_meas : AEStronglyMeasurable (fun Z : E ↦ g (x₀ + N⁻¹ • Z)) μ :=
    hg_meas.comp_quasiMeasurePreserving hqmp
  have hgN_bdd : ∀ᵐ Z ∂μ, ‖g (x₀ + N⁻¹ • Z)‖ ≤ 2 * C := by
    filter_upwards [hqmp.ae hg_bdd] with Z hZ
    rwa [Real.norm_eq_abs]
  have hprod_int : Integrable (fun Z : E ↦ g (x₀ + N⁻¹ • Z) * K Z) μ := by
    simpa only [mul_comm] using Integrable.bdd_mul hK_int hgN_meas hgN_bdd
  have hprod_nn : 0 ≤ᵐ[μ] fun Z : E ↦ g (x₀ + N⁻¹ • Z) * K Z :=
    hK_nn.mono fun Z hKZ ↦ mul_nonneg (abs_nonneg _) hKZ
  have hint_nn : 0 ≤ ∫ Z : E, g (x₀ + N⁻¹ • Z) * K Z ∂μ := integral_nonneg_of_ae hprod_nn
  -- Split integral over `ball 0 R` and `(ball 0 R)ᶜ`.
  have hsplit : ∫ Z : E, g (x₀ + N⁻¹ • Z) * K Z ∂μ =
      (∫ Z in Metric.ball (0 : E) R, g (x₀ + N⁻¹ • Z) * K Z ∂μ) +
        ∫ Z in (Metric.ball (0 : E) R)ᶜ, g (x₀ + N⁻¹ • Z) * K Z ∂μ :=
    (integral_add_compl measurableSet_ball hprod_int).symm
  -- Estimate tail on `(ball 0 R)ᶜ`.
  have htail_N : ∫ Z in (Metric.ball (0 : E) R)ᶜ, g (x₀ + N⁻¹ • Z) * K Z ∂μ ≤
      (2 * C) * ∫ Z in (Metric.ball (0 : E) R)ᶜ, K Z ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hprod_int.integrableOn (hK_int.integrableOn.const_mul (2 * C)) ?_
    filter_upwards [ae_restrict_of_ae hgN_bdd, ae_restrict_of_ae hK_nn] with Z hZ hKZ
    have hZ' : g (x₀ + N⁻¹ • Z) ≤ 2 * C := (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])
    exact mul_le_mul_of_nonneg_right hZ' hKZ
  -- Estimate bulk on `ball 0 R` via `K = min K M + (K - min K M)`.
  have hgN_int_ball : IntegrableOn (fun Z : E ↦ g (x₀ + N⁻¹ • Z)) (Metric.ball (0 : E) R) μ :=
    Integrable.of_bound hgN_meas.restrict (2 * C) (ae_restrict_of_ae hgN_bdd)
  have hK_diff_int : IntegrableOn (fun Z : E ↦ K Z - min (K Z) M) (Metric.ball (0 : E) R) μ :=
    hK_int.integrableOn.sub (hK_int.integrableOn.inf (integrableOn_const measure_ball_lt_top.ne))
  have hbulk_N : ∫ Z in Metric.ball (0 : E) R, g (x₀ + N⁻¹ • Z) * K Z ∂μ ≤
      M * ∫ Z in Metric.ball (0 : E) R, g (x₀ + N⁻¹ • Z) ∂μ +
        (2 * C) * ∫ Z in Metric.ball (0 : E) R, (K Z - min (K Z) M) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hgN_int_ball.const_mul M) (hK_diff_int.const_mul (2 * C))]
    refine integral_mono_ae hprod_int.integrableOn
      ((hgN_int_ball.const_mul M).add (hK_diff_int.const_mul (2 * C))) ?_
    filter_upwards [ae_restrict_of_ae hgN_bdd] with Z hZ
    have hZ' : g (x₀ + N⁻¹ • Z) ≤ 2 * C := (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])
    have hgZ_nn : 0 ≤ g (x₀ + N⁻¹ • Z) := abs_nonneg _
    have hdiff_nn : 0 ≤ K Z - min (K Z) M := sub_nonneg.mpr (min_le_left _ _)
    calc g (x₀ + N⁻¹ • Z) * K Z
        = g (x₀ + N⁻¹ • Z) * min (K Z) M + g (x₀ + N⁻¹ • Z) * (K Z - min (K Z) M) := by ring
      _ ≤ M * g (x₀ + N⁻¹ • Z) + (2 * C) * (K Z - min (K Z) M) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right hZ' hdiff_nn)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) hgZ_nn
  rw [setIntegral_ball_add_inv_smul_eq_measureReal_mul_setAverage μ g x₀ hR_pos hN] at hbulk_N
  change dist (∫ Z : E, g (x₀ + N⁻¹ • Z) * K Z ∂μ) 0 < ε
  change M * (μ.real (Metric.ball (0 : E) R) * ⨍ z in Metric.ball x₀ (R / N), g z ∂μ) < ε / 3
    at hnear_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn, hsplit]
  linarith [hbulk_N, htail_N, hnear_lt, htrunc_small, htail_small]

/-- **Approximate-identity convergence at Lebesgue points (dilated kernel)**: let `E` be a
finite-dimensional real normed space (`n = Module.finrank ℝ E`) equipped with an additive Haar
measure `μ`, let `a : E → ℝ` be `μ`-almost everywhere strongly measurable and essentially bounded,
let `x₀` be an open-ball Lebesgue point of `a`, and let `K : E → ℝ` be `μ`-integrable and
`μ`-almost everywhere nonnegative. Then
\[
  \int_E |a(z) - a^\star(x_0)| \, N^n K(N(z - x_0)) \, d\mu(z) \longrightarrow 0
  \qquad \text{as } N \to \infty.
\] -/
theorem tendsto_integral_abs_sub_mul_dilate_of_isLebesguePoint
    (μ : Measure E) [μ.IsAddHaarMeasure] {a K : E → ℝ} {x₀ : E}
    (ha_meas : AEStronglyMeasurable a μ) (ha_bdd : ∃ C, ∀ᵐ z ∂μ, |a z| ≤ C)
    (hx₀ : IsLebesguePoint μ a x₀) (hK_int : Integrable K μ) (hK_nn : 0 ≤ᵐ[μ] K) :
    Tendsto (fun N : ℝ ↦
      ∫ z : E, |a z - preciseRep μ a x₀| * (N ^ Module.finrank ℝ E * K (N • (z - x₀))) ∂μ)
      atTop (𝓝 0) := by
  refine (tendsto_integral_abs_sub_mul_kernel_of_isLebesguePoint
    μ ha_meas ha_bdd hx₀ hK_int hK_nn).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  -- Change of variables: Z = N • (z - x₀), i.e., z = x₀ + N⁻¹ • Z.
  let F : E → ℝ := fun w ↦ |a (x₀ + w) - preciseRep μ a x₀| * (N ^ Module.finrank ℝ E * K (N • w))
  have h1 : (∫ Z : E, |a (x₀ + N⁻¹ • Z) - preciseRep μ a x₀| * K Z ∂μ) =
      (N ^ Module.finrank ℝ E)⁻¹ * ∫ Z : E, F (N⁻¹ • Z) ∂μ := by
    rw [← integral_const_mul]
    congr 1; ext Z
    dsimp [F]
    rw [smul_inv_smul₀ hN.ne']
    have hpow_ne : (N ^ Module.finrank ℝ E : ℝ) ≠ 0 := pow_ne_zero _ hN.ne'
    field_simp [hpow_ne]
  rw [h1, Measure.integral_comp_inv_smul_of_nonneg μ F hN.le, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero _ hN.ne')]
  have hshift : ∫ z : E, F (z + -x₀) ∂μ = ∫ z : E, F z ∂μ := by
    have hemb : MeasurableEmbedding (fun z : E ↦ z + -x₀) :=
      (MeasurableEquiv.addRight (-x₀)).measurableEmbedding
    rw [← hemb.integral_map, map_add_right_eq_self]
  refine hshift.symm.trans (congrArg (fun fn ↦ ∫ z : E, fn z ∂μ) (funext fun z ↦ ?_))
  simp [F, sub_eq_add_neg]

end KernelConvergence

/-! ### 4. Concrete Positive and Negative Witnesses on `ℝ` (`ex:mt-precise-rep-witnesses`) -/

section RealWitnesses

/-- Positive witness on `ℝ`: the precise representative of `id : ℝ → ℝ` at `0` equals `0`. -/
theorem preciseRep_id_zero_real :
    preciseRep (volume : Measure ℝ) (id : ℝ → ℝ) 0 = 0 :=
  preciseRep_of_continuousAt continuous_id.continuousAt
    (.of_forall fun _ ↦ continuous_id.aestronglyMeasurable.restrict)

/-- Positive witness on `ℝ`: `0` is an open-ball Lebesgue point of `id : ℝ → ℝ` with respect to
Lebesgue measure. -/
theorem isLebesguePoint_id_zero_real :
    IsLebesguePoint (volume : Measure ℝ) (id : ℝ → ℝ) 0 :=
  isLebesguePoint_of_continuousAt continuous_id.continuousAt
    (continuous_id.locallyIntegrable 0)

/-- At the jump discontinuity `0`, the open-ball averages of the Heaviside indicator
`(Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))` exist and equal `1 / 2`, so its precise representative
at `0` equals `1 / 2`. -/
theorem preciseRep_indicator_Ici_zero_real :
    preciseRep (volume : Measure ℝ)
      (Set.indicator (Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) 0 = 1 / 2 := by
  refine preciseRep_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : (0 : ℝ) < r := hr
  have hball : Metric.ball (0 : ℝ) r = Ioo (-r) r := by
    simpa using Real.ball_eq_Ioo 0 r
  have hinter : Metric.ball (0 : ℝ) r ∩ Ici (0 : ℝ) = Ico 0 r := by
    rw [hball]
    ext y
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun ⟨⟨_, hyr⟩, hy0⟩ ↦ ⟨hy0, hyr⟩, fun ⟨hy0, hyr⟩ ↦ ⟨⟨by linarith, hyr⟩, hy0⟩⟩
  rw [setAverage_eq, hball, Real.volume_real_Ioo, ← hball, setIntegral_indicator measurableSet_Ici,
    hinter, setIntegral_const, Real.volume_real_Ico, sub_zero, max_eq_left hr_pos.le,
    max_eq_left (by linarith : 0 ≤ r - -r), smul_eq_mul, smul_eq_mul, mul_one]
  field_simp [hr_pos.ne']
  ring

/-- Negative witness on `ℝ`: although the open-ball averages of
`(Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))` converge to `1 / 2` at `0`, `0` is **not** a Lebesgue
point of `(Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))`, because the mean absolute deviation from
`1 / 2` on `(-r, r)` is identically `1 / 2`. -/
theorem not_isLebesguePoint_indicator_Ici_zero_real :
    ¬ IsLebesguePoint (volume : Measure ℝ)
      (Set.indicator (Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) 0 := by
  rw [isLebesguePoint_iff, preciseRep_indicator_Ici_zero_real]
  intro hlim
  have hconst_half : (fun r : ℝ ↦
      ⨍ y in Metric.ball (0 : ℝ) r,
        |Set.indicator (Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) y - 1 / 2| ∂volume) =ᶠ[𝓝[>] 0]
      fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : (0 : ℝ) < r := hr
    have hball_pos : (volume : Measure ℝ) (Metric.ball (0 : ℝ) r) ≠ 0 :=
      (Metric.measure_ball_pos volume 0 hr_pos).ne'
    have hball_top : (volume : Measure ℝ) (Metric.ball (0 : ℝ) r) ≠ ⊤ := measure_ball_lt_top.ne
    have hpt : ∀ y : ℝ, |Set.indicator (Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) y - 1 / 2| = 1 / 2 := by
      intro y
      by_cases hy : y ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hy]; norm_num
      · rw [indicator_of_notMem hy]; norm_num
    simp_rw [hpt]
    exact setAverage_const hball_pos hball_top (1 / 2 : ℝ)
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have heq : (0 : ℝ) = 1 / 2 :=
    tendsto_nhds_unique (hlim.congr' hconst_half) (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  norm_num at heq

/-- `[Nontrivial]` non-vacuity and non-tautology witness on `(ℝ, volume)`: there exist locally
integrable bounded-near-`0` functions on `ℝ` for which `0` is a Lebesgue point, and bounded
functions whose open-ball averages converge at `0` yet `0` is not a Lebesgue point. -/
theorem exists_isLebesguePoint_and_not_real :
    (∃ h : ℝ → ℝ, LocallyIntegrable h volume ∧ preciseRep volume h 0 = 0 ∧
      IsLebesguePoint volume h 0) ∧
    (∃ h : ℝ → ℝ, LocallyIntegrable h volume ∧ preciseRep volume h 0 = 1 / 2 ∧
      ¬ IsLebesguePoint volume h 0) :=
  ⟨⟨id, continuous_id.locallyIntegrable, preciseRep_id_zero_real, isLebesguePoint_id_zero_real⟩,
    ⟨Set.indicator (Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)),
      (locallyIntegrable_const 1).indicator measurableSet_Ici,
      preciseRep_indicator_Ici_zero_real, not_isLebesguePoint_indicator_Ici_zero_real⟩⟩

end RealWitnesses

end PaperLib.MeasureTheory

end
