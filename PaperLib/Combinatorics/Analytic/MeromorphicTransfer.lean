module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multi-Pole Meromorphic Singularity Transfer on Complex Discs

This module develops multi-pole meromorphic singularity subtraction and Taylor-coefficient
asymptotics for complex functions having finitely many simple poles inside an open disc centered at
the origin:

1. **Simple-pole disc predicate (`Combinatorics.Analytic.HasSimplePolesOnBall`)**: characterizes a
   complex function `F : ℂ → ℂ` on `Metric.ball 0 R` (`0 < R`) that is holomorphic off a finite set
   `S : Finset ℂ` of nonzero points in `Metric.ball 0 R` and admits finite local normalized limits
   `(1 - z / ζ) * F z → c ζ` along `𝓝[≠] ζ` for each `ζ ∈ S`.
2. **Meromorphy and local polar asymptotics (`HasSimplePolesOnBall.meromorphicOn`,
   `HasSimplePolesOnBall.isEquivalent_at_pole`)**: proves that `F` is meromorphic on
   `Metric.ball 0 R` and satisfies `F ~[𝓝[≠] ζ] (fun z ↦ c ζ / (1 - z / ζ))` whenever `c ζ ≠ 0`.
3. **Principal-part subtraction
   (`HasSimplePolesOnBall.exists_differentiableOn_sub_principalParts`,
   `hasSimplePolesOnBall_div_add`, `hasSimplePolesOnBall_div`)**: subtracts
   `∑ ζ ∈ S, c ζ / (1 - z / ζ)` and removes every singularity in `S` via Riemann's removable
   singularity theorem to obtain a holomorphic remainder `G` on the full open disc
   `Metric.ball 0 R`, and constructs `HasSimplePolesOnBall` from holomorphic quotients `P / Q + g`
   with simple zeros of `Q`.
4. **Multi-pole Taylor coefficient transfer (`HasSimplePolesOnBall.isLittleO_coeff_sub_sum_inv_pow`,
   `HasSimplePolesOnBall.isLittleO_coeff_sub_sum_inv_pow_of_nhds`,
   `HasSimplePolesOnBall.tendsto_norm_coeff_sub_mul_pow`,
   `HasSimplePolesOnBall.isEquivalent_coeff_of_nhds`,
   `HasSimplePolesOnBall.isEquivalent_coeff_of_sphere`,
   `HasSimplePolesOnBall.isEquivalent_coeff_of_singleton`)**: transfers the polar expansion to an
   exponentially small remainder `a n - ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹ = o(ρ ^ (-n))` for every
   `0 < ρ < R`, and deduces asymptotic equivalence `a ~[atTop] fun n ↦ ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹`
   when all poles lie on a common circle `‖ζ‖ = r < R` and the normalized oscillatory sum is
   eventually bounded away from zero (or for a single pole `S = {ζ}`).
5. **Sharpness witnesses (`hasSimplePolesOnBall_one_sub_sq_inv`,
   `not_isEquivalent_coeff_one_sub_sq_inv`)**: demonstrates odd-index cancellation on
   `(1 - z ^ 2)⁻¹` together with failure of `~[atTop]` under an analytic perturbation when the
   oscillatory lower bound is omitted.

All results in this module hold under standard Lean axioms.

## Main declarations

* `Combinatorics.Analytic.HasSimplePolesOnBall`,
  `Combinatorics.Analytic.hasSimplePolesOnBall_def`,
  `Combinatorics.Analytic.hasSimplePolesOnBall_iff`.
* `Combinatorics.Analytic.HasSimplePolesOnBall.R_pos`,
  `Combinatorics.Analytic.HasSimplePolesOnBall.mem_ball`,
  `Combinatorics.Analytic.HasSimplePolesOnBall.ne_zero`,
  `Combinatorics.Analytic.HasSimplePolesOnBall.differentiableOn`,
  `Combinatorics.Analytic.HasSimplePolesOnBall.tendsto_one_sub_div_mul`.
* `Combinatorics.Analytic.HasSimplePolesOnBall.meromorphicOn`,
  `Combinatorics.Analytic.HasSimplePolesOnBall.isEquivalent_at_pole`.
* `Combinatorics.Analytic.HasSimplePolesOnBall.exists_differentiableOn_sub_principalParts`,
  `Combinatorics.Analytic.hasSimplePolesOnBall_div_add`,
  `Combinatorics.Analytic.hasSimplePolesOnBall_div`.
* `Combinatorics.Analytic.HasSimplePolesOnBall.isLittleO_coeff_sub_sum_inv_pow`,
  `Combinatorics.Analytic.HasSimplePolesOnBall.isLittleO_coeff_sub_sum_inv_pow_of_nhds`,
  `Combinatorics.Analytic.HasSimplePolesOnBall.tendsto_norm_coeff_sub_mul_pow`,
  `Combinatorics.Analytic.HasSimplePolesOnBall.isEquivalent_coeff_of_nhds`,
  `Combinatorics.Analytic.HasSimplePolesOnBall.isEquivalent_coeff_of_sphere`,
  `Combinatorics.Analytic.HasSimplePolesOnBall.isEquivalent_coeff_of_singleton`.
* `Combinatorics.Analytic.hasSimplePolesOnBall_one_sub_sq_inv`,
  `Combinatorics.Analytic.not_isEquivalent_coeff_one_sub_sq_inv`.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press
  (2009), Chapter IV (Theorem IV.10) and Chapter VI (Theorem VI.5).
* Philippe Flajolet and Andrew Odlyzko, "Singularity Analysis of Generating Functions",
  *SIAM Journal on Discrete Mathematics* 3 (1990), 216–240.
* Edward A. Bender, "Asymptotic Methods in Enumeration", *SIAM Review* 16 (1974), 485–515.
* Richard P. Stanley, *Enumerative Combinatorics*, Cambridge University Press (1997).
* Walter Bridges, William Craig, *On the distribution of the norm of partitions*,
  arXiv:2308.00123 (2023) (source licensed under CC0 1.0).
-/

public section

open Asymptotics Filter Set
open scoped Topology Asymptotics NNReal ENNReal

namespace Combinatorics.Analytic

/-! ### Simple-Pole Configuration on an Open Complex Disc -/

/-- A function `F : ℂ → ℂ` has at most simple poles at a finite set `S` of nonzero points in the
open disc `Metric.ball 0 R` (`0 < R`) with normalized polar coefficients `c : ℂ → ℂ` if `F` is
complex-differentiable on `Metric.ball 0 R \ S` and `(1 - z / ζ) * F z` tends to `c ζ` along the
punctured neighborhood `𝓝[≠] ζ` for every `ζ ∈ S`. -/
@[expose]
def HasSimplePolesOnBall (F : ℂ → ℂ) (S : Finset ℂ) (c : ℂ → ℂ) (R : ℝ) : Prop :=
  0 < R ∧
    (∀ ζ ∈ S, ζ ∈ Metric.ball (0 : ℂ) R ∧ ζ ≠ 0) ∧
    DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R \ (S : Set ℂ)) ∧
    ∀ ζ ∈ S, Filter.Tendsto (fun z ↦ (1 - z / ζ) * F z) (nhdsWithin ζ {ζ}ᶜ) (nhds (c ζ))

/-- Definitional unfolding of `Combinatorics.Analytic.HasSimplePolesOnBall`. -/
theorem hasSimplePolesOnBall_def (F : ℂ → ℂ) (S : Finset ℂ) (c : ℂ → ℂ) (R : ℝ) :
    HasSimplePolesOnBall F S c R =
      (0 < R ∧
        (∀ ζ ∈ S, ζ ∈ Metric.ball (0 : ℂ) R ∧ ζ ≠ 0) ∧
        DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R \ (S : Set ℂ)) ∧
        ∀ ζ ∈ S, Filter.Tendsto (fun z ↦ (1 - z / ζ) * F z) (nhdsWithin ζ {ζ}ᶜ) (nhds (c ζ))) :=
  rfl

/-- Characterization of `Combinatorics.Analytic.HasSimplePolesOnBall`. -/
@[grind =]
theorem hasSimplePolesOnBall_iff {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ} :
    HasSimplePolesOnBall F S c R ↔
      0 < R ∧
        (∀ ζ ∈ S, ζ ∈ Metric.ball (0 : ℂ) R ∧ ζ ≠ 0) ∧
        DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R \ (S : Set ℂ)) ∧
        ∀ ζ ∈ S, Filter.Tendsto (fun z ↦ (1 - z / ζ) * F z) (nhdsWithin ζ {ζ}ᶜ) (nhds (c ζ)) :=
  Iff.rfl

namespace HasSimplePolesOnBall

/-- The outer disc radius `R` is strictly positive. -/
theorem R_pos {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) : 0 < R :=
  h.1

/-- Every candidate pole `ζ ∈ S` lies strictly inside `Metric.ball 0 R`. -/
theorem mem_ball {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) {ζ : ℂ} (hζ : ζ ∈ S) : ζ ∈ Metric.ball (0 : ℂ) R :=
  (h.2.1 ζ hζ).1

/-- Every candidate pole `ζ ∈ S` is nonzero. -/
theorem ne_zero {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) {ζ : ℂ} (hζ : ζ ∈ S) : ζ ≠ 0 :=
  (h.2.1 ζ hζ).2

/-- `F` is complex-differentiable on `Metric.ball 0 R \ S`. -/
theorem differentiableOn {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) :
    DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R \ (S : Set ℂ)) :=
  h.2.2.1

/-- Along the punctured neighborhood `𝓝[≠] ζ` of `ζ ∈ S`, `(1 - z / ζ) * F z` tends to `c ζ`. -/
theorem tendsto_one_sub_div_mul {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) {ζ : ℂ} (hζ : ζ ∈ S) :
    Filter.Tendsto (fun z ↦ (1 - z / ζ) * F z) (nhdsWithin ζ {ζ}ᶜ) (nhds (c ζ)) :=
  h.2.2.2 ζ hζ

/-! ### Meromorphy, Local Polar Equivalence, and Principal-Part Subtraction -/

private lemma isOpen_ball_sdiff_finset (R : ℝ) (T : Finset ℂ) :
    IsOpen (Metric.ball (0 : ℂ) R \ (T : Set ℂ)) :=
  Metric.isOpen_ball.sdiff T.finite_toSet.isClosed

private lemma ball_sdiff_mem_nhdsWithin (S : Finset ℂ) (R : ℝ) {ζ : ℂ}
    (hζ_ball : ζ ∈ Metric.ball (0 : ℂ) R) :
    Metric.ball (0 : ℂ) R \ (S : Set ℂ) ∈ 𝓝[≠] ζ := by
  classical
  have hU_open : IsOpen (Metric.ball (0 : ℂ) R \ ((S.erase ζ : Finset ℂ) : Set ℂ)) :=
    isOpen_ball_sdiff_finset R (S.erase ζ)
  have hζU : ζ ∈ Metric.ball (0 : ℂ) R \ ((S.erase ζ : Finset ℂ) : Set ℂ) :=
    ⟨hζ_ball, by simp⟩
  refine mem_nhdsWithin.mpr ⟨Metric.ball (0 : ℂ) R \ ((S.erase ζ : Finset ℂ) : Set ℂ),
    hU_open, hζU, fun z hz ↦ ⟨hz.1.1, fun hzS ↦ ?_⟩⟩
  exact hz.1.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hz.2, hzS⟩))

private lemma punctured_ball_mem_nhdsWithin
    {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) {ζ : ℂ} (hζ : ζ ∈ S) :
    Metric.ball (0 : ℂ) R \ (S : Set ℂ) ∈ 𝓝[≠] ζ :=
  ball_sdiff_mem_nhdsWithin S R (h.mem_ball hζ)

private lemma one_sub_div_ne_zero {z ζ : ℂ} (hζ0 : ζ ≠ 0) (hz : z ≠ ζ) :
    1 - z / ζ ≠ 0 := by
  intro h0
  apply hz
  have h1 : z / ζ = 1 := (sub_eq_zero.mp h0).symm
  exact (div_eq_one_iff_eq hζ0).mp h1

/-- Any function satisfying `HasSimplePolesOnBall F S c R` is meromorphic on `Metric.ball 0 R`. -/
theorem meromorphicOn {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) :
    MeromorphicOn F (Metric.ball (0 : ℂ) R) := by
  intro z₀ hz₀
  by_cases hzS : z₀ ∈ S
  · refine ⟨2, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_⟩
    · filter_upwards [punctured_ball_mem_nhdsWithin h hzS] with z hz
      have hF : DifferentiableAt ℂ F z :=
        h.differentiableOn.differentiableAt
          ((isOpen_ball_sdiff_finset R S).mem_nhds hz)
      exact (((differentiableAt_id.sub (differentiableAt_const z₀)).pow 2).smul hF)
    · rw [continuousAt_iff_punctured_nhds]
      have hlim : Filter.Tendsto (fun z ↦ (z - z₀) * (-z₀ * ((1 - z / z₀) * F z)))
          (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) * (-z₀ * c z₀))) := by
        refine Filter.Tendsto.mul ?_ (tendsto_const_nhds.mul (h.tendsto_one_sub_div_mul hzS))
        exact (continuous_id.sub continuous_const).continuousWithinAt
      have hzero : (z₀ - z₀) * (-z₀ * c z₀) = (z₀ - z₀) ^ 2 • F z₀ := by simp
      rw [hzero] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz₀_ne : z₀ ≠ 0 := h.ne_zero hzS
      simp only [smul_eq_mul]
      calc
        (z - z₀) * (-z₀ * ((1 - z / z₀) * F z))
            = (z - z₀) * ((-z₀ * (1 - z / z₀)) * F z) := by ring
        _ = (z - z₀) * ((z - z₀) * F z) := by
            congr 2
            field_simp [hz₀_ne]
            ring
        _ = (z - z₀) ^ 2 * F z := by ring
  · have hmem : z₀ ∈ Metric.ball (0 : ℂ) R \ (S : Set ℂ) := ⟨hz₀, hzS⟩
    exact (h.differentiableOn.analyticAt
      ((isOpen_ball_sdiff_finset R S).mem_nhds hmem)).meromorphicAt

/-- At any pole `ζ ∈ S` with nonzero polar coefficient `c ζ ≠ 0`, `F` is asymptotically equivalent
along `𝓝[≠] ζ` to the local simple-pole model `z ↦ c ζ / (1 - z / ζ)`. -/
theorem isEquivalent_at_pole {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) {ζ : ℂ} (hζ : ζ ∈ S) (hc : c ζ ≠ 0) :
    F ~[nhdsWithin ζ {ζ}ᶜ] (fun z ↦ c ζ / (1 - z / ζ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim : Filter.Tendsto (fun z ↦ ((1 - z / ζ) * F z) / c ζ) (𝓝[≠] ζ) (𝓝 1) := by
    simpa [div_self hc] using (h.tendsto_one_sub_div_mul hζ).div_const (c ζ)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h1 : 1 - z / ζ ≠ 0 := one_sub_div_ne_zero (h.ne_zero hζ) hz
  simp only [Pi.div_apply]
  field_simp [h1, hc]

private lemma analyticAt_localFactor {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) {ζ : ℂ} (hζ : ζ ∈ S) :
    AnalyticAt ℂ (Function.update (fun z ↦ (1 - z / ζ) * F z) ζ (c ζ)) ζ := by
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · filter_upwards [punctured_ball_mem_nhdsWithin h hζ, self_mem_nhdsWithin] with z hz hzne
    have hF : DifferentiableAt ℂ F z :=
      h.differentiableOn.differentiableAt ((isOpen_ball_sdiff_finset R S).mem_nhds hz)
    have hd : DifferentiableAt ℂ (fun w ↦ (1 - w / ζ) * F w) z :=
      ((differentiableAt_const 1).sub (differentiableAt_id.div_const ζ)).mul hF
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hzne] with w hw
    exact Function.update_of_ne hw _ _
  · exact continuousAt_update_same.mpr (h.tendsto_one_sub_div_mul hζ)

private lemma exists_tendsto_sub_principalParts_at_pole
    {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) {ζ : ℂ} (hζ : ζ ∈ S) :
    ∃ w : ℂ, Filter.Tendsto (fun z ↦ F z - ∑ η ∈ S, c η / (1 - z / η)) (𝓝[≠] ζ) (𝓝 w) := by
  classical
  let K : ℂ → ℂ := Function.update (fun z ↦ (1 - z / ζ) * F z) ζ (c ζ)
  have hK_diff : DifferentiableAt ℂ K ζ := (analyticAt_localFactor h hζ).differentiableAt
  have hslope : Filter.Tendsto (slope K ζ) (𝓝[≠] ζ) (𝓝 (deriv K ζ)) :=
    hasDerivAt_iff_tendsto_slope.mp hK_diff.hasDerivAt
  have hmain : Filter.Tendsto (fun z ↦ F z - c ζ / (1 - z / ζ)) (𝓝[≠] ζ)
      (𝓝 (-ζ * deriv K ζ)) := by
    refine (tendsto_const_nhds.mul hslope).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hζ0 : ζ ≠ 0 := h.ne_zero hζ
    have h1 : 1 - z / ζ ≠ 0 := one_sub_div_ne_zero hζ0 hz
    have hzζ : z - ζ ≠ 0 := sub_ne_zero.mpr hz
    have hKz : K z = (1 - z / ζ) * F z := Function.update_of_ne hz _ _
    have hKζ : K ζ = c ζ := Function.update_self ζ (c ζ) (fun z ↦ (1 - z / ζ) * F z)
    rw [slope_def_field, hKz, hKζ]
    have hnum : (1 - z / ζ) * F z - c ζ = (1 - z / ζ) * (F z - c ζ / (1 - z / ζ)) := by
      rw [mul_sub, mul_div_cancel₀ _ h1]
    have hfac : -ζ * ((1 - z / ζ) / (z - ζ)) = 1 := by
      field_simp [hζ0, hzζ]
      ring
    calc
      -ζ * (((1 - z / ζ) * F z - c ζ) / (z - ζ))
          = (-ζ * ((1 - z / ζ) / (z - ζ))) * (F z - c ζ / (1 - z / ζ)) := by
              rw [hnum]
              ring
      _ = F z - c ζ / (1 - z / ζ) := by rw [hfac, one_mul]
  have hrest : Filter.Tendsto (fun z ↦ ∑ η ∈ S.erase ζ, c η / (1 - z / η)) (𝓝[≠] ζ)
      (𝓝 (∑ η ∈ S.erase ζ, c η / (1 - ζ / η))) := by
    have hsum : ∀ T : Finset ℂ, (∀ η ∈ T, η ∈ S.erase ζ) →
        Filter.Tendsto (fun z ↦ ∑ η ∈ T, c η / (1 - z / η)) (𝓝 ζ)
          (𝓝 (∑ η ∈ T, c η / (1 - ζ / η))) := by
      intro T hT
      induction T using Finset.cons_induction with
      | empty => simp
      | cons η t hη ih =>
          have hmem : η ∈ S.erase ζ := hT η (Finset.mem_cons_self η t)
          have hηS : η ∈ S := Finset.mem_of_mem_erase hmem
          have hζη : ζ ≠ η := (Finset.mem_erase.mp hmem).1.symm
          have h1 : 1 - ζ / η ≠ 0 := one_sub_div_ne_zero (h.ne_zero hηS) hζη
          have hcont : ContinuousAt (fun z : ℂ ↦ c η / (1 - z / η)) ζ :=
            continuousAt_const.div (continuousAt_const.sub (continuousAt_id.div_const η)) h1
          have ih' := ih fun x hx ↦ hT x (Finset.mem_cons_of_mem hx)
          simpa [Finset.sum_cons, Finset.sum_insert hη] using hcont.tendsto.add ih'
    exact (hsum (S.erase ζ) fun _ h ↦ h).mono_left nhdsWithin_le_nhds
  refine ⟨-ζ * deriv K ζ - ∑ η ∈ S.erase ζ, c η / (1 - ζ / η), ?_⟩
  refine (hmain.sub hrest).congr' (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only
  rw [← Finset.add_sum_erase _ _ hζ]
  ring

/-- Subtracting the finite sum of simple principal parts `∑ ζ ∈ S, c ζ / (1 - z / ζ)` from `F`
removes all singularities in `S` and extends to a function `G` that is complex-differentiable on
the entire open disc `Metric.ball 0 R`. -/
theorem exists_differentiableOn_sub_principalParts
    {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R : ℝ}
    (h : HasSimplePolesOnBall F S c R) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball (0 : ℂ) R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R \ (S : Set ℂ), G z = F z - ∑ ζ ∈ S, c ζ / (1 - z / ζ) := by
  classical
  let D : ℂ → ℂ := fun z ↦ F z - ∑ ζ ∈ S, c ζ / (1 - z / ζ)
  let L : ℂ → ℂ := fun z ↦
    if hz : z ∈ S then (exists_tendsto_sub_principalParts_at_pole h hz).choose else D z
  have hD_diff : ∀ z ∈ Metric.ball (0 : ℂ) R \ (S : Set ℂ), DifferentiableAt ℂ D z := by
    intro z hz
    have hF : DifferentiableAt ℂ F z :=
      h.differentiableOn.differentiableAt ((isOpen_ball_sdiff_finset R S).mem_nhds hz)
    refine hF.sub (DifferentiableAt.fun_sum fun ζ hζ ↦ ?_)
    have hzζ : z ≠ ζ := fun hEq ↦ hz.2 (hEq ▸ hζ)
    have h1 : 1 - z / ζ ≠ 0 := one_sub_div_ne_zero (h.ne_zero hζ) hzζ
    exact (differentiableAt_const (c ζ)).div
      ((differentiableAt_const 1).sub (differentiableAt_id.div_const ζ)) h1
  have hL_eq : ∀ z ∈ Metric.ball (0 : ℂ) R \ (S : Set ℂ), L z = D z := by
    intro z hz
    have hzS : z ∉ S := hz.2
    simp [L, hzS]
  refine ⟨L, ?_, hL_eq⟩
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hzS : z₀ ∈ S
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        ?_ ?_).differentiableAt
    · filter_upwards [punctured_ball_mem_nhdsWithin h hzS] with z hz
      refine (hD_diff z hz).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ball_sdiff_finset R S).mem_nhds hz] with w hw
      exact hL_eq w hw
    · rw [continuousAt_iff_punctured_nhds]
      have hspec : Filter.Tendsto D (𝓝[≠] z₀)
          (𝓝 (exists_tendsto_sub_principalParts_at_pole h hzS).choose) :=
        (exists_tendsto_sub_principalParts_at_pole h hzS).choose_spec
      have hLz₀ : L z₀ = (exists_tendsto_sub_principalParts_at_pole h hzS).choose := by
        simp [L, hzS]
      rw [hLz₀]
      refine hspec.congr' ?_
      filter_upwards [punctured_ball_mem_nhdsWithin h hzS] with z hz
      exact (hL_eq z hz).symm
  · have hmem : z₀ ∈ Metric.ball (0 : ℂ) R \ (S : Set ℂ) := ⟨hz₀, hzS⟩
    refine (hD_diff z₀ hmem).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ball_sdiff_finset R S).mem_nhds hmem] with w hw
    exact hL_eq w hw

/-! ### Multi-Pole Taylor Coefficient Transfer -/

private lemma hasSum_sub_principalParts_on_ball
    {F G : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R r₀ : ℝ} {a : ℕ → ℂ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hS_r₀ : ∀ ζ ∈ S, r₀ ≤ ‖ζ‖)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) r₀, HasSum (fun n : ℕ ↦ a n * z ^ n) (F z))
    (hG_eq : ∀ z ∈ Metric.ball (0 : ℂ) R \ (S : Set ℂ), G z = F z - ∑ ζ ∈ S, c ζ / (1 - z / ζ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r₀) :
    HasSum (fun n : ℕ ↦ (a n - ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) * z ^ n) (G z) := by
  have hz_norm : ‖z‖ < r₀ := by simpa using hz
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    exact hz_norm.trans_le hr₀R
  have hz_notMem : z ∉ (S : Set ℂ) := by
    intro hzS
    exact (hz_norm.trans_le (hS_r₀ z hzS)).ne rfl
  have hpole : ∀ ζ ∈ S, HasSum (fun n : ℕ ↦ (c ζ * (ζ ^ n)⁻¹) * z ^ n) (c ζ / (1 - z / ζ)) := by
    intro ζ hζ
    have hζ_pos : 0 < ‖ζ‖ := hr₀.trans_le (hS_r₀ ζ hζ)
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp hζ_pos.ne'
    have hlt : ‖z / ζ‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one hζ_pos).mpr (hz_norm.trans_le (hS_r₀ ζ hζ))
    have hgeom : HasSum (fun n : ℕ ↦ c ζ * (z / ζ) ^ n) (c ζ * (1 - z / ζ)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one hlt).mul_left (c ζ)
    rw [← div_eq_mul_inv] at hgeom
    refine hgeom.congr_fun fun n ↦ ?_
    rw [div_pow, div_eq_mul_inv]
    ring
  have hsum_poles : HasSum (fun n : ℕ ↦ (∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) * z ^ n)
      (∑ ζ ∈ S, c ζ / (1 - z / ζ)) := by
    simpa [Finset.sum_mul] using hasSum_sum hpole
  have hsub := (ha z hz).sub hsum_poles
  rw [← hG_eq z ⟨hzR, hz_notMem⟩] at hsub
  exact hsub.congr_fun fun n ↦ by ring

private lemma summable_remainder_coeff_mul_pow
    {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R r₀ ρ : ℝ} {a : ℕ → ℂ}
    (h : HasSimplePolesOnBall F S c R) (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hS_r₀ : ∀ ζ ∈ S, r₀ ≤ ‖ζ‖)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) r₀, HasSum (fun n : ℕ ↦ a n * z ^ n) (F z))
    (hρ0 : 0 < ρ) (hρR : ρ < R) :
    Summable (fun n : ℕ ↦ (a n - ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) * (ρ : ℂ) ^ n) := by
  obtain ⟨G, hG_diff, hG_eq⟩ := h.exists_differentiableOn_sub_principalParts
  let g : ℕ → ℂ := fun n ↦ a n - ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹
  have hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) r₀, HasSum (fun n : ℕ ↦ g n * z ^ n) (G z) :=
    fun z hz ↦ hasSum_sub_principalParts_on_ball hr₀ hr₀R hS_r₀ ha hG_eq hz
  let r₁ : ℝ≥0 := ⟨r₀ / 2, by positivity⟩
  have hr₁_pos : (0 : ℝ) < r₁ := by change 0 < r₀ / 2; linarith
  have hr₁_lt : (r₁ : ℝ) < r₀ := by change r₀ / 2 < r₀; linarith
  have hr₁_rad : (r₁ : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ g).radius := by
    have hz₁ : ((r₁ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      simp [Complex.norm_real, hr₁_lt]
    have htend : Filter.Tendsto (fun n : ℕ ↦ ‖g n‖ * (r₁ : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ ‖g n * ((r₁ : ℝ) : ℂ) ^ n‖) Filter.atTop (𝓝 0) := by
        have ht := (continuous_norm.tendsto 0).comp (hg_sum _ hz₁).summable.tendsto_atTop_zero
        simpa [Function.comp_def] using ht
      refine h0.congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr₁_pos.le]
    refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
    refine htend.congr fun n ↦ ?_
    simp
  have hG_ofScalars : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ g) 0 r₁ := by
    refine ⟨hr₁_rad, ENNReal.coe_pos.mpr (by exact_mod_cast hr₁_pos), fun {y} hy ↦ ?_⟩
    have hy_ball : y ∈ Metric.ball (0 : ℂ) r₀ := by
      have hy_lt : ‖y‖ < (r₁ : ℝ) := by
        simpa [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] using hy
      simp [Metric.mem_ball, dist_zero_right, hy_lt.trans hr₁_lt]
    have hs := hg_sum y hy_ball
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
  let ρ₁ : ℝ := (ρ + R) / 2
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ_lt_ρ₁ : ρ < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁_lt_R : ρ₁ < R := by dsimp [ρ₁]; linarith
  let ρ₁_nn : ℝ≥0 := ⟨ρ₁, hρ₁_pos.le⟩
  have hρ₁_nn_pos : 0 < ρ₁_nn := by exact_mod_cast hρ₁_pos
  have hG_cauchy : HasFPowerSeriesOnBall G (cauchyPowerSeries G 0 ρ₁_nn) 0 ρ₁_nn :=
    (hG_diff.mono (Metric.closedBall_subset_ball hρ₁_lt_R)).hasFPowerSeriesOnBall hρ₁_nn_pos
  have hp_eq : FormalMultilinearSeries.ofScalars ℂ g = cauchyPowerSeries G 0 ρ₁_nn :=
    hG_ofScalars.hasFPowerSeriesAt.eq_formalMultilinearSeries hG_cauchy.hasFPowerSeriesAt
  rw [← hp_eq] at hG_cauchy
  have hρ_eball : (ρ : ℂ) ∈ Metric.eball (0 : ℂ) ρ₁_nn := by
    have hnorm : ‖(ρ : ℂ)‖ < (ρ₁_nn : ℝ) := by
      rw [Complex.norm_of_nonneg hρ0.le]
      exact hρ_lt_ρ₁
    simpa [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] using hnorm
  have hsum_ρ := hG_cauchy.hasSum hρ_eball
  have hsum_ρ' : HasSum (fun n : ℕ ↦ (a n - ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) * (ρ : ℂ) ^ n) (G ρ) := by
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, g, mul_comm]
      using hsum_ρ
  exact hsum_ρ'.summable

/-- If `F` has at most simple poles on `Metric.ball 0 R` at `S` with polar coefficients `c`, every
pole satisfies `r₀ ≤ ‖ζ‖`, and `∑ a n * z ^ n` converges to `F z` on `Metric.ball 0 r₀`, then for
every `0 < ρ < R` the remainder after subtracting `∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹` is `o(ρ ^ (-n))` as
`n → ∞`. -/
theorem isLittleO_coeff_sub_sum_inv_pow
    {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R r₀ ρ : ℝ} {a : ℕ → ℂ}
    (h : HasSimplePolesOnBall F S c R) (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hS_r₀ : ∀ ζ ∈ S, r₀ ≤ ‖ζ‖)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) r₀, HasSum (fun n : ℕ ↦ a n * z ^ n) (F z))
    (hρ0 : 0 < ρ) (hρR : ρ < R) :
    (fun n : ℕ ↦ a n - ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) =o[Filter.atTop]
      (fun n : ℕ ↦ ((ρ : ℂ) ^ n)⁻¹) := by
  have hs := summable_remainder_coeff_mul_pow h hr₀ hr₀R hS_r₀ ha hρ0 hρR
  refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_
  · refine Filter.Eventually.of_forall fun n hn ↦ ?_
    have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    exact absurd hn (inv_ne_zero (pow_ne_zero n hρ_ne))
  · refine hs.tendsto_atTop_zero.congr fun n ↦ ?_
    rw [div_inv_eq_mul]

/-- Real-norm form of multi-pole Taylor coefficient transfer: for every `0 < ρ < R`,
`‖a n - ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹‖ * ρ ^ n → 0` as `n → ∞`. -/
theorem tendsto_norm_coeff_sub_mul_pow
    {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R r₀ ρ : ℝ} {a : ℕ → ℂ}
    (h : HasSimplePolesOnBall F S c R) (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hS_r₀ : ∀ ζ ∈ S, r₀ ≤ ‖ζ‖)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) r₀, HasSum (fun n : ℕ ↦ a n * z ^ n) (F z))
    (hρ0 : 0 < ρ) (hρR : ρ < R) :
    Filter.Tendsto (fun n : ℕ ↦ ‖a n - ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹‖ * ρ ^ n)
      Filter.atTop (nhds 0) := by
  have hs := summable_remainder_coeff_mul_pow h hr₀ hr₀R hS_r₀ ha hρ0 hρR
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖(a n - ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) * (ρ : ℂ) ^ n‖)
      Filter.atTop (nhds 0) := by
    have h0 := (continuous_norm.tendsto 0).comp hs.tendsto_atTop_zero
    simpa [Function.comp_def] using h0
  refine htend.congr fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hρ0.le]

/-- Neighborhood-convergence form of `isLittleO_coeff_sub_sum_inv_pow`: if
`∑ a n * z ^ n` converges to `F z` on some neighborhood of `0`, then for every `0 < ρ < R`
the remainder after subtracting `∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹` is `o(ρ ^ (-n))` as `n → ∞`. -/
theorem isLittleO_coeff_sub_sum_inv_pow_of_nhds
    {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R ρ : ℝ} {a : ℕ → ℂ}
    (h : HasSimplePolesOnBall F S c R)
    (ha : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ a n * z ^ n) (F z))
    (hρ0 : 0 < ρ) (hρR : ρ < R) :
    (fun n : ℕ ↦ a n - ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) =o[Filter.atTop]
      (fun n : ℕ ↦ ((ρ : ℂ) ^ n)⁻¹) := by
  obtain ⟨r₁, hr₁_pos, hr₁_sum⟩ := Metric.eventually_nhds_iff.mp ha
  by_cases hS : S.Nonempty
  · let m : ℝ := S.inf' hS (fun ζ ↦ ‖ζ‖)
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff hS).mpr fun ζ hζ ↦ norm_pos_iff.mpr (h.ne_zero hζ)
    let r₀ : ℝ := min r₁ (min R m)
    have hr₀ : 0 < r₀ := lt_min hr₁_pos (lt_min h.R_pos hm_pos)
    have hr₀R : r₀ ≤ R := (min_le_right _ _).trans (min_le_left _ _)
    have hS_r₀ : ∀ ζ ∈ S, r₀ ≤ ‖ζ‖ := fun ζ hζ ↦
      (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ hζ))
    have ha_ball : ∀ z ∈ Metric.ball (0 : ℂ) r₀, HasSum (fun n : ℕ ↦ a n * z ^ n) (F z) :=
      fun z hz ↦ hr₁_sum (by simpa [Metric.mem_ball] using
        (by simpa [Metric.mem_ball] using hz : dist z 0 < r₀).trans_le (min_le_left _ _))
    exact h.isLittleO_coeff_sub_sum_inv_pow hr₀ hr₀R hS_r₀ ha_ball hρ0 hρR
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    let r₀ : ℝ := min r₁ R
    have hr₀ : 0 < r₀ := lt_min hr₁_pos h.R_pos
    have hr₀R : r₀ ≤ R := min_le_right _ _
    have ha_ball : ∀ z ∈ Metric.ball (0 : ℂ) r₀, HasSum (fun n : ℕ ↦ a n * z ^ n) (F z) :=
      fun z hz ↦ hr₁_sum (by simpa [Metric.mem_ball] using
        (by simpa [Metric.mem_ball] using hz : dist z 0 < r₀).trans_le (min_le_left _ _))
    exact h.isLittleO_coeff_sub_sum_inv_pow hr₀ hr₀R (fun _ hζ ↦ by simp at hζ) ha_ball hρ0 hρR

/-- Neighborhood-convergence form of `isEquivalent_coeff_of_sphere`: if `0 < r < R`,
`∑ a n * z ^ n` converges to `F z` near `0`, and the normalized oscillatory prefactor
`∑ ζ ∈ S, c ζ * ((ζ / r) ^ n)⁻¹` is eventually bounded below in norm by some `δ > 0`, then the
Taylor coefficients satisfy `a ~[atTop] fun n ↦ ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹`. -/
theorem isEquivalent_coeff_of_nhds
    {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R r : ℝ} {a : ℕ → ℂ}
    (h : HasSimplePolesOnBall F S c R) (hr0 : 0 < r) (hrR : r < R)
    (ha : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ a n * z ^ n) (F z))
    (hδ : ∃ δ > 0, ∀ᶠ n in Filter.atTop, δ ≤ ‖∑ ζ ∈ S, c ζ * ((ζ / (r : ℂ)) ^ n)⁻¹‖) :
    a ~[Filter.atTop] (fun n : ℕ ↦ ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) := by
  obtain ⟨δ, hδ0, hδ_ev⟩ := hδ
  have ho := h.isLittleO_coeff_sub_sum_inv_pow_of_nhds ha hr0 hrR
  have hbigO : (fun n : ℕ ↦ ((r : ℂ) ^ n)⁻¹) =O[Filter.atTop]
      (fun n : ℕ ↦ ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) := by
    refine Asymptotics.IsBigO.of_bound δ⁻¹ ?_
    filter_upwards [hδ_ev] with n hn
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hscale : (∑ ζ ∈ S, c ζ * ((ζ / (r : ℂ)) ^ n)⁻¹) =
        (∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) * (r : ℂ) ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      rw [div_pow, inv_div, div_eq_mul_inv]
      ring
    rw [hscale, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le] at hn
    have hpow_pos : 0 < r ^ n := pow_pos hr0 n
    rw [norm_inv, norm_pow, Complex.norm_of_nonneg hr0.le]
    rw [inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div, div_le_div_iff₀ hpow_pos hδ0]
    linarith
  exact Asymptotics.IsLittleO.isEquivalent (ho.trans_isBigO hbigO)

/-- When all simple poles `ζ ∈ S` lie on a common circle `‖ζ‖ = r < R` and the normalized
oscillatory prefactor `∑ ζ ∈ S, c ζ * ((ζ / r) ^ n)⁻¹` is eventually bounded below in norm by some
`δ > 0`, the Taylor coefficients satisfy `a ~[atTop] fun n ↦ ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹`. -/
theorem isEquivalent_coeff_of_sphere
    {F : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} {R r : ℝ} {a : ℕ → ℂ}
    (h : HasSimplePolesOnBall F S c R) (hr0 : 0 < r) (hrR : r < R)
    (hS_sph : ∀ ζ ∈ S, ‖ζ‖ = r)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ a n * z ^ n) (F z))
    (hδ : ∃ δ > 0, ∀ᶠ n in Filter.atTop, δ ≤ ‖∑ ζ ∈ S, c ζ * ((ζ / (r : ℂ)) ^ n)⁻¹‖) :
    a ~[Filter.atTop] (fun n : ℕ ↦ ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) := by
  let _ := hS_sph
  exact h.isEquivalent_coeff_of_nhds hr0 hrR
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr0) ha) hδ

/-- Single-pole asymptotic coefficient transfer: if `F` has at most simple poles on
`Metric.ball 0 R` at `{ζ}` with nonzero polar weight `c ζ ≠ 0` and `∑ a n * z ^ n` converges to
`F z` on some neighborhood of `0`, then `a ~[atTop] fun n ↦ c ζ * (ζ ^ n)⁻¹`. -/
theorem isEquivalent_coeff_of_singleton
    {F : ℂ → ℂ} {ζ : ℂ} {c : ℂ → ℂ} {R : ℝ} {a : ℕ → ℂ}
    (h : HasSimplePolesOnBall F {ζ} c R) (hc : c ζ ≠ 0)
    (ha : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ a n * z ^ n) (F z)) :
    a ~[Filter.atTop] (fun n : ℕ ↦ c ζ * (ζ ^ n)⁻¹) := by
  have hζ_mem : ζ ∈ ({ζ} : Finset ℂ) := Finset.mem_singleton_self ζ
  have hr0 : 0 < ‖ζ‖ := norm_pos_iff.mpr (h.ne_zero hζ_mem)
  have hrR : ‖ζ‖ < R := by simpa using h.mem_ball hζ_mem
  have hδ : ∃ δ > 0, ∀ᶠ n in Filter.atTop,
      δ ≤ ‖∑ η ∈ ({ζ} : Finset ℂ), c η * ((η / (‖ζ‖ : ℂ)) ^ n)⁻¹‖ := by
    refine ⟨‖c ζ‖, norm_pos_iff.mpr hc, Filter.Eventually.of_forall fun n ↦ ?_⟩
    have hunit : ‖ζ / (‖ζ‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_self hr0.ne']
    rw [Finset.sum_singleton, norm_mul, norm_inv, norm_pow, hunit, one_pow, inv_one, mul_one]
  simpa using h.isEquivalent_coeff_of_nhds hr0 hrR ha hδ

end HasSimplePolesOnBall

/-- If `P`, `Q`, and `g` are holomorphic on `Metric.ball 0 R` (`0 < R`), every `ζ ∈ S` is a
nonzero simple zero of `Q` in `Metric.ball 0 R`, and every zero of `Q` in `Metric.ball 0 R` lies
in `S`, then `fun z ↦ P z / Q z + g z` has at most simple poles on `Metric.ball 0 R` at `S` with
normalized polar weights `fun ζ ↦ -P ζ / (ζ * deriv Q ζ)`. -/
theorem hasSimplePolesOnBall_div_add {P Q g : ℂ → ℂ} {S : Finset ℂ} {R : ℝ}
    (hR : 0 < R)
    (hP : DifferentiableOn ℂ P (Metric.ball 0 R))
    (hQ : DifferentiableOn ℂ Q (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hS : ∀ ζ ∈ S, ζ ∈ Metric.ball (0 : ℂ) R ∧ ζ ≠ 0 ∧ Q ζ = 0 ∧ deriv Q ζ ≠ 0)
    (hzeros : ∀ z ∈ Metric.ball (0 : ℂ) R, Q z = 0 → z ∈ S) :
    HasSimplePolesOnBall (fun z ↦ P z / Q z + g z) S (fun ζ ↦ -P ζ / (ζ * deriv Q ζ)) R := by
  refine ⟨hR, fun ζ hζ ↦ ⟨(hS ζ hζ).1, (hS ζ hζ).2.1⟩, ?_, ?_⟩
  · refine ((hP.mono sdiff_subset).div (hQ.mono sdiff_subset) fun z hz ↦ ?_).add
      (hg.mono sdiff_subset)
    exact fun hQz ↦ hz.2 (hzeros z hz.1 hQz)
  · intro ζ hζ
    obtain ⟨hζ_ball, hζ0, hQζ, hQ'ζ⟩ := hS ζ hζ
    have hP_cont : ContinuousAt P ζ :=
      (hP.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)).continuousAt
    have hg_cont : ContinuousAt g ζ :=
      (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)).continuousAt
    have hQ_diff : DifferentiableAt ℂ Q ζ :=
      hQ.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)
    have hQ_slope : Filter.Tendsto (fun z ↦ Q z / (z - ζ)) (𝓝[≠] ζ) (𝓝 (deriv Q ζ)) := by
      have hsl := hasDerivAt_iff_tendsto_slope.mp hQ_diff.hasDerivAt
      refine hsl.congr' (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [slope_def_field, hQζ]
    have hratio : Filter.Tendsto (fun z ↦ -(P z / (ζ * (Q z / (z - ζ)))))
        (𝓝[≠] ζ) (𝓝 (-P ζ / (ζ * deriv Q ζ))) := by
      have hden : Filter.Tendsto (fun z ↦ ζ * (Q z / (z - ζ)))
          (𝓝[≠] ζ) (𝓝 (ζ * deriv Q ζ)) :=
        tendsto_const_nhds.mul hQ_slope
      have hdiv := (Filter.Tendsto.div hP_cont.continuousWithinAt hden
        (mul_ne_zero hζ0 hQ'ζ)).neg
      simpa [neg_div] using hdiv
    have hg_term : Filter.Tendsto (fun z ↦ (1 - z / ζ) * g z) (𝓝[≠] ζ) (𝓝 0) := by
      have h1 : ContinuousAt (fun z ↦ 1 - z / ζ) ζ :=
        continuousAt_const.sub (continuousAt_id.div_const ζ)
      have hmul : Filter.Tendsto (fun z ↦ (1 - z / ζ) * g z) (𝓝[≠] ζ)
          (𝓝 ((1 - ζ / ζ) * g ζ)) := (h1.mul hg_cont).continuousWithinAt
      simpa [div_self hζ0] using hmul
    have hsum := hratio.add hg_term
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [HasSimplePolesOnBall.ball_sdiff_mem_nhdsWithin S R hζ_ball,
      self_mem_nhdsWithin] with z hz hzne
    have hQz : Q z ≠ 0 := fun h0 ↦ hz.2 (hzeros z hz.1 h0)
    have hzz : z - ζ ≠ 0 := sub_ne_zero.mpr hzne
    field_simp [hζ0, hQz, hzz]
    ring

/-- Quotient specialization (`g = 0`) of `hasSimplePolesOnBall_div_add`: if `P` and `Q` are
holomorphic on `Metric.ball 0 R` (`0 < R`), every `ζ ∈ S` is a nonzero simple zero of `Q` in
`Metric.ball 0 R`, and every zero of `Q` in `Metric.ball 0 R` lies in `S`, then `fun z ↦ P z / Q z`
has at most simple poles on `Metric.ball 0 R` at `S` with normalized polar weights
`fun ζ ↦ -P ζ / (ζ * deriv Q ζ)`. -/
theorem hasSimplePolesOnBall_div {P Q : ℂ → ℂ} {S : Finset ℂ} {R : ℝ}
    (hR : 0 < R)
    (hP : DifferentiableOn ℂ P (Metric.ball 0 R))
    (hQ : DifferentiableOn ℂ Q (Metric.ball 0 R))
    (hS : ∀ ζ ∈ S, ζ ∈ Metric.ball (0 : ℂ) R ∧ ζ ≠ 0 ∧ Q ζ = 0 ∧ deriv Q ζ ≠ 0)
    (hzeros : ∀ z ∈ Metric.ball (0 : ℂ) R, Q z = 0 → z ∈ S) :
    HasSimplePolesOnBall (fun z ↦ P z / Q z) S (fun ζ ↦ -P ζ / (ζ * deriv Q ζ)) R := by
  simpa using hasSimplePolesOnBall_div_add hR hP hQ (differentiableOn_const 0) hS hzeros

/-! ### Two-Pole Non-Vacuity and Oscillatory Cancellation Witnesses -/

private lemma hasSimplePolesOnBall_linear_two_poles (α β : ℂ) :
    HasSimplePolesOnBall (fun z : ℂ ↦ α / (1 - z) + β / (1 + z))
      ({1, -1} : Finset ℂ) (fun z ↦ if z = 1 then α else β) 2 := by
  have h1_ne_neg1 : (1 : ℂ) ≠ -1 := by norm_num
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro ζ hζ
    rcases Finset.mem_insert.mp hζ with rfl | hζ'
    · exact ⟨by simp, one_ne_zero⟩
    · rw [Finset.mem_singleton.mp hζ']
      exact ⟨by simp, neg_ne_zero.mpr one_ne_zero⟩
  · intro z hz
    have hz1 : 1 - z ≠ 0 := by
      intro h0
      have hz_eq : z = 1 := (sub_eq_zero.mp h0).symm
      exact hz.2 (by simp [hz_eq])
    have hz2 : 1 + z ≠ 0 := by
      intro h0
      have hz_eq : z = -1 := eq_neg_of_add_eq_zero_right h0
      exact hz.2 (by simp [hz_eq])
    exact (((differentiableAt_const α).div
        ((differentiableAt_const 1).sub differentiableAt_id) hz1).add
      ((differentiableAt_const β).div
        ((differentiableAt_const 1).add differentiableAt_id) hz2)).differentiableWithinAt
  · intro ζ hζ
    rcases Finset.mem_insert.mp hζ with rfl | hζ'
    · simp only [↓reduceIte]
      have hlim : Filter.Tendsto (fun z : ℂ ↦ α + (1 - z) * (β / (1 + z)))
          (𝓝[≠] (1 : ℂ)) (𝓝 (α + (1 - 1) * (β / (1 + 1)))) := by
        have hcont : ContinuousAt (fun z : ℂ ↦ α + (1 - z) * (β / (1 + z))) 1 :=
          continuousAt_const.add ((continuousAt_const.sub continuousAt_id).mul
            (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)))
        exact hcont.continuousWithinAt
      simp only [sub_self, zero_mul, add_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      rw [div_one]
      field_simp [hz1]
    · rw [Finset.mem_singleton.mp hζ']
      simp only [h1_ne_neg1.symm, ↓reduceIte]
      have hlim : Filter.Tendsto (fun z : ℂ ↦ (1 + z) * (α / (1 - z)) + β)
          (𝓝[≠] (-1 : ℂ)) (𝓝 ((1 + (-1)) * (α / (1 - (-1))) + β)) := by
        have hcont : ContinuousAt (fun z : ℂ ↦ (1 + z) * (α / (1 - z)) + β) (-1) :=
          ((continuousAt_const.add continuousAt_id).mul
            (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num))).add
            continuousAt_const
        exact hcont.continuousWithinAt
      simp only [add_neg_cancel, zero_mul, zero_add] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz2 : 1 + z ≠ 0 := by
        intro h0
        exact hz (eq_neg_of_add_eq_zero_right h0)
      have hdiv : 1 - z / (-1 : ℂ) = 1 + z := by ring
      rw [hdiv]
      field_simp [hz2]

private lemma hasSum_linear_two_poles (α β : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (α + β * (-1 : ℂ) ^ n) * z ^ n) (α / (1 - z) + β / (1 + z)) := by
  have hnorm : ‖z‖ < 1 := by simpa using hz
  have h1 : HasSum (fun n : ℕ ↦ α * z ^ n) (α / (1 - z)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hnorm).mul_left α
  have h2 : HasSum (fun n : ℕ ↦ β * (-z) ^ n) (β / (1 + z)) := by
    have hnorm_neg : ‖-z‖ < 1 := by simpa using hnorm
    simpa [sub_neg_eq_add, div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hnorm_neg).mul_left β
  refine (h1.add h2).congr_fun fun n ↦ ?_
  rw [neg_eq_neg_one_mul z, mul_pow]
  ring

private theorem exists_hasSimplePolesOnBall_two_poles_witness :
    ∃ (F : ℂ → ℂ) (S : Finset ℂ) (c : ℂ → ℂ) (a : ℕ → ℂ) (r R : ℝ),
      S = {1, -1} ∧
      HasSimplePolesOnBall F S c R ∧
      0 < r ∧ r < R ∧
      (∀ ζ ∈ S, ‖ζ‖ = r) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ a n * z ^ n) (F z)) ∧
      (∃ δ > 0, ∀ᶠ n in Filter.atTop, δ ≤ ‖∑ ζ ∈ S, c ζ * ((ζ / (r : ℂ)) ^ n)⁻¹‖) ∧
      (a ~[Filter.atTop] fun n : ℕ ↦ ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹) := by
  let F : ℂ → ℂ := fun z ↦ 1 / (1 - z) + 2 / (1 + z)
  let S : Finset ℂ := {1, -1}
  let c : ℂ → ℂ := fun z ↦ if z = 1 then 1 else 2
  let a : ℕ → ℂ := fun n ↦ 1 + 2 * (-1 : ℂ) ^ n
  have h1_ne : (1 : ℂ) ≠ -1 := by norm_num
  have hF : HasSimplePolesOnBall F S c 2 := hasSimplePolesOnBall_linear_two_poles 1 2
  have hsph : ∀ ζ ∈ S, ‖ζ‖ = (1 : ℝ) := by
    intro ζ hζ
    rcases Finset.mem_insert.mp hζ with rfl | hζ'
    · simp
    · rw [Finset.mem_singleton.mp hζ']
      simp
  have ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (F z) :=
    fun z hz ↦ hasSum_linear_two_poles 1 2 hz
  have hδ : ∃ δ > 0, ∀ᶠ n in Filter.atTop, δ ≤ ‖∑ ζ ∈ S, c ζ * ((ζ / ((1 : ℝ) : ℂ)) ^ n)⁻¹‖ := by
    refine ⟨1, zero_lt_one, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [Finset.sum_pair h1_ne]
    simp only [c, ↓reduceIte, h1_ne.symm, Complex.ofReal_one, div_one, one_pow, inv_one, mul_one]
    rcases n.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hpow : (-1 : ℂ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      have hinv : ((-1 : ℂ) ^ (k + k))⁻¹ = 1 := by rw [hpow, inv_one]
      rw [hinv]
      norm_num
    · have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      have hinv : ((-1 : ℂ) ^ (2 * k + 1))⁻¹ = -1 := by rw [hpow, inv_neg, inv_one]
      rw [hinv]
      norm_num
  refine ⟨F, S, c, a, 1, 2, rfl, hF, zero_lt_one, by norm_num, hsph, ha, hδ, ?_⟩
  exact hF.isEquivalent_coeff_of_sphere zero_lt_one (by norm_num) hsph ha hδ

/-- For `(1 - z ^ 2)⁻¹ = (1 / 2) / (1 - z) + (1 / 2) / (1 + z)`, `HasSimplePolesOnBall` holds on
`Metric.ball 0 2` with `S = {1, -1}` and constant polar weight `1 / 2`, while both the Taylor
coefficients and the polar main term vanish identically along odd indices `2 * m + 1`. -/
theorem hasSimplePolesOnBall_one_sub_sq_inv :
    HasSimplePolesOnBall (fun z : ℂ ↦ (1 - z ^ 2)⁻¹) ({1, -1} : Finset ℂ) (fun _ ↦ 1 / 2) 2 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ ((1 + (-1 : ℂ) ^ n) / 2) * z ^ n) ((1 - z ^ 2)⁻¹)) ∧
      ∀ m : ℕ, ∑ ζ ∈ ({1, -1} : Finset ℂ), (1 / 2 : ℂ) * (ζ ^ (2 * m + 1))⁻¹ = 0 := by
  have h1_ne : (1 : ℂ) ≠ -1 := by norm_num
  have hbase := hasSimplePolesOnBall_linear_two_poles (1 / 2) (1 / 2)
  have hfun_eq : ∀ z ∈ Metric.ball (0 : ℂ) 2 \ (({1, -1} : Finset ℂ) : Set ℂ),
      (1 / 2 : ℂ) / (1 - z) + (1 / 2 : ℂ) / (1 + z) = (1 - z ^ 2)⁻¹ := by
    intro z hz
    have hz1 : 1 - z ≠ 0 := by
      intro h0
      have hz_eq : z = 1 := (sub_eq_zero.mp h0).symm
      exact hz.2 (by simp [hz_eq])
    have hz2 : 1 + z ≠ 0 := by
      intro h0
      have hz_eq : z = -1 := eq_neg_of_add_eq_zero_right h0
      exact hz.2 (by simp [hz_eq])
    have hzsq : 1 - z ^ 2 ≠ 0 := by
      have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
      rw [hfac]
      exact mul_ne_zero hz1 hz2
    field_simp [hz1, hz2, hzsq]
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hbase.R_pos, fun ζ hζ ↦ ⟨hbase.mem_ball hζ, hbase.ne_zero hζ⟩,
      hbase.differentiableOn.congr (fun z hz ↦ (hfun_eq z hz).symm), fun ζ hζ ↦ ?_⟩
    have ht := hbase.tendsto_one_sub_div_mul hζ
    simp only [ite_self] at ht
    refine ht.congr' ?_
    filter_upwards [HasSimplePolesOnBall.punctured_ball_mem_nhdsWithin hbase hζ] with z hz
    rw [hfun_eq z hz]
  · intro z hz
    have hz_norm : ‖z‖ < 1 := by simpa using hz
    have hz2 : z ∈ Metric.ball (0 : ℂ) 2 \ (({1, -1} : Finset ℂ) : Set ℂ) := by
      refine ⟨by simp [Metric.mem_ball, dist_zero_right]; linarith, fun hzS ↦ ?_⟩
      rcases Finset.mem_insert.mp hzS with rfl | hζ'
      · norm_num at hz_norm
      · rw [Finset.mem_singleton.mp hζ'] at hz_norm
        norm_num at hz_norm
    rw [← hfun_eq z hz2]
    refine (hasSum_linear_two_poles (1 / 2) (1 / 2) hz).congr_fun fun n ↦ ?_
    ring
  · intro m
    rw [Finset.sum_pair h1_ne]
    have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    simp [hpow]

/-- Perturbing `(1 - z ^ 2)⁻¹` by the function `(1 - z / 3)⁻¹`, which is holomorphic on
`Metric.ball 0 2`, preserves `HasSimplePolesOnBall` with `S = {1, -1}`, `c = 1 / 2`, and circle
poles `‖ζ‖ = 1`, while `a ~[atTop] fun n ↦ ∑ ζ ∈ S, c ζ * (ζ ^ n)⁻¹` fails because the polar sum
vanishes on odd indices whereas `a (2 * m + 1) = 3 ^ (-(2 * m + 1)) ≠ 0`. -/
theorem not_isEquivalent_coeff_one_sub_sq_inv :
    HasSimplePolesOnBall (fun z : ℂ ↦ (1 - z ^ 2)⁻¹ + (1 - z / 3)⁻¹)
        ({1, -1} : Finset ℂ) (fun _ ↦ 1 / 2) 2 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ ((1 + (-1 : ℂ) ^ n) / 2 + (3 : ℂ)⁻¹ ^ n) * z ^ n)
          ((1 - z ^ 2)⁻¹ + (1 - z / 3)⁻¹)) ∧
      ¬ ((fun n : ℕ ↦ (1 + (-1 : ℂ) ^ n) / 2 + (3 : ℂ)⁻¹ ^ n) ~[Filter.atTop]
          fun n : ℕ ↦ ∑ ζ ∈ ({1, -1} : Finset ℂ), (1 / 2 : ℂ) * (ζ ^ n)⁻¹) := by
  obtain ⟨hsq, hsq_sum, hodd_zero⟩ := hasSimplePolesOnBall_one_sub_sq_inv
  have hpert_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z / 3)⁻¹) (Metric.ball (0 : ℂ) 2) := by
    intro z hz
    have hnorm : ‖z‖ < 2 := by simpa using hz
    have hne : 1 - z / 3 ≠ 0 := by
      intro h0
      have hdiv : z / 3 = 1 := (sub_eq_zero.mp h0).symm
      have hz3 : z = 3 := (div_eq_one_iff_eq (by norm_num)).mp hdiv
      rw [hz3] at hnorm
      norm_num at hnorm
    exact (((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_id : DifferentiableAt ℂ (fun w : ℂ ↦ w) z).div_const 3)).inv
      hne).differentiableWithinAt
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hsq.R_pos, fun ζ hζ ↦ ⟨hsq.mem_ball hζ, hsq.ne_zero hζ⟩,
      hsq.differentiableOn.add (hpert_diff.mono sdiff_subset), fun ζ hζ ↦ ?_⟩
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 2 := hsq.mem_ball hζ
    have hcont_pert : ContinuousAt (fun z : ℂ ↦ (1 - z / 3)⁻¹) ζ :=
      (hpert_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)).continuousAt
    have hlim0 : Filter.Tendsto (fun z : ℂ ↦ (1 - z / ζ) * (1 - z / 3)⁻¹) (𝓝[≠] ζ) (𝓝 0) := by
      have hc1 : ContinuousAt (fun z : ℂ ↦ 1 - z / ζ) ζ :=
        continuousAt_const.sub (continuousAt_id.div_const ζ)
      have hval : (1 - ζ / ζ) * (1 - ζ / 3)⁻¹ = 0 := by
        rw [div_self (hsq.ne_zero hζ), sub_self, zero_mul]
      have hcont_prod : ContinuousAt (fun z : ℂ ↦ (1 - z / ζ) * (1 - z / 3)⁻¹) ζ := by
        simpa [Pi.mul_def] using hc1.mul hcont_pert
      have hlim_nhds : Filter.Tendsto (fun z : ℂ ↦ (1 - z / ζ) * (1 - z / 3)⁻¹)
          (𝓝 ζ) (𝓝 0) := by
        simpa [hval] using hcont_prod.tendsto
      exact hlim_nhds.mono_left nhdsWithin_le_nhds
    simpa [mul_add] using (hsq.tendsto_one_sub_div_mul hζ).add hlim0
  · intro z hz
    have hnorm : ‖z‖ < 1 := by simpa using hz
    have hnorm3 : ‖z / (3 : ℂ)‖ < 1 := by
      rw [norm_div]
      norm_num
      linarith
    have h3 : HasSum (fun n : ℕ ↦ (3 : ℂ)⁻¹ ^ n * z ^ n) ((1 - z / 3)⁻¹) := by
      refine (hasSum_geometric_of_norm_lt_one hnorm3).congr_fun fun n ↦ ?_
      rw [div_pow, div_eq_mul_inv, inv_pow]
      ring
    refine ((hsq_sum z hz).add h3).congr_fun fun n ↦ by ring
  · intro heq
    have hbound := heq.isLittleO.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Filter.eventually_atTop] at hbound
    obtain ⟨N, hN⟩ := hbound
    have hspec := hN (2 * N + 1) (by omega)
    have hodd_a : (1 + (-1 : ℂ) ^ (2 * N + 1)) / 2 = 0 := by
      have hpow : (-1 : ℂ) ^ (2 * N + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hpow]
      ring
    simp only [Pi.sub_apply, hodd_zero N, hodd_a, zero_add, sub_zero, norm_zero, mul_zero,
      norm_le_zero_iff] at hspec
    exact pow_ne_zero (2 * N + 1) (inv_ne_zero (by norm_num : (3 : ℂ) ≠ 0)) hspec

end Combinatorics.Analytic

end
