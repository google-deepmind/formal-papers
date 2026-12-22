module

public import PaperLib.Probability.LogSobolev.Gaussian
public import PaperLib.Probability.LogSobolev.Tensorization
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Logarithmic Sobolev Inequalities on Uniform Intervals and Euclidean Cubes

This module establishes the dimension-independent logarithmic Sobolev inequality on uniform
intervals $(a, b] \subset \mathbb{R}$ (`TauCeti.Probability.uniformMeasure a b`) and on
$d$-dimensional Euclidean cubes $(-R, R]^d \subset \mathbb{R}^d_2$ (`EuclideanSpace ℝ (Fin d)`),
together with a smooth mollification extension from $C^\infty$ to $C^1$ test functions on compactly
supported probability measures:

1. **Uniform cube measure**: defines `MeasureTheory.Measure.uniformCube d R` as the pushforward of
   the $d$-fold product of `TauCeti.Probability.uniformMeasure (-R) R` onto
   `EuclideanSpace ℝ (Fin d)`, proving probability-measure instances and compact-ball support
   bounds.
2. **One-dimensional uniform logarithmic Sobolev inequality**: transports Gross's standard
   Gaussian logarithmic Sobolev inequality
   (`ProbabilityTheory.logSobolevInequality_gaussianReal_zero_one`) along the smooth monotone
   Gaussian error-function rescaling
   $\varphi_R(t) = \frac{2 R}{\sqrt{2 \pi}} \int_0^t e^{-s^2 / 2}\,ds$ onto
   `TauCeti.Probability.uniformMeasure (-R) R` ($2 R^2 / \pi$), and extends by translation to any
   interval $a < b$ (`(b - a) ^ 2 / (2 * Real.pi)`).
3. **Dimension-free cube tensorization and $\pi$-cube specialization**: applies finite Hilbert
   product tensorization (`MeasureTheory.Measure.LogSobolevInequality.piLp`) to prove
   `(uniformCube d R).LogSobolevInequality (2 * R ^ 2 / Real.pi)` for all $d \in \mathbb{N}$ and
   $R > 0$, and specializes at $R = \pi$ to the dimension-free constant $2\pi$.
4. **Extension to $C^1$ observables on compactly supported measures**: convolves a compactly
   supported cutoff of any $f \in C^1(\mathbb{R}^d_2)$ with shrinking normalized smooth bumps
   (`ContDiffBump.shrinking`) and passes to the limit by dominated convergence, yielding
   `MeasureTheory.Measure.LogSobolevInequality.entropy_sq_le_of_contDiff_one` and its specialization
   to `uniformCube d R`.
5. **Base cases and negative-constant obstruction**: proves that no negative constant $C < 0$ is
   admissible on `TauCeti.Probability.uniformMeasure a b` ($a < b$) and that the zero-dimensional
   cube `uniformCube 0 R` satisfies the inequality for every real constant $C$.

## Main declarations

* `MeasureTheory.Measure.uniformCube`, `MeasureTheory.Measure.uniformCube_def`,
  `MeasureTheory.Measure.uniformCube_apply`,
  `MeasureTheory.Measure.isProbabilityMeasure_uniformCube`,
  `MeasureTheory.Measure.isProbabilityMeasure_uniformCube_zero`,
  `MeasureTheory.Measure.ae_mem_closedBall_uniformCube`: uniform product measure on
  $(-R, R]^d \subset \text{EuclideanSpace }\mathbb{R}\text{ (Fin }d\text{)}$.
* `MeasureTheory.Measure.logSobolevInequality_uniformMeasure`,
  `MeasureTheory.Measure.logSobolevInequality_uniformMeasure_symm`: one-dimensional logarithmic
  Sobolev inequality on `TauCeti.Probability.uniformMeasure a b` ($a < b$) with constant
  $(b - a)^2 / (2\pi)$, and symmetric specialization $2 R^2 / \pi$ on $(-R, R]$.
* `MeasureTheory.Measure.logSobolevInequality_uniformCube`,
  `MeasureTheory.Measure.logSobolevInequality_uniformCube_pi`: dimension-free logarithmic Sobolev
  inequality on $(-R, R]^d$ and $(-\pi, \pi]^d$.
* `MeasureTheory.Measure.LogSobolevInequality.entropy_sq_le_of_contDiff_one`,
  `MeasureTheory.Measure.uniformCube_entropy_sq_le_of_contDiff_one`: extension of the logarithmic
  Sobolev inequality to $C^1$ functions on compactly supported probability measures.
* `MeasureTheory.Measure.not_logSobolevInequality_uniformMeasure_of_lt_zero`,
  `MeasureTheory.Measure.logSobolevInequality_uniformCube_zero_dim`: negative-constant obstruction
  and zero-dimensional base case.

## References

* Xia Huang, Dong Ye, *Asymptotically sharp Hardy-Rellich inequalities on lattices*,
  arXiv:2607.23057 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-! ### Uniform measures on Euclidean cubes -/

section UniformMeasures

/-- Uniform product measure on the `d`-dimensional half-open Euclidean cube `(-R, R]^d` inside
`EuclideanSpace ℝ (Fin d)`, defined as the pushforward of the `d`-fold product of
`TauCeti.Probability.uniformMeasure (-R) R`. Because the boundary has Lebesgue measure zero, it
agrees with the normalized Lebesgue measure on `[-R, R]^d`. -/
noncomputable def uniformCube (d : ℕ) (R : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-R) R).map (WithLp.toLp 2)

/-- Definitional unfolding of `MeasureTheory.Measure.uniformCube`. -/
theorem uniformCube_def (d : ℕ) (R : ℝ) :
    uniformCube d R =
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-R) R).map
        (WithLp.toLp 2) :=
  (rfl)

/-- Evaluation of `MeasureTheory.Measure.uniformCube d R` on a measurable set. -/
@[simp]
theorem uniformCube_apply (d : ℕ) (R : ℝ) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) :
    uniformCube d R s =
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-R) R)
        ((WithLp.toLp 2) ⁻¹' s) := by
  rw [uniformCube_def, Measure.map_apply (WithLp.measurable_toLp 2 _) hs]

/-- For `0 < R`, `uniformCube d R` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_uniformCube (d : ℕ) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (uniformCube d R) where
  measure_univ := by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-R) R) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
    rw [uniformCube_apply d R MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- In dimension `d = 0`, `uniformCube 0 R` is a probability measure for every `R : ℝ`. -/
theorem isProbabilityMeasure_uniformCube_zero (R : ℝ) :
    IsProbabilityMeasure (uniformCube 0 R) where
  measure_univ := by
    have : ∀ i : Fin 0, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-R) R) :=
      fun i ↦ i.elim0
    rw [uniformCube_apply 0 R MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- For `0 ≤ R`, `uniformCube d R` is supported in the closed Euclidean ball of radius `√d * R`
centered at the origin. -/
theorem ae_mem_closedBall_uniformCube (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ x ∂uniformCube d R,
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (√d * R) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · rcases eq_or_ne d 0 with rfl | hd
    · exact .of_forall fun x ↦ by
        rw [Subsingleton.elim x 0]
        simp
    · have huniv : uniformCube d 0 Set.univ = 0 := by
        have h0 : TauCeti.Probability.uniformMeasure (-0 : ℝ) 0 = 0 :=
          TauCeti.Probability.uniformMeasure_eq_zero_of_le (by norm_num)
        have hne : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
        have huniv_pi : (Set.univ : Set (Fin d → ℝ)) = Set.pi Set.univ fun _ ↦ Set.univ := by
          ext; simp
        rw [uniformCube_apply d 0 MeasurableSet.univ, Set.preimage_univ]
        simp_rw [h0]
        rw [huniv_pi, Measure.pi_pi]
        simp [hd]
      rw [ae_iff]
      exact measure_mono_null (Set.subset_univ _) huniv
  · have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-R) R) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
    rw [ae_iff]
    change (uniformCube d R) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (√d * R))ᶜ = 0
    rw [uniformCube_apply d R measurableSet_closedBall.compl]
    change (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-R) R)
      {y | WithLp.toLp 2 y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (√d * R)} = 0
    rw [← ae_iff]
    have hcoord :
        ∀ᵐ y ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-R) R),
          ∀ i : Fin d, y i ∈ Set.Icc (-R) R := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval
        (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-R) R) i).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx)
    filter_upwards [hcoord] with y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (√d * R) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖y i‖ ^ 2
          ≤ ∑ _ : Fin d, R ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
            have habs : |y i| ≤ R := abs_le.mpr (hy i)
            exact sq_le_sq.mpr (by rwa [abs_of_nonneg hRpos.le])
        _ = (d : ℝ) * R ^ 2 := by simp
    nlinarith [norm_nonneg (WithLp.toLp 2 y), mul_nonneg (Real.sqrt_nonneg d) hRpos.le]

end UniformMeasures

/-! ### One-dimensional uniform logarithmic Sobolev inequality via Gaussian CDF transport -/

section OneDimLSI

/-- Smooth monotone Gaussian error-function rescaling `(2 * R / √(2 * π)) * ∫_0^t exp (-s^2 / 2) ds`
mapping `ℝ` onto `(-R, R)`. -/
private def gaussianRescale (R t : ℝ) : ℝ :=
  (2 * R / √(2 * Real.pi)) * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2)

private lemma hasDerivAt_gaussianRescale (R t : ℝ) :
    HasDerivAt (gaussianRescale R) ((2 * R / √(2 * Real.pi)) * Real.exp (-t ^ 2 / 2)) t := by
  have hg : Continuous fun s : ℝ ↦ Real.exp (-s ^ 2 / 2) := by fun_prop
  have hftc : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Real.exp (-s ^ 2 / 2))
      (Real.exp (-t ^ 2 / 2)) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  exact hftc.const_mul (2 * R / √(2 * Real.pi))

private lemma contDiff_gaussianRescale (R : ℝ) :
    ContDiff ℝ ∞ (gaussianRescale R) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_gaussianRescale R t).differentiableAt, ?_⟩
  have hderiv : deriv (gaussianRescale R) =
      fun t ↦ (2 * R / √(2 * Real.pi)) * Real.exp (-t ^ 2 / 2) :=
    funext fun t ↦ (hasDerivAt_gaussianRescale R t).deriv
  rw [hderiv]
  fun_prop

private lemma norm_fderiv_gaussianRescale_le {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ‖fderiv ℝ (gaussianRescale R) t‖ ≤ 2 * R / √(2 * Real.pi) := by
  rw [← norm_deriv_eq_norm_fderiv, (hasDerivAt_gaussianRescale R t).deriv, Real.norm_eq_abs]
  have hc : 0 ≤ 2 * R / √(2 * Real.pi) := by positivity
  have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  rw [abs_of_nonneg (mul_nonneg hc (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hc hexp

private lemma strictMono_gaussianRescale {R : ℝ} (hR : 0 < R) :
    StrictMono (gaussianRescale R) :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_gaussianRescale R t).deriv]
    positivity

private lemma integrableOn_exp_neg_half_sq_Ioi :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (Set.Ioi 0) := by
  have heq : (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) = fun s ↦ Real.exp (-(1 / 2) * s ^ 2) := by
    ext s; ring_nf
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn

private lemma integral_exp_neg_half_sq_Ioi :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ 2 / 2) = √(2 * Real.pi) / 2 := by
  have heq : (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) = fun s ↦ Real.exp (-(1 / 2) * s ^ 2) := by
    ext s; ring_nf
  rw [heq, integral_gaussian_Ioi (1 / 2)]
  congr 1
  field_simp

private lemma tendsto_gaussianRescale_atTop (R : ℝ) :
    Tendsto (gaussianRescale R) atTop (𝓝 R) := by
  have hint := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) integrableOn_exp_neg_half_sq_Ioi
    tendsto_id
  rw [integral_exp_neg_half_sq_Ioi] at hint
  have hlim := hint.const_mul (2 * R / √(2 * Real.pi))
  have hpi : √(2 * Real.pi) ≠ 0 := by positivity
  have hval : (2 * R / √(2 * Real.pi)) * (√(2 * Real.pi) / 2) = R := by
    calc (2 * R / √(2 * Real.pi)) * (√(2 * Real.pi) / 2)
        = R * (√(2 * Real.pi) / √(2 * Real.pi)) := by ring
      _ = R * 1 := by rw [div_self hpi]
      _ = R := by ring
  rwa [hval] at hlim

private lemma gaussianRescale_neg (R t : ℝ) :
    gaussianRescale R (-t) = -gaussianRescale R t := by
  have hH : ∀ u : ℝ,
      HasDerivAt (fun x ↦ gaussianRescale R x + gaussianRescale R (-x)) 0 u := by
    intro u
    have h1 := hasDerivAt_gaussianRescale R u
    have h2 := (hasDerivAt_gaussianRescale R (-u)).comp u (hasDerivAt_neg u)
    have hadd : HasDerivAt (fun x ↦ gaussianRescale R x + gaussianRescale R (-x))
        ((2 * R / √(2 * Real.pi)) * Real.exp (-u ^ 2 / 2) +
          (2 * R / √(2 * Real.pi)) * Real.exp (-(-u) ^ 2 / 2) * (-1)) u := h1.add h2
    convert hadd using 1
    ring_nf
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hH u).differentiableAt)
    (fun u ↦ (hH u).deriv) t 0
  have h0 : gaussianRescale R 0 + gaussianRescale R (-0) = 0 := by
    simp [gaussianRescale]
  linarith

private lemma tendsto_gaussianRescale_atBot (R : ℝ) :
    Tendsto (gaussianRescale R) atBot (𝓝 (-R)) := by
  have hneg : gaussianRescale R = fun t ↦ -gaussianRescale R (-t) := by
    ext t
    linarith [gaussianRescale_neg R t]
  rw [hneg]
  exact ((tendsto_gaussianRescale_atTop R).comp tendsto_neg_atBot_atTop).neg

private lemma gaussianRescale_mem_Ioo {R : ℝ} (hR : 0 < R) (t : ℝ) :
    gaussianRescale R t ∈ Set.Ioo (-R) R := by
  have hmono := strictMono_gaussianRescale hR
  refine ⟨?_, ?_⟩
  · have hle : -R ≤ gaussianRescale R (t - 1) :=
      le_of_tendsto (tendsto_gaussianRescale_atBot R)
        ((eventually_le_atBot (t - 1)).mono fun _ hs ↦ hmono.monotone hs)
    exact hle.trans_lt (hmono (sub_one_lt t))
  · have hge : gaussianRescale R (t + 1) ≤ R :=
      ge_of_tendsto (tendsto_gaussianRescale_atTop R)
        ((eventually_ge_atTop (t + 1)).mono fun _ hs ↦ hmono.monotone hs)
    exact (hmono (lt_add_one t)).trans_le hge

private lemma integral_gaussianPDFReal_zero_one_Iic (t : ℝ) :
    ∫ s in Set.Iic t, gaussianPDFReal 0 1 s =
      1 / 2 + (√(2 * Real.pi))⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2) := by
  have hpdf (s : ℝ) : gaussianPDFReal 0 1 s = (√(2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) := by
    simp [gaussianPDFReal]
  have hint_all : Integrable (gaussianPDFReal 0 1) :=
    integrable_gaussianPDFReal 0 1
  have hIoi : ∫ s in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 s = 1 / 2 := by
    simp_rw [hpdf]
    rw [integral_const_mul, integral_exp_neg_half_sq_Ioi]
    have hpi : √(2 * Real.pi) ≠ 0 := by positivity
    calc (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi) / 2)
        = (√(2 * Real.pi) / √(2 * Real.pi)) / 2 := by ring
      _ = 1 / 2 := by rw [div_self hpi]
  have hIic0 : ∫ s in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 s = 1 / 2 := by
    have hsplit : (∫ s in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 s) +
        (∫ s in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 s) = ∫ s, gaussianPDFReal 0 1 s := by
      simpa [Set.compl_Iic] using
        MeasureTheory.integral_add_compl measurableSet_Iic hint_all
    rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero, hIoi] at hsplit
    linarith
  have hIic_split {a b : ℝ} (hab : a ≤ b) :
      ∫ s in Set.Iic b, gaussianPDFReal 0 1 s =
        (∫ s in Set.Iic a, gaussianPDFReal 0 1 s) + ∫ s in Set.Ioc a b, gaussianPDFReal 0 1 s := by
    rw [← Set.Iic_union_Ioc_eq_Iic hab,
      setIntegral_union (Set.disjoint_left.mpr fun x (h1 : x ∈ Set.Iic a) (h2 : x ∈ Set.Ioc a b) ↦
        not_lt_of_ge h1 h2.1)
        measurableSet_Ioc hint_all.integrableOn hint_all.integrableOn]
  have hdiff : (∫ s in Set.Iic t, gaussianPDFReal 0 1 s) -
      (∫ s in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 s) =
      ∫ s in (0 : ℝ)..t, gaussianPDFReal 0 1 s := by
    rcases le_total 0 t with ht | ht
    · rw [intervalIntegral.integral_of_le ht, hIic_split ht]
      ring
    · rw [intervalIntegral.integral_of_ge ht, hIic_split ht]
      ring
  have h0t : ∫ s in (0 : ℝ)..t, gaussianPDFReal 0 1 s =
      (√(2 * Real.pi))⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2) := by
    simp_rw [hpdf]
    exact intervalIntegral.integral_const_mul _ _
  linarith

private lemma map_gaussianRescale_eq_uniformMeasure {R : ℝ} (hR : 0 < R) :
    (gaussianReal 0 1).map (gaussianRescale R) =
      TauCeti.Probability.uniformMeasure (-R) R := by
  let φ := gaussianRescale R
  have hφm : Measurable φ := (contDiff_gaussianRescale R).continuous.measurable
  have hprob1 : IsProbabilityMeasure ((gaussianReal 0 1).map φ) :=
    ⟨by rw [Measure.map_apply hφm MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have hprob2 : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-R) R) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply hφm measurableSet_Iic]
  rcases le_or_gt x (-R) with hx1 | hx1
  · have hemp : φ ⁻¹' Set.Iic x = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hx1.trans_lt (gaussianRescale_mem_Ioo hR t).1
    have hinter : Set.Iic x ∩ Set.Ioc (-R) R = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      intro ⟨hy1, hy2, _⟩
      linarith
    rw [hemp, measure_empty, TauCeti.Probability.uniformMeasure_apply, hinter, measure_empty,
      mul_zero]
  · rcases le_or_gt R x with hx2 | hx2
    · have huniv : φ ⁻¹' Set.Iic x = Set.univ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (gaussianRescale_mem_Ioo hR t).2.le.trans hx2
      have hinter : Set.Iic x ∩ Set.Ioc (-R) R = Set.Ioc (-R) R := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, and_iff_right_iff_imp]
        intro hy
        exact hy.2.trans hx2
      rw [huniv, measure_univ, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc,
        ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < R - -R),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith : R - -R ≠ 0), ENNReal.ofReal_one]
    · obtain ⟨a, ha⟩ := ((tendsto_order.1 (tendsto_gaussianRescale_atBot R)).2 x hx1).exists
      obtain ⟨b, hb⟩ := ((tendsto_order.1 (tendsto_gaussianRescale_atTop R)).1 x hx2).exists
      have hab : a ≤ b := by
        rcases le_total a b with h | h
        · exact h
        · exfalso
          linarith [(strictMono_gaussianRescale hR).monotone h]
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab
        (contDiff_gaussianRescale R).continuous.continuousOn ⟨ha.le, hb.le⟩
      have hpre : φ ⁻¹' Set.Iic x = Set.Iic t := by
        ext s
        simp only [Set.mem_preimage, Set.mem_Iic]
        rw [← ht, (strictMono_gaussianRescale hR).le_iff_le]
      rw [hpre, gaussianReal_apply 0 one_ne_zero (Set.Iic t)]
      have hlint : ∫⁻ s in Set.Iic t, gaussianPDF 0 1 s =
          ENNReal.ofReal (∫ s in Set.Iic t, gaussianPDFReal 0 1 s) := by
        simp_rw [gaussianPDF]
        exact (ofReal_integral_eq_lintegral_ofReal
          (integrable_gaussianPDFReal 0 1).integrableOn
          (.of_forall fun _ ↦ gaussianPDFReal_nonneg _ _ _)).symm
      rw [hlint, integral_gaussianPDFReal_zero_one_Iic]
      have hinter : Set.Iic x ∩ Set.Ioc (-R) R = Set.Ioc (-R) x := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨hyx, hy1, _⟩ ↦ ⟨hy1, hyx⟩, fun ⟨hy1, hyx⟩ ↦ ⟨hyx, hy1, hyx.trans hx2.le⟩⟩
      rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc,
        ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < R - -R),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]
      congr 1
      have hφt : φ t = x := ht
      dsimp [φ, gaussianRescale] at hφt
      have h2R : 2 * R ≠ 0 := by positivity
      calc 1 / 2 + (√(2 * Real.pi))⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2)
          = (2 * R)⁻¹ * (R + (2 * R / √(2 * Real.pi)) *
              ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2)) := by
            field_simp [h2R]
        _ = (R - -R)⁻¹ * (x - -R) := by
            rw [hφt]
            ring

/-- **Symmetric one-dimensional uniform logarithmic Sobolev inequality**: for every `R > 0`,
`TauCeti.Probability.uniformMeasure (-R) R` satisfies `LogSobolevInequality` with constant
`2 * R ^ 2 / π`. -/
theorem logSobolevInequality_uniformMeasure_symm {R : ℝ} (hR : 0 < R) :
    (TauCeti.Probability.uniformMeasure (-R) R).LogSobolevInequality
      (2 * R ^ 2 / Real.pi) := by
  have h1 :=
    ProbabilityTheory.logSobolevInequality_gaussianReal_zero_one.map_of_contDiff_norm_fderiv_le
      zero_le_one (contDiff_gaussianRescale R) (norm_fderiv_gaussianRescale_le hR)
  rw [map_gaussianRescale_eq_uniformMeasure hR] at h1
  have hpi : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hconst : (2 * R / √(2 * Real.pi)) ^ 2 * 1 = 2 * R ^ 2 / Real.pi := by
    calc (2 * R / √(2 * Real.pi)) ^ 2 * 1
        = 4 * R ^ 2 / (√(2 * Real.pi) ^ 2) := by ring
      _ = 4 * R ^ 2 / (2 * Real.pi) := by rw [hpi]
      _ = 2 * R ^ 2 / Real.pi := by ring
  rwa [hconst] at h1

/-- **One-dimensional uniform logarithmic Sobolev inequality**: for every `a < b`,
`TauCeti.Probability.uniformMeasure a b` satisfies `LogSobolevInequality` with constant
`(b - a) ^ 2 / (2 * π)`. -/
theorem logSobolevInequality_uniformMeasure {a b : ℝ} (hab : a < b) :
    (TauCeti.Probability.uniformMeasure a b).LogSobolevInequality
      ((b - a) ^ 2 / (2 * Real.pi)) := by
  let R : ℝ := (b - a) / 2
  let c : ℝ := (a + b) / 2
  have hR : 0 < R := by dsimp only [R]; linarith
  have hmap :
      (TauCeti.Probability.uniformMeasure (-R) R).map (· + c) =
        TauCeti.Probability.uniformMeasure a b := by
    have h1 :
        (TauCeti.Probability.uniformMeasure 0 1).map (fun x : ℝ ↦ (-R) + (R - -R) * x) =
          TauCeti.Probability.uniformMeasure (-R) R :=
      TauCeti.Probability.map_uniformMeasure_affine (by linarith : -R < R)
    have h2 :
        (TauCeti.Probability.uniformMeasure 0 1).map (fun x : ℝ ↦ a + (b - a) * x) =
          TauCeti.Probability.uniformMeasure a b :=
      TauCeti.Probability.map_uniformMeasure_affine hab
    have hm1 : Measurable (fun x : ℝ ↦ x + c) := measurable_id.add_const c
    have hm2 : Measurable (fun x : ℝ ↦ (-R) + (R - -R) * x) :=
      (measurable_const_mul _).const_add _
    rw [← h1, Measure.map_map hm1 hm2, ← h2]
    congr 1
    ext x
    dsimp only [Function.comp_def, R, c]
    ring
  have hlsi := (logSobolevInequality_uniformMeasure_symm hR).map_add_right c
  rw [hmap] at hlsi
  have hconst : 2 * R ^ 2 / Real.pi = (b - a) ^ 2 / (2 * Real.pi) := by
    dsimp only [R]
    ring
  rwa [hconst] at hlsi

end OneDimLSI

/-! ### Dimension-free Euclidean cube tensorization -/

section CubeTensorization

/-- **Dimension-free Euclidean cube logarithmic Sobolev inequality**: for every `d : ℕ` and
`R > 0`, the uniform product measure `uniformCube d R` on `(-R, R]^d ⊂ EuclideanSpace ℝ (Fin d)`
satisfies `LogSobolevInequality` with constant `2 * R ^ 2 / π`, independent of the dimension `d`.
-/
theorem logSobolevInequality_uniformCube (d : ℕ) {R : ℝ} (hR : 0 < R) :
    (uniformCube d R).LogSobolevInequality (2 * R ^ 2 / Real.pi) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-R) R) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let C : ℝ≥0 := ⟨2 * R ^ 2 / Real.pi, by positivity⟩
  exact LogSobolevInequality.piLp (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-R) R) C
    fun _ ↦ logSobolevInequality_uniformMeasure_symm hR

/-- **Euclidean `π`-cube logarithmic Sobolev inequality**: for every dimension `d : ℕ`, the
uniform measure on `(-π, π]^d ⊂ EuclideanSpace ℝ (Fin d)` satisfies `LogSobolevInequality` with
constant `2 * π`. -/
theorem logSobolevInequality_uniformCube_pi (d : ℕ) :
    (uniformCube d Real.pi).LogSobolevInequality (2 * Real.pi) := by
  have h := logSobolevInequality_uniformCube d Real.pi_pos
  have hc : 2 * Real.pi ^ 2 / Real.pi = 2 * Real.pi := by
    field_simp [Real.pi_ne_zero]
  rwa [hc] at h

end CubeTensorization

/-! ### Extension from `C^∞` to `C^1` functions on compactly supported measures -/

section ContDiffOneExtension

/-- **Extension of `LogSobolevInequality` to `C^1` observables on compactly supported probability
measures**: if `μ` is a probability measure on `EuclideanSpace ℝ (Fin d)` supported on a compact
set `K` (`μ Kᶜ = 0`) and `μ.LogSobolevInequality C`, then the logarithmic Sobolev inequality
holds for every continuously differentiable function `f : EuclideanSpace ℝ (Fin d) → ℝ`
(`ContDiff ℝ 1 f`). -/
theorem LogSobolevInequality.entropy_sq_le_of_contDiff_one {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    {C : ℝ} (hLSI : μ.LogSobolevInequality C)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν : Measure E := volume
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R₁ : ℝ := max R₀ 0 + 1
  have hR₁ : 0 < R₁ := by positivity
  let χ : ContDiffBump (0 : E) := ⟨R₁, R₁ + 1, hR₁, lt_add_one R₁⟩
  let g : E → ℝ := fun x ↦ χ x * f x
  have hg_cs : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hg_c1 : ContDiff ℝ 1 g :=
    (χ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).mul hf
  have hg_nhds : ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
    intro x hx
    have hxball : x ∈ Metric.ball (0 : E) R₁ := by
      have hx0 : dist x 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hx)
      rw [Metric.mem_ball]
      linarith [le_max_left R₀ 0]
    filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
    simp [g, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  have hg_eq_f : ∀ x ∈ K, g x = f x := fun x hx ↦ (hg_nhds x hx).eq_of_nhds
  have hg_fderiv_eq_f : ∀ x ∈ K, fderiv ℝ g x = fderiv ℝ f x := fun x hx ↦ (hg_nhds x hx).fderiv_eq
  let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦ ContDiffBump.shrinking zero_lt_one n
  let gn : ℕ → E → ℝ := fun n ↦ (ρ n).normed ν ⋆[lsmul ℝ ℝ, ν] g
  have hgn_smooth (n : ℕ) : ContDiff ℝ ∞ (gn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ n).contDiff_normed hg_c1.continuous.locallyIntegrable
  have hL : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR E = lsmul ℝ ℝ := by
    ext c L; simp
  have hgn_fderiv (n : ℕ) (x : E) :
      fderiv ℝ (gn n) x = ((ρ n).normed ν ⋆[lsmul ℝ ℝ, ν] fderiv ℝ g) x := by
    have hd := hg_cs.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
      (((ρ n).continuous_normed (μ := ν)).locallyIntegrable (μ := ν)) hg_c1 x
    rw [hL] at hd
    exact hd.fderiv
  obtain ⟨M₀, hM₀⟩ := hg_cs.exists_bound_of_continuous hg_c1.continuous
  obtain ⟨M₁, hM₁⟩ :=
    (hg_cs.fderiv ℝ).exists_bound_of_continuous (hg_c1.continuous_fderiv one_ne_zero)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (g 0)).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ g 0)).trans (hM₁ 0)
  have hgn_bdd (n : ℕ) (x : E) : |gn n x| ≤ M₀ := by
    simpa [Real.norm_eq_abs] using (ρ n).norm_normed_convolution_le (μ := ν) (.of_forall hM₀) x
  have hdgn_bdd (n : ℕ) (x : E) : ‖fderiv ℝ (gn n) x‖ ≤ M₁ := by
    rw [hgn_fderiv]
    exact (ρ n).norm_normed_convolution_le (μ := ν) (.of_forall hM₁) x
  obtain ⟨K_log, hK_log⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := M₀ ^ 2)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
  have hgn_sq_mem (n : ℕ) (x : E) : gn n x ^ 2 ∈ Set.Icc (0 : ℝ) (M₀ ^ 2) :=
    ⟨sq_nonneg _, by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgn_bdd n x) 2⟩
  have hρ_tend : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  have hgn_tend (x : E) : Tendsto (fun n ↦ gn n x) atTop (𝓝 (g x)) :=
    (ContDiffBump.tendstoUniformly_normed_convolution (μ := ν) hρ_tend
      (hg_cs.uniformContinuous_of_continuous hg_c1.continuous)).tendsto_at x
  have hdgn_tend (x : E) : Tendsto (fun n ↦ fderiv ℝ (gn n) x) atTop (𝓝 (fderiv ℝ g x)) := by
    have hunif := ContDiffBump.tendstoUniformly_normed_convolution (μ := ν) hρ_tend
      ((hg_cs.fderiv ℝ).uniformContinuous_of_continuous (hg_c1.continuous_fderiv one_ne_zero))
    simpa only [hgn_fderiv] using hunif.tendsto_at x
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ gn n x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ (gn n) x‖ ^ 2 ∂μ := by
    have hd_mem : MemLp (fun x ↦ ‖fderiv ℝ (gn n) x‖) 2 μ :=
      MemLp.of_bound ((hgn_smooth n).continuous_fderiv (by simp)).norm.aestronglyMeasurable M₁
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hdgn_bdd n x)
    have h2 : Integrable (fun x ↦ gn n x ^ 2) μ :=
      Integrable.of_bound ((hgn_smooth n).continuous.pow 2).aestronglyMeasurable (M₀ ^ 2)
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (hgn_sq_mem n x).2)
    have h2log : Integrable (fun x ↦ gn n x ^ 2 * Real.log (gn n x ^ 2)) μ :=
      Integrable.of_bound
        (Real.continuous_mul_log.comp ((hgn_smooth n).continuous.pow 2)).aestronglyMeasurable K_log
        (.of_forall fun x ↦ hK_log _ (hgn_sq_mem n x))
    exact hLSI.apply (gn n) (hgn_smooth n) hd_mem h2 h2log
  have hlim_sq : Tendsto (fun n ↦ ∫ x, gn n x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M₀ ^ 2)
      (fun n ↦ ((hgn_smooth n).continuous.pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hgn_sq_mem n x).2)
      (.of_forall fun x ↦ (hgn_tend x).pow 2)
  have hlim_sq_log : Tendsto (fun n ↦ ∫ x, gn n x ^ 2 * Real.log (gn n x ^ 2) ∂μ) atTop
      (𝓝 (∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ K_log)
      (fun n ↦
        (Real.continuous_mul_log.comp ((hgn_smooth n).continuous.pow 2)).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ .of_forall fun x ↦ hK_log _ (hgn_sq_mem n x))
      (.of_forall fun x ↦ Real.continuous_mul_log.continuousAt.tendsto.comp ((hgn_tend x).pow 2))
  have hlim_ent : Tendsto (fun n ↦ μ.entropy (fun x ↦ gn n x ^ 2)) atTop
      (𝓝 (μ.entropy (fun x ↦ g x ^ 2))) := by
    simp_rw [Measure.entropy_def]
    exact hlim_sq_log.sub (Real.continuous_mul_log.continuousAt.tendsto.comp hlim_sq)
  have hlim_en : Tendsto (fun n ↦ 2 * C * ∫ x, ‖fderiv ℝ (gn n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)) :=
    (tendsto_integral_of_dominated_convergence (fun _ ↦ M₁ ^ 2)
      (fun n ↦ (((hgn_smooth n).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdgn_bdd n x) 2)
      (.of_forall fun x ↦ ((hdgn_tend x).norm).pow 2)).const_mul (2 * C)
  have hg_ineq : μ.entropy (fun x ↦ g x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ :=
    le_of_tendsto_of_tendsto hlim_ent hlim_en (.of_forall hstep)
  have hae : ∀ᵐ x ∂μ, x ∈ K := ae_iff.mpr hμK
  have hfg_ae : (fun x ↦ g x ^ 2) =ᵐ[μ] fun x ↦ f x ^ 2 :=
    hae.mono fun x hx ↦ by dsimp only; rw [hg_eq_f x hx]
  have hdg_ae : (fun x ↦ ‖fderiv ℝ g x‖ ^ 2) =ᵐ[μ] fun x ↦ ‖fderiv ℝ f x‖ ^ 2 :=
    hae.mono fun x hx ↦ by dsimp only; rw [hg_fderiv_eq_f x hx]
  rwa [Measure.entropy_congr_ae μ hfg_ae, integral_congr_ae hdg_ae] at hg_ineq

/-- **Cube logarithmic Sobolev inequality for `C^1` observables**: for every `d : ℕ`, `R > 0`, and
`f : EuclideanSpace ℝ (Fin d) → ℝ` with `ContDiff ℝ 1 f`, `uniformCube d R` satisfies the
logarithmic Sobolev inequality with constant `2 * R ^ 2 / π`. -/
theorem uniformCube_entropy_sq_le_of_contDiff_one (d : ℕ) {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    (uniformCube d R).entropy (fun x ↦ f x ^ 2) ≤
      2 * (2 * R ^ 2 / Real.pi) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂uniformCube d R := by
  have : IsProbabilityMeasure (uniformCube d R) := isProbabilityMeasure_uniformCube d hR
  exact (logSobolevInequality_uniformCube d hR).entropy_sq_le_of_contDiff_one
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (√d * R))
    (ae_iff.mp (ae_mem_closedBall_uniformCube d hR.le)) hf

end ContDiffOneExtension

/-! ### Base cases and negative-constant obstruction -/

section BaseCases

/-- **Negative-constant obstruction on uniform intervals**: for `a < b` and any `C < 0`, the
uniform probability measure `TauCeti.Probability.uniformMeasure a b` does not satisfy
`LogSobolevInequality` with constant `C`. -/
theorem not_logSobolevInequality_uniformMeasure_of_lt_zero {a b C : ℝ} (hab : a < b)
    (hC : C < 0) :
    ¬ (TauCeti.Probability.uniformMeasure a b).LogSobolevInequality C := by
  intro hLSI
  let μ := TauCeti.Probability.uniformMeasure a b
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let M : ℝ := max |a| |b|
  have hmem_abs : ∀ x ∈ Set.Ioc a b, |x| ≤ M := fun x hx ↦
    abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
  have hderiv (x : ℝ) : ‖fderiv ℝ (id : ℝ → ℝ) x‖ = 1 := by
    rw [fderiv_id, ContinuousLinearMap.norm_id]
  have hd_mem : MemLp (fun x : ℝ ↦ ‖fderiv ℝ (id : ℝ → ℝ) x‖) 2 μ := by
    simp_rw [hderiv]
    exact memLp_const 1
  have h2 : Integrable (fun x : ℝ ↦ (id x) ^ 2) μ :=
    Integrable.of_bound (continuous_id.pow 2).aestronglyMeasurable (M ^ 2)
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ by
        rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hmem_abs x hx) 2)
  have h2log : Integrable (fun x : ℝ ↦ (id x) ^ 2 * Real.log ((id x) ^ 2)) μ := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    refine Integrable.of_bound
      (Real.continuous_mul_log.comp (continuous_id.pow 2)).aestronglyMeasurable K
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ hK _ ⟨sq_nonneg _, ?_⟩)
    rw [id_eq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmem_abs x hx) 2
  have happly := hLSI.apply id contDiff_id hd_mem h2 h2log
  simp only [hderiv, one_pow, integral_const, probReal_univ, one_smul, mul_one] at happly
  have hnonneg : 0 ≤ μ.entropy (fun x : ℝ ↦ (id x) ^ 2) :=
    Measure.entropy_nonneg μ (.of_forall fun _ ↦ sq_nonneg _) h2 h2log
  linarith

/-- **Zero-dimensional cube base case**: in dimension `d = 0`, `EuclideanSpace ℝ (Fin 0)` is a
subsingleton, so `uniformCube 0 R` satisfies `LogSobolevInequality` for every real constant `C`
and every `R : ℝ`. -/
theorem logSobolevInequality_uniformCube_zero_dim (R C : ℝ) :
    (uniformCube 0 R).LogSobolevInequality C := by
  have : IsProbabilityMeasure (uniformCube 0 R) := isProbabilityMeasure_uniformCube_zero R
  exact logSobolevInequality_of_subsingleton (uniformCube 0 R) C

end BaseCases

end MeasureTheory.Measure
