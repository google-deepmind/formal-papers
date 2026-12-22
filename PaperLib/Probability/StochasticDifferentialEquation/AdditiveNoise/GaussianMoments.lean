module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multivariate Standard Brownian Motion, Diffusion Square Roots, and Gaussian Increment Moments

This module establishes reusable multivariate Gaussian and Brownian moment infrastructure for
additive-noise stochastic differential equations:

1. **Multivariate standard Brownian motion (`ProbabilityTheory.IsStandardBrownianVec`)**: a
   canonical predicate on processes `W : ℝ → Ω → EuclideanSpace ℝ (Fin d)` built directly on
   Mathlib's `IsPreBrownianReal`, requiring vanishing at `0`, continuous sample paths, measurable
   evaluations, pre-Brownian coordinates on `ℝ≥0`, and mutually independent coordinate processes.
   We establish its probability-measure, joint-measurability, coordinate-Brownian, increment-law,
   and multivariate Gaussian law APIs, together with unconditional existence witnesses on product
   Wiener space (for a single process and for arbitrary independent families) and a non-vacuity
   negative witness for `d ≥ 1`.
2. **Diffusion matrix square root (`ProbabilityTheory.diffSqrt`)**: defines
   `diffSqrt A = CFC.sqrt ((2 : ℝ) • A)` for finite square real matrices via Mathlib's continuous
   functional calculus (`MatrixOrder`), proving symmetry, positive semidefiniteness, the square
   identities `diffSqrt A * diffSqrt A = (2 : ℝ) • A` and
   `(diffSqrt A)ᵀ * diffSqrt A = (2 : ℝ) • A`, the trace identity
   `Matrix.trace ((diffSqrt A)ᵀ * diffSqrt A) = 2 * Matrix.trace A`, and closed forms at `0` and
   `1`.
3. **Sharp standard Gaussian moment recurrence and bound**: using the Gamma representation of
   `stdGaussianAbsMoment`, proves Stein's recurrence
   `stdGaussianAbsMoment q = (q - 1) * stdGaussianAbsMoment (q - 2)` for `1 < q` and the sharp
   Lyapunov-Stein moment bound `(stdGaussianAbsMoment q) ^ (1 / q) ≤ √(max 1 (q - 1))` for all
   `0 < q`.
4. **Multivariate Gaussian matrix-vector increment `L^q` bounds**: for any
   `B : Matrix (Fin d) (Fin m) ℝ`, any standard `m`-dimensional Brownian motion `W`, any
   `0 ≤ s ≤ t`, and any `0 < q`, proves `MemLp` integrability, the exact second-moment Frobenius
   isometry
   `∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ 2 ∂P = Matrix.trace (Bᵀ * B) * (t - s)`,
   and the sharp `L^q` bound
   `(∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q ∂P) ^ (1 / q) ≤`
   `√(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √(t - s)`,
   together with square-matrix `Matrix.toEuclideanCLM` and `diffSqrt` specializations.

## Main declarations

* `ProbabilityTheory.IsStandardBrownianVec`, `ProbabilityTheory.isStandardBrownianVec_iff`,
  `ProbabilityTheory.IsStandardBrownianVec.isProbabilityMeasure`,
  `ProbabilityTheory.IsStandardBrownianVec.measurable_uncurry`,
  `ProbabilityTheory.IsStandardBrownianVec.coord_isBrownianReal`,
  `ProbabilityTheory.IsStandardBrownianVec.hasLaw_coord_sub`,
  `ProbabilityTheory.IsStandardBrownianVec.hasLaw_coord_eval`,
  `ProbabilityTheory.IsStandardBrownianVec.iIndepFun_coord_sub`,
  `ProbabilityTheory.IsStandardBrownianVec.iIndepFun_coord_eval`,
  `ProbabilityTheory.IsStandardBrownianVec.hasLaw_sub_smul_stdGaussian`,
  `ProbabilityTheory.IsStandardBrownianVec.hasLaw_sub`,
  `ProbabilityTheory.IsStandardBrownianVec.hasLaw_eval`,
  `ProbabilityTheory.exists_isStandardBrownianVec`,
  `ProbabilityTheory.exists_iIndepFun_isStandardBrownianVec`,
  `ProbabilityTheory.not_isStandardBrownianVec_zero`,
  `ProbabilityTheory.exists_not_isStandardBrownianVec`.
* `ProbabilityTheory.diffSqrt`, `ProbabilityTheory.diffSqrt_def`,
  `ProbabilityTheory.diffSqrt_posSemidef`, `ProbabilityTheory.diffSqrt_isSymm`,
  `ProbabilityTheory.diffSqrt_mul_self`, `ProbabilityTheory.transpose_diffSqrt_mul_self`,
  `ProbabilityTheory.trace_transpose_mul_diffSqrt`, `ProbabilityTheory.diffSqrt_zero`,
  `ProbabilityTheory.diffSqrt_one`, `ProbabilityTheory.diffSqrt_of_not_posSemidef`,
  `ProbabilityTheory.trace_transpose_mul_self_eq_sum_sq`,
  `ProbabilityTheory.trace_transpose_mul_self_nonneg`.
* `ProbabilityTheory.stdGaussianAbsMoment_eq_sub_one_mul`,
  `ProbabilityTheory.rpow_stdGaussianAbsMoment_le_sqrt`,
  `ProbabilityTheory.rpow_stdGaussianAbsMoment_le_sqrt_max`.
* `ProbabilityTheory.IsStandardBrownianVec.hasLaw_toEuclideanLin_sub_coord`,
  `ProbabilityTheory.IsStandardBrownianVec.integral_abs_toEuclideanLin_sub_coord_rpow`,
  `ProbabilityTheory.IsStandardBrownianVec.integral_norm_toEuclideanLin_sub_sq`,
  `ProbabilityTheory.IsStandardBrownianVec.memLp_toEuclideanLin_sub`,
  `ProbabilityTheory.IsStandardBrownianVec.memLp_norm_toEuclideanLin_sub`,
  `ProbabilityTheory.IsStandardBrownianVec.memLp_norm_toEuclideanCLM_sub`,
  `ProbabilityTheory.IsStandardBrownianVec.rpow_integral_norm_toEuclideanLin_sub_le`,
  `ProbabilityTheory.IsStandardBrownianVec.rpow_integral_norm_toEuclideanCLM_sub_le`,
  `ProbabilityTheory.IsStandardBrownianVec.rpow_integral_norm_toEuclideanLin_le`,
  `ProbabilityTheory.IsStandardBrownianVec.rpow_integral_norm_toEuclideanCLM_le`,
  `ProbabilityTheory.IsStandardBrownianVec.rpow_integral_norm_diffSqrt_sub_le`.
-/

public section

open MeasureTheory Matrix WithLp
open scoped ENNReal NNReal Real Topology MatrixOrder

namespace ProbabilityTheory

/-! ### Standard multivariate Brownian motion -/

section StandardBrownianVec

/-- A stochastic process `W : ℝ → Ω → EuclideanSpace ℝ (Fin d)` is a **standard `d`-dimensional
Brownian motion** under `P` if every sample path starts at `0` and is continuous on `ℝ`, every
evaluation `W t` is measurable, each coordinate restricted to `ℝ≥0` is a real pre-Brownian motion
(`IsPreBrownianReal`), and the coordinate processes on `ℝ≥0` are mutually independent. -/
structure IsStandardBrownianVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop where
  /-- Every sample path starts at `0` at time `0`. -/
  init_zero : ∀ ω, W 0 ω = 0
  /-- Every sample path `t ↦ W t ω` is continuous on `ℝ`. -/
  continuous_path : ∀ ω, Continuous (fun t ↦ W t ω)
  /-- Each time-`t` evaluation `W t` is measurable. -/
  measurable_eval : ∀ t, Measurable (W t)
  /-- Each coordinate process on `ℝ≥0` is a real pre-Brownian motion under `P`. -/
  coord_preBrownian : ∀ i : Fin d, IsPreBrownianReal (fun (t : ℝ≥0) ω ↦ W t ω i) P
  /-- The coordinate processes on `ℝ≥0` are mutually independent under `P`. -/
  coord_indep : iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) ↦ W t ω i) P

/-- Expanded equivalence characterizing `IsStandardBrownianVec W P`. -/
@[grind =]
theorem isStandardBrownianVec_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} :
    IsStandardBrownianVec W P ↔
      (∀ ω, W 0 ω = 0) ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      (∀ t, Measurable (W t)) ∧
      (∀ i : Fin d, IsPreBrownianReal (fun (t : ℝ≥0) ω ↦ W t ω i) P) ∧
      iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) ↦ W t ω i) P :=
  ⟨fun h ↦ ⟨h.init_zero, h.continuous_path, h.measurable_eval, h.coord_preBrownian, h.coord_indep⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}

/-- Any measure supporting a standard `d`-dimensional Brownian motion is a probability measure. -/
theorem IsStandardBrownianVec.isProbabilityMeasure (hW : IsStandardBrownianVec W P) :
    IsProbabilityMeasure P :=
  hW.coord_indep.isProbabilityMeasure

/-- A standard `d`-dimensional Brownian motion is jointly measurable on `ℝ × Ω`. -/
theorem IsStandardBrownianVec.measurable_uncurry (hW : IsStandardBrownianVec W P) :
    Measurable (Function.uncurry W) :=
  measurable_uncurry_of_continuous_of_measurable hW.continuous_path hW.measurable_eval

/-- Each coordinate process of a standard `d`-dimensional Brownian motion is a real Brownian
motion (`IsBrownianReal`) on `ℝ≥0`. -/
theorem IsStandardBrownianVec.coord_isBrownianReal (hW : IsStandardBrownianVec W P) (i : Fin d) :
    IsBrownianReal (fun (t : ℝ≥0) ω ↦ W t ω i) P where
  toIsPreBrownianReal := hW.coord_preBrownian i
  cont := .of_forall fun ω ↦ by
    have hc : Continuous (fun t : ℝ≥0 ↦ W (t : ℝ) ω) :=
      (hW.continuous_path ω).comp NNReal.continuous_coe
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hc

/-- For `0 ≤ s ≤ t`, each coordinate increment `W t ω i - W s ω i` has law
`gaussianReal 0 ⟨t - s, _⟩`. -/
theorem IsStandardBrownianVec.hasLaw_coord_sub (hW : IsStandardBrownianVec W P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin d) :
    HasLaw (fun ω ↦ W t ω i - W s ω i) (gaussianReal 0 ⟨t - s, sub_nonneg.mpr hst⟩) P := by
  let s' : ℝ≥0 := ⟨s, hs⟩
  let t' : ℝ≥0 := ⟨t, hs.trans hst⟩
  have hlaw : HasLaw (fun ω ↦ W t ω i - W s ω i) (gaussianReal 0 (nnDist t'.val s'.val)) P :=
    (hW.coord_preBrownian i).hasLaw_sub t' s'
  have hdist : nnDist t'.val s'.val = ⟨t - s, sub_nonneg.mpr hst⟩ := by
    ext
    change |t - s| = t - s
    exact abs_of_nonneg (sub_nonneg.mpr hst)
  rwa [hdist] at hlaw

/-- For `0 ≤ t`, each coordinate evaluation `W t ω i` has law `gaussianReal 0 ⟨t, ht⟩`. -/
theorem IsStandardBrownianVec.hasLaw_coord_eval (hW : IsStandardBrownianVec W P)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    HasLaw (fun ω ↦ W t ω i) (gaussianReal 0 ⟨t, ht⟩) P := by
  simpa [hW.init_zero] using hW.hasLaw_coord_sub le_rfl ht i

/-- For `0 ≤ s ≤ t`, the coordinate increments `ω ↦ W t ω i - W s ω i` are mutually independent. -/
theorem IsStandardBrownianVec.iIndepFun_coord_sub (hW : IsStandardBrownianVec W P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    iIndepFun (fun (i : Fin d) ω ↦ W t ω i - W s ω i) P := by
  let s' : ℝ≥0 := ⟨s, hs⟩
  let t' : ℝ≥0 := ⟨t, hs.trans hst⟩
  have hmeas : ∀ _ : Fin d, Measurable (fun f : ℝ≥0 → ℝ ↦ f t' - f s') := fun _ ↦
    (measurable_pi_apply t').sub (measurable_pi_apply s')
  exact hW.coord_indep.comp (fun _ f ↦ f t' - f s') hmeas

/-- For `0 ≤ t`, the coordinate evaluations `ω ↦ W t ω i` are mutually independent. -/
theorem IsStandardBrownianVec.iIndepFun_coord_eval (hW : IsStandardBrownianVec W P)
    {t : ℝ} (ht : 0 ≤ t) :
    iIndepFun (fun (i : Fin d) ω ↦ W t ω i) P := by
  simpa [hW.init_zero] using hW.iIndepFun_coord_sub le_rfl ht

/-- For `0 ≤ s ≤ t`, the increment `W t - W s` has law
`(stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √(t - s) • x)`. -/
theorem IsStandardBrownianVec.hasLaw_sub_smul_stdGaussian (hW : IsStandardBrownianVec W P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ W t ω - W s ω)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √(t - s) • x)) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmeas_sub : Measurable (fun ω ↦ W t ω - W s ω) :=
    (hW.measurable_eval t).sub (hW.measurable_eval s)
  refine ⟨hmeas_sub.aemeasurable, ?_⟩
  have hcoord_meas : ∀ i : Fin d, Measurable (fun ω ↦ W t ω i - W s ω i) := fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval t)).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval s))
  have hpi : P.map (fun ω (i : Fin d) ↦ W t ω i - W s ω i) =
      Measure.pi (fun _ : Fin d ↦ gaussianReal 0 ⟨t - s, sub_nonneg.mpr hst⟩) := by
    rw [(hW.iIndepFun_coord_sub hs hst).map_fun_eq_pi_map fun i ↦ (hcoord_meas i).aemeasurable]
    congr 1
    funext i
    exact (hW.hasLaw_coord_sub hs hst i).map_eq
  have hcomp : (fun ω ↦ W t ω - W s ω) =
      (WithLp.toLp 2) ∘ (fun ω (i : Fin d) ↦ W t ω i - W s ω i) := by
    ext ω i
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (.of_eval hcoord_meas), hpi]
  have hscale : Measure.pi (fun _ : Fin d ↦ gaussianReal 0 ⟨t - s, sub_nonneg.mpr hst⟩) =
      (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map
        (fun (x : Fin d → ℝ) i ↦ √(t - s) * x i) := by
    symm
    rw [Measure.pi_map_pi fun _ : Fin d ↦ (measurable_const_mul √(t - s)).aemeasurable]
    congr 1
    funext i
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp [Real.sq_sqrt (sub_nonneg.mpr hst)]
      rfl
  rw [hscale, Measure.map_map (by fun_prop) (by fun_prop), ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- For `0 ≤ s ≤ t`, the increment `W t - W s` has multivariate Gaussian law
`multivariateGaussian 0 ((t - s) • (1 : Matrix (Fin d) (Fin d) ℝ))`. -/
theorem IsStandardBrownianVec.hasLaw_sub (hW : IsStandardBrownianVec W P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ W t ω - W s ω)
      (multivariateGaussian 0 ((t - s) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hsub := hW.hasLaw_sub_smul_stdGaussian hs hst
  have hsqrt : CFC.sqrt ((t - s) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      √(t - s) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine CFC.sqrt_unique (a := (t - s) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (b := √(t - s) • (1 : Matrix (Fin d) (Fin d) ℝ)) ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
        Real.mul_self_sqrt (sub_nonneg.mpr hst)]
    · exact (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg
  have hlaw_eq :
      multivariateGaussian 0 ((t - s) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √(t - s) • x) := by
    rw [multivariateGaussian, hsqrt]
    congr 1
    ext x i
    simp
  rwa [hlaw_eq]

/-- For `0 ≤ t`, the evaluation `W t` has multivariate Gaussian law
`multivariateGaussian 0 (t • (1 : Matrix (Fin d) (Fin d) ℝ))`. -/
theorem IsStandardBrownianVec.hasLaw_eval (hW : IsStandardBrownianVec W P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (W t) (multivariateGaussian 0 (t • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  simpa [hW.init_zero] using hW.hasLaw_sub le_rfl ht

end StandardBrownianVec

section StandardBrownianVecWitnesses

/-- **Unconditional existence of standard `d`-dimensional Brownian motion**: for every `d : ℕ`,
there exist a measurable space `Ω`, a probability measure `P`, and a process
`W : ℝ → Ω → EuclideanSpace ℝ (Fin d)` satisfying `IsStandardBrownianVec W P`. -/
theorem exists_isStandardBrownianVec (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)), IsStandardBrownianVec W P := by
  let Ω : Type := Fin d → (ℕ → C(unitInterval, ℝ))
  let P : Measure Ω := Measure.pi fun _ : Fin d ↦ stdWienerInfinitePi
  let W : ℝ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ WithLp.toLp 2 fun i ↦ gluedWienerProcess t.toNNReal (ω i)
  refine ⟨Ω, inferInstance, P, W, fun ω ↦ by ext i; simp [W], fun ω ↦ ?_, fun t ↦ ?_,
    fun i ↦ ?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <|
      continuous_pi fun i ↦ (continuous_gluedWienerProcess (ω i)).comp continuous_real_toNNReal
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp <|
      .of_eval fun i ↦ (measurable_gluedWienerProcess t.toNNReal).comp (measurable_pi_apply i)
  · have hmp : MeasurePreserving (fun ω : Ω ↦ ω i) P stdWienerInfinitePi :=
      measurePreserving_eval (fun _ : Fin d ↦ stdWienerInfinitePi) i
    refine ⟨fun I ↦ ?_⟩
    convert (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp.hasLaw using 1
    ext ω t; simp [W]
  · have hindep : iIndepFun (fun (i : Fin d) (ω : Ω) ↦ ω i) P :=
      iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hmeas : ∀ _ : Fin d,
        Measurable (fun (η : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) ↦ gluedWienerProcess t η) :=
      fun _ ↦ .of_eval fun t ↦ measurable_gluedWienerProcess t
    convert hindep.comp (fun _ η (t : ℝ≥0) ↦ gluedWienerProcess t η) hmeas using 1
    ext i ω t; simp [W]

/-- **Existence of an arbitrary independent family of standard `d`-dimensional Brownian motions**:
for every index type `ι` and dimension `d : ℕ`, there exist a probability space `(Ω, P)` and a
family `W : ι → ℝ → Ω → EuclideanSpace ℝ (Fin d)` of mutually independent standard `d`-dimensional
Brownian motions. -/
theorem exists_iIndepFun_isStandardBrownianVec.{u} (ι : Type u) (d : ℕ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ι → ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ k : ι, IsStandardBrownianVec (W k) P) ∧
      iIndepFun (fun (k : ι) ω (t : ℝ) ↦ W k t ω) P := by
  obtain ⟨Ω₀, mΩ₀, P₀, W₀, hW₀⟩ := exists_isStandardBrownianVec d
  let _ : MeasurableSpace Ω₀ := mΩ₀
  have : IsProbabilityMeasure P₀ := hW₀.isProbabilityMeasure
  let Ω : Type u := ι → Ω₀
  let P : Measure Ω := Measure.infinitePi fun _ : ι ↦ P₀
  let W : ι → ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun k t ω ↦ W₀ t (ω k)
  refine ⟨Ω, inferInstance, P, W, fun k ↦ ?_, ?_⟩
  · have hmp : MeasurePreserving (fun ω : Ω ↦ ω k) P P₀ :=
      measurePreserving_eval_infinitePi (fun _ : ι ↦ P₀) k
    have hproj : Measurable (fun ω : Ω ↦ ω k) := measurable_pi_apply k
    refine ⟨fun ω ↦ hW₀.init_zero (ω k), fun ω ↦ hW₀.continuous_path (ω k),
      fun t ↦ (hW₀.measurable_eval t).comp hproj,
      fun i ↦ ⟨fun I ↦ ((hW₀.coord_preBrownian i).hasLaw I).comp hmp.hasLaw⟩, ?_⟩
    have hmeas : ∀ i : Fin d, Measurable (fun (η : Ω₀) (t : ℝ≥0) ↦ W₀ t η i) := fun i ↦
      .of_eval fun t ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₀.measurable_eval t)
    have hmap : P.map (fun ω : Ω ↦ ω k) = P₀ := hmp.map_eq
    change iIndepFun (fun i ↦ (fun (η : Ω₀) (t : ℝ≥0) ↦ W₀ t η i) ∘ fun ω : Ω ↦ ω k) P
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ ((hmeas i).comp hproj).aemeasurable]
    have hlhs : P.map (fun ω (i : Fin d) (t : ℝ≥0) ↦ W₀ t (ω k) i) =
        P₀.map (fun η (i : Fin d) (t : ℝ≥0) ↦ W₀ t η i) := by
      rw [← hmap, Measure.map_map (.of_eval hmeas) hproj]; rfl
    change P.map (fun ω (i : Fin d) (t : ℝ≥0) ↦ W₀ t (ω k) i) = _
    rw [hlhs, hW₀.coord_indep.map_fun_eq_pi_map fun i ↦ (hmeas i).aemeasurable]
    congr 1; funext i; rw [← hmap, Measure.map_map (hmeas i) hproj]
  · have hindep : iIndepFun (fun (k : ι) (ω : Ω) ↦ ω k) P :=
      TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ι ↦ P₀)
    exact hindep.comp (fun _ η t ↦ W₀ t η) fun _ ↦ .of_eval fun t ↦ hW₀.measurable_eval t

/-- For `d ≥ 1`, the identically zero process is not a standard `d`-dimensional Brownian motion
under any measure `P`. -/
theorem not_isStandardBrownianVec_zero {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    ¬ IsStandardBrownianVec (fun (_ : ℝ) (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin d))) P := by
  intro hW
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hlaw : HasLaw (fun _ : Ω ↦ (0 : ℝ)) (gaussianReal 0 1) P :=
    hW.hasLaw_coord_eval zero_le_one ⟨0, hd⟩
  have hvar := hlaw.variance_eq
  rw [variance_id_gaussianReal, variance_eq_integral aemeasurable_const] at hvar
  simp at hvar

/-- Non-vacuity negative witness: for every `d ≥ 1`, there exist a nontrivial probability space and
a continuous process starting at `0` that fails `IsStandardBrownianVec`. -/
theorem exists_not_isStandardBrownianVec {d : ℕ} (hd : 0 < d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ ω, W 0 ω = 0) ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧ ¬ IsStandardBrownianVec W P :=
  ⟨ℝ, inferInstance, inferInstance, Measure.dirac 0, inferInstance, fun _ _ ↦ 0,
    fun _ ↦ rfl, fun _ ↦ continuous_const, not_isStandardBrownianVec_zero hd (Measure.dirac 0)⟩

end StandardBrownianVecWitnesses

/-! ### Diffusion matrix square root and Frobenius trace identity -/

section DiffusionSqrt

/-- Frobenius trace identity: `Matrix.trace (Bᵀ * B) = ∑ i, ∑ j, (B i j) ^ 2`. -/
theorem trace_transpose_mul_self_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    Matrix.trace (Bᵀ * B) = ∑ i : m, ∑ j : n, (B i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- For any real matrix `B`, `0 ≤ Matrix.trace (Bᵀ * B)`. -/
theorem trace_transpose_mul_self_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    0 ≤ Matrix.trace (Bᵀ * B) := by
  rw [trace_transpose_mul_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Diffusion square root `√(2 A)` of a real square matrix `A`, defined via the continuous
functional calculus `CFC.sqrt ((2 : ℝ) • A)`. For `A.PosSemidef`, this is the unique symmetric
positive semidefinite matrix satisfying `diffSqrt A * diffSqrt A = (2 : ℝ) • A`. -/
noncomputable def diffSqrt (A : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt ((2 : ℝ) • A)

/-- Definitional expansion of `ProbabilityTheory.diffSqrt`. -/
theorem diffSqrt_def (A : Matrix n n ℝ) :
    diffSqrt A = CFC.sqrt ((2 : ℝ) • A) := by rfl

/-- `diffSqrt A` is always positive semidefinite. -/
theorem diffSqrt_posSemidef (A : Matrix n n ℝ) : (diffSqrt A).PosSemidef :=
  (CFC.sqrt_nonneg ((2 : ℝ) • A)).posSemidef

/-- `diffSqrt A` is always symmetric. -/
theorem diffSqrt_isSymm (A : Matrix n n ℝ) : (diffSqrt A).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (diffSqrt_posSemidef A).isHermitian

/-- For positive semidefinite `A`, `diffSqrt A * diffSqrt A = (2 : ℝ) • A`. -/
theorem diffSqrt_mul_self {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    diffSqrt A * diffSqrt A = (2 : ℝ) • A := by
  rw [diffSqrt_def]
  exact CFC.sqrt_mul_sqrt_self ((2 : ℝ) • A) (hA.smul (by norm_num : (0 : ℝ) ≤ 2)).nonneg

/-- For positive semidefinite `A`, `(diffSqrt A)ᵀ * diffSqrt A = (2 : ℝ) • A`. -/
theorem transpose_diffSqrt_mul_self {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (diffSqrt A)ᵀ * diffSqrt A = (2 : ℝ) • A := by
  rw [(diffSqrt_isSymm A).eq, diffSqrt_mul_self hA]

/-- For positive semidefinite `A`,
`Matrix.trace ((diffSqrt A)ᵀ * diffSqrt A) = 2 * Matrix.trace A`. -/
theorem trace_transpose_mul_diffSqrt {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    Matrix.trace ((diffSqrt A)ᵀ * diffSqrt A) = 2 * Matrix.trace A := by
  rw [transpose_diffSqrt_mul_self hA, Matrix.trace_smul, smul_eq_mul]

/-- `diffSqrt 0 = 0`. -/
@[simp]
theorem diffSqrt_zero : diffSqrt (0 : Matrix n n ℝ) = 0 := by
  simp [diffSqrt_def]

/-- `diffSqrt 1 = √2 • 1`. -/
@[simp]
theorem diffSqrt_one : diffSqrt (1 : Matrix n n ℝ) = √(2 : ℝ) • (1 : Matrix n n ℝ) := by
  rw [diffSqrt_def]
  refine CFC.sqrt_unique (a := (2 : ℝ) • (1 : Matrix n n ℝ))
    (b := √(2 : ℝ) • (1 : Matrix n n ℝ)) ?_ ?_
  · rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, Real.mul_self_sqrt zero_le_two]
  · exact (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg 2)).nonneg

/-- Outside the positive semidefinite cone, `diffSqrt A = 0`. -/
theorem diffSqrt_of_not_posSemidef {A : Matrix n n ℝ} (hA : ¬ A.PosSemidef) :
    diffSqrt A = 0 := by
  rw [diffSqrt_def]
  refine CFC.sqrt_of_not_nonneg fun h2A ↦ hA ?_
  have hhalf : ((2 : ℝ)⁻¹ • ((2 : ℝ) • A)).PosSemidef :=
    h2A.posSemidef.smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  simpa [smul_smul] using hhalf

end DiffusionSqrt

/-! ### Sharp standard Gaussian moment recurrence and bound -/

section StdGaussianMomentBound

/-- Stein's recurrence for standard Gaussian absolute moments: for every `1 < q`,
`stdGaussianAbsMoment q = (q - 1) * stdGaussianAbsMoment (q - 2)`. -/
theorem stdGaussianAbsMoment_eq_sub_one_mul {q : ℝ} (hq : 1 < q) :
    stdGaussianAbsMoment q = (q - 1) * stdGaussianAbsMoment (q - 2) := by
  have hq1 : -1 < q := by linarith
  have hq2 : -1 < q - 2 := by linarith
  rw [stdGaussianAbsMoment_eq_gamma hq1, stdGaussianAbsMoment_eq_gamma hq2]
  have harg : (q + 1) / 2 = (q - 1) / 2 + 1 := by ring
  have hne : (q - 1) / 2 ≠ 0 := by linarith
  have hgam : Real.Gamma ((q + 1) / 2) = ((q - 1) / 2) * Real.Gamma ((q - 1) / 2) := by
    rw [harg, Real.Gamma_add_one hne]
  have hpow : (2 : ℝ) ^ (q / 2) = (2 : ℝ) ^ ((q - 2) / 2) * 2 := by
    rw [show q / 2 = (q - 2) / 2 + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
  have harg2 : (q - 2 + 1) / 2 = (q - 1) / 2 := by ring
  rw [hgam, hpow, harg2]
  ring

private lemma eLpNorm_eq_rpow_integral_of_integrable {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {f : α → E} {q : ℝ} (hq : 0 < q)
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun ω ↦ ‖f ω‖ ^ q) μ) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal = (∫ ω, ‖f ω‖ ^ q ∂μ) ^ (1 / q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq.le]
  have hlint := ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hcongr : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂μ = ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ q) ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw [hcongr, ← hlint, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

private lemma eLpNorm_id_gaussianReal_eq {p : ℝ} (hp : 0 < p) :
    (eLpNorm (fun z : ℝ ↦ z) (ENNReal.ofReal p) (gaussianReal 0 1)).toReal =
      (stdGaussianAbsMoment p) ^ (1 / p) := by
  simpa only [Real.norm_eq_abs, stdGaussianAbsMoment_def] using
    eLpNorm_eq_rpow_integral_of_integrable hp measurable_id'.aestronglyMeasurable
      (integrable_abs_rpow_gaussianReal 1 hp.le)

private lemma rpow_stdGaussianAbsMoment_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (stdGaussianAbsMoment p) ^ (1 / p) ≤ (stdGaussianAbsMoment q) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  rw [← eLpNorm_id_gaussianReal_eq hp, ← eLpNorm_id_gaussianReal_eq hq]
  have hmem : MemLp (fun z : ℝ ↦ z) (ENNReal.ofReal q) (gaussianReal 0 1) :=
    (TauCeti.memLp_ofReal_iff_integrable_norm_rpow hq measurable_id'.aestronglyMeasurable).mpr
      (by simpa only [Real.norm_eq_abs] using integrable_abs_rpow_gaussianReal 1 hq.le)
  exact ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq))

/-- Sharp standard Gaussian moment bound for `q ≥ 2`:
`(stdGaussianAbsMoment q) ^ (1 / q) ≤ √(q - 1)`. -/
theorem rpow_stdGaussianAbsMoment_le_sqrt {q : ℝ} (hq : 2 ≤ q) :
    (stdGaussianAbsMoment q) ^ (1 / q) ≤ √(q - 1) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · norm_num
  · have hq0 : 0 < q := by linarith
    have hq2_pos : 0 < q - 2 := by linarith
    have hM_pos : 0 < stdGaussianAbsMoment q := stdGaussianAbsMoment_pos (by linarith)
    have hmono : (stdGaussianAbsMoment (q - 2)) ^ (1 / (q - 2)) ≤
        (stdGaussianAbsMoment q) ^ (1 / q) :=
      rpow_stdGaussianAbsMoment_mono hq2_pos (by linarith)
    have hlyap : stdGaussianAbsMoment (q - 2) ≤ (stdGaussianAbsMoment q) ^ ((q - 2) / q) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (stdGaussianAbsMoment_nonneg _) _) hmono
        hq2_pos.le
      rw [← Real.rpow_mul (stdGaussianAbsMoment_nonneg _),
        ← Real.rpow_mul (stdGaussianAbsMoment_nonneg _),
        one_div_mul_cancel hq2_pos.ne', Real.rpow_one, one_div_mul_eq_div] at hpow
      exact hpow
    have hstein : stdGaussianAbsMoment q = (q - 1) * stdGaussianAbsMoment (q - 2) :=
      stdGaussianAbsMoment_eq_sub_one_mul (by linarith)
    have hbound : stdGaussianAbsMoment q ≤ (q - 1) * (stdGaussianAbsMoment q) ^ ((q - 2) / q) := by
      calc stdGaussianAbsMoment q
          = (q - 1) * stdGaussianAbsMoment (q - 2) := hstein
        _ ≤ (q - 1) * (stdGaussianAbsMoment q) ^ ((q - 2) / q) :=
            mul_le_mul_of_nonneg_left hlyap (by linarith)
    have hpow_pos : 0 < (stdGaussianAbsMoment q) ^ ((q - 2) / q) :=
      Real.rpow_pos_of_pos hM_pos _
    have hdiv : (stdGaussianAbsMoment q) ^ (2 / q) ≤ q - 1 := by
      have h1 : stdGaussianAbsMoment q / (stdGaussianAbsMoment q) ^ ((q - 2) / q) ≤ q - 1 :=
        (div_le_iff₀ hpow_pos).mpr hbound
      have h2 : stdGaussianAbsMoment q / (stdGaussianAbsMoment q) ^ ((q - 2) / q) =
          (stdGaussianAbsMoment q) ^ (2 / q) := by
        have hsub : (stdGaussianAbsMoment q) ^ (1 : ℝ) /
            (stdGaussianAbsMoment q) ^ ((q - 2) / q) =
            (stdGaussianAbsMoment q) ^ (1 - (q - 2) / q) :=
          (Real.rpow_sub hM_pos 1 ((q - 2) / q)).symm
        rw [Real.rpow_one] at hsub
        rw [hsub]
        congr 1
        field_simp [hq0.ne']
        ring
      rwa [h2] at h1
    have hsqrt := Real.sqrt_le_sqrt hdiv
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le,
      show 2 / q * (1 / 2) = 1 / q by field_simp [hq0.ne']] at hsqrt

/-- Sharp standard Gaussian moment bound for all `0 < q`:
`(stdGaussianAbsMoment q) ^ (1 / q) ≤ √(max 1 (q - 1))`. -/
theorem rpow_stdGaussianAbsMoment_le_sqrt_max {q : ℝ} (hq : 0 < q) :
    (stdGaussianAbsMoment q) ^ (1 / q) ≤ √(max 1 (q - 1)) := by
  by_cases hq2 : 2 ≤ q
  · rw [max_eq_right (by linarith)]
    exact rpow_stdGaussianAbsMoment_le_sqrt hq2
  · push Not at hq2
    rw [max_eq_left (by linarith), Real.sqrt_one]
    calc (stdGaussianAbsMoment q) ^ (1 / q)
        ≤ (stdGaussianAbsMoment 2) ^ (1 / (2 : ℝ)) := rpow_stdGaussianAbsMoment_mono hq hq2.le
      _ = 1 := by simp

end StdGaussianMomentBound

/-! ### Multivariate Gaussian matrix-vector increment `L^q` bounds -/

section GaussianIncrementLq

variable {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
  {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}

/-- For `0 ≤ s ≤ t` and any matrix `B : Matrix (Fin d) (Fin m) ℝ`, the `i`-th coordinate of
`Matrix.toEuclideanLin B (W t ω - W s ω)` has centered Gaussian law with variance
`(t - s) * ∑ j, (B i j) ^ 2`. -/
theorem IsStandardBrownianVec.hasLaw_toEuclideanLin_sub_coord (hW : IsStandardBrownianVec W P)
    (B : Matrix (Fin d) (Fin m) ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin d) :
    HasLaw (fun ω ↦ Matrix.toEuclideanLin B (W t ω - W s ω) i)
      (gaussianReal 0 ⟨(t - s) * ∑ j : Fin m, (B i j) ^ 2,
        mul_nonneg (sub_nonneg.mpr hst) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let c : Fin m → ℝ := fun j ↦ B i j
  let X : Fin m → Ω → ℝ := fun j ω ↦ c j * (W t ω j - W s ω j)
  have hX_meas : ∀ j : Fin m, Measurable (X j) := fun j ↦
    measurable_const.mul
      (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable.comp (hW.measurable_eval t)).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable.comp (hW.measurable_eval s)))
  have hX_indep : iIndepFun X P :=
    (hW.iIndepFun_coord_sub hs hst).comp (fun j x ↦ c j * x) fun j ↦ measurable_const_mul _
  let vj : Fin m → ℝ≥0 := fun j ↦
    ⟨(c j) ^ 2 * (t - s), mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hst)⟩
  have hX_law : ∀ j : Fin m, HasLaw (X j) (gaussianReal 0 (vj j)) P := fun j ↦ by
    have hmul := gaussianReal_const_mul (hW.hasLaw_coord_sub hs hst j) (c j)
    have hvar : NNReal.mk ((c j) ^ 2) (sq_nonneg _) * ⟨t - s, sub_nonneg.mpr hst⟩ = vj j := by
      ext
      rfl
    simpa only [mul_zero, hvar] using hmul
  have heq : (fun ω ↦ Matrix.toEuclideanLin B (W t ω - W s ω) i) =
      fun ω ↦ ∑ j : Fin m, X j ω := by
    ext ω
    simp [X, c, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  have hsum_meas : Measurable (fun ω ↦ ∑ j : Fin m, X j ω) :=
    Finset.measurable_sum _ fun j _ ↦ hX_meas j
  refine ⟨hsum_meas.aemeasurable, ?_⟩
  let v : ℝ≥0 := ⟨(t - s) * ∑ j : Fin m, (c j) ^ 2,
    mul_nonneg (sub_nonneg.mpr hst) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  have : IsProbabilityMeasure (P.map (fun ω ↦ ∑ j : Fin m, X j ω)) :=
    (Measure.isProbabilityMeasure_map_iff hsum_meas.aemeasurable).mpr inferInstance
  have : IsFiniteMeasure (gaussianReal 0 v) := inferInstance
  change P.map (fun ω ↦ ∑ j : Fin m, X j ω) = gaussianReal 0 v
  refine Measure.ext_of_charFun (funext fun u : ℝ ↦ ?_)
  rw [hX_indep.charFun_map_fun_sum_eq_prod fun j ↦ (hX_meas j).aemeasurable, Finset.prod_apply,
    charFun_gaussianReal]
  have hprod : ∏ j : Fin m, charFun (P.map (X j)) u =
      ∏ j : Fin m, Complex.exp (↑u * ↑(0 : ℝ) * Complex.I - ↑(vj j : ℝ) * ↑u ^ 2 / 2) :=
    Finset.prod_congr rfl fun j _ ↦ (hX_law j).map_eq ▸ charFun_gaussianReal u
  rw [hprod, ← Complex.exp_sum]
  congr 1
  have hv_sum : (v : ℝ) = ∑ j : Fin m, (vj j : ℝ) := by
    change (t - s) * ∑ j : Fin m, (c j) ^ 2 = ∑ j : Fin m, (c j) ^ 2 * (t - s)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hv_sum]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_sum,
    Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]

/-- Exact `q`-th absolute moment of each coordinate of `Matrix.toEuclideanLin B (W t - W s)` for
`0 < q` and `0 ≤ s ≤ t`. -/
theorem IsStandardBrownianVec.integral_abs_toEuclideanLin_sub_coord_rpow
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin m) ℝ)
    {s t q : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hq : 0 < q) (i : Fin d) :
    ∫ ω, |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ q ∂P =
      stdGaussianAbsMoment q * ((t - s) * ∑ j : Fin m, (B i j) ^ 2) ^ (q / 2) := by
  set v : ℝ≥0 := ⟨(t - s) * ∑ j : Fin m, (B i j) ^ 2,
    mul_nonneg (sub_nonneg.mpr hst) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  have hlaw := hW.hasLaw_toEuclideanLin_sub_coord B hs hst i
  have hcomp : ∫ ω, |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ q ∂P =
      ∫ z : ℝ, |z| ^ q ∂gaussianReal 0 v :=
    hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ q) (by fun_prop)
  rw [hcomp]
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hq.ne']
    have hv0 : (t - s) * ∑ j : Fin m, (B i j) ^ 2 = 0 := congrArg NNReal.toReal hv
    rw [hv0, Real.zero_rpow (by positivity), mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext
        simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ q) = fun x : ℝ ↦ (v : ℝ) ^ (q / 2) * |x| ^ q :=
      funext fun x ↦ by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg x), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (NNReal.coe_nonneg v), show 1 / 2 * q = q / 2 by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]
    rfl

private lemma integrable_abs_toEuclideanLin_sub_coord_rpow
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin m) ℝ)
    {s t q : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hq : 0 ≤ q) (i : Fin d) :
    Integrable (fun ω ↦ |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ q) P := by
  have hlaw := hW.hasLaw_toEuclideanLin_sub_coord B hs hst i
  have hg := integrable_abs_rpow_gaussianReal
    ⟨(t - s) * ∑ j : Fin m, (B i j) ^ 2,
      mul_nonneg (sub_nonneg.mpr hst) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩ hq
  rw [← hlaw.map_eq] at hg
  exact (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg

/-- Exact second-moment Frobenius isometry for `Matrix.toEuclideanLin B (W t - W s)`:
`∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ 2 ∂P = Matrix.trace (Bᵀ * B) * (t - s)`. -/
theorem IsStandardBrownianVec.integral_norm_toEuclideanLin_sub_sq
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin m) ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ 2 ∂P =
      Matrix.trace (Bᵀ * B) * (t - s) := by
  have hsq : ∀ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ 2 =
      ∑ i : Fin d, |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ (2 : ℝ) := fun ω ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_two, sq_abs]
  simp_rw [hsq]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_abs_toEuclideanLin_sub_coord_rpow hW B hs hst zero_le_two i]
  simp_rw [hW.integral_abs_toEuclideanLin_sub_coord_rpow B hs hst two_pos,
    stdGaussianAbsMoment_two, one_mul, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  rw [← Finset.mul_sum, mul_comm, trace_transpose_mul_self_eq_sum_sq]

private lemma integrable_norm_toEuclideanLin_sub_rpow
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin m) ℝ)
    {s t q : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hq : 0 < q) :
    Integrable (fun ω ↦ ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q) P := by
  have hmeas : Measurable (fun ω ↦ Matrix.toEuclideanLin B (W t ω - W s ω)) :=
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
      ((hW.measurable_eval t).sub (hW.measurable_eval s))
  have hdom : ∀ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q ≤
      (d : ℝ) ^ (q / 2) * ∑ i : Fin d, |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ q := by
    intro ω
    have hnorm : ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q =
        (∑ i : Fin d, |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ 2) ^ (q / 2) := by
      conv_lhs =>
        rw [show q = (2 : ℝ) * (q / 2) by ring, Real.rpow_mul (norm_nonneg _), Real.rpow_two,
          EuclideanSpace.real_norm_sq_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
    rw [hnorm]
    rcases eq_or_ne d 0 with rfl | hd
    · simp [Real.zero_rpow (by positivity : q / 2 ≠ 0)]
    · have hhd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin d ↦ |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ 2)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩)
      have hsum_le : ∑ i : Fin d, |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ 2 ≤
          (d : ℝ) * |Matrix.toEuclideanLin B (W t ω - W s ω) i₀| ^ 2 := by
        calc ∑ i : Fin d, |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ 2
            ≤ ∑ _i : Fin d, |Matrix.toEuclideanLin B (W t ω - W s ω) i₀| ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
          _ = (d : ℝ) * |Matrix.toEuclideanLin B (W t ω - W s ω) i₀| ^ 2 := by simp
      calc (∑ i : Fin d, |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ 2) ^ (q / 2)
          ≤ ((d : ℝ) * |Matrix.toEuclideanLin B (W t ω - W s ω) i₀| ^ 2) ^ (q / 2) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le (by positivity)
        _ = (d : ℝ) ^ (q / 2) * |Matrix.toEuclideanLin B (W t ω - W s ω) i₀| ^ q := by
            rw [Real.mul_rpow hhd.le (sq_nonneg _), ← Real.rpow_natCast,
              ← Real.rpow_mul (abs_nonneg _)]
            simp [show (2 : ℝ) * (q / 2) = q by ring]
        _ ≤ (d : ℝ) ^ (q / 2) * ∑ i : Fin d, |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ q :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
                (Finset.mem_univ i₀))
              (Real.rpow_nonneg hhd.le _)
  have hint_rhs : Integrable
      (fun ω ↦ (d : ℝ) ^ (q / 2) *
        ∑ i : Fin d, |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ q) P :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_abs_toEuclideanLin_sub_coord_rpow hW B hs hst hq.le i).const_mul _
  exact hint_rhs.mono' (hmeas.norm.pow_const q).aestronglyMeasurable (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hdom ω)

/-- `Matrix.toEuclideanLin B (W t - W s)` belongs to `L^q(P)` for every `0 < q` and `0 ≤ s ≤ t`. -/
theorem IsStandardBrownianVec.memLp_toEuclideanLin_sub
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin m) ℝ)
    {s t q : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hq : 0 < q) :
    MemLp (fun ω ↦ Matrix.toEuclideanLin B (W t ω - W s ω)) (ENNReal.ofReal q) P := by
  have hmeas : Measurable (fun ω ↦ Matrix.toEuclideanLin B (W t ω - W s ω)) :=
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
      ((hW.measurable_eval t).sub (hW.measurable_eval s))
  exact (TauCeti.memLp_ofReal_iff_integrable_norm_rpow hq hmeas.aestronglyMeasurable).mpr
    (integrable_norm_toEuclideanLin_sub_rpow hW B hs hst hq)

/-- `ω ↦ ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖` belongs to `L^q(P)` for every `0 < q` and
`0 ≤ s ≤ t`. -/
theorem IsStandardBrownianVec.memLp_norm_toEuclideanLin_sub
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin m) ℝ)
    {s t q : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hq : 0 < q) :
    MemLp (fun ω ↦ ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖) (ENNReal.ofReal q) P :=
  (hW.memLp_toEuclideanLin_sub B hs hst hq).norm

/-- Square-matrix specialization: `ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (W t ω - W s ω)‖`
belongs to `L^q(P)` for every `0 < q` and `0 ≤ s ≤ t`. -/
theorem IsStandardBrownianVec.memLp_norm_toEuclideanCLM_sub
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (B : Matrix (Fin d) (Fin d) ℝ) {s t q : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hq : 0 < q) :
    MemLp (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (W t ω - W s ω)‖) (ENNReal.ofReal q) P :=
  hW.memLp_norm_toEuclideanLin_sub B hs hst hq

/-- **Multivariate Gaussian increment `L^q` moment bound**:
for any rectangular matrix `B : Matrix (Fin d) (Fin m) ℝ`, any standard `m`-dimensional Brownian
motion `W`, any `0 ≤ s ≤ t`, and any `0 < q`,
`(∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q ∂P) ^ (1 / q) ≤`
`√(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √(t - s)`. -/
theorem IsStandardBrownianVec.rpow_integral_norm_toEuclideanLin_sub_le
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin m) ℝ)
    {s t q : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hq : 0 < q) :
    (∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q ∂P) ^ (1 / q) ≤
      √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √(t - s) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmeas_vec : Measurable (fun ω ↦ Matrix.toEuclideanLin B (W t ω - W s ω)) :=
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
      ((hW.measurable_eval t).sub (hW.measurable_eval s))
  by_cases hq2 : 2 ≤ q
  · rw [max_eq_right (by linarith)]
    have hr : 1 ≤ q / 2 := by linarith
    have hr_pos : 0 < q / 2 := by linarith
    let Y : Fin d → Ω → ℝ := fun i ω ↦ (Matrix.toEuclideanLin B (W t ω - W s ω) i) ^ 2
    have hY_meas : ∀ i : Fin d, AEStronglyMeasurable (Y i) P := fun i ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp hmeas_vec).pow_const
        2).aestronglyMeasurable
    have hY_norm_eq : ∀ (i : Fin d) ω,
        ‖Y i ω‖ ^ (q / 2) = |Matrix.toEuclideanLin B (W t ω - W s ω) i| ^ q := fun i ω ↦ by
      simp only [Y, Real.norm_eq_abs, abs_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      simp [show (2 : ℝ) * (q / 2) = q by ring]
    have hY_int : ∀ i : Fin d, Integrable (fun ω ↦ ‖Y i ω‖ ^ (q / 2)) P := fun i ↦ by
      simpa only [hY_norm_eq i] using
        integrable_abs_toEuclideanLin_sub_coord_rpow hW B hs hst hq.le i
    have hY_mem : ∀ i : Fin d, MemLp (Y i) (ENNReal.ofReal (q / 2)) P := fun i ↦
      (TauCeti.memLp_ofReal_iff_integrable_norm_rpow hr_pos (hY_meas i)).mpr (hY_int i)
    have hsum_norm : ∀ ω, ‖(∑ i : Fin d, Y i) ω‖ ^ (q / 2) =
        ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q := fun ω ↦ by
      have hpt : (∑ i : Fin d, Y i) ω = ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ 2 := by
        simp [Y, EuclideanSpace.real_norm_sq_eq]
      rw [hpt, Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)]
      simp [show (2 : ℝ) * (q / 2) = q by ring]
    have hsum_mem : MemLp (∑ i : Fin d, Y i) (ENNReal.ofReal (q / 2)) P :=
      memLp_finsetSum' Finset.univ fun i _ ↦ hY_mem i
    have htri_real : (eLpNorm (∑ i : Fin d, Y i) (ENNReal.ofReal (q / 2)) P).toReal ≤
        ∑ i : Fin d, (eLpNorm (Y i) (ENNReal.ofReal (q / 2)) P).toReal := by
      rw [← ENNReal.toReal_sum fun i _ ↦ (hY_mem i).eLpNorm_lt_top.ne]
      exact ENNReal.toReal_mono
        (ENNReal.sum_lt_top.mpr fun i _ ↦ (hY_mem i).eLpNorm_lt_top).ne
        (eLpNorm_sum_le (by simpa using ENNReal.ofReal_le_ofReal hr))
    have hlhs_eq : (eLpNorm (∑ i : Fin d, Y i) (ENNReal.ofReal (q / 2)) P).toReal =
        (∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q ∂P) ^ (2 / q) := by
      have hint_sum : Integrable (fun ω ↦ ‖(∑ i : Fin d, Y i) ω‖ ^ (q / 2)) P := by
        simpa only [hsum_norm] using integrable_norm_toEuclideanLin_sub_rpow hW B hs hst hq
      rw [eLpNorm_eq_rpow_integral_of_integrable hr_pos hsum_mem.aestronglyMeasurable hint_sum,
        show 1 / (q / 2) = 2 / q by ring]
      simp_rw [hsum_norm]
    have hrhs_le : ∀ i : Fin d,
        (eLpNorm (Y i) (ENNReal.ofReal (q / 2)) P).toReal ≤
          (q - 1) * ((t - s) * ∑ j : Fin m, (B i j) ^ 2) := fun i ↦ by
      rw [eLpNorm_eq_rpow_integral_of_integrable hr_pos (hY_meas i) (hY_int i),
        show 1 / (q / 2) = 2 / q by ring]
      simp_rw [hY_norm_eq i]
      rw [hW.integral_abs_toEuclideanLin_sub_coord_rpow B hs hst hq i]
      have hv_nn : 0 ≤ (t - s) * ∑ j : Fin m, (B i j) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hst) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Real.mul_rpow (stdGaussianAbsMoment_nonneg q) (Real.rpow_nonneg hv_nn _),
        ← Real.rpow_mul hv_nn, show q / 2 * (2 / q) = 1 by field_simp [hq.ne'], Real.rpow_one]
      have hM : (stdGaussianAbsMoment q) ^ (2 / q) ≤ q - 1 := by
        have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (stdGaussianAbsMoment_nonneg q) _)
          (rpow_stdGaussianAbsMoment_le_sqrt hq2) 2
        rw [Real.sq_sqrt (by linarith), ← Real.rpow_natCast,
          ← Real.rpow_mul (stdGaussianAbsMoment_nonneg q),
          show 1 / q * ((2 : ℕ) : ℝ) = 2 / q by norm_num; ring] at h2
        exact h2
      exact mul_le_mul_of_nonneg_right hM hv_nn
    have hsq_bound :
        (∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q ∂P) ^ (2 / q) ≤
          (q - 1) * Matrix.trace (Bᵀ * B) * (t - s) := by
      calc (∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q ∂P) ^ (2 / q)
          ≤ ∑ i : Fin d, (eLpNorm (Y i) (ENNReal.ofReal (q / 2)) P).toReal := hlhs_eq ▸ htri_real
        _ ≤ ∑ i : Fin d, (q - 1) * ((t - s) * ∑ j : Fin m, (B i j) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hrhs_le i
        _ = (q - 1) * Matrix.trace (Bᵀ * B) * (t - s) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, trace_transpose_mul_self_eq_sum_sq]; ring
    have hsqrt := Real.sqrt_le_sqrt hsq_bound
    have hint_nn : 0 ≤ ∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ q ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hint_nn,
      show 2 / q * (1 / 2) = 1 / q by field_simp [hq.ne'],
      Real.sqrt_mul (mul_nonneg (by linarith) (trace_transpose_mul_self_nonneg B)),
      Real.sqrt_mul (by linarith)] at hsqrt
  · push Not at hq2
    rw [max_eq_left (by linarith), Real.sqrt_one, one_mul]
    have hmem2 := hW.memLp_toEuclideanLin_sub B hs hst two_pos
    have hmono := ENNReal.toReal_mono hmem2.eLpNorm_lt_top.ne
      (eLpNorm_le_eLpNorm_of_exponent_le (f := fun ω ↦ Matrix.toEuclideanLin B (W t ω - W s ω))
        (μ := P) (ENNReal.ofReal_le_ofReal hq2.le))
    rw [eLpNorm_eq_rpow_integral_of_integrable hq hmeas_vec.aestronglyMeasurable
        (integrable_norm_toEuclideanLin_sub_rpow hW B hs hst hq),
      eLpNorm_eq_rpow_integral_of_integrable two_pos hmeas_vec.aestronglyMeasurable
        (integrable_norm_toEuclideanLin_sub_rpow hW B hs hst two_pos)] at hmono
    have h2eq : (∫ ω, ‖Matrix.toEuclideanLin B (W t ω - W s ω)‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
        √(Matrix.trace (Bᵀ * B)) * √(t - s) := by
      simp_rw [Real.rpow_two]
      rw [hW.integral_norm_toEuclideanLin_sub_sq B hs hst, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (trace_transpose_mul_self_nonneg B)]
    exact h2eq ▸ hmono

/-- Square-matrix specialization of `rpow_integral_norm_toEuclideanLin_sub_le` using
`Matrix.toEuclideanCLM (𝕜 := ℝ)`. -/
theorem IsStandardBrownianVec.rpow_integral_norm_toEuclideanCLM_sub_le
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (B : Matrix (Fin d) (Fin d) ℝ) {s t q : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hq : 0 < q) :
    (∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (W t ω - W s ω)‖ ^ q ∂P) ^ (1 / q) ≤
      √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √(t - s) :=
  hW.rpow_integral_norm_toEuclideanLin_sub_le B hs hst hq

/-- Evaluation-at-`t` specialization (`s = 0`) of `rpow_integral_norm_toEuclideanLin_sub_le`. -/
theorem IsStandardBrownianVec.rpow_integral_norm_toEuclideanLin_le
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin m) ℝ)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    (∫ ω, ‖Matrix.toEuclideanLin B (W t ω)‖ ^ q ∂P) ^ (1 / q) ≤
      √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √t := by
  simpa [hW.init_zero] using hW.rpow_integral_norm_toEuclideanLin_sub_le B le_rfl ht hq

/-- Square-matrix evaluation-at-`t` specialization (`s = 0`) using
`Matrix.toEuclideanCLM (𝕜 := ℝ)`. -/
theorem IsStandardBrownianVec.rpow_integral_norm_toEuclideanCLM_le
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (B : Matrix (Fin d) (Fin d) ℝ) {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    (∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (W t ω)‖ ^ q ∂P) ^ (1 / q) ≤
      √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √t :=
  hW.rpow_integral_norm_toEuclideanLin_le B ht hq

/-- Diffusion square-root specialization: for positive semidefinite `A : Matrix (Fin d) (Fin d) ℝ`,
`(∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (diffSqrt A) (W t ω - W s ω)‖ ^ q ∂P) ^ (1 / q) ≤`
`√(max 1 (q - 1)) * √(2 * Matrix.trace A) * √(t - s)`. -/
theorem IsStandardBrownianVec.rpow_integral_norm_diffSqrt_sub_le
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {s t q : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hq : 0 < q) :
    (∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (diffSqrt A) (W t ω - W s ω)‖ ^ q ∂P) ^ (1 / q) ≤
      √(max 1 (q - 1)) * √(2 * Matrix.trace A) * √(t - s) := by
  simpa only [trace_transpose_mul_diffSqrt hA] using
    hW.rpow_integral_norm_toEuclideanCLM_sub_le (diffSqrt A) hs hst hq

end GaussianIncrementLq

end ProbabilityTheory
