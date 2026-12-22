module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.Diffusion.PathSpaceDuhamel
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import Mathlib.Probability.Kernel.Composition.Prod

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Canonical 2D Stationary Independent Ornstein–Uhlenbeck Process and Discrete AR(1) Kernels

This module constructs the canonical two-dimensional stationary independent Ornstein–Uhlenbeck
continuous path process on `[0, ∞)` (`ProbabilityTheory.stationaryOU2DSpace`,
`ProbabilityTheory.stationaryOU2DMeasure`, `ProbabilityTheory.stationaryIndependentOU2D`), the
two-dimensional Duhamel pathwise map `ProbabilityTheory.ouDuhamelMap2D`, scaled planar Brownian
motion `ProbabilityTheory.scaledWienerPath2D`, and the exact 1D and 2D diagonal discrete Gaussian
AR(1) step kernels `ProbabilityTheory.discreteOU1DKernel` and
`ProbabilityTheory.discreteOU2DKernel`. Built on two independent copies of `stdWienerInfinitePi`
and the stationary Gaussian product initial law
of `ouDuhamelMap2D`, Borel measurability, independence of the two coordinate path processes, exact
stationarity of all one-dimensional marginals, exact auto- and cross-covariances, the pathwise
Langevin integral equation, and the conditional moments of `discreteOU2DKernel`.

## Main declarations

* `ProbabilityTheory.stationaryOU2DSpace`, `ProbabilityTheory.stationaryOU2DMeasure`,
  `ProbabilityTheory.scaledWienerPath`, `ProbabilityTheory.scaledWienerPath2D`,
  `ProbabilityTheory.ouDuhamelMap2D`, `ProbabilityTheory.continuous_ouDuhamelMap2D`,
  `ProbabilityTheory.stationaryIndependentOU2D`,
  `ProbabilityTheory.stationaryIndependentOU2D_apply`,
  `ProbabilityTheory.indepFun_stationaryIndependentOU2D_coords`,
  `ProbabilityTheory.hasLaw_stationaryIndependentOU2D_eval`,
  `ProbabilityTheory.covariance_stationaryIndependentOU2D_fst`,
  `ProbabilityTheory.covariance_stationaryIndependentOU2D_snd`,
  `ProbabilityTheory.covariance_stationaryIndependentOU2D_cross`,
  `ProbabilityTheory.stationaryIndependentOU2D_integral_eq`.
* `ProbabilityTheory.discreteOU1DKernel`, `ProbabilityTheory.discreteOU2DKernel`,
  `ProbabilityTheory.memLp_sub_discreteOU2DKernel`,
  `ProbabilityTheory.integral_fst_sub_discreteOU2DKernel`,
  `ProbabilityTheory.integral_snd_sub_discreteOU2DKernel`,
  `ProbabilityTheory.integral_cent_sq_discreteOU2DKernel`,
  `ProbabilityTheory.integral_cent_cross_discreteOU2DKernel`,
  `ProbabilityTheory.integral_cent_pow_four_discreteOU2DKernel`.

## References

* Nayef Shkeir, Tobias Grafke, *Optimal scaling and curvature correction for constrained MCMC on
  spheres*, arXiv:2610.17946 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Canonical 2D Stationary Independent Ornstein–Uhlenbeck Process -/

section StationaryIndependentOU2D

/-- Canonical sample space for the 2D stationary independent Ornstein–Uhlenbeck process:
initial state in `ℝ × ℝ` paired with two independent copies of the infinite-product Wiener space
`ℕ → C(unitInterval, ℝ)`. -/
abbrev stationaryOU2DSpace : Type :=
  (ℝ × ℝ) × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)))

/-- Canonical probability measure on `stationaryOU2DSpace` with independent initial coordinates
`gaussianReal 0 (v₁ / (2 α₁))` and `gaussianReal 0 (v₂ / (2 α₂))`, and two independent standard
Wiener processes `stdWienerInfinitePi`. -/
noncomputable def stationaryOU2DMeasure (α₁ α₂ v₁ v₂ : ℝ) : Measure stationaryOU2DSpace :=
  ((gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))).prod
      (gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂))))).prod
    (stdWienerInfinitePi.prod stdWienerInfinitePi)

instance instIsProbabilityMeasure_stationaryOU2DMeasure (α₁ α₂ v₁ v₂ : ℝ) :
    IsProbabilityMeasure (stationaryOU2DMeasure α₁ α₂ v₁ v₂) := by
  unfold stationaryOU2DMeasure; infer_instance

/-- Continuous scaled glued Brownian motion `u ↦ √v * gluedWienerProcess u ω` as a `C(ℝ≥0, ℝ)`. -/
noncomputable def scaledWienerPath (v : ℝ) (ω : ℕ → C(unitInterval, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u ↦ Real.sqrt v * gluedWienerProcess u ω,
    continuous_const.mul (continuous_gluedWienerProcess ω)⟩

/-- Pointwise evaluation of `scaledWienerPath`. -/
@[simp, grind =]
theorem scaledWienerPath_apply (v : ℝ) (ω : ℕ → C(unitInterval, ℝ)) (u : ℝ≥0) :
    scaledWienerPath v ω u = Real.sqrt v * gluedWienerProcess u ω := rfl

/-- Borel measurability of `scaledWienerPath v`. -/
theorem measurable_scaledWienerPath (v : ℝ) : Measurable (scaledWienerPath v) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]; intro u _
  exact measurable_const.mul (measurable_gluedWienerProcess u)

/-- **2D Ornstein–Uhlenbeck Duhamel map**
`(y, w) ↦ (ouDuhamelMap α₁ (y.1, w₁), ouDuhamelMap α₂ (y.2, w₂))` on
`(ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) → C(ℝ≥0, ℝ × ℝ)`. -/
noncomputable def ouDuhamelMap2D (α₁ α₂ : ℝ) (p : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)) : C(ℝ≥0, ℝ × ℝ) :=
  (ouDuhamelMap α₁ (p.1.1, ContinuousMap.fst.comp p.2)).prodMk
    (ouDuhamelMap α₂ (p.1.2, ContinuousMap.snd.comp p.2))

/-- Definitional expansion of `ProbabilityTheory.ouDuhamelMap2D`. -/
theorem ouDuhamelMap2D_def (α₁ α₂ : ℝ) (p : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)) :
    ouDuhamelMap2D α₁ α₂ p =
      (ouDuhamelMap α₁ (p.1.1, ContinuousMap.fst.comp p.2)).prodMk
        (ouDuhamelMap α₂ (p.1.2, ContinuousMap.snd.comp p.2)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ouDuhamelMap2D`. -/
@[simp, grind =]
theorem ouDuhamelMap2D_apply (α₁ α₂ : ℝ) (p : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)) (u : ℝ≥0) :
    ouDuhamelMap2D α₁ α₂ p u =
      (ouDuhamelMap α₁ (p.1.1, ContinuousMap.fst.comp p.2) u,
        ouDuhamelMap α₂ (p.1.2, ContinuousMap.snd.comp p.2) u) := rfl

/-- Joint continuity of `ouDuhamelMap2D α₁ α₂` in the compact-open topology. -/
@[fun_prop]
theorem continuous_ouDuhamelMap2D (α₁ α₂ : ℝ) : Continuous (ouDuhamelMap2D α₁ α₂) := by
  have h1 : Continuous fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) ↦
      ouDuhamelMap α₁ (p.1.1, ContinuousMap.fst.comp p.2) :=
    (continuous_ouDuhamelMap α₁).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((ContinuousMap.continuous_postcomp ContinuousMap.fst).comp continuous_snd))
  have h2 : Continuous fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) ↦
      ouDuhamelMap α₂ (p.1.2, ContinuousMap.snd.comp p.2) :=
    (continuous_ouDuhamelMap α₂).comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((ContinuousMap.continuous_postcomp ContinuousMap.snd).comp continuous_snd))
  exact ContinuousMap.continuous_of_continuous_uncurry _ <|
    (continuous_eval.comp ((h1.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_eval.comp ((h2.comp continuous_fst).prodMk continuous_snd))

/-- Canonical 2D driving scaled Brownian motion path
`ω ↦ (√v₁ B₁, √v₂ B₂)` in `C(ℝ≥0, ℝ × ℝ)`. -/
noncomputable def scaledWienerPath2D (v₁ v₂ : ℝ)
    (ω : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) : C(ℝ≥0, ℝ × ℝ) :=
  (scaledWienerPath v₁ ω.1).prodMk (scaledWienerPath v₂ ω.2)

/-- Pointwise evaluation of `scaledWienerPath2D`. -/
@[simp, grind =]
theorem scaledWienerPath2D_apply (v₁ v₂ : ℝ)
    (ω : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) (u : ℝ≥0) :
    scaledWienerPath2D v₁ v₂ ω u =
      (Real.sqrt v₁ * gluedWienerProcess u ω.1, Real.sqrt v₂ * gluedWienerProcess u ω.2) := rfl

/-- Borel measurability of `scaledWienerPath2D v₁ v₂`. -/
theorem measurable_scaledWienerPath2D (v₁ v₂ : ℝ) : Measurable (scaledWienerPath2D v₁ v₂) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]; intro u _
  exact (measurable_const.mul ((measurable_gluedWienerProcess u).comp measurable_fst)).prodMk
    (measurable_const.mul ((measurable_gluedWienerProcess u).comp measurable_snd))

/-- **Canonical 2D stationary independent Ornstein–Uhlenbeck continuous path process**
`stationaryIndependentOU2D α₁ α₂ v₁ v₂ : stationaryOU2DSpace → C(ℝ≥0, ℝ × ℝ)` with mean-reversion
rates `α₁, α₂` and diffusion variances `v₁, v₂`. -/
noncomputable def stationaryIndependentOU2D (α₁ α₂ v₁ v₂ : ℝ) (ω : stationaryOU2DSpace) :
    C(ℝ≥0, ℝ × ℝ) :=
  ouDuhamelMap2D α₁ α₂ (ω.1, scaledWienerPath2D v₁ v₂ ω.2)

/-- Definitional expansion of `ProbabilityTheory.stationaryIndependentOU2D`. -/
theorem stationaryIndependentOU2D_def (α₁ α₂ v₁ v₂ : ℝ) (ω : stationaryOU2DSpace) :
    stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω =
      ouDuhamelMap2D α₁ α₂ (ω.1, scaledWienerPath2D v₁ v₂ ω.2) := rfl

/-- Pointwise evaluation of `stationaryIndependentOU2D`. -/
@[simp, grind =]
theorem stationaryIndependentOU2D_apply (α₁ α₂ v₁ v₂ : ℝ) (ω : stationaryOU2DSpace) (u : ℝ≥0) :
    stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω u =
      (ouDuhamelMap α₁ (ω.1.1, scaledWienerPath v₁ ω.2.1) u,
        ouDuhamelMap α₂ (ω.1.2, scaledWienerPath v₂ ω.2.2) u) := by
  ext <;> rfl

/-- Borel measurability of `stationaryIndependentOU2D α₁ α₂ v₁ v₂`. -/
theorem measurable_stationaryIndependentOU2D (α₁ α₂ v₁ v₂ : ℝ) :
    Measurable (stationaryIndependentOU2D α₁ α₂ v₁ v₂) :=
  (continuous_ouDuhamelMap2D α₁ α₂).measurable.comp
    (measurable_fst.prodMk ((measurable_scaledWienerPath2D v₁ v₂).comp measurable_snd))

/-- First-coordinate representation of `stationaryIndependentOU2D` via
`ornsteinUhlenbeckPathwise`. -/
theorem stationaryIndependentOU2D_fst_eq_ornsteinUhlenbeckPathwise (α₁ α₂ v₁ v₂ : ℝ)
    (ω : stationaryOU2DSpace) (u : ℝ≥0) :
    (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω u).1 =
      ornsteinUhlenbeckPathwise α₁ 0 (Real.sqrt v₁) ω.1.1 gluedWienerProcess u ω.2.1 := by
  simpa [stationaryIndependentOU2D_apply, scaledWienerPath] using
    ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise α₁ (Real.sqrt v₁) ω.1.1
      (continuous_gluedWienerProcess ω.2.1) (gluedWienerProcess_zero ω.2.1) u

/-- Second-coordinate representation of `stationaryIndependentOU2D` via
`ornsteinUhlenbeckPathwise`. -/
theorem stationaryIndependentOU2D_snd_eq_ornsteinUhlenbeckPathwise (α₁ α₂ v₁ v₂ : ℝ)
    (ω : stationaryOU2DSpace) (u : ℝ≥0) :
    (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω u).2 =
      ornsteinUhlenbeckPathwise α₂ 0 (Real.sqrt v₂) ω.1.2 gluedWienerProcess u ω.2.2 := by
  simpa [stationaryIndependentOU2D_apply, scaledWienerPath] using
    ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise α₂ (Real.sqrt v₂) ω.1.2
      (continuous_gluedWienerProcess ω.2.2) (gluedWienerProcess_zero ω.2.2) u

private lemma indepFun_prod_fst_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) (Prod.snd : Ω₁ × Ω₂ → Ω₂) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  rw [(measurePreserving_fst (μ := μ) (ν := ν)).map_eq,
    (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]
  simp

private lemma measurePreserving_shuffle_stationaryOU2D (α₁ α₂ v₁ v₂ : ℝ) :
    MeasurePreserving
      (fun ω : stationaryOU2DSpace ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2)))
      (stationaryOU2DMeasure α₁ α₂ v₁ v₂)
      (((gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))).prod stdWienerInfinitePi).prod
        ((gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂)))).prod stdWienerInfinitePi)) := by
  let μ₁ := gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))
  let μ₂ := gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂)))
  let W := stdWienerInfinitePi
  let e : stationaryOU2DSpace →
      (ℝ × (ℕ → C(unitInterval, ℝ))) × (ℝ × (ℕ → C(unitInterval, ℝ))) :=
    fun ω ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))
  have he : Measurable e := by fun_prop
  refine ⟨he, ?_⟩
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply he (hA.prod hB)]
  have h1 : ∀ a : ℝ × ℝ, (W.prod W) {w | (a.1, w.1) ∈ A ∧ (a.2, w.2) ∈ B} =
      W {w₁ | (a.1, w₁) ∈ A} * W {w₂ | (a.2, w₂) ∈ B} := fun a ↦ by
    have hset : {w : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) |
        (a.1, w.1) ∈ A ∧ (a.2, w.2) ∈ B} =
        {w₁ | (a.1, w₁) ∈ A} ×ˢ {w₂ | (a.2, w₂) ∈ B} := rfl
    rw [hset, Measure.prod_prod]
  rw [stationaryOU2DMeasure, Measure.prod_apply (he (hA.prod hB))]
  change ∫⁻ a, (W.prod W) {w | (a.1, w.1) ∈ A ∧ (a.2, w.2) ∈ B} ∂(μ₁.prod μ₂) = _
  simp_rw [h1]
  have hf₁ : Measurable fun x₁ : ℝ ↦ W {w₁ | (x₁, w₁) ∈ A} := measurable_measure_prodMk_left hA
  have hf₂ : Measurable fun x₂ : ℝ ↦ W {w₂ | (x₂, w₂) ∈ B} := measurable_measure_prodMk_left hB
  rw [lintegral_prod_mul hf₁.aemeasurable hf₂.aemeasurable,
    Measure.prod_apply hA, Measure.prod_apply hB]; rfl

/-- **Independence of the two coordinate OU path processes** in `C(ℝ≥0, ℝ)`. -/
theorem indepFun_stationaryIndependentOU2D_coords (α₁ α₂ v₁ v₂ : ℝ) :
    IndepFun
      (fun ω ↦ ContinuousMap.fst.comp (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω))
      (fun ω ↦ ContinuousMap.snd.comp (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω))
      (stationaryOU2DMeasure α₁ α₂ v₁ v₂) := by
  let μ₁ := gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))
  let μ₂ := gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂)))
  let e : stationaryOU2DSpace →
      (ℝ × (ℕ → C(unitInterval, ℝ))) × (ℝ × (ℕ → C(unitInterval, ℝ))) :=
    fun ω ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))
  have hmp := measurePreserving_shuffle_stationaryOU2D α₁ α₂ v₁ v₂
  let f₁ : ℝ × (ℕ → C(unitInterval, ℝ)) → C(ℝ≥0, ℝ) :=
    fun p ↦ ouDuhamelMap α₁ (p.1, scaledWienerPath v₁ p.2)
  let f₂ : ℝ × (ℕ → C(unitInterval, ℝ)) → C(ℝ≥0, ℝ) :=
    fun p ↦ ouDuhamelMap α₂ (p.1, scaledWienerPath v₂ p.2)
  have hf₁ : Measurable f₁ :=
    (continuous_ouDuhamelMap α₁).measurable.comp
      (measurable_fst.prodMk ((measurable_scaledWienerPath v₁).comp measurable_snd))
  have hf₂ : Measurable f₂ :=
    (continuous_ouDuhamelMap α₂).measurable.comp
      (measurable_fst.prodMk ((measurable_scaledWienerPath v₂).comp measurable_snd))
  have hind_prod : IndepFun (f₁ ∘ Prod.fst) (f₂ ∘ Prod.snd)
      ((μ₁.prod stdWienerInfinitePi).prod (μ₂.prod stdWienerInfinitePi)) :=
    (indepFun_prod_fst_snd (μ₁.prod stdWienerInfinitePi) (μ₂.prod stdWienerInfinitePi)).comp
      hf₁ hf₂
  have hind_pull : IndepFun (fun ω ↦ f₁ (e ω).1) (fun ω ↦ f₂ (e ω).2)
      (stationaryOU2DMeasure α₁ α₂ v₁ v₂) := by
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (hf₁.comp (measurable_fst.comp hmp.measurable)).aemeasurable
      (hf₂.comp (measurable_snd.comp hmp.measurable)).aemeasurable).mpr ?_
    have hmap_p := (indepFun_iff_map_prod_eq_prod_map_map (hf₁.comp measurable_fst).aemeasurable
      (hf₂.comp measurable_snd).aemeasurable).mp hind_prod
    rw [← hmp.map_eq, Measure.map_map (by fun_prop) hmp.measurable,
      Measure.map_map (hf₁.comp measurable_fst) hmp.measurable,
      Measure.map_map (hf₂.comp measurable_snd) hmp.measurable] at hmap_p
    exact hmap_p
  refine hind_pull.congr (.of_forall fun ω ↦ by ext u; rfl) (.of_forall fun ω ↦ by ext u; rfl)

private lemma singleOU_decomp (α v : ℝ) (u : ℝ≥0) (p : ℝ × (ℕ → C(unitInterval, ℝ))) :
    ouDuhamelMap α (p.1, scaledWienerPath v p.2) u =
      Real.exp (-α * (u : ℝ)) * p.1 +
        ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess u p.2 := by
  have h1 := ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise α (Real.sqrt v) p.1
    (continuous_gluedWienerProcess p.2) (gluedWienerProcess_zero p.2) u
  change ouDuhamelMap α (p.1, ⟨fun s ↦ Real.sqrt v * gluedWienerProcess s p.2,
    continuous_const.mul (continuous_gluedWienerProcess p.2)⟩) u = _
  rw [h1]
  simp only [ornsteinUhlenbeckPathwise_apply, sub_zero, zero_add, mul_zero,
    gluedWienerProcess_zero, sub_self]
  ring

private lemma measurable_singleOU_zero (α v : ℝ) (u : ℝ≥0) :
    Measurable fun w : ℕ → C(unitInterval, ℝ) ↦
      ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess u w := by
  have h_eq : (fun w ↦ ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess u w) =
      fun w ↦ ouDuhamelMap α (0, scaledWienerPath v w) u := by
    ext w
    simpa [scaledWienerPath] using
      (ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise α (Real.sqrt v) 0
        (continuous_gluedWienerProcess w) (gluedWienerProcess_zero w) u).symm
  rw [h_eq]
  exact (ContinuousMap.measurable_eval u).comp
    ((continuous_ouDuhamelMap α).measurable.comp
      (measurable_const.prodMk (measurable_scaledWienerPath v)))

private lemma hasLaw_singleOU_eval {α v : ℝ} (hα : 0 < α) (hv : 0 < v) (t : ℝ≥0) :
    HasLaw
      (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ ouDuhamelMap α (p.1, scaledWienerPath v p.2) t)
      (gaussianReal 0 (Real.toNNReal (v / (2 * α))))
      ((gaussianReal 0 (Real.toNNReal (v / (2 * α)))).prod stdWienerInfinitePi) := by
  let μ := gaussianReal 0 (Real.toNNReal (v / (2 * α)))
  let P := μ.prod stdWienerInfinitePi
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  have hdecomp : (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      ouDuhamelMap α (p.1, scaledWienerPath v p.2) t) =
      (fun p ↦ Real.exp (-α * (t : ℝ)) * p.1) +
        (fun p ↦ ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess t p.2) := by
    ext p; exact singleOU_decomp α v t p
  rw [hdecomp]
  have hX₁ : HasLaw (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ Real.exp (-α * (t : ℝ)) * p.1)
      (gaussianReal 0 (NNReal.mk ((Real.exp (-α * (t : ℝ))) ^ 2) (sq_nonneg _) *
        Real.toNNReal (v / (2 * α)))) P := by
    have hfst : HasLaw (Prod.fst : ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ) μ P :=
      (measurePreserving_fst (μ := μ) (ν := stdWienerInfinitePi)).hasLaw
    simpa [mul_zero] using gaussianReal_const_mul hfst (Real.exp (-α * (t : ℝ)))
  have hX₂ : HasLaw (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess t p.2)
      (gaussianReal 0 (ornsteinUhlenbeckVar α (Real.sqrt v) t)) P := by
    have h0 := hB.hasLaw_ornsteinUhlenbeckPathwise hα 0 (Real.sqrt v) 0 t
    rw [show ornsteinUhlenbeckMean α 0 t 0 = 0 by simp [ornsteinUhlenbeckMean_apply]] at h0
    have hm2 := measurable_singleOU_zero α v t
    refine ⟨(hm2.comp measurable_snd).aemeasurable, ?_⟩
    change P.map ((fun w ↦ ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess t w) ∘
      Prod.snd) = _
    rw [← Measure.map_map hm2 measurable_snd,
      (measurePreserving_snd (μ := μ) (ν := stdWienerInfinitePi)).map_eq, h0.map_eq]
  have hind : IndepFun (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ Real.exp (-α * (t : ℝ)) * p.1)
      (fun p ↦ ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess t p.2) P :=
    (indepFun_prod_fst_snd μ stdWienerInfinitePi).comp
      (measurable_const.mul measurable_id) (measurable_singleOU_zero α v t)
  have hsum : HasLaw
      ((fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ Real.exp (-α * (t : ℝ)) * p.1) +
        fun p ↦ ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess t p.2)
      (gaussianReal (0 + 0)
        (NNReal.mk ((Real.exp (-α * (t : ℝ))) ^ 2) (sq_nonneg _) * Real.toNNReal (v / (2 * α)) +
          ornsteinUhlenbeckVar α (Real.sqrt v) t)) P :=
    ⟨(hX₁.aemeasurable.add hX₂.aemeasurable),
      gaussianReal_add_gaussianReal_of_indepFun hind hX₁ hX₂⟩
  have hvar_eq :
      NNReal.mk ((Real.exp (-α * (t : ℝ))) ^ 2) (sq_nonneg _) * Real.toNNReal (v / (2 * α)) +
        ornsteinUhlenbeckVar α (Real.sqrt v) t = Real.toNNReal (v / (2 * α)) := by
    ext; simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk,
      coe_ornsteinUhlenbeckVar hα t.coe_nonneg (Real.sqrt v),
      Real.coe_toNNReal _ (by positivity : 0 ≤ v / (2 * α)), Real.sq_sqrt hv.le]
    have hexp2 : Real.exp (-α * (t : ℝ)) ^ 2 = Real.exp (-2 * α * (t : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp2]; ring
  rw [zero_add, hvar_eq] at hsum; exact hsum

/-- **Stationarity of the one-dimensional marginals of `stationaryIndependentOU2D`**: for every
`t : ℝ≥0` and `α₁, α₂, v₁, v₂ > 0`, the time-`t` evaluation has exact law
`gaussianReal 0 (v₁ / (2 α₁)) ⊗ gaussianReal 0 (v₂ / (2 α₂))`. -/
theorem hasLaw_stationaryIndependentOU2D_eval {α₁ α₂ v₁ v₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (t : ℝ≥0) :
    HasLaw (fun ω ↦ stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω t)
      ((gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))).prod
        (gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂)))))
      (stationaryOU2DMeasure α₁ α₂ v₁ v₂) := by
  have hmp := measurePreserving_shuffle_stationaryOU2D α₁ α₂ v₁ v₂
  let g₁ : ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun p ↦ ouDuhamelMap α₁ (p.1, scaledWienerPath v₁ p.2) t
  let g₂ : ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun p ↦ ouDuhamelMap α₂ (p.1, scaledWienerPath v₂ p.2) t
  have hg₁ : Measurable g₁ :=
    (ContinuousMap.measurable_eval t).comp ((continuous_ouDuhamelMap α₁).measurable.comp
      (measurable_fst.prodMk ((measurable_scaledWienerPath v₁).comp measurable_snd)))
  have hg₂ : Measurable g₂ :=
    (ContinuousMap.measurable_eval t).comp ((continuous_ouDuhamelMap α₂).measurable.comp
      (measurable_fst.prodMk ((measurable_scaledWienerPath v₂).comp measurable_snd)))
  have h1 := hasLaw_singleOU_eval hα₁ hv₁ t
  have h2 := hasLaw_singleOU_eval hα₂ hv₂ t
  refine ⟨((ContinuousMap.measurable_eval t).comp
    (measurable_stationaryIndependentOU2D α₁ α₂ v₁ v₂)).aemeasurable, ?_⟩
  change (stationaryOU2DMeasure α₁ α₂ v₁ v₂).map
    (Prod.map g₁ g₂ ∘ fun ω ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))) = _
  rw [← Measure.map_map (hg₁.prodMap hg₂) hmp.measurable, hmp.map_eq,
    ← Measure.map_prod_map _ _ hg₁ hg₂, h1.map_eq, h2.map_eq]

private lemma memLp_singleOU_eval {α v : ℝ} (u : ℝ≥0) :
    MemLp (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ ouDuhamelMap α (p.1, scaledWienerPath v p.2) u)
      2 ((gaussianReal 0 (Real.toNNReal (v / (2 * α)))).prod stdWienerInfinitePi) := by
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  have hdec : (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      ouDuhamelMap α (p.1, scaledWienerPath v p.2) u) =
      (fun p ↦ Real.exp (-α * (u : ℝ)) * p.1) +
        (fun p ↦ ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess u p.2) := by
    ext p; exact singleOU_decomp α v u p
  rw [hdec]
  exact (((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst).const_mul _).add
    ((hB.memLp_ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 u).comp_measurePreserving
      measurePreserving_snd)

private lemma covariance_singleOU {α v : ℝ} (hα : 0 < α) (hv : 0 < v) (s t : ℝ≥0) :
    cov[fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ ouDuhamelMap α (p.1, scaledWienerPath v p.2) s,
      fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ ouDuhamelMap α (p.1, scaledWienerPath v p.2) t;
      (gaussianReal 0 (Real.toNNReal (v / (2 * α)))).prod stdWienerInfinitePi] =
      (v / (2 * α)) * Real.exp (-α * |(t : ℝ) - (s : ℝ)|) := by
  let μ := gaussianReal 0 (Real.toNNReal (v / (2 * α)))
  let P := μ.prod stdWienerInfinitePi
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  let A (u : ℝ≥0) : ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦ Real.exp (-α * (u : ℝ)) * p.1
  let B (u : ℝ≥0) : ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun p ↦ ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess u p.2
  have hdec (u : ℝ≥0) :
      (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ ouDuhamelMap α (p.1, scaledWienerPath v p.2) u) =
        A u + B u := by
    ext p; exact singleOU_decomp α v u p
  have hA_lp (u : ℝ≥0) : MemLp (A u) 2 P :=
    ((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst).const_mul _
  have hB_lp (u : ℝ≥0) : MemLp (B u) 2 P :=
    (hB.memLp_ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 u).comp_measurePreserving
      measurePreserving_snd
  have hind (u r : ℝ≥0) : IndepFun (A u) (B r) P :=
    (indepFun_prod_fst_snd μ stdWienerInfinitePi).comp
      (measurable_const.mul measurable_id) (measurable_singleOU_zero α v r)
  rw [hdec s, hdec t, covariance_add_left (hA_lp s) (hB_lp s) ((hA_lp t).add (hB_lp t)),
    covariance_add_right (hA_lp s) (hA_lp t) (hB_lp t),
    covariance_add_right (hB_lp s) (hA_lp t) (hB_lp t),
    (hind s t).covariance_eq_zero (hA_lp s) (hB_lp t),
    (hind t s).symm.covariance_eq_zero (hB_lp s) (hA_lp t), add_zero, zero_add]
  have hcovA : cov[A s, A t; P] =
      Real.exp (-α * ((t : ℝ) + (s : ℝ))) * (v / (2 * α)) := by
    have hfst_mp : MeasurePreserving (Prod.fst : ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ) P μ :=
      measurePreserving_fst
    have hid_cov : cov[fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ p.1,
        fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ p.1; P] = v / (2 * α) := by
      have hv_map := variance_map (μ := P) (X := id) (Y := Prod.fst) aemeasurable_id
        hfst_mp.measurable.aemeasurable
      rw [hfst_mp.map_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)] at hv_map
      rw [covariance_self measurable_fst.aemeasurable]; exact hv_map.symm
    calc cov[A s, A t; P]
        = Real.exp (-α * (s : ℝ)) * (Real.exp (-α * (t : ℝ)) *
            cov[fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ p.1,
              fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ p.1; P]) := by
          rw [covariance_const_mul_left, covariance_const_mul_right]
      _ = Real.exp (-α * ((t : ℝ) + (s : ℝ))) * (v / (2 * α)) := by
          rw [hid_cov, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hcovB : cov[B s, B t; P] =
      (v / (2 * α)) * (Real.exp (-α * |(t : ℝ) - (s : ℝ)|) -
        Real.exp (-α * ((t : ℝ) + (s : ℝ)))) := by
    have hsnd_mp : MeasurePreserving (Prod.snd : ℝ × (ℕ → C(unitInterval, ℝ)) → _) P
        stdWienerInfinitePi := measurePreserving_snd
    have hpull : cov[B s, B t; P] =
        cov[fun w ↦ ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess s w,
          fun w ↦ ornsteinUhlenbeckPathwise α 0 (Real.sqrt v) 0 gluedWienerProcess t w;
          stdWienerInfinitePi] := by
      rw [← hsnd_mp.map_eq, covariance_map
        (measurable_singleOU_zero α v s).aestronglyMeasurable
        (measurable_singleOU_zero α v t).aestronglyMeasurable hsnd_mp.measurable.aemeasurable]
      rfl
    simpa [Real.sq_sqrt hv.le] using
      hpull.trans (hB.covariance_ornsteinUhlenbeckPathwise hα.ne' 0 (Real.sqrt v) 0 s t)
  rw [hcovA, hcovB]; ring

/-- Exact first-coordinate auto-covariance of `stationaryIndependentOU2D`. -/
theorem covariance_stationaryIndependentOU2D_fst {α₁ α₂ v₁ v₂ : ℝ}
    (hα₁ : 0 < α₁) (hv₁ : 0 < v₁) (s t : ℝ≥0) :
    cov[fun ω ↦ (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω s).1,
      fun ω ↦ (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω t).1;
      stationaryOU2DMeasure α₁ α₂ v₁ v₂] =
      (v₁ / (2 * α₁)) * Real.exp (-α₁ * |(t : ℝ) - (s : ℝ)|) := by
  have hmp := measurePreserving_fst.comp (measurePreserving_shuffle_stationaryOU2D α₁ α₂ v₁ v₂)
  have hf (u : ℝ≥0) : Measurable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      ouDuhamelMap α₁ (p.1, scaledWienerPath v₁ p.2) u) :=
    (ContinuousMap.measurable_eval u).comp ((continuous_ouDuhamelMap α₁).measurable.comp
      (measurable_fst.prodMk ((measurable_scaledWienerPath v₁).comp measurable_snd)))
  rw [← covariance_singleOU hα₁ hv₁ s t, ← hmp.map_eq,
    covariance_map (hf s).aestronglyMeasurable (hf t).aestronglyMeasurable
      hmp.measurable.aemeasurable]
  rfl

/-- Exact second-coordinate auto-covariance of `stationaryIndependentOU2D`. -/
theorem covariance_stationaryIndependentOU2D_snd {α₁ α₂ v₁ v₂ : ℝ}
    (hα₂ : 0 < α₂) (hv₂ : 0 < v₂) (s t : ℝ≥0) :
    cov[fun ω ↦ (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω s).2,
      fun ω ↦ (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω t).2;
      stationaryOU2DMeasure α₁ α₂ v₁ v₂] =
      (v₂ / (2 * α₂)) * Real.exp (-α₂ * |(t : ℝ) - (s : ℝ)|) := by
  have hmp := measurePreserving_snd.comp (measurePreserving_shuffle_stationaryOU2D α₁ α₂ v₁ v₂)
  have hf (u : ℝ≥0) : Measurable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      ouDuhamelMap α₂ (p.1, scaledWienerPath v₂ p.2) u) :=
    (ContinuousMap.measurable_eval u).comp ((continuous_ouDuhamelMap α₂).measurable.comp
      (measurable_fst.prodMk ((measurable_scaledWienerPath v₂).comp measurable_snd)))
  rw [← covariance_singleOU hα₂ hv₂ s t, ← hmp.map_eq,
    covariance_map (hf s).aestronglyMeasurable (hf t).aestronglyMeasurable
      hmp.measurable.aemeasurable]
  rfl

/-- Vanishing cross-covariance between the two independent OU coordinates. -/
theorem covariance_stationaryIndependentOU2D_cross (α₁ α₂ v₁ v₂ : ℝ) (s t : ℝ≥0) :
    cov[fun ω ↦ (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω s).1,
      fun ω ↦ (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω t).2;
      stationaryOU2DMeasure α₁ α₂ v₁ v₂] = 0 := by
  have hind := (indepFun_stationaryIndependentOU2D_coords α₁ α₂ v₁ v₂).comp
    (ContinuousMap.measurable_eval s) (ContinuousMap.measurable_eval t)
  have hmp₁ := measurePreserving_fst.comp (measurePreserving_shuffle_stationaryOU2D α₁ α₂ v₁ v₂)
  have hmp₂ := measurePreserving_snd.comp (measurePreserving_shuffle_stationaryOU2D α₁ α₂ v₁ v₂)
  have h1 : MemLp (fun ω ↦ (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω s).1) 2
      (stationaryOU2DMeasure α₁ α₂ v₁ v₂) :=
    (memLp_singleOU_eval (α := α₁) (v := v₁) s).comp_measurePreserving hmp₁
  have h2 : MemLp (fun ω ↦ (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω t).2) 2
      (stationaryOU2DMeasure α₁ α₂ v₁ v₂) :=
    (memLp_singleOU_eval (α := α₂) (v := v₂) t).comp_measurePreserving hmp₂
  exact hind.covariance_eq_zero h1 h2

/-- Exact pathwise Langevin integral SDE for both coordinates of `stationaryIndependentOU2D`. -/
theorem stationaryIndependentOU2D_integral_eq (α₁ α₂ v₁ v₂ : ℝ) (ω : stationaryOU2DSpace)
    (t : ℝ≥0) :
    (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω t).1 =
        (ω.1.1 - α₁ * ∫ s in (0 : ℝ)..(t : ℝ),
          (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω s.toNNReal).1) +
        Real.sqrt v₁ * gluedWienerProcess t ω.2.1 ∧
      (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω t).2 =
        (ω.1.2 - α₂ * ∫ s in (0 : ℝ)..(t : ℝ),
          (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω s.toNNReal).2) +
        Real.sqrt v₂ * gluedWienerProcess t ω.2.2 := by
  refine ⟨?_, ?_⟩
  · simp_rw [stationaryIndependentOU2D_fst_eq_ornsteinUhlenbeckPathwise]
    have h := ornsteinUhlenbeckPathwise_eq_integral α₁ 0 (Real.sqrt v₁) ω.1.1
      (continuous_gluedWienerProcess ω.2.1) t
    simpa [gluedWienerProcess_zero] using h
  · simp_rw [stationaryIndependentOU2D_snd_eq_ornsteinUhlenbeckPathwise]
    have h := ornsteinUhlenbeckPathwise_eq_integral α₂ 0 (Real.sqrt v₂) ω.1.2
      (continuous_gluedWienerProcess ω.2.2) t
    simpa [gluedWienerProcess_zero] using h

end StationaryIndependentOU2D

/-! ### 2. Exact Discrete Gaussian AR(1) Step Kernel and Conditional Moments -/

section DiscreteGaussianAR1

open scoped ProbabilityTheory

/-- One-dimensional discrete Gaussian AR(1) transition kernel
`x ↦ gaussianReal ((1 - α / c) * x) (toNNReal (v / c))`, realized as the measurable pushforward of
`Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 1)`. -/
noncomputable def discreteOU1DKernel (α v c : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ ↦ (1 - α / c) * p.1 + Real.sqrt (Real.toNNReal (v / c)) * p.2)

/-- Definitional expansion of `ProbabilityTheory.discreteOU1DKernel`. -/
theorem discreteOU1DKernel_def (α v c : ℝ) :
    discreteOU1DKernel α v c =
      (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (1 - α / c) * p.1 + Real.sqrt (Real.toNNReal (v / c)) * p.2) := rfl

/-- `discreteOU1DKernel α v c` is a Markov transition kernel on `ℝ`. -/
instance instIsMarkovKernel_discreteOU1DKernel (α v c : ℝ) :
    IsMarkovKernel (discreteOU1DKernel α v c) := by
  rw [discreteOU1DKernel_def]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp, grind =]
theorem discreteOU1DKernel_apply (α v c x : ℝ) :
    discreteOU1DKernel α v c x =
      gaussianReal ((1 - α / c) * x) (Real.toNNReal (v / c)) := by
  rw [discreteOU1DKernel_def, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply]
  have hprod : (Measure.dirac x).prod (gaussianReal 0 1) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ (x, z)) := by
    ext s hs
    rw [Measure.prod_apply hs, lintegral_dirac, Measure.map_apply (by fun_prop) hs]
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  change (gaussianReal 0 1).map
      (fun z : ℝ ↦ (1 - α / c) * x + Real.sqrt (Real.toNNReal (v / c)) * z) = _
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp only [mul_zero, add_zero, mul_one]
  congr 1; apply NNReal.coe_injective
  simp only [NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- Two-dimensional diagonal discrete Gaussian AR(1) transition kernel on `ℝ × ℝ` with independent
coordinate steps `discreteOU1DKernel α₁ v₁ c x.1` and `discreteOU1DKernel α₂ v₂ c x.2`. -/
noncomputable def discreteOU2DKernel (α₁ α₂ v₁ v₂ c : ℝ) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  ((discreteOU1DKernel α₁ v₁ c).comap Prod.fst measurable_fst) ×ₖ
    ((discreteOU1DKernel α₂ v₂ c).comap Prod.snd measurable_snd)

/-- Definitional expansion of `ProbabilityTheory.discreteOU2DKernel`. -/
theorem discreteOU2DKernel_def (α₁ α₂ v₁ v₂ c : ℝ) :
    discreteOU2DKernel α₁ α₂ v₁ v₂ c =
      ((discreteOU1DKernel α₁ v₁ c).comap Prod.fst measurable_fst) ×ₖ
        ((discreteOU1DKernel α₂ v₂ c).comap Prod.snd measurable_snd) := rfl

/-- `discreteOU2DKernel α₁ α₂ v₁ v₂ c` is a Markov transition kernel on `ℝ × ℝ`. -/
instance instIsMarkovKernel_discreteOU2DKernel (α₁ α₂ v₁ v₂ c : ℝ) :
    IsMarkovKernel (discreteOU2DKernel α₁ α₂ v₁ v₂ c) := by
  rw [discreteOU2DKernel_def]; infer_instance

@[simp, grind =]
theorem discreteOU2DKernel_apply (α₁ α₂ v₁ v₂ c : ℝ) (x : ℝ × ℝ) :
    discreteOU2DKernel α₁ α₂ v₁ v₂ c x =
      (gaussianReal ((1 - α₁ / c) * x.1) (Real.toNNReal (v₁ / c))).prod
        (gaussianReal ((1 - α₂ / c) * x.2) (Real.toNNReal (v₂ / c))) := by
  rw [discreteOU2DKernel_def, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
    discreteOU1DKernel_apply, discreteOU1DKernel_apply]

private lemma memLp_sub_const_gaussianReal (m x : ℝ) (v : ℝ≥0) (p : ℕ) :
    MemLp (fun y : ℝ ↦ y - x) p (gaussianReal m v) :=
  (memLp_id_gaussianReal' (μ := m) (v := v) (p : ℝ≥0∞) (by simp)).sub (memLp_const x)

private lemma integral_sub_gaussianReal_step (α v c x : ℝ) :
    ∫ y, (y - x) ∂gaussianReal ((1 - α / c) * x) (Real.toNNReal (v / c)) = -(α / c) * x := by
  have hint : Integrable (fun y : ℝ ↦ y)
      (gaussianReal ((1 - α / c) * x) (Real.toNNReal (v / c))) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  rw [integral_sub hint (integrable_const x), integral_const]
  simp only [integral_id_gaussianReal, probReal_univ, one_smul]; ring

private lemma integral_cent_sq_gaussianReal_step {v c : ℝ} (hv : 0 ≤ v) (hc : 0 < c)
    (α x : ℝ) :
    ∫ y, (y - x - -(α / c) * x) ^ 2 ∂
        gaussianReal ((1 - α / c) * x) (Real.toNNReal (v / c)) = v / c := by
  set m : ℝ := (1 - α / c) * x
  set w : ℝ≥0 := Real.toNNReal (v / c)
  have hw : (w : ℝ) = v / c := Real.coe_toNNReal _ (div_nonneg hv hc.le)
  have heq : (fun y : ℝ ↦ (y - x - -(α / c) * x) ^ 2) = fun y ↦ (y - m) ^ 2 := by
    ext y; dsimp [m]; ring
  rw [heq]
  have hid : Integrable (fun y : ℝ ↦ y) (gaussianReal m w) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal m w) :=
    TauCeti.integrable_pow_gaussianReal m w 2
  have hexp : (fun y : ℝ ↦ (y - m) ^ 2) = fun y : ℝ ↦ (y ^ 2 - 2 * m * y) + m ^ 2 := by
    ext y; ring
  rw [hexp, integral_add (f := fun y : ℝ ↦ y ^ 2 - 2 * m * y) (g := fun _ ↦ m ^ 2)
      (hsq.sub (hid.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub (f := fun y : ℝ ↦ y ^ 2) (g := fun y : ℝ ↦ 2 * m * y)
      hsq (hid.const_mul (2 * m)),
    TauCeti.Probability.integral_sq_gaussianReal, integral_const_mul, integral_const]
  simp only [integral_id_gaussianReal, probReal_univ, one_smul, hw]; ring

private lemma integral_cent_pow_four_gaussianReal_step {v c : ℝ} (hv : 0 ≤ v) (hc : 0 < c)
    (α x : ℝ) :
    ∫ y, (y - x - -(α / c) * x) ^ 4 ∂
        gaussianReal ((1 - α / c) * x) (Real.toNNReal (v / c)) = 3 * (v / c) ^ 2 := by
  set m : ℝ := (1 - α / c) * x
  set w : ℝ≥0 := Real.toNNReal (v / c)
  have hw : (w : ℝ) = v / c := Real.coe_toNNReal _ (div_nonneg hv hc.le)
  have heq : (fun y : ℝ ↦ (y - x - -(α / c) * x) ^ 4) = fun y ↦ (y - m) ^ 4 := by
    ext y; dsimp [m]; ring
  rw [heq, TauCeti.Probability.integral_sub_pow_four_gaussianReal, hw]

private lemma integral_prod_fst_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β) [IsProbabilityMeasure ν] (f : α → ℝ) :
    ∫ p, f p.1 ∂(μ.prod ν) = ∫ a, f a ∂μ := by
  simpa using integral_prod_mul (μ := μ) (ν := ν) f (fun _ ↦ (1 : ℝ))

private lemma integral_prod_snd_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] (g : β → ℝ) :
    ∫ p, g p.2 ∂(μ.prod ν) = ∫ b, g b ∂ν := by
  simpa using integral_prod_mul (μ := μ) (ν := ν) (fun _ ↦ (1 : ℝ)) g

/-- Coordinate `L⁴` integrability for `discreteOU2DKernel`. -/
theorem memLp_sub_discreteOU2DKernel (α₁ α₂ v₁ v₂ c : ℝ) (x : ℝ × ℝ) :
    MemLp (fun y : ℝ × ℝ ↦ y.1 - x.1) (4 : ℕ) (discreteOU2DKernel α₁ α₂ v₁ v₂ c x) ∧
      MemLp (fun y : ℝ × ℝ ↦ y.2 - x.2) (4 : ℕ) (discreteOU2DKernel α₁ α₂ v₁ v₂ c x) := by
  rw [discreteOU2DKernel_apply]
  exact ⟨(memLp_sub_const_gaussianReal _ x.1 _ 4).comp_measurePreserving measurePreserving_fst,
    (memLp_sub_const_gaussianReal _ x.2 _ 4).comp_measurePreserving measurePreserving_snd⟩

/-- First-coordinate conditional drift of `discreteOU2DKernel`. -/
theorem integral_fst_sub_discreteOU2DKernel (α₁ α₂ v₁ v₂ c : ℝ) (x : ℝ × ℝ) :
    ∫ y, (y.1 - x.1) ∂discreteOU2DKernel α₁ α₂ v₁ v₂ c x = -(α₁ / c) * x.1 := by
  rw [discreteOU2DKernel_apply, integral_prod_fst_prob _ _ (fun y₁ ↦ y₁ - x.1)]
  exact integral_sub_gaussianReal_step α₁ v₁ c x.1

/-- Second-coordinate conditional drift of `discreteOU2DKernel`. -/
theorem integral_snd_sub_discreteOU2DKernel (α₁ α₂ v₁ v₂ c : ℝ) (x : ℝ × ℝ) :
    ∫ y, (y.2 - x.2) ∂discreteOU2DKernel α₁ α₂ v₁ v₂ c x = -(α₂ / c) * x.2 := by
  rw [discreteOU2DKernel_apply, integral_prod_snd_prob _ _ (fun y₂ ↦ y₂ - x.2)]
  exact integral_sub_gaussianReal_step α₂ v₂ c x.2

/-- Exact centered conditional variances of `discreteOU2DKernel` for `0 ≤ v₁`, `0 ≤ v₂`, `0 < c`. -/
theorem integral_cent_sq_discreteOU2DKernel {v₁ v₂ c : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hc : 0 < c) (α₁ α₂ : ℝ) (x : ℝ × ℝ) :
    ∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂discreteOU2DKernel α₁ α₂ v₁ v₂ c x) ^ 2 ∂
        discreteOU2DKernel α₁ α₂ v₁ v₂ c x = v₁ / c ∧
      ∫ y, (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂discreteOU2DKernel α₁ α₂ v₁ v₂ c x) ^ 2 ∂
        discreteOU2DKernel α₁ α₂ v₁ v₂ c x = v₂ / c := by
  rw [integral_fst_sub_discreteOU2DKernel, integral_snd_sub_discreteOU2DKernel,
    discreteOU2DKernel_apply]
  exact ⟨by rw [integral_prod_fst_prob _ _ (fun y₁ ↦ (y₁ - x.1 - -(α₁ / c) * x.1) ^ 2)];
            exact integral_cent_sq_gaussianReal_step hv₁ hc α₁ x.1,
         by rw [integral_prod_snd_prob _ _ (fun y₂ ↦ (y₂ - x.2 - -(α₂ / c) * x.2) ^ 2)];
            exact integral_cent_sq_gaussianReal_step hv₂ hc α₂ x.2⟩

/-- Vanishing centered conditional cross-covariance of `discreteOU2DKernel`. -/
theorem integral_cent_cross_discreteOU2DKernel (α₁ α₂ v₁ v₂ c : ℝ) (x : ℝ × ℝ) :
    ∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂discreteOU2DKernel α₁ α₂ v₁ v₂ c x) *
        (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂discreteOU2DKernel α₁ α₂ v₁ v₂ c x) ∂
        discreteOU2DKernel α₁ α₂ v₁ v₂ c x = 0 := by
  rw [integral_fst_sub_discreteOU2DKernel, integral_snd_sub_discreteOU2DKernel,
    discreteOU2DKernel_apply,
    integral_prod_mul (f := fun y₁ : ℝ ↦ y₁ - x.1 - -(α₁ / c) * x.1)
      (g := fun y₂ : ℝ ↦ y₂ - x.2 - -(α₂ / c) * x.2)]
  have hz : ∫ y₁, (y₁ - x.1 - -(α₁ / c) * x.1) ∂
      gaussianReal ((1 - α₁ / c) * x.1) (Real.toNNReal (v₁ / c)) = 0 := by
    have hint : Integrable (fun y₁ : ℝ ↦ y₁ - x.1)
        (gaussianReal ((1 - α₁ / c) * x.1) (Real.toNNReal (v₁ / c))) :=
      ((memLp_sub_const_gaussianReal _ x.1 _ 4).mono_exponent (by norm_num)).integrable le_rfl
    rw [integral_sub hint (integrable_const _), integral_sub_gaussianReal_step, integral_const]
    simp
  rw [hz, zero_mul]

/-- Exact centered fourth conditional moments of `discreteOU2DKernel` (`3 * (vᵢ / c)^2`). -/
theorem integral_cent_pow_four_discreteOU2DKernel {v₁ v₂ c : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hc : 0 < c) (α₁ α₂ : ℝ) (x : ℝ × ℝ) :
    ∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂discreteOU2DKernel α₁ α₂ v₁ v₂ c x) ^ 4 ∂
        discreteOU2DKernel α₁ α₂ v₁ v₂ c x = 3 * (v₁ / c) ^ 2 ∧
      ∫ y, (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂discreteOU2DKernel α₁ α₂ v₁ v₂ c x) ^ 4 ∂
        discreteOU2DKernel α₁ α₂ v₁ v₂ c x = 3 * (v₂ / c) ^ 2 := by
  rw [integral_fst_sub_discreteOU2DKernel, integral_snd_sub_discreteOU2DKernel,
    discreteOU2DKernel_apply]
  exact ⟨by rw [integral_prod_fst_prob _ _ (fun y₁ ↦ (y₁ - x.1 - -(α₁ / c) * x.1) ^ 4)];
            exact integral_cent_pow_four_gaussianReal_step hv₁ hc α₁ x.1,
         by rw [integral_prod_snd_prob _ _ (fun y₂ ↦ (y₂ - x.2 - -(α₂ / c) * x.2) ^ 4)];
            exact integral_cent_pow_four_gaussianReal_step hv₂ hc α₂ x.2⟩

end DiscreteGaussianAR1

end ProbabilityTheory
