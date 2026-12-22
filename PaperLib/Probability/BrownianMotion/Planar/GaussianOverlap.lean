module

public import PaperLib.Probability.BrownianMotion.EuclideanStayBall
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import TauCeti.Probability.BrownianMotion.Vector.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Planar Brownian Motion: Paths, Exact Ball Probabilities, and Overlap Bounds

Reusable Layer 3 API for planar Brownian motion `planarBM W t ω : EuclideanSpace ℝ (Fin 2)` on
`TauCeti.Probability.IsBrownianVector W P` (`W : Fin 2 → ℝ≥0 → Ω → ℝ`):

1. **Planar path & continuous modification**: `planarBM`, `continuousPlanarBM`,
   `planarBMPathOnUnit` (a.s. continuity, joint `AEMeasurable`/measurable versions).
2. **Exact increment ball probabilities**: `hasLaw_planarBM_sub_multivariateGaussian`,
   `probReal_norm_planarBM_sub_lt`, `probReal_norm_planarBM_sub_le`
   (`1 - Real.exp (-r ^ 2 / (2 * |u - t|))`).
3. **Disjoint-interval independence & overlap bounds**: `isGaussianProcess_planarBM_linComb4`,
   `memLp_coord_sub`, `cov_increment_eq_overlap`, `indepFun_planarBM_increments_disjoint`,
   `iIndepFun_planarBM_increments_of_pairwise_disjoint_Ioo`,
   `probReal_norm_planarBM_sub_lt_and_lt_le_of_overlap_pos`,
   `probReal_norm_planarBM_sub_lt_and_lt_le`, `lintegral_mul_sub_multivariateGaussian_le`.

## Main declarations

- `ProbabilityTheory.planarBM`, `ProbabilityTheory.continuousPlanarBM`,
  `ProbabilityTheory.planarBMPathOnUnit`, `ProbabilityTheory.ae_continuous_planarBM`,
  `ProbabilityTheory.ae_continuousPlanarBM_eq_planarBM`,
  `ProbabilityTheory.aemeasurable_continuousPlanarBM`,
  `ProbabilityTheory.aemeasurable_continuousPlanarBM_uncurry`,
  `ProbabilityTheory.aemeasurable_planarBMPathOnUnit`.
- `ProbabilityTheory.hasLaw_planarBM_sub_multivariateGaussian`,
  `ProbabilityTheory.probReal_norm_planarBM_sub_lt`,
  `ProbabilityTheory.probReal_norm_planarBM_sub_le`.
- `ProbabilityTheory.isGaussianProcess_planarBM_linComb4`,
  `ProbabilityTheory.memLp_coord_sub`, `ProbabilityTheory.cov_increment_eq_overlap`,
  `ProbabilityTheory.indepFun_planarBM_increments_disjoint`,
  `ProbabilityTheory.iIndepFun_planarBM_increments_of_pairwise_disjoint_Ioo`,
  `ProbabilityTheory.probReal_norm_planarBM_sub_lt_and_lt_le_of_overlap_pos`,
  `ProbabilityTheory.probReal_norm_planarBM_sub_lt_and_lt_le`,
  `ProbabilityTheory.lintegral_mul_sub_multivariateGaussian_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Planar Brownian Path and Continuous Modification -/

section PlanarPath

variable {Ω : Type*}

/-- Planar Brownian path `W_t(ω) = (W_{0, t}(ω), W_{1, t}(ω)) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def planarBM (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ W i t ω)

/-- Definitional unfolding of `planarBM`. -/
theorem planarBM_def (W : Fin 2 → ℝ≥0 → Ω → ℝ) :
    planarBM W = fun t ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ W i t ω) := rfl

/-- Coordinate evaluation `planarBM W t ω i = W i t ω`. -/
@[simp, grind =]
theorem planarBM_apply (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin 2) :
    planarBM W t ω i = W i t ω := rfl

/-- Squared Euclidean norm identity `‖planarBM W t ω‖ ^ 2 = (W 0 t ω) ^ 2 + (W 1 t ω) ^ 2`. -/
theorem norm_sq_planarBM (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖planarBM W t ω‖ ^ 2 = (W 0 t ω) ^ 2 + (W 1 t ω) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, planarBM_apply]

/-- Identification `planarBM W = euclideanDisplacedProcess 0 W`. -/
theorem planarBM_eq_euclideanDisplacedProcess (W : Fin 2 → ℝ≥0 → Ω → ℝ) :
    planarBM W = euclideanDisplacedProcess 0 W := by
  ext t ω i; simp [planarBM_apply, euclideanDisplacedProcess_apply]

/-- Everywhere-continuous planar Brownian modification, equal to `planarBM W · ω` whenever the
latter is continuous in `t` and identically `0` otherwise. -/
def continuousPlanarBM (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) := by
  classical exact if Continuous (planarBM W · ω) then planarBM W t ω else 0

/-- Definitional unfolding of `continuousPlanarBM`. -/
theorem continuousPlanarBM_def (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    continuousPlanarBM W t ω =
      (by classical exact if Continuous (planarBM W · ω) then planarBM W t ω else 0) := rfl

/-- `continuousPlanarBM W · ω` is continuous in `t : ℝ≥0` for every `ω : Ω`. -/
theorem continuous_continuousPlanarBM (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Continuous (continuousPlanarBM W · ω) := by
  classical
  by_cases hω : Continuous (planarBM W · ω)
  · simpa only [continuousPlanarBM_def, ite_eq_left hω] using hω
  · simpa only [continuousPlanarBM_def, ite_eq_right hω] using continuous_const

/-- Whenever `planarBM W · ω` is continuous, `continuousPlanarBM W t ω = planarBM W t ω`. -/
theorem continuousPlanarBM_eq_planarBM_of_continuous {W : Fin 2 → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : Continuous (planarBM W · ω)) (t : ℝ≥0) :
    continuousPlanarBM W t ω = planarBM W t ω := by
  classical simp [continuousPlanarBM_def, hω]

/-- Restriction of `continuousPlanarBM W` to `[0, 1]` as a `C(Set.Icc (0 : ℝ) 1, ·)` path. -/
def planarBMPathOnUnit (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun t ↦ continuousPlanarBM W (Real.toNNReal t.val) ω,
    (continuous_continuousPlanarBM W ω).comp (continuous_real_toNNReal.comp continuous_subtypeVal)⟩

/-- Definitional unfolding of `planarBMPathOnUnit`. -/
theorem planarBMPathOnUnit_def (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    planarBMPathOnUnit W ω =
      ⟨fun t ↦ continuousPlanarBM W (Real.toNNReal t.val) ω,
        (continuous_continuousPlanarBM W ω).comp
          (continuous_real_toNNReal.comp continuous_subtypeVal)⟩ := rfl

/-- Pointwise evaluation of `planarBMPathOnUnit`. -/
@[simp, grind =]
theorem planarBMPathOnUnit_apply (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : Set.Icc (0 : ℝ) 1) :
    planarBMPathOnUnit W ω t = continuousPlanarBM W (Real.toNNReal t.val) ω := rfl

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

/-- Under `IsBrownianVector W P`, `planarBM W · ω` is `P`-almost surely continuous. -/
theorem ae_continuous_planarBM (hW : IsBrownianVector W P) :
    ∀ᵐ ω ∂P, Continuous (planarBM W · ω) :=
  (ae_all_iff.mpr hW.ae_continuous).mono fun _ hω ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi hω)

/-- Under `IsBrownianVector W P`, `continuousPlanarBM W` and `planarBM W` are
`P`-indistinguishable. -/
theorem ae_continuousPlanarBM_eq_planarBM (hW : IsBrownianVector W P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, continuousPlanarBM W t ω = planarBM W t ω :=
  (ae_continuous_planarBM hW).mono fun _ hω t ↦ continuousPlanarBM_eq_planarBM_of_continuous hω t

/-- Under `IsPreBrownianVector W P`, `planarBM W t` is `P`-a.e. measurable for every `t`. -/
theorem aemeasurable_planarBM (hW : IsPreBrownianVector W P) (t : ℝ≥0) :
    AEMeasurable (planarBM W t) P :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp_aemeasurable
    (AEMeasurable.of_eval fun i ↦ hW.aemeasurable i t)

/-- Under `IsBrownianVector W P`, `continuousPlanarBM W t` is `P`-a.e. measurable for every `t`. -/
theorem aemeasurable_continuousPlanarBM (hW : IsBrownianVector W P) (t : ℝ≥0) :
    AEMeasurable (continuousPlanarBM W t) P :=
  (aemeasurable_planarBM hW.toIsPreBrownianVector t).congr
    ((ae_continuousPlanarBM_eq_planarBM hW).mono fun _ h ↦ (h t).symm)

/-- When coordinates `W i t` are measurable and every path `planarBM W · ω` is continuous,
`continuousPlanarBM W t` is measurable for every `t : ℝ≥0`. -/
theorem measurable_continuousPlanarBM (hmeas : ∀ i t, Measurable (W i t))
    (hcont : ∀ ω, Continuous (planarBM W · ω)) (t : ℝ≥0) :
    Measurable (continuousPlanarBM W t) := by
  rw [show continuousPlanarBM W t = planarBM W t from
    funext fun ω ↦ continuousPlanarBM_eq_planarBM_of_continuous (hcont ω) t]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ hmeas i t)

/-- Under `IsBrownianVector W P`, `continuousPlanarBM W` is jointly `AEMeasurable` on `ℝ≥0 × Ω`
with respect to `μ.prod P` for any measure `μ` on `ℝ≥0`. -/
theorem aemeasurable_continuousPlanarBM_uncurry (hW : IsBrownianVector W P)
    (μ : Measure ℝ≥0) :
    AEMeasurable (fun p : ℝ≥0 × Ω ↦ continuousPlanarBM W p.1 p.2) (μ.prod P) := by
  let Φ : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 2)) :=
    fun ω ↦ ⟨fun t ↦ continuousPlanarBM W t ω, continuous_continuousPlanarBM W ω⟩
  have hΦ : AEMeasurable Φ P := (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr
    fun t _ ↦ aemeasurable_continuousPlanarBM hW t
  exact (ContinuousEval.continuous_eval.comp
      (continuous_snd.prodMk continuous_fst)).measurable.comp_aemeasurable
    (aemeasurable_id.fst.prodMk (hΦ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))

/-- When coordinates `W i t` are measurable and every path `planarBM W · ω` is continuous,
`continuousPlanarBM W` is jointly measurable on `ℝ≥0 × Ω`. -/
theorem measurable_continuousPlanarBM_uncurry (hmeas : ∀ i t, Measurable (W i t))
    (hcont : ∀ ω, Continuous (planarBM W · ω)) :
    Measurable (Function.uncurry (continuousPlanarBM W)) :=
  measurable_uncurry_of_continuous_of_measurable (continuous_continuousPlanarBM W)
    (measurable_continuousPlanarBM hmeas hcont)

/-- Under `IsBrownianVector W P`, `planarBMPathOnUnit W` is `P`-a.e. measurable into
`C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))`. -/
theorem aemeasurable_planarBMPathOnUnit (hW : IsBrownianVector W P) :
    AEMeasurable (planarBMPathOnUnit W) P :=
  (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
    aemeasurable_continuousPlanarBM hW (Real.toNNReal t.val)

/-- When coordinates `W i t` are measurable and every path `planarBM W · ω` is continuous,
`planarBMPathOnUnit W` is measurable into `C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))`. -/
theorem measurable_planarBMPathOnUnit (hmeas : ∀ i t, Measurable (W i t))
    (hcont : ∀ ω, Continuous (planarBM W · ω)) :
    Measurable (planarBMPathOnUnit W) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
    measurable_continuousPlanarBM hmeas hcont (Real.toNNReal t.val)

end PlanarPath

/-! ### 2. Exact Increment Ball Probability and Isotropic Gaussian Law -/

section BallProbability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

/-- Under `IsPreBrownianVector W P`, the planar increment `planarBM W u - planarBM W t` has the
centered isotropic 2D Gaussian law `multivariateGaussian 0 (|u - t| • 1)`. -/
theorem hasLaw_planarBM_sub_multivariateGaussian (hW : IsPreBrownianVector W P) (u t : ℝ≥0) :
    HasLaw (fun ω ↦ planarBM W u ω - planarBM W t ω)
      (multivariateGaussian 0 (|(u : ℝ) - t| • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
  have := hW.isProbabilityMeasure
  let v : ℝ≥0 := nnDist (u : ℝ) (t : ℝ)
  have hpi := (hW.iIndepFun_sub t u).hasLaw_pi fun i ↦ (hW.isPreBrownianReal i).hasLaw_sub u t
  have htolp : HasLaw (fun ω ↦ planarBM W u ω - planarBM W t ω)
      ((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v).map (WithLp.toLp 2)) P :=
    ((HasLaw.mk (by fun_prop) rfl).fun_comp hpi).congr
      (Eventually.of_forall fun ω ↦ by ext i; simp [planarBM_apply])
  rw [show |(u : ℝ) - t| = (v : ℝ) by simp [v, coe_nnDist, Real.dist_eq],
    multivariateGaussian_smul_one_eq_map_pi]
  exact htolp

private lemma hasLaw_norm_sq_div_planarBM_sub_exp (hW : IsPreBrownianVector W P)
    {u t : ℝ≥0} (hut : u ≠ t) :
    HasLaw (fun ω ↦ ‖planarBM W u ω - planarBM W t ω‖ ^ 2 / |(u : ℝ) - t|)
      (expMeasure (1 / 2)) P := by
  have := hW.isProbabilityMeasure
  have hdist_pos : 0 < |(u : ℝ) - t| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hut))
  let Z : Fin 2 → Ω → ℝ := fun i ω ↦ (W i u ω - W i t ω) / Real.sqrt |(u : ℝ) - t|
  have hindZ : iIndepFun Z P :=
    (hW.iIndepFun_sub t u).comp (fun _ y ↦ y / Real.sqrt |(u : ℝ) - t|) (fun _ ↦ by fun_prop)
  have hlawZ : ∀ i : Fin 2, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦ by
    have hdiv := gaussianReal_div_const ((hW.isPreBrownianReal i).hasLaw_sub u t)
      (Real.sqrt |(u : ℝ) - t|)
    convert hdiv using 2
    · rw [zero_div]
    · rw [← NNReal.coe_inj, NNReal.coe_div, coe_nnDist, Real.dist_eq, NNReal.coe_one]
      change 1 = |(u : ℝ) - t| / (Real.sqrt |(u : ℝ) - t|) ^ 2
      rw [Real.sq_sqrt hdist_pos.le, div_self hdist_pos.ne']
  have hchi := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindZ hlawZ
  simp only [Fintype.card_fin, Nat.cast_ofNat, chiSquaredMeasure_two] at hchi
  refine hchi.congr (Eventually.of_forall fun ω ↦ ?_)
  have hsq : ‖planarBM W u ω - planarBM W t ω‖ ^ 2 = ∑ i : Fin 2, (W i u ω - W i t ω) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [planarBM_apply]
  simp only [Z, div_pow, Real.sq_sqrt hdist_pos.le, ← Finset.sum_div, hsq]

/-- **Exact planar Brownian increment ball probability (strict radius)**: for `u ≠ t` and `0 < r`,
`P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r} = 1 - Real.exp (-r ^ 2 / (2 * |u - t|))`. -/
theorem probReal_norm_planarBM_sub_lt (hW : IsPreBrownianVector W P)
    {u t : ℝ≥0} (hut : u ≠ t) {r : ℝ} (hr : 0 < r) :
    P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r} =
      1 - Real.exp (-r ^ 2 / (2 * |(u : ℝ) - t|)) := by
  have := hW.isProbabilityMeasure
  have hdist_pos : 0 < |(u : ℝ) - t| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hut))
  have hset : {ω | ‖planarBM W u ω - planarBM W t ω‖ < r} =
      {ω | ‖planarBM W u ω - planarBM W t ω‖ ^ 2 / |(u : ℝ) - t| < r ^ 2 / |(u : ℝ) - t|} := by
    ext ω; simp only [mem_ofPred_eq, div_lt_div_iff_of_pos_right hdist_pos]
    exact ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) (by decide),
      fun h ↦ lt_of_pow_lt_pow_left₀ 2 hr.le h⟩
  have : IsProbabilityMeasure (expMeasure (1 / 2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have : NullSingletonClass (expMeasure (1 / 2 : ℝ)) := nullSingletonClass_expMeasure (1 / 2)
  rw [hset, (hasLaw_norm_sq_div_planarBM_sub_exp hW hut).measureReal_eq
      (p := (· < r ^ 2 / |(u : ℝ) - t|)) measurableSet_Iio,
    show {x : ℝ | x < r ^ 2 / |(u : ℝ) - t|} = (Ici (r ^ 2 / |(u : ℝ) - t|))ᶜ from by ext; simp,
    measureReal_compl measurableSet_Ici, probReal_univ, ← measureReal_congr Ioi_ae_eq_Ici,
    measureReal_Ioi_expMeasure (by positivity) (r ^ 2 / |(u : ℝ) - t|),
    ite_eq_left (div_nonneg (sq_nonneg r) hdist_pos.le)]
  congr 2; ring

/-- **Exact planar Brownian increment ball probability (closed ball)**: for `u ≠ t` and `0 < r`,
`P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ ≤ r} = 1 - Real.exp (-r ^ 2 / (2 * |u - t|))`. -/
theorem probReal_norm_planarBM_sub_le (hW : IsPreBrownianVector W P)
    {u t : ℝ≥0} (hut : u ≠ t) {r : ℝ} (hr : 0 < r) :
    P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ ≤ r} =
      1 - Real.exp (-r ^ 2 / (2 * |(u : ℝ) - t|)) := by
  have hdist_pos : 0 < |(u : ℝ) - t| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hut))
  have hlaw := hasLaw_norm_sq_div_planarBM_sub_exp hW hut
  have : NullSingletonClass (expMeasure (1 / 2 : ℝ)) := nullSingletonClass_expMeasure (1 / 2)
  have hle_eq : {ω | ‖planarBM W u ω - planarBM W t ω‖ ≤ r} =
      {ω | ‖planarBM W u ω - planarBM W t ω‖ ^ 2 / |(u : ℝ) - t| ≤ r ^ 2 / |(u : ℝ) - t|} := by
    ext ω; simp only [mem_ofPred_eq, div_le_div_iff_of_pos_right hdist_pos]
    exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ le_of_pow_le_pow_left₀ (by decide) hr.le h⟩
  have hlt_eq : {ω | ‖planarBM W u ω - planarBM W t ω‖ ^ 2 / |(u : ℝ) - t| <
        r ^ 2 / |(u : ℝ) - t|} = {ω | ‖planarBM W u ω - planarBM W t ω‖ < r} := by
    ext ω; simp only [mem_ofPred_eq, div_lt_div_iff_of_pos_right hdist_pos]
    exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 hr.le h,
      fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) (by decide)⟩
  rw [hle_eq, hlaw.measureReal_eq (p := (· ≤ r ^ 2 / |(u : ℝ) - t|)) measurableSet_Iic,
    show {x : ℝ | x ≤ r ^ 2 / |(u : ℝ) - t|} = Iic (r ^ 2 / |(u : ℝ) - t|) from rfl,
    ← measureReal_congr Iio_ae_eq_Iic,
    show Iio (r ^ 2 / |(u : ℝ) - t|) = {x : ℝ | x < r ^ 2 / |(u : ℝ) - t|} from rfl,
    ← hlaw.measureReal_eq (p := (· < r ^ 2 / |(u : ℝ) - t|)) measurableSet_Iio, hlt_eq]
  exact probReal_norm_planarBM_sub_lt hW hut hr

end BallProbability

/-! ### 3. Disjoint-Interval Independence and Overlapping-Interval Gaussian Bounds -/

section DisjointAndOverlap

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

/-- Under `IsPreBrownianVector W P`, any four-term linear combination of planar Brownian
evaluations `c₁ k • planarBM W (t₁ k) + ... + c₄ k • planarBM W (t₄ k)` is a Gaussian process. -/
theorem isGaussianProcess_planarBM_linComb4 {ι : Type*} (hW : IsPreBrownianVector W P)
    (t₁ t₂ t₃ t₄ : ι → ℝ≥0) (c₁ c₂ c₃ c₄ : ι → ℝ) :
    IsGaussianProcess (fun k ω ↦
      c₁ k • planarBM W (t₁ k) ω + c₂ k • planarBM W (t₂ k) ω +
        c₃ k • planarBM W (t₃ k) ω + c₄ k • planarBM W (t₄ k) ω) P := by
  classical
  refine hW.isGaussianProcess.of_isGaussianProcess fun k ↦ ?_
  let S : Finset (Fin 2 × ℝ≥0) :=
    {(0, t₁ k), (0, t₂ k), (0, t₃ k), (0, t₄ k), (1, t₁ k), (1, t₂ k), (1, t₃ k), (1, t₄ k)}
  refine ⟨S,
    { toFun z := WithLp.toLp 2 (fun i : Fin 2 ↦
        c₁ k * z ⟨(i, t₁ k), by fin_cases i <;> simp [S]⟩ +
          c₂ k * z ⟨(i, t₂ k), by fin_cases i <;> simp [S]⟩ +
          c₃ k * z ⟨(i, t₃ k), by fin_cases i <;> simp [S]⟩ +
          c₄ k * z ⟨(i, t₄ k), by fin_cases i <;> simp [S]⟩)
      map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring },
    fun ω ↦ by ext i; fin_cases i <;> simp [planarBM_apply]⟩

private lemma isGaussianProcess_planarBM_sub {ι : Type*} (hW : IsPreBrownianVector W P)
    (u t : ι → ℝ≥0) :
    IsGaussianProcess (fun k ω ↦ planarBM W (u k) ω - planarBM W (t k) ω) P :=
  (isGaussianProcess_planarBM_linComb4 hW u t u u 1 (-1) 0 0).congr fun _ ↦
    Eventually.of_forall fun _ ↦ by simp [sub_eq_add_neg]

/-- Under `IsPreBrownianVector W P`, each coordinate increment `W i u - W i t` belongs to
`L^2(P)`. -/
theorem memLp_coord_sub (hW : IsPreBrownianVector W P) (i : Fin 2) (u t : ℝ≥0) :
    MemLp (fun ω ↦ W i u ω - W i t ω) 2 P :=
  (hW.memLp_two_eval i u).sub (hW.memLp_two_eval i t)

/-- Exact covariance identity for coordinate Brownian increments:
`cov[W i u - W i t, W i u' - W i t'; P] = min u u' - min u t' - min t u' + min t t'`. -/
theorem cov_increment_eq_overlap (hW : IsPreBrownianVector W P) (i : Fin 2)
    (u t u' t' : ℝ≥0) :
    cov[fun ω ↦ W i u ω - W i t ω, fun ω ↦ W i u' ω - W i t' ω; P] =
      min (u : ℝ) u' - min (u : ℝ) t' - min (t : ℝ) u' + min (t : ℝ) t' := by
  have := hW.isProbabilityMeasure
  have hm (s : ℝ≥0) : MemLp (W i s) 2 P := hW.memLp_two_eval i s
  rw [covariance_fun_sub_fun_sub (hm u) (hm t) (hm u') (hm t'),
    (hW.isPreBrownianReal i).covariance_eval, (hW.isPreBrownianReal i).covariance_eval,
    (hW.isPreBrownianReal i).covariance_eval, (hW.isPreBrownianReal i).covariance_eval]
  simp only [NNReal.coe_min]

private lemma cov_inner_eq_zero_of_coord_indep [IsFiniteMeasure P]
    {X Y : Ω → EuclideanSpace ℝ (Fin 2)}
    (hX_mem : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY_mem : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ Y ω i; P] = 0)
    (hoff : ∀ {i j : Fin 2}, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] = 0)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    cov[fun ω ↦ ⟪x, X ω⟫, fun ω ↦ ⟪y, Y ω⟫; P] = 0 := by
  have hx : (fun ω ↦ ⟪x, X ω⟫) = ∑ i : Fin 2, fun ω ↦ x i * X ω i := by
    ext ω; rw [PiLp.inner_apply]; simp [mul_comm]
  have hy : (fun ω ↦ ⟪y, Y ω⟫) = ∑ j : Fin 2, fun ω ↦ y j * Y ω j := by
    ext ω; rw [PiLp.inner_apply]; simp [mul_comm]
  rw [hx, hy, covariance_sum_sum (fun i ↦ (hX_mem i).const_mul _)
    (fun j ↦ (hY_mem j).const_mul _)]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  rcases eq_or_ne i j with rfl | hij
  · rw [hdiag i, mul_zero, mul_zero]
  · rw [hoff hij, mul_zero, mul_zero]

private lemma cov_inner_planarBM_sub_eq_zero (hW : IsPreBrownianVector W P)
    {u₁ t₁ u₂ t₂ : ℝ≥0}
    (hcov : ∀ i : Fin 2, cov[fun ω ↦ W i u₁ ω - W i t₁ ω, fun ω ↦ W i u₂ ω - W i t₂ ω; P] = 0)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    cov[fun ω ↦ ⟪x, planarBM W u₁ ω - planarBM W t₁ ω⟫,
      fun ω ↦ ⟪y, planarBM W u₂ ω - planarBM W t₂ ω⟫; P] = 0 := by
  have := hW.isProbabilityMeasure
  refine cov_inner_eq_zero_of_coord_indep (fun i ↦ memLp_coord_sub hW i u₁ t₁)
    (fun j ↦ memLp_coord_sub hW j u₂ t₂) hcov (fun hij ↦ ?_) x y
  have hind := ((hW.iIndepFun.indepFun hij).comp
    ((measurable_pi_apply u₁).sub (measurable_pi_apply t₁))
    ((measurable_pi_apply u₂).sub (measurable_pi_apply t₂))).covariance_eq_zero
    (memLp_coord_sub hW _ u₁ t₁) (memLp_coord_sub hW _ u₂ t₂)
  simpa only [Function.comp_def, Pi.sub_apply, PiLp.sub_apply, planarBM_apply] using hind

private lemma cov_ordered_increments_eq_zero_of_disjoint {a₁ b₁ a₂ b₂ s₁ s₂ : ℝ}
    (ha₁ : a₁ ≤ s₁) (hs₁ : s₁ ≤ b₁) (ha₂ : a₂ ≤ s₂) (hs₂ : s₂ ≤ b₂)
    (hdisj : Disjoint (Ioo a₁ b₁) (Ioo a₂ b₂)) :
    min s₁ s₂ - min s₁ a₂ - min a₁ s₂ + min a₁ a₂ = 0 := by
  have hmin : min s₁ s₂ - min s₁ a₂ - min a₁ s₂ + min a₁ a₂ =
      max 0 (min s₁ s₂ - max a₁ a₂) := by simp only [min_def, max_def]; split_ifs <;> linarith
  rw [hmin, max_eq_left_iff, sub_nonpos]
  by_contra! hlt
  have hm₁ : max a₁ a₂ < (max a₁ a₂ + min s₁ s₂) / 2 := by linarith
  have hm₂ : (max a₁ a₂ + min s₁ s₂) / 2 < min s₁ s₂ := by linarith
  exact Set.disjoint_left.mp hdisj
    ⟨(le_max_left a₁ a₂).trans_lt hm₁, hm₂.trans_le ((min_le_left s₁ s₂).trans hs₁)⟩
    ⟨(le_max_right a₁ a₂).trans_lt hm₁, hm₂.trans_le ((min_le_right s₁ s₂).trans hs₂)⟩

/-- **Disjoint-interval increment independence**: if `max u₁ t₁ ≤ min u₂ t₂`, then the planar
Brownian increments `planarBM W u₁ - planarBM W t₁` and `planarBM W u₂ - planarBM W t₂` are
independent under `P`. -/
theorem indepFun_planarBM_increments_disjoint (hW : IsPreBrownianVector W P)
    {u₁ t₁ u₂ t₂ : ℝ≥0} (hdisj : max u₁ t₁ ≤ min u₂ t₂) :
    IndepFun (fun ω ↦ planarBM W u₁ ω - planarBM W t₁ ω)
      (fun ω ↦ planarBM W u₂ ω - planarBM W t₂ ω) P := by
  have := hW.isProbabilityMeasure
  have hXY : IsGaussianProcess (Sum.elim (fun (_ : Unit) ω ↦ planarBM W u₁ ω - planarBM W t₁ ω)
      (fun (_ : Unit) ω ↦ planarBM W u₂ ω - planarBM W t₂ ω)) P :=
    (isGaussianProcess_planarBM_sub hW (Sum.elim (fun _ ↦ u₁) (fun _ ↦ u₂))
      (Sum.elim (fun _ ↦ t₁) (fun _ ↦ t₂))).congr fun s ↦
      Eventually.of_forall fun _ ↦ by cases s <;> rfl
  refine (hXY.indepFun_of_covariance_inner
    (fun _ ↦ (aemeasurable_planarBM hW u₁).sub (aemeasurable_planarBM hW t₁))
    (fun _ ↦ (aemeasurable_planarBM hW u₂).sub (aemeasurable_planarBM hW t₂))
    fun _ _ x y ↦ cov_inner_planarBM_sub_eq_zero hW (fun i ↦ by
      rw [cov_increment_eq_overlap hW i u₁ t₁ u₂ t₂]
      simp [NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (hdisj.trans (min_le_left _ _))),
        NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (hdisj.trans (min_le_left _ _))),
        NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (hdisj.trans (min_le_right _ _))),
        NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (hdisj.trans (min_le_right _ _)))])
      x y).comp (measurable_pi_apply ()) (measurable_pi_apply ())

/-- **Mutual independence of continuous planar Brownian path increments on intervals with pairwise
disjoint open interiors**: given intervals `[a k, b k]` (`a k ≤ b k`) with pairwise disjoint
`Ioo (a k : ℝ) (b k)`, the normalized-time increment paths on `C(Set.Icc (0 : ℝ) 1, ·)` are
mutually independent under `P`. -/
theorem iIndepFun_planarBM_increments_of_pairwise_disjoint_Ioo {κ : Type*}
    (hW : IsBrownianVector W P) {a b : κ → ℝ≥0} (hab : ∀ k, a k ≤ b k)
    (hdisj : Pairwise (fun k₁ k₂ ↦ Disjoint (Ioo (a k₁ : ℝ) (b k₁)) (Ioo (a k₂ : ℝ) (b k₂)))) :
    iIndepFun (fun k ω ↦
      (⟨fun t : Set.Icc (0 : ℝ) 1 ↦
          continuousPlanarBM W (a k + (b k - a k) * Real.toNNReal t.val) ω -
            continuousPlanarBM W (a k) ω,
        ((continuous_continuousPlanarBM W ω).comp
          (continuous_const.add (continuous_const.mul
            (continuous_real_toNNReal.comp continuous_subtypeVal)))).sub continuous_const⟩ :
        C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)))) P := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  let τ (k : κ) (t : Set.Icc (0 : ℝ) 1) : ℝ≥0 := a k + (b k - a k) * Real.toNNReal t.val
  let Y (k : κ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
    planarBM W (τ k t) ω - planarBM W (a k) ω
  have hG : IsGaussianProcess (fun (p : (k : κ) × Set.Icc (0 : ℝ) 1) ω ↦ Y p.1 p.2 ω) P :=
    isGaussianProcess_planarBM_sub hW.toIsPreBrownianVector
      (fun p : (k : κ) × Set.Icc (0 : ℝ) 1 ↦ τ p.1 p.2)
      (fun p : (k : κ) × Set.Icc (0 : ℝ) 1 ↦ a p.1)
  have hindY : iIndepFun (fun k ω t ↦ Y k t ω) P :=
    hG.iIndepFun_of_covariance_inner
      (fun k t ↦ (aemeasurable_planarBM hW.toIsPreBrownianVector (τ k t)).sub
        (aemeasurable_planarBM hW.toIsPreBrownianVector (a k)))
      fun k₁ k₂ hk t₁ t₂ x y ↦ by
        dsimp only [Y]
        refine cov_inner_planarBM_sub_eq_zero hW.toIsPreBrownianVector (fun i ↦ ?_) x y
        rw [cov_increment_eq_overlap hW.toIsPreBrownianVector i
          (τ k₁ t₁) (a k₁) (τ k₂ t₂) (a k₂)]
        have hτ (k : κ) (t : Set.Icc (0 : ℝ) 1) : (τ k t : ℝ) ≤ (b k : ℝ) :=
          NNReal.coe_le_coe.mpr (by
            calc a k + (b k - a k) * Real.toNNReal t.val
                ≤ a k + (b k - a k) * 1 := add_le_add_right
                  (mul_le_mul_of_nonneg_left (Real.toNNReal_le_one.mpr t.property.2) zero_le) (a k)
              _ = b k := by rw [mul_one, add_tsub_cancel_of_le (hab k)])
        exact cov_ordered_increments_eq_zero_of_disjoint (NNReal.coe_le_coe.mpr le_self_add)
          (hτ k₁ t₁) (NNReal.coe_le_coe.mpr le_self_add) (hτ k₂ t₂) (hdisj hk)
  let F (k : κ) (ω : Ω) : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun t ↦ continuousPlanarBM W (τ k t) ω - continuousPlanarBM W (a k) ω,
      ((continuous_continuousPlanarBM W ω).comp
        (continuous_const.add (continuous_const.mul
          (continuous_real_toNNReal.comp continuous_subtypeVal)))).sub continuous_const⟩
  have hindF_fun : iIndepFun (fun k ω t ↦ F k ω t) P :=
    hindY.congr fun k ↦ (ae_continuousPlanarBM_eq_planarBM hW).mono fun ω hω ↦ by
      ext t i; simp [F, Y, hω]
  rw [iIndepFun_iff_iIndep] at hindF_fun ⊢
  have hcomap (k : κ) :
      (inferInstance : MeasurableSpace C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))).comap (F k) =
        MeasurableSpace.pi.comap (fun ω t ↦ F k ω t) := by
    rw [@BorelSpace.measurable_eq C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) _ _ inferInstance,
      ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup, MeasurableSpace.pi,
      MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def]
    congr 1; funext t
    rw [@BorelSpace.measurable_eq (EuclideanSpace ℝ (Fin 2)) _ _ inferInstance]
  change iIndep (fun k ↦ MeasurableSpace.comap (F k) inferInstance) P
  simpa only [hcomap] using hindF_fun

private lemma volume_real_Ioo_min_max {u t : ℝ≥0} :
    (volume (Ioo (min (u : ℝ) t) (max (u : ℝ) t))).toReal = |(u : ℝ) - t| := by
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs,
    abs_sub_comm]

private lemma cov_ordered_sub_eq_overlap (hW : IsPreBrownianVector W P) (i : Fin 2)
    (u t u' t' : ℝ≥0) :
    cov[fun ω ↦ W i (max u t) ω - W i (min u t) ω,
      fun ω ↦ W i (max u' t') ω - W i (min u' t') ω; P] =
      (volume (Ioo (min (u : ℝ) t) (max (u : ℝ) t) ∩
        Ioo (min (u' : ℝ) t') (max (u' : ℝ) t'))).toReal := by
  rw [cov_increment_eq_overlap hW i (max u t) (min u t) (max u' t') (min u' t'),
    NNReal.coe_max, NNReal.coe_min, NNReal.coe_max, NNReal.coe_min,
    show min (max (u : ℝ) t) (max (u' : ℝ) t') - min (max (u : ℝ) t) (min (u' : ℝ) t') -
      min (min (u : ℝ) t) (max (u' : ℝ) t') + min (min (u : ℝ) t) (min (u' : ℝ) t') =
      max 0 (min (max (u : ℝ) t) (max (u' : ℝ) t') - max (min (u : ℝ) t) (min (u' : ℝ) t')) by
      simp only [min_def, max_def]; split_ifs <;> linarith]
  simp only [Ioo_inter_Ioo, Real.volume_Ioo]
  rcases le_total (max (min (u : ℝ) t) (min (u' : ℝ) t'))
      (min (max (u : ℝ) t) (max (u' : ℝ) t')) with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
  · rw [max_eq_left (sub_nonpos.mpr h), ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h),
      ENNReal.toReal_zero]

private lemma interval_symmDiff_identities {I I' : Set ℝ}
    (hI : MeasurableSet I) (hI' : MeasurableSet I')
    (hIfin : volume I ≠ ⊤) (hI'fin : volume I' ≠ ⊤) :
    (volume I).toReal = (volume (I ∩ I')).toReal + (volume (I \ I')).toReal ∧
      (volume I').toReal = (volume (I ∩ I')).toReal + (volume (I' \ I)).toReal ∧
      (volume (symmDiff I I')).toReal = (volume (I \ I')).toReal + (volume (I' \ I)).toReal ∧
      (volume I).toReal * (volume I').toReal - (volume (I ∩ I')).toReal ^ 2 =
        (volume (I ∩ I')).toReal * (volume (symmDiff I I')).toReal +
          (volume (I \ I')).toReal * (volume (I' \ I)).toReal := by
  have hL : (volume I).toReal = (volume (I ∩ I')).toReal + (volume (I \ I')).toReal := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hIfin (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top hIfin (measure_mono sdiff_subset)), measure_inter_add_sdiff I hI']
  have hL' : (volume I').toReal = (volume (I ∩ I')).toReal + (volume (I' \ I)).toReal := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hI'fin (measure_mono inter_subset_right))
      (ne_top_of_le_ne_top hI'fin (measure_mono sdiff_subset)), inter_comm,
      measure_inter_add_sdiff I' hI]
  have hb : (volume (symmDiff I I')).toReal =
      (volume (I \ I')).toReal + (volume (I' \ I)).toReal := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hIfin (measure_mono sdiff_subset))
      (ne_top_of_le_ne_top hI'fin (measure_mono sdiff_subset)), symmDiff_def,
      measure_union disjoint_sdiff_sdiff (hI'.diff hI)]
  refine ⟨hL, hL', hb, ?_⟩; rw [hL, hL', hb]; ring

private lemma gaussianReal_probReal_Icc_le (v : ℝ≥0) (hv : 0 < v) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (gaussianReal 0 v).real (Icc (c - r) (c + r)) ≤
      (2 * r) / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
  have hpt : ∀ x : ℝ, gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := fun x ↦ by
    simp only [gaussianPDFReal_def, sub_zero]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
        (by positivity)))
  calc (gaussianReal 0 v).real (Icc (c - r) (c + r))
      = ∫ x in Icc (c - r) (c + r), gaussianPDFReal 0 v x := by
        rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv.ne',
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
            fun x _ ↦ gaussianPDFReal_nonneg 0 v x)]
    _ ≤ ∫ _ in Icc (c - r) (c + r), (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ ↦ hpt x
    _ = (2 * r) / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring

private lemma probReal_norm_planarBM_sub_lt_le_div (hW : IsPreBrownianVector W P)
    {u t : ℝ≥0} (hut : u ≠ t) {r : ℝ} (hr : 0 < r) :
    P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r} ≤ r ^ 2 / (2 * |(u : ℝ) - t|) := by
  rw [probReal_norm_planarBM_sub_lt hW hut hr]
  have hle := Real.add_one_le_exp (-r ^ 2 / (2 * |(u : ℝ) - t|))
  rw [neg_div] at hle ⊢; linarith

private lemma probReal_indep_gaussian_overlap_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z Y : Ω → EuclideanSpace ℝ (Fin 2)} (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P)
    (hind_ZY : IndepFun Z Y P) (hind_Y01 : IndepFun (fun ω ↦ Y ω 0) (fun ω ↦ Y ω 1) P)
    {vY : ℝ≥0} (hvY : 0 < vY) (hlawY : ∀ i : Fin 2, HasLaw (fun ω ↦ Y ω i) (gaussianReal 0 vY) P)
    (c : ℝ) {r : ℝ} (hr : 0 < r) :
    P.real {ω | ‖Z ω‖ < r ∧ ‖c • Z ω + Y ω‖ < r} ≤
      (2 * r ^ 2 / (Real.pi * (vY : ℝ))) * P.real {ω | ‖Z ω‖ < r} := by
  have hY_ball (z : EuclideanSpace ℝ (Fin 2)) :
      P.real {ω | ‖c • z + Y ω‖ < r} ≤ 2 * r ^ 2 / (Real.pi * (vY : ℝ)) := by
    have hsub : {ω | ‖c • z + Y ω‖ < r} ⊆
        (fun ω ↦ Y ω 0) ⁻¹' Icc (-c * z 0 - r) (-c * z 0 + r) ∩
          (fun ω ↦ Y ω 1) ⁻¹' Icc (-c * z 1 - r) (-c * z 1 + r) := fun ω hω ↦ by
      have h0 := abs_le.mp (by simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (c • z + Y ω) 0).trans hω.le)
      have h1 := abs_le.mp (by simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (c • z + Y ω) 1).trans hω.le)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hm (i : Fin 2) :
        P.real ((fun ω ↦ Y ω i) ⁻¹' Icc (-c * z i - r) (-c * z i + r)) ≤
          (2 * r) / Real.sqrt (2 * Real.pi * (vY : ℝ)) :=
      ((hlawY i).measureReal_eq (p := (· ∈ Icc (-c * z i - r) (-c * z i + r)))
        measurableSet_Icc).symm ▸ gaussianReal_probReal_Icc_le vY hvY (-c * z i) hr
    calc P.real {ω | ‖c • z + Y ω‖ < r}
        ≤ P.real ((fun ω ↦ Y ω 0) ⁻¹' Icc (-c * z 0 - r) (-c * z 0 + r) ∩
            (fun ω ↦ Y ω 1) ⁻¹' Icc (-c * z 1 - r) (-c * z 1 + r)) := measureReal_mono hsub
      _ = P.real ((fun ω ↦ Y ω 0) ⁻¹' Icc (-c * z 0 - r) (-c * z 0 + r)) *
            P.real ((fun ω ↦ Y ω 1) ⁻¹' Icc (-c * z 1 - r) (-c * z 1 + r)) := by
          rw [measureReal_def, hind_Y01.measure_inter_preimage_eq_mul _ _
            measurableSet_Icc measurableSet_Icc, ENNReal.toReal_mul, ← measureReal_def,
            ← measureReal_def]
      _ ≤ (2 * r / Real.sqrt (2 * Real.pi * (vY : ℝ))) ^ 2 := by
          rw [sq]; exact mul_le_mul (hm 0) (hm 1) measureReal_nonneg (by positivity)
      _ = 2 * r ^ 2 / (Real.pi * (vY : ℝ)) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  let S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {p | ‖p.1‖ < r ∧ ‖c • p.1 + p.2‖ < r}
  have hS : MeasurableSet S :=
    (measurableSet_lt (continuous_norm.comp continuous_fst).measurable measurable_const).inter
      (measurableSet_lt (continuous_norm.comp
        (((continuous_const (y := c)).smul continuous_fst).add continuous_snd)).measurable
        measurable_const)
  have hprod : ((P.map Z).prod (P.map Y)) S ≤
      ENNReal.ofReal (2 * r ^ 2 / (Real.pi * (vY : ℝ))) * (P.map Z) {z | ‖z‖ < r} := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ z, P.map Y (Prod.mk z ⁻¹' S) ∂(P.map Z)
        ≤ ∫⁻ z, {z | ‖z‖ < r}.indicator
            (fun _ ↦ ENNReal.ofReal (2 * r ^ 2 / (Real.pi * (vY : ℝ)))) z ∂(P.map Z) := by
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : ‖z‖ < r
          · have hmk : Prod.mk z ⁻¹' S = {y | ‖c • z + y‖ < r} := by ext; simp [S, hz]
            have hmy : P.map Y {y | ‖c • z + y‖ < r} = P {ω | ‖c • z + Y ω‖ < r} :=
              Measure.map_apply_of_aemeasurable hY
                (measurableSet_lt (continuous_const.add continuous_id).norm.measurable
                  measurable_const)
            rw [hmk, indicator_of_mem (show z ∈ {z | ‖z‖ < r} from hz), hmy,
              ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
            exact ENNReal.ofReal_le_ofReal (hY_ball z)
          · have hmk : Prod.mk z ⁻¹' S = ∅ := by ext; simp [S, hz]
            simp [hmk, hz]
      _ = ENNReal.ofReal (2 * r ^ 2 / (Real.pi * (vY : ℝ))) * (P.map Z) {z | ‖z‖ < r} := by
          rw [lintegral_indicator (measurableSet_lt continuous_norm.measurable measurable_const),
            setLIntegral_const, mul_comm]
  have hZ_eq : (P.map Z).real {z | ‖z‖ < r} = P.real {ω | ‖Z ω‖ < r} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hZ
      (measurableSet_lt continuous_norm.measurable measurable_const), ← measureReal_def]; rfl
  rw [show {ω | ‖Z ω‖ < r ∧ ‖c • Z ω + Y ω‖ < r} = (fun ω ↦ (Z ω, Y ω)) ⁻¹' S from rfl,
    measureReal_def, ← Measure.map_apply_of_aemeasurable (hZ.prodMk hY) hS,
    hind_ZY.map_prod_eq_prod_map_map hZ hY]
  refine (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hprod).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def, hZ_eq]

/-- **Bivariate overlapping-interval planar Gaussian bound (positive intersection, `b = 0`
allowed)**: if `0 < a` where `a = (volume (I ∩ I')).toReal`, then
`P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r ∧ ‖planarBM W u' ω - planarBM W t' ω‖ < r}`
is at most `min 1 (r ^ 2 / a)`. -/
theorem probReal_norm_planarBM_sub_lt_and_lt_le_of_overlap_pos (hW : IsPreBrownianVector W P)
    {u t u' t' : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (ha : 0 < (volume (Ioo (min (u : ℝ) t) (max (u : ℝ) t) ∩
      Ioo (min (u' : ℝ) t') (max (u' : ℝ) t'))).toReal) :
    let I := Ioo (min (u : ℝ) t) (max (u : ℝ) t)
    let I' := Ioo (min (u' : ℝ) t') (max (u' : ℝ) t')
    let a := (volume (I ∩ I')).toReal
    P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r ∧
      ‖planarBM W u' ω - planarBM W t' ω‖ < r} ≤ min 1 (r ^ 2 / a) := by
  intro I I' a
  have := hW.isProbabilityMeasure
  have hI_le : a ≤ |(u : ℝ) - t| := by
    rw [← volume_real_Ioo_min_max]
    exact ENNReal.toReal_mono measure_Ioo_lt_top.ne (measure_mono inter_subset_left)
  have hut : u ≠ t := fun h ↦ by simp [h] at hI_le; linarith
  refine le_min measureReal_le_one ?_
  calc P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r ∧
        ‖planarBM W u' ω - planarBM W t' ω‖ < r}
      ≤ P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r} :=
        measureReal_mono fun _ (h : _ ∧ _) ↦ h.1
    _ ≤ r ^ 2 / (2 * |(u : ℝ) - t|) := probReal_norm_planarBM_sub_lt_le_div hW hut hr
    _ ≤ r ^ 2 / a := by gcongr; linarith

/-- **Bivariate overlapping-interval planar Gaussian bound**: for `u t u' t' : ℝ≥0` and `0 < r`,
letting `a = (volume (I ∩ I')).toReal` and `b = (volume (symmDiff I I')).toReal`, whenever
`0 < a` and `0 < b`,
`P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r ∧ ‖planarBM W u' ω - planarBM W t' ω‖ < r}`
is at most `min 1 (r ^ 2 / a) * min 1 (r ^ 2 / b)`. -/
theorem probReal_norm_planarBM_sub_lt_and_lt_le (hW : IsPreBrownianVector W P)
    {u t u' t' : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (ha : 0 < (volume (Ioo (min (u : ℝ) t) (max (u : ℝ) t) ∩
      Ioo (min (u' : ℝ) t') (max (u' : ℝ) t'))).toReal)
    (hb : 0 < (volume (symmDiff (Ioo (min (u : ℝ) t) (max (u : ℝ) t))
      (Ioo (min (u' : ℝ) t') (max (u' : ℝ) t')))).toReal) :
    let I := Ioo (min (u : ℝ) t) (max (u : ℝ) t)
    let I' := Ioo (min (u' : ℝ) t') (max (u' : ℝ) t')
    let a := (volume (I ∩ I')).toReal
    let b := (volume (symmDiff I I')).toReal
    P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r ∧
      ‖planarBM W u' ω - planarBM W t' ω‖ < r} ≤
      min 1 (r ^ 2 / a) * min 1 (r ^ 2 / b) := by
  have := hW.isProbabilityMeasure
  dsimp only
  set I := Ioo (min (u : ℝ) t) (max (u : ℝ) t)
  set I' := Ioo (min (u' : ℝ) t') (max (u' : ℝ) t')
  set a := (volume (I ∩ I')).toReal
  set b := (volume (symmDiff I I')).toReal
  set L := |(u : ℝ) - t|
  set L' := |(u' : ℝ) - t'|
  obtain ⟨hL_eq, hL'_eq, hb_eq, hdet_eq⟩ := interval_symmDiff_identities (I := I) (I' := I')
    measurableSet_Ioo measurableSet_Ioo measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  rw [volume_real_Ioo_min_max] at hL_eq hdet_eq
  rw [volume_real_Ioo_min_max] at hL'_eq hdet_eq
  have hL_pos : 0 < L := by have : 0 ≤ (volume (I \ I')).toReal := ENNReal.toReal_nonneg; linarith
  have hL'_pos : 0 < L' := by have : 0 ≤ (volume (I' \ I)).toReal := ENNReal.toReal_nonneg; linarith
  have hut : u ≠ t := fun h ↦ by simp [L, h] at hL_pos
  have hu't' : u' ≠ t' := fun h ↦ by simp [L', h] at hL'_pos
  have hdet_ge : a * b ≤ L * L' - a ^ 2 := by
    have : 0 ≤ (volume (I \ I')).toReal * (volume (I' \ I)).toReal := by positivity
    linarith
  have hbound_add : P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r ∧
      ‖planarBM W u' ω - planarBM W t' ω‖ < r} ≤ r ^ 2 / (a + b) := by
    rcases le_total L' L with hLL' | hL'L
    · calc P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r ∧
            ‖planarBM W u' ω - planarBM W t' ω‖ < r}
          ≤ P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r} :=
            measureReal_mono fun _ (h : _ ∧ _) ↦ h.1
        _ ≤ r ^ 2 / (2 * L) := probReal_norm_planarBM_sub_lt_le_div hW hut hr
        _ ≤ r ^ 2 / (a + b) := by gcongr; linarith
    · calc P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r ∧
            ‖planarBM W u' ω - planarBM W t' ω‖ < r}
          ≤ P.real {ω | ‖planarBM W u' ω - planarBM W t' ω‖ < r} :=
            measureReal_mono fun _ (h : _ ∧ _) ↦ h.2
        _ ≤ r ^ 2 / (2 * L') := probReal_norm_planarBM_sub_lt_le_div hW hu't' hr
        _ ≤ r ^ 2 / (a + b) := by gcongr; linarith
  let sgn₁ : ℝ := if t ≤ u then 1 else -1
  let sgn₂ : ℝ := if t' ≤ u' then 1 else -1
  let c : ℝ := (sgn₁ * sgn₂ * a) / L
  let Z : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ planarBM W u ω - planarBM W t ω
  let Z' : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ planarBM W u' ω - planarBM W t' ω
  let Y : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ Z' ω - c • Z ω
  have hsgn₁ (i : Fin 2) (ω : Ω) :
      W i u ω - W i t ω = sgn₁ * (W i (max u t) ω - W i (min u t) ω) := by
    by_cases htu : t ≤ u <;> simp [sgn₁, htu, le_of_not_ge]
  have hsgn₂ (i : Fin 2) (ω : Ω) :
      W i u' ω - W i t' ω = sgn₂ * (W i (max u' t') ω - W i (min u' t') ω) := by
    by_cases htu : t' ≤ u' <;> simp [sgn₂, htu, le_of_not_ge]
  have hmemZ (i : Fin 2) : MemLp (fun ω ↦ Z ω i) 2 P := memLp_coord_sub hW i u t
  have hmemZ' (i : Fin 2) : MemLp (fun ω ↦ Z' ω i) 2 P := memLp_coord_sub hW i u' t'
  have hmemY (i : Fin 2) : MemLp (fun ω ↦ Y ω i) 2 P := (hmemZ' i).sub ((hmemZ i).const_mul c)
  have hcov_ZZ' (i : Fin 2) : cov[fun ω ↦ Z ω i, fun ω ↦ Z' ω i; P] = sgn₁ * sgn₂ * a := by
    rw [show (fun ω ↦ Z ω i) = fun ω ↦ sgn₁ * (W i (max u t) ω - W i (min u t) ω) from
        funext (hsgn₁ i),
      show (fun ω ↦ Z' ω i) = fun ω ↦ sgn₂ * (W i (max u' t') ω - W i (min u' t') ω) from
        funext (hsgn₂ i),
      covariance_const_mul_left, covariance_const_mul_right,
      cov_ordered_sub_eq_overlap hW i u t u' t']; ring
  have hvarZ (i : Fin 2) : Var[fun ω ↦ Z ω i; P] = L := by
    rw [show (fun ω ↦ Z ω i) = W i u - W i t from rfl,
      ((hW.isPreBrownianReal i).hasLaw_sub u t).variance_eq, variance_id_gaussianReal,
      coe_nnDist, Real.dist_eq]
    rfl
  have hvarZ' (i : Fin 2) : Var[fun ω ↦ Z' ω i; P] = L' := by
    rw [show (fun ω ↦ Z' ω i) = W i u' - W i t' from rfl,
      ((hW.isPreBrownianReal i).hasLaw_sub u' t').variance_eq, variance_id_gaussianReal,
      coe_nnDist, Real.dist_eq]
    rfl
  have hcov_YZ (i : Fin 2) : cov[fun ω ↦ Y ω i, fun ω ↦ Z ω i; P] = 0 := by
    rw [show (fun ω ↦ Y ω i) = (fun ω ↦ Z' ω i) - fun ω ↦ c * Z ω i from rfl,
      covariance_sub_left (hmemZ' i) ((hmemZ i).const_mul c) (hmemZ i),
      covariance_const_mul_left, covariance_comm (fun ω ↦ Z' ω i), hcov_ZZ' i,
      covariance_self (hmemZ i).aemeasurable, hvarZ i]
    simp only [c]; field_simp [hL_pos.ne']; ring
  let φZ : (ℝ≥0 → ℝ) → ℝ := fun f ↦ f u - f t
  let φY : (ℝ≥0 → ℝ) → ℝ := fun f ↦ (f u' - f t') - c * (f u - f t)
  have hφZ : Measurable φZ :=
    (measurable_pi_apply (a := u) : Measurable fun f : ℝ≥0 → ℝ ↦ f u).sub
      (measurable_pi_apply t)
  have hφY : Measurable φY :=
    ((measurable_pi_apply (a := u') : Measurable fun f : ℝ≥0 → ℝ ↦ f u').sub
      (measurable_pi_apply t')).sub
      (((measurable_pi_apply (a := u) : Measurable fun f : ℝ≥0 → ℝ ↦ f u).sub
        (measurable_pi_apply t)).const_mul c)
  have hG_ZY : IsGaussianProcess (Sum.elim (fun (_ : Unit) ↦ Z) (fun (_ : Unit) ↦ Y)) P := by
    refine (isGaussianProcess_planarBM_linComb4 hW
      (Sum.elim (fun _ ↦ u) (fun _ ↦ u')) (Sum.elim (fun _ ↦ t) (fun _ ↦ t'))
      (Sum.elim (fun _ ↦ u) (fun _ ↦ u)) (Sum.elim (fun _ ↦ t) (fun _ ↦ t))
      1 (-1) (Sum.elim 0 (fun _ ↦ -c)) (Sum.elim 0 (fun _ ↦ c))).congr fun s ↦
      Eventually.of_forall fun ω ↦ ?_
    cases s <;> (ext i; simp [Y, Z, Z', planarBM_apply]; ring)
  have hind_ZY : IndepFun Z Y P :=
    (hG_ZY.indepFun_of_covariance_inner
      (fun _ ↦ (aemeasurable_planarBM hW u).sub (aemeasurable_planarBM hW t))
      (fun _ ↦ ((aemeasurable_planarBM hW u').sub (aemeasurable_planarBM hW t')).sub
        (((aemeasurable_planarBM hW u).sub (aemeasurable_planarBM hW t)).const_smul c))
      fun _ _ x y ↦ cov_inner_eq_zero_of_coord_indep hmemZ hmemY
        (fun i ↦ by rw [covariance_comm (fun ω ↦ Z ω i), hcov_YZ i])
        (fun hij ↦ ((hW.iIndepFun.indepFun hij).comp hφZ hφY).covariance_eq_zero
          (hmemZ _) (hmemY _))
        x y).comp (measurable_pi_apply ()) (measurable_pi_apply ())
  have hind_Y01 : IndepFun (fun ω ↦ Y ω 0) (fun ω ↦ Y ω 1) P :=
    (hW.iIndepFun.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp hφY hφY
  have hY_gauss (i : Fin 2) : HasGaussianLaw (fun ω ↦ Y ω i) P :=
    ((hG_ZY.hasGaussianLaw {(Sum.inr () : Unit ⊕ Unit)}).map
      { toFun x := (x ⟨Sum.inr (), by simp⟩) i
        map_add' _ _ := by simp
        map_smul' _ _ := by simp }).congr (Eventually.of_forall fun _ ↦ rfl)
  have hY_mean (i : Fin 2) : ∫ ω, Y ω i ∂P = 0 := by
    have hz : ∫ ω, Z ω i ∂P = 0 := by
      simp [Z, planarBM_apply, integral_sub ((hW.isPreBrownianReal i).integrable_eval u)
        ((hW.isPreBrownianReal i).integrable_eval t), hW.integral_eval]
    have hz' : ∫ ω, Z' ω i ∂P = 0 := by
      simp [Z', planarBM_apply, integral_sub ((hW.isPreBrownianReal i).integrable_eval u')
        ((hW.isPreBrownianReal i).integrable_eval t'), hW.integral_eval]
    rw [show (fun ω ↦ Y ω i) = fun ω ↦ Z' ω i - c * Z ω i from rfl,
      integral_sub ((hmemZ' i).integrable one_le_two)
        (((hmemZ i).const_mul c).integrable one_le_two),
      integral_const_mul, hz', hz, mul_zero, sub_zero]
  let vY_real : ℝ := (L * L' - a ^ 2) / L
  have hvY_pos : 0 < vY_real := div_pos (lt_of_lt_of_le (mul_pos ha hb) hdet_ge) hL_pos
  let vY : ℝ≥0 := ⟨vY_real, hvY_pos.le⟩
  have hvarY (i : Fin 2) : Var[fun ω ↦ Y ω i; P] = vY := by
    have hs1 : sgn₁ ^ 2 = 1 := by by_cases h : t ≤ u <;> simp [sgn₁, h]
    have hs2 : sgn₂ ^ 2 = 1 := by by_cases h : t' ≤ u' <;> simp [sgn₂, h]
    change Var[fun ω ↦ Y ω i; P] = vY_real
    rw [show (fun ω ↦ Y ω i) = (fun ω ↦ Z' ω i) - fun ω ↦ c * Z ω i from rfl,
      variance_sub (hmemZ' i) ((hmemZ i).const_mul c), variance_const_mul,
      covariance_const_mul_right, hvarZ' i, hvarZ i, covariance_comm (fun ω ↦ Z' ω i), hcov_ZZ' i]
    dsimp only [vY_real, c]; field_simp [hL_pos.ne']; rw [hs1, hs2]; ring
  have hlawY (i : Fin 2) : HasLaw (fun ω ↦ Y ω i) (gaussianReal 0 vY) P := by
    refine ⟨(hY_gauss i).aemeasurable, ?_⟩
    have hint : ∫ x : ℝ, id x ∂P.map (fun ω ↦ Y ω i) = 0 := by
      rw [integral_map (hY_gauss i).aemeasurable measurable_id.aestronglyMeasurable]
      exact hY_mean i
    have hvar : Var[id; P.map (fun ω ↦ Y ω i)] = vY := by
      rw [variance_map measurable_id.aemeasurable (hY_gauss i).aemeasurable]; exact hvarY i
    rw [(hY_gauss i).isGaussian_map.eq_gaussianReal, hint, hvar]; simp
  have hbound_prod : P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r ∧
      ‖planarBM W u' ω - planarBM W t' ω‖ < r} ≤ r ^ 4 / (a * b) := by
    have hZ_m : AEMeasurable Z P := (aemeasurable_planarBM hW u).sub (aemeasurable_planarBM hW t)
    have hY_m : AEMeasurable Y P :=
      ((aemeasurable_planarBM hW u').sub (aemeasurable_planarBM hW t')).sub (hZ_m.const_smul c)
    have hle := probReal_indep_gaussian_overlap_le hZ_m hY_m hind_ZY hind_Y01 hvY_pos hlawY c hr
    simp only [Z, Y, Z', add_sub_cancel] at hle
    calc P.real {ω | ‖planarBM W u ω - planarBM W t ω‖ < r ∧
          ‖planarBM W u' ω - planarBM W t' ω‖ < r}
        ≤ (2 * r ^ 2 / (Real.pi * vY_real)) * (r ^ 2 / (2 * L)) :=
          hle.trans (mul_le_mul_of_nonneg_left
            (probReal_norm_planarBM_sub_lt_le_div hW hut hr) (by positivity))
      _ = r ^ 4 / (Real.pi * (L * L' - a ^ 2)) := by
          dsimp only [vY_real]; field_simp [hL_pos.ne', hvY_pos.ne']
      _ ≤ r ^ 4 / (Real.pi * (a * b)) := by gcongr
      _ ≤ r ^ 4 / (a * b) := div_le_div_of_nonneg_left (by positivity) (mul_pos ha hb)
          (le_mul_of_one_le_left (mul_pos ha hb).le (by linarith [Real.two_le_pi]))
  rcases le_total 1 (r ^ 2 / a) with ha1 | ha1 <;> rcases le_total 1 (r ^ 2 / b) with hb1 | hb1
  · simp only [min_eq_left, ha1, hb1, mul_one]; exact measureReal_le_one
  · simp only [min_eq_left ha1, min_eq_right hb1, one_mul]
    exact hbound_add.trans (by gcongr; linarith)
  · simp only [min_eq_right ha1, min_eq_left hb1, mul_one]
    exact hbound_add.trans (by gcongr; linarith)
  · simp only [min_eq_right ha1, min_eq_right hb1]; exact hbound_prod.trans_eq (by ring)

/-- **Independent-gap planar set intersection expectation bound**: if
`Δ : Ω → EuclideanSpace ℝ (Fin 2)` has centered isotropic 2D Gaussian law
`multivariateGaussian 0 (d • 1)` with `d > 0`, independent of `X : Ω → α`, and
`f, g : α → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞` are jointly measurable, then
`∫⁻ ω, ∫⁻ x, f (X ω) x * g (X ω) (x - Δ ω) ∂volume ∂P` is at most
`ENNReal.ofReal (1 / (2 * Real.pi * d)) *
∫⁻ ω, (∫⁻ x, f (X ω) x ∂volume) * (∫⁻ y, g (X ω) y ∂volume) ∂P`. -/
theorem lintegral_mul_sub_multivariateGaussian_le {α : Type*} [MeasurableSpace α]
    {X : Ω → α} {Δ : Ω → EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 < d)
    (hΔ : HasLaw Δ (multivariateGaussian 0 (d • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P)
    (hX : AEMeasurable X P) (hIndep : IndepFun X Δ P)
    {f g : α → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, ∫⁻ x, f (X ω) x * g (X ω) (x - Δ ω) ∂volume ∂P ≤
      ENNReal.ofReal (1 / (2 * Real.pi * d)) *
        ∫⁻ ω, (∫⁻ x, f (X ω) x ∂volume) * (∫⁻ y, g (X ω) y ∂volume) ∂P := by
  have : IsProbabilityMeasure P := ⟨by
    simpa [Measure.map_apply_of_aemeasurable hΔ.aemeasurable MeasurableSet.univ] using
      (congrArg (· univ) hΔ.map_eq).trans measure_univ⟩
  let S : Matrix (Fin 2) (Fin 2) ℝ := d • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul hd
  have hpdf_le (z : EuclideanSpace ℝ (Fin 2)) :
      multivariateGaussianPDF 0 S z ≤ ENNReal.ofReal (1 / (2 * Real.pi * d)) := by
    rw [congr_fun (multivariateGaussianPDF_def 0 S) z,
      congr_fun (multivariateGaussianPDFReal_def 0 S) z]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Fintype.card_fin, Nat.cast_ofNat, sub_zero]
    have hexp : Real.exp (-⟪z, S⁻¹.toEuclideanLin z⟫ / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hquad : 0 ≤ ⟪z, S⁻¹.toEuclideanLin z⟫ := by
        simpa [PiLp.inner_apply, dotProduct, mul_comm] using
          hS.inv.posSemidef.dotProduct_mulVec_nonneg z.ofLp
      linarith
    have hcoeff : (2 * Real.pi) ^ (-(2 : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
        1 / (2 * Real.pi * d) := by
      rw [show S.det = d ^ 2 by simp [S, Fintype.card_fin],
        show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
        ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]
      norm_num; rw [Real.rpow_neg_one]; ring
    exact (mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (by positivity) (Real.rpow_nonneg hS.det_pos.le _))).trans_eq
      (by rw [mul_one, hcoeff])
  let Φ : α × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun p ↦ ∫⁻ x, f p.1 x * g p.1 (x - p.2) ∂volume
  have hΦ_meas : Measurable Φ :=
    Measurable.lintegral_prod_right (f := fun (p : α × EuclideanSpace ℝ (Fin 2)) x ↦
        f p.1 x * g p.1 (x - p.2))
      ((hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hg.comp (measurable_fst.fst.prodMk (measurable_snd.sub measurable_fst.snd))))
  have hΨ_meas : Measurable (fun a : α ↦ (∫⁻ x, f a x ∂volume) * (∫⁻ y, g a y ∂volume)) :=
    (Measurable.lintegral_prod_right hf).mul (Measurable.lintegral_prod_right hg)
  have hinner (a : α) :
      ∫⁻ z, Φ (a, z) ∂(P.map Δ) ≤
        ENNReal.ofReal (1 / (2 * Real.pi * d)) *
          ((∫⁻ x, f a x ∂volume) * (∫⁻ y, g a y ∂volume)) := by
    rw [hΔ.map_eq, multivariateGaussian_eq_withDensity hS 0]
    change ∫⁻ z, (Φ ∘ Prod.mk a) z ∂volume.withDensity (multivariateGaussianPDF 0 S) ≤ _
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (measurable_multivariateGaussianPDF 0 S).aemeasurable
      (hΦ_meas.comp measurable_prodMk_left).aemeasurable]
    calc ∫⁻ z, multivariateGaussianPDF 0 S z * Φ (a, z) ∂volume
        ≤ ∫⁻ z, ENNReal.ofReal (1 / (2 * Real.pi * d)) * Φ (a, z) ∂volume :=
          lintegral_mono fun z ↦ mul_le_mul_of_nonneg_right (hpdf_le z) bot_le
      _ = ENNReal.ofReal (1 / (2 * Real.pi * d)) *
            ∫⁻ x, ∫⁻ z, f a x * g a (x - z) ∂volume ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; dsimp only [Φ]
          have hfg : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              f a p.1 * g a (p.1 - p.2)) :=
            (hf.comp ((measurable_const (a := a)).prodMk measurable_fst)).mul
              (hg.comp ((measurable_const (a := a)).prodMk (measurable_fst.sub measurable_snd)))
          exact lintegral_lintegral_swap (μ := volume) (ν := volume)
            (f := fun z x ↦ f a x * g a (x - z)) (hfg.comp measurable_swap).aemeasurable
      _ = ENNReal.ofReal (1 / (2 * Real.pi * d)) *
            ((∫⁻ x, f a x ∂volume) * (∫⁻ y, g a y ∂volume)) := by
          congr 1
          have hsub (x : EuclideanSpace ℝ (Fin 2)) :
              ∫⁻ z, f a x * g a (x - z) ∂volume = f a x * ∫⁻ y, g a y ∂volume := by
            have hgz : Measurable (fun z ↦ g a (x - z)) :=
              hg.comp ((measurable_const (a := a)).prodMk
                ((measurable_const (a := x)).sub measurable_id))
            rw [lintegral_const_mul _ hgz]
            congr 1
            exact (Measure.measurePreserving_sub_left volume x).lintegral_comp
              (hg.comp ((measurable_const (a := a)).prodMk measurable_id))
          simp_rw [hsub]
          exact lintegral_mul_const _ (hf.comp ((measurable_const (a := a)).prodMk measurable_id))
  calc ∫⁻ ω, ∫⁻ x, f (X ω) x * g (X ω) (x - Δ ω) ∂volume ∂P
      = ∫⁻ a, ∫⁻ z, Φ (a, z) ∂(P.map Δ) ∂(P.map X) := by
        rw [← lintegral_prod Φ hΦ_meas.aemeasurable,
          ← hIndep.map_prod_eq_prod_map_map hX hΔ.aemeasurable,
          lintegral_map' hΦ_meas.aemeasurable (hX.prodMk hΔ.aemeasurable)]
    _ ≤ ∫⁻ a, ENNReal.ofReal (1 / (2 * Real.pi * d)) *
          ((∫⁻ x, f a x ∂volume) * (∫⁻ y, g a y ∂volume)) ∂(P.map X) := lintegral_mono hinner
    _ = ENNReal.ofReal (1 / (2 * Real.pi * d)) *
          ∫⁻ ω, (∫⁻ x, f (X ω) x ∂volume) * (∫⁻ y, g (X ω) y ∂volume) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_map' hΨ_meas.aemeasurable hX]

end DisjointAndOverlap

end ProbabilityTheory
