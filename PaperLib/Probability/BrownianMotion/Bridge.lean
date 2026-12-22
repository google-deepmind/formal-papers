module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.BrownianMotion.Basic

import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Brownian Bridges, Pinning Orthogonality, and Projective Time-Change Duality

This module formalizes standard (zero-pinned) and endpoint-pinned Brownian bridges on a finite
horizon `T : ℝ≥0`, establishes their Gaussian finite-dimensional distributions, mean and covariance
functions, marginal Gaussian laws, sample-path continuity, terminal independence, orthogonal chord
decomposition, time-reversal invariance, and failure of independent increments, and proves the
projective Möbius-type time-change duality between Brownian motion on `[0, ∞)` and Brownian bridges
on `[0, T]`:

1. **Centered and endpoint-pinned Brownian bridges (`ProbabilityTheory.brownianBridge`,
   `ProbabilityTheory.pinnedBrownianBridge`)**: pathwise secant projection
   `W t ω - (t / T) * W T ω` clamped to `0` for `t ≥ T`, and affine interpolant
   `(1 - min(t, T) / T) * a + (min(t, T) / T) * b + brownianBridge T W t ω` from `a` to `b`.
2. **Gaussian law, covariance kernel, terminal independence, and time reversal**:
   under `IsPreBrownianReal W P`, `brownianBridge T W` and `pinnedBrownianBridge T a b W` (`0 < T`)
   are Gaussian processes with covariance `min s t - s * t / T` on `[0, T]`, marginal law
   `gaussianReal 0 ⟨t * (1 - t / T), _⟩`, almost-sure continuity under `IsBrownianReal W P`,
   independence of `brownianBridge T W` from `W T`, time-reversal `IdentDistrib` invariance, and
   `¬ HasIndepIncrements` (witnessed on `stdWienerInfinitePi` via `gluedWienerProcess`).
3. **Projective time-change duality (`ProbabilityTheory.projectiveBridge`,
   `ProbabilityTheory.projectiveBrownian`)**: forward scaling `(1 - t / T) * W (T * t / (T - t))`
   has identical finite-dimensional laws to `brownianBridge T W` and `P`-almost surely continuous
   paths on `ℝ≥0` (via `IsBrownianReal.ae_tendsto_div_atTop_zero`), while inverse scaling
   `(1 + u / T) * brownianBridge T W (T * u / (T + u))` yields a (pre-)Brownian motion independent
   of `W T`.

## Main declarations

* `ProbabilityTheory.brownianBridge`, `ProbabilityTheory.brownianBridge_def`,
  `ProbabilityTheory.brownianBridge_of_lt`, `ProbabilityTheory.brownianBridge_of_ge`,
  `ProbabilityTheory.brownianBridge_self`, `ProbabilityTheory.brownianBridge_zero_horizon`,
  `ProbabilityTheory.brownianBridge_of_le`, `ProbabilityTheory.brownianBridge_eq_min`.
* `ProbabilityTheory.pinnedBrownianBridge`, `ProbabilityTheory.pinnedBrownianBridge_def`,
  `ProbabilityTheory.pinnedBrownianBridge_of_pos`,
  `ProbabilityTheory.pinnedBrownianBridge_zero_horizon`,
  `ProbabilityTheory.pinnedBrownianBridge_of_le`, `ProbabilityTheory.pinnedBrownianBridge_of_ge`,
  `ProbabilityTheory.pinnedBrownianBridge_self`,
  `ProbabilityTheory.pinnedBrownianBridge_zero_endpoints`.
* `ProbabilityTheory.isGaussianProcess_brownianBridge`, `ProbabilityTheory.ae_brownianBridge_zero`,
  `ProbabilityTheory.integral_brownianBridge`, `ProbabilityTheory.memLp_brownianBridge`,
  `ProbabilityTheory.covariance_brownianBridge`,
  `ProbabilityTheory.covariance_brownianBridge_of_le`,
  `ProbabilityTheory.hasLaw_brownianBridge_of_le`, `ProbabilityTheory.ae_continuous_brownianBridge`.
* `ProbabilityTheory.isGaussianProcess_pinnedBrownianBridge`,
  `ProbabilityTheory.ae_pinnedBrownianBridge_zero`,
  `ProbabilityTheory.integral_pinnedBrownianBridge_of_le`,
  `ProbabilityTheory.covariance_pinnedBrownianBridge_of_le`,
  `ProbabilityTheory.ae_continuous_pinnedBrownianBridge`.
* `ProbabilityTheory.indepFun_brownianBridge_eval`,
  `ProbabilityTheory.eq_brownianBridge_add_secant_of_le`, `ProbabilityTheory.timeReversedBridge`,
  `ProbabilityTheory.isGaussianProcess_timeReversedBridge`,
  `ProbabilityTheory.integral_timeReversedBridge`,
  `ProbabilityTheory.covariance_timeReversedBridge_of_le`,
  `ProbabilityTheory.identDistrib_restrict_timeReversedBridge`,
  `ProbabilityTheory.covariance_brownianBridge_increments_half`,
  `ProbabilityTheory.not_hasIndepIncrements_brownianBridge`,
  `ProbabilityTheory.exists_brownianBridge_not_hasIndepIncrements_witness`.
* `ProbabilityTheory.projectiveBridge`, `ProbabilityTheory.projectiveBridge_def`,
  `ProbabilityTheory.projectiveBridge_of_lt`, `ProbabilityTheory.projectiveBridge_of_ge`,
  `ProbabilityTheory.isGaussianProcess_projectiveBridge`,
  `ProbabilityTheory.integral_projectiveBridge`,
  `ProbabilityTheory.covariance_projectiveBridge_of_le`,
  `ProbabilityTheory.identDistrib_restrict_projectiveBridge`,
  `ProbabilityTheory.ae_continuous_projectiveBridge`.
* `ProbabilityTheory.projectiveBrownian`, `ProbabilityTheory.projectiveBrownian_def`,
  `ProbabilityTheory.projectiveBrownian_of_pos`,
  `ProbabilityTheory.projectiveBrownian_zero_horizon`,
  `ProbabilityTheory.isPreBrownianReal_projectiveBrownian`,
  `ProbabilityTheory.indepFun_projectiveBrownian_eval`,
  `ProbabilityTheory.isBrownianReal_projectiveBrownian`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Pathwise centered and endpoint-pinned Brownian bridges -/

section BridgeDefs

variable {Ω : Type*}

/-- **Standard (zero-pinned) Brownian bridge** of horizon `T : ℝ≥0` driven by `W : ℝ≥0 → Ω → ℝ`,
subtracting the secant chord `(t / T) * W T ω` on `[0, T)` and clamped to `0` for `t ≥ T`. -/
def brownianBridge (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t < T then W t ω - (t : ℝ) / (T : ℝ) * W T ω else 0

/-- Definitional unfolding of `brownianBridge`. -/
theorem brownianBridge_def (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    brownianBridge T W t ω = if t < T then W t ω - (t : ℝ) / (T : ℝ) * W T ω else 0 := by
  rfl

/-- For `t < T`, `brownianBridge T W t ω` equals `W t ω - (t / T) * W T ω`. -/
theorem brownianBridge_of_lt {T t : ℝ≥0} (ht : t < T) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianBridge T W t ω = W t ω - (t : ℝ) / (T : ℝ) * W T ω := by
  rw [brownianBridge_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- For `t ≥ T`, `brownianBridge T W t ω` vanishes identically. -/
@[simp, grind =]
theorem brownianBridge_of_ge {T t : ℝ≥0} (ht : T ≤ t) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianBridge T W t ω = 0 := by
  rw [brownianBridge_def, ite_eq_right_iff.mpr fun h ↦ absurd ht (not_le.mpr h)]

/-- At the horizon `t = T`, `brownianBridge T W T` vanishes identically. -/
theorem brownianBridge_self (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianBridge T W T ω = 0 :=
  brownianBridge_of_ge le_rfl W ω

/-- On degenerate horizon `T = 0`, `brownianBridge 0 W` vanishes identically. -/
theorem brownianBridge_zero_horizon (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    brownianBridge 0 W t ω = 0 :=
  brownianBridge_of_ge (zero_le (a := t)) W ω

/-- On `[0, T]` with `0 < T`, `brownianBridge T W t ω` agrees with `W t ω - (t / T) * W T ω`. -/
theorem brownianBridge_of_le {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianBridge T W t ω = W t ω - (t : ℝ) / (T : ℝ) * W T ω := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact brownianBridge_of_lt hlt W ω
  · have hT_ne : (t : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
    rw [brownianBridge_self, div_self hT_ne, one_mul, sub_self]

/-- Unified clamping formula for `0 < T`: `brownianBridge T W t ω` equals
`W (min t T) ω - (min t T / T) * W T ω` for all `t : ℝ≥0`. -/
theorem brownianBridge_eq_min {T : ℝ≥0} (hT : 0 < T) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    brownianBridge T W t ω = W (min t T) ω - ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * W T ω := by
  rcases lt_or_ge t T with hlt | hge
  · rw [brownianBridge_of_lt hlt, min_eq_left hlt.le]
  · have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
    rw [brownianBridge_of_ge hge, min_eq_right hge, div_self hT_ne, one_mul, sub_self]

/-- **Orthogonal chord decomposition**: for `0 < T` and `t ≤ T`, `W t ω` splits pathwise into
`brownianBridge T W t ω + (t / T) * W T ω`. -/
theorem eq_brownianBridge_add_secant_of_le {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    W t ω = brownianBridge T W t ω + (t : ℝ) / (T : ℝ) * W T ω := by
  rw [brownianBridge_of_le hT ht, sub_add_cancel]

/-- **Endpoint-pinned Brownian bridge** on horizon `T : ℝ≥0` from `a : ℝ` at `t = 0` to `b : ℝ` at
`t = T` (clamped at `b` for `t ≥ T`, and identically `b` when `T = 0`). -/
def pinnedBrownianBridge (T : ℝ≥0) (a b : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if T = 0 then b
  else (1 - ((min t T : ℝ≥0) : ℝ) / (T : ℝ)) * a +
    (((min t T : ℝ≥0) : ℝ) / (T : ℝ)) * b + brownianBridge T W t ω

/-- Definitional unfolding of `pinnedBrownianBridge`. -/
theorem pinnedBrownianBridge_def (T : ℝ≥0) (a b : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    pinnedBrownianBridge T a b W t ω =
      if T = 0 then b
      else (1 - ((min t T : ℝ≥0) : ℝ) / (T : ℝ)) * a +
        (((min t T : ℝ≥0) : ℝ) / (T : ℝ)) * b + brownianBridge T W t ω := by
  rfl

/-- For `0 < T`, `pinnedBrownianBridge T a b W t ω` equals the clamped affine interpolant plus
`brownianBridge T W t ω`. -/
theorem pinnedBrownianBridge_of_pos {T : ℝ≥0} (hT : 0 < T) (a b : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    pinnedBrownianBridge T a b W t ω =
      (1 - ((min t T : ℝ≥0) : ℝ) / (T : ℝ)) * a +
        (((min t T : ℝ≥0) : ℝ) / (T : ℝ)) * b + brownianBridge T W t ω := by
  rw [pinnedBrownianBridge_def, ite_eq_right_iff.mpr fun h ↦ absurd h hT.ne']

/-- On degenerate horizon `T = 0`, `pinnedBrownianBridge 0 a b W` equals `b` identically. -/
theorem pinnedBrownianBridge_zero_horizon (a b : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    pinnedBrownianBridge 0 a b W t ω = b := by
  simp [pinnedBrownianBridge_def]

/-- On `[0, T]` with `0 < T`, `pinnedBrownianBridge T a b W t ω` equals
`(1 - t / T) * a + (t / T) * b + brownianBridge T W t ω`. -/
theorem pinnedBrownianBridge_of_le {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T) (a b : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    pinnedBrownianBridge T a b W t ω =
      (1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * b + brownianBridge T W t ω := by
  rw [pinnedBrownianBridge_of_pos hT, min_eq_left ht]

/-- For `t ≥ T`, `pinnedBrownianBridge T a b W t ω` is clamped to the terminal endpoint `b`. -/
@[simp, grind =]
theorem pinnedBrownianBridge_of_ge {T t : ℝ≥0} (ht : T ≤ t) (a b : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    pinnedBrownianBridge T a b W t ω = b := by
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · exact pinnedBrownianBridge_zero_horizon a b W t ω
  · have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
    rw [pinnedBrownianBridge_of_pos hT, min_eq_right ht, brownianBridge_of_ge ht, div_self hT_ne]
    ring

/-- At the horizon `t = T`, `pinnedBrownianBridge T a b W T` equals `b` identically. -/
theorem pinnedBrownianBridge_self (T : ℝ≥0) (a b : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    pinnedBrownianBridge T a b W T ω = b :=
  pinnedBrownianBridge_of_ge le_rfl a b W ω

/-- With zero endpoints `a = b = 0`, `pinnedBrownianBridge T 0 0 W` reduces to
`brownianBridge T W`. -/
@[simp]
theorem pinnedBrownianBridge_zero_endpoints (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    pinnedBrownianBridge T 0 0 W t ω = brownianBridge T W t ω := by
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · simp
  · simp [pinnedBrownianBridge_of_pos hT]

end BridgeDefs

/-! ### Private Gaussian-process helpers for affine shifts and finite-dimensional `IdentDistrib` -/

section GaussianHelpers

private lemma isGaussianProcess_add_const
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) (m : ι → ℝ) :
    IsGaussianProcess (fun t ω ↦ m t + X t ω) P where
  hasGaussianLaw I := by
    have h1 := hX.hasGaussianLaw I
    have heq : (fun ω ↦ I.restrict (fun t ↦ m t + X t ω)) =
        (fun x : I → ℝ ↦ (fun i : I ↦ m i) + x) ∘ (fun ω ↦ I.restrict (X · ω)) := by
      ext ω i; simp
    rw [heq]
    have hmeas : AEMeasurable ((fun x : I → ℝ ↦ (fun i : I ↦ m i) + x) ∘
        fun ω ↦ I.restrict (X · ω)) P :=
      (measurable_const_add _).comp_aemeasurable h1.aemeasurable
    have hmap : P.map ((fun x : I → ℝ ↦ (fun i : I ↦ m i) + x) ∘ fun ω ↦ I.restrict (X · ω)) =
        (P.map (fun ω ↦ I.restrict (X · ω))).map (fun x : I → ℝ ↦ (fun i : I ↦ m i) + x) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_const_add _).aemeasurable
        h1.aemeasurable).symm
    have := h1.isGaussian_map
    exact ⟨hmeas, by rw [hmap]; infer_instance⟩

private lemma identDistrib_restrict_of_isGaussianProcess
    {Ω Ω' ι : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmean : ∀ t, P[X t] = P'[Y t])
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P'])
    (I : Finset ι) :
    IdentDistrib (fun ω ↦ I.restrict (X · ω)) (fun ω ↦ I.restrict (Y · ω)) P P' := by
  refine ⟨(hX.hasGaussianLaw I).aemeasurable, (hY.hasGaussianLaw I).aemeasurable, ?_⟩
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (hX.hasGaussianLaw I).isGaussian_map
  have := (hY.hasGaussianLaw I).isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_comm, ContinuousLinearEquiv.integral_comp_comm]
      congr 1; ext i
      rw [eval_integral, eval_integral]
      · exact hmean i
      · exact fun j ↦ (hY.hasGaussianLaw_eval j).integrable
      · exact fun j ↦ (hX.hasGaussianLaw_eval j).integrable
    any_goals fun_prop
    · exact .of_eval fun _ ↦ hY.aemeasurable _
    · exact .of_eval fun _ ↦ hX.aemeasurable _
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_map, covariance_map]
      · exact hcov i j
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact .of_eval fun _ ↦ hY.aemeasurable _
      · exact .of_eval fun _ ↦ hX.aemeasurable _
    · exact fun i ↦ ((hY.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i ↦ ((hX.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

end GaussianHelpers

/-! ### Gaussian law, covariance kernel, terminal independence, and time reversal -/

section BridgeProperties

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Under `IsPreBrownianReal W P`, `brownianBridge T W` is a Gaussian process on `ℝ≥0`. -/
theorem isGaussianProcess_brownianBridge (hW : IsPreBrownianReal W P) (T : ℝ≥0) :
    IsGaussianProcess (brownianBridge T W) P := by
  apply hW.isGaussianProcess.of_isGaussianProcess
  intro t
  by_cases ht : t < T
  · classical
    exact ⟨{t, T},
      { toFun x := x ⟨t, by simp⟩ - (t : ℝ) / (T : ℝ) * x ⟨T, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring },
      fun ω ↦ by simp [brownianBridge_of_lt ht]⟩
  · exact ⟨∅, 0, fun ω ↦ by simp [brownianBridge_of_ge (le_of_not_gt ht)]⟩

/-- At `t = 0`, `brownianBridge T W 0` vanishes `P`-almost surely. -/
theorem ae_brownianBridge_zero (hW : IsPreBrownianReal W P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, brownianBridge T W 0 ω = 0 := by
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · exact .of_forall fun ω ↦ brownianBridge_zero_horizon W 0 ω
  · filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
    simp [brownianBridge_of_lt hT, h0]

/-- Every coordinate evaluation of `brownianBridge T W` has zero expectation. -/
@[simp]
theorem integral_brownianBridge (hW : IsPreBrownianReal W P) (T t : ℝ≥0) :
    P[brownianBridge T W t] = 0 := by
  by_cases ht : t < T
  · have hfun : brownianBridge T W t = fun ω ↦ W t ω - (t : ℝ) / (T : ℝ) * W T ω :=
      funext (brownianBridge_of_lt ht W)
    rw [hfun, integral_sub (hW.integrable_eval t) ((hW.integrable_eval T).const_mul _),
      integral_const_mul, hW.integral_eval, hW.integral_eval]
    ring
  · have hfun : brownianBridge T W t = 0 := funext (brownianBridge_of_ge (le_of_not_gt ht) W)
    simp [hfun]

/-- Every coordinate evaluation of `brownianBridge T W` belongs to `Lᵖ(P)` for all `p ≠ ∞`. -/
theorem memLp_brownianBridge (hW : IsPreBrownianReal W P) (T t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (brownianBridge T W t) p P :=
  ((isGaussianProcess_brownianBridge hW T).hasGaussianLaw_eval t).memLp hp

/-- General covariance formula for `brownianBridge T W` at arbitrary times `s, t : ℝ≥0`. -/
theorem covariance_brownianBridge (hW : IsPreBrownianReal W P) (T s t : ℝ≥0) :
    cov[brownianBridge T W s, brownianBridge T W t; P] =
      if T = 0 then 0
      else min ((min s T : ℝ≥0) : ℝ) ((min t T : ℝ≥0) : ℝ) -
        ((min s T : ℝ≥0) : ℝ) * ((min t T : ℝ≥0) : ℝ) / (T : ℝ) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · have hs0 : brownianBridge 0 W s = 0 := funext (brownianBridge_zero_horizon W s)
    simp [hs0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hT.ne']
    have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
    have hs_eq : brownianBridge T W s =
        fun ω ↦ W (min s T) ω - ((min s T : ℝ≥0) : ℝ) / (T : ℝ) * W T ω :=
      funext (brownianBridge_eq_min hT W s)
    have ht_eq : brownianBridge T W t =
        fun ω ↦ W (min t T) ω - ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * W T ω :=
      funext (brownianBridge_eq_min hT W t)
    have hL2 (u : ℝ≥0) : MemLp (W u) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    have hc1 : MemLp (fun ω ↦ ((min s T : ℝ≥0) : ℝ) / (T : ℝ) * W T ω) 2 P :=
      (hL2 T).const_mul _
    have hc2 : MemLp (fun ω ↦ ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * W T ω) 2 P :=
      (hL2 T).const_mul _
    rw [hs_eq, ht_eq,
      covariance_fun_sub_left (Z := fun ω ↦ W (min t T) ω - ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * W T ω)
        (hL2 (min s T)) hc1 ((hL2 (min t T)).sub hc2),
      covariance_fun_sub_right (hL2 (min s T)) (hL2 (min t T)) hc2,
      covariance_fun_sub_right hc1 (hL2 (min t T)) hc2,
      covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_left, covariance_const_mul_right,
      hW.covariance_eval, hW.covariance_eval, hW.covariance_eval, hW.covariance_eval,
      min_eq_left (min_le_right s T), min_eq_right (min_le_right t T), min_self]
    push_cast
    field_simp [hT_ne]
    ring

/-- **Covariance kernel of the Brownian bridge**: for `0 < T` and `s, t ≤ T`,
`cov[brownianBridge T W s, brownianBridge T W t; P] = min s t - s * t / T`. -/
theorem covariance_brownianBridge_of_le (hW : IsPreBrownianReal W P) {T s t : ℝ≥0}
    (hT : 0 < T) (hs : s ≤ T) (ht : t ≤ T) :
    cov[brownianBridge T W s, brownianBridge T W t; P] =
      min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) / (T : ℝ) := by
  rw [covariance_brownianBridge hW T s t, ite_eq_right_iff.mpr fun h ↦ absurd h hT.ne',
    min_eq_left hs, min_eq_left ht]

/-- **Marginal Gaussian law of the Brownian bridge**: for `0 < T` and `t ≤ T`,
`brownianBridge T W t` has centered Gaussian law `gaussianReal 0 ⟨t * (1 - t / T), _⟩`. -/
theorem hasLaw_brownianBridge_of_le (hW : IsPreBrownianReal W P) {T t : ℝ≥0}
    (hT : 0 < T) (ht : t ≤ T) :
    HasLaw (brownianBridge T W t)
      (gaussianReal 0
        ⟨(t : ℝ) * (1 - (t : ℝ) / (T : ℝ)),
          mul_nonneg t.coe_nonneg
            (sub_nonneg.mpr ((div_le_one (NNReal.coe_pos.mpr hT)).mpr
              (NNReal.coe_le_coe.mpr ht)))⟩) P := by
  have hgauss := (isGaussianProcess_brownianBridge hW T).hasGaussianLaw_eval t
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal, integral_brownianBridge hW T t]
  have hvar : Var[brownianBridge T W t; P] = (t : ℝ) * (1 - (t : ℝ) / (T : ℝ)) := by
    rw [← covariance_self hgauss.aemeasurable, covariance_brownianBridge_of_le hW hT ht ht,
      min_self]
    ring
  have hv_eq : Var[brownianBridge T W t; P].toNNReal =
      ⟨(t : ℝ) * (1 - (t : ℝ) / (T : ℝ)),
        mul_nonneg t.coe_nonneg
          (sub_nonneg.mpr ((div_le_one (NNReal.coe_pos.mpr hT)).mpr
            (NNReal.coe_le_coe.mpr ht)))⟩ := by
    apply Nonneg.ext
    rw [hvar]
    exact Real.coe_toNNReal _ (mul_nonneg t.coe_nonneg
      (sub_nonneg.mpr ((div_le_one (NNReal.coe_pos.mpr hT)).mpr (NNReal.coe_le_coe.mpr ht))))
  rw [hv_eq]

/-- Under `IsBrownianReal W P`, `brownianBridge T W` has `P`-almost surely continuous paths. -/
theorem ae_continuous_brownianBridge (hW : IsBrownianReal W P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ brownianBridge T W t ω) := by
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · exact .of_forall fun ω ↦ by simp_rw [brownianBridge_zero_horizon]; exact continuous_const
  · filter_upwards [hW.cont] with ω hcont
    simp_rw [brownianBridge_eq_min hT]
    have hmin_cont : Continuous (fun t : ℝ≥0 ↦ min t T) := continuous_id.min continuous_const
    exact (hcont.comp hmin_cont).sub
      (((NNReal.continuous_coe.comp hmin_cont).div_const (T : ℝ)).mul continuous_const)

/-- Under `IsPreBrownianReal W P` and `0 < T`, `pinnedBrownianBridge T a b W` is Gaussian. -/
theorem isGaussianProcess_pinnedBrownianBridge (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) (a b : ℝ) :
    IsGaussianProcess (pinnedBrownianBridge T a b W) P := by
  have heq : pinnedBrownianBridge T a b W = fun t ω ↦
      ((1 - ((min t T : ℝ≥0) : ℝ) / (T : ℝ)) * a + (((min t T : ℝ≥0) : ℝ) / (T : ℝ)) * b) +
        brownianBridge T W t ω :=
    funext₂ (pinnedBrownianBridge_of_pos hT a b W)
  rw [heq]
  exact isGaussianProcess_add_const (isGaussianProcess_brownianBridge hW T) _

/-- At `t = 0` with `0 < T`, `pinnedBrownianBridge T a b W 0` equals `a` `P`-almost surely. -/
theorem ae_pinnedBrownianBridge_zero (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) (a b : ℝ) :
    ∀ᵐ ω ∂P, pinnedBrownianBridge T a b W 0 ω = a := by
  filter_upwards [ae_brownianBridge_zero hW T] with ω h0
  rw [pinnedBrownianBridge_of_le hT (zero_le (a := T)), h0]
  simp

/-- For `0 < T` and `t ≤ T`, `P[pinnedBrownianBridge T a b W t] = (1 - t / T) * a + (t / T) * b`. -/
theorem integral_pinnedBrownianBridge_of_le (hW : IsPreBrownianReal W P) {T t : ℝ≥0}
    (hT : 0 < T) (ht : t ≤ T) (a b : ℝ) :
    P[pinnedBrownianBridge T a b W t] =
      (1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * b := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have heq : pinnedBrownianBridge T a b W t = fun ω ↦
      ((1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * b) + brownianBridge T W t ω :=
    funext (pinnedBrownianBridge_of_le hT ht a b W)
  rw [heq, integral_add (integrable_const _)
    ((isGaussianProcess_brownianBridge hW T).hasGaussianLaw_eval t).integrable,
    integral_const, probReal_univ, one_smul, integral_brownianBridge hW T t, add_zero]

/-- For `0 < T` and `s, t ≤ T`, `pinnedBrownianBridge T a b W` has covariance
`min s t - s * t / T`. -/
theorem covariance_pinnedBrownianBridge_of_le (hW : IsPreBrownianReal W P) {T s t : ℝ≥0}
    (hT : 0 < T) (hs : s ≤ T) (ht : t ≤ T) (a b : ℝ) :
    cov[pinnedBrownianBridge T a b W s, pinnedBrownianBridge T a b W t; P] =
      min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) / (T : ℝ) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hs_eq : pinnedBrownianBridge T a b W s = fun ω ↦
      brownianBridge T W s ω + ((1 - (s : ℝ) / (T : ℝ)) * a + ((s : ℝ) / (T : ℝ)) * b) := by
    ext ω; rw [pinnedBrownianBridge_of_le hT hs, add_comm]
  have ht_eq : pinnedBrownianBridge T a b W t = fun ω ↦
      brownianBridge T W t ω + ((1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * b) := by
    ext ω; rw [pinnedBrownianBridge_of_le hT ht, add_comm]
  have hint (u : ℝ≥0) : Integrable (brownianBridge T W u) P :=
    ((isGaussianProcess_brownianBridge hW T).hasGaussianLaw_eval u).integrable
  rw [hs_eq, ht_eq, covariance_add_const_left (hint s) _,
    covariance_add_const_right (hint t) _, covariance_brownianBridge_of_le hW hT hs ht]

/-- Under `IsBrownianReal W P`, `pinnedBrownianBridge T a b W` has `P`-almost surely continuous
sample paths on `ℝ≥0`. -/
theorem ae_continuous_pinnedBrownianBridge (hW : IsBrownianReal W P) (T : ℝ≥0) (a b : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ pinnedBrownianBridge T a b W t ω) := by
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · exact .of_forall fun ω ↦ by simp_rw [pinnedBrownianBridge_zero_horizon]; exact continuous_const
  · filter_upwards [ae_continuous_brownianBridge hW T] with ω hcont
    simp_rw [pinnedBrownianBridge_of_pos hT]
    have hmin_cont : Continuous (fun t : ℝ≥0 ↦ ((min t T : ℝ≥0) : ℝ) / (T : ℝ)) :=
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const (T : ℝ)
    exact (((continuous_const.sub hmin_cont).mul continuous_const).add
      (hmin_cont.mul continuous_const)).add hcont

/-- **Terminal independence of the Brownian bridge**: for `0 < T`, the entire bridge process
`ω ↦ (t ↦ brownianBridge T W t ω)` on `ℝ≥0` is independent of `W T` under `P`. -/
theorem indepFun_brownianBridge_eval (hW : IsPreBrownianReal W P) {T : ℝ≥0} (hT : 0 < T) :
    IndepFun (fun ω t ↦ brownianBridge T W t ω) (W T) P := by
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have hind : IndepFun (fun ω t ↦ brownianBridge T W t ω) (fun ω (_ : Unit) ↦ W T ω) P := by
    apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    · apply hW.isGaussianProcess.of_isGaussianProcess
      rintro (t | _)
      · classical
        exact ⟨{min t T, T},
          { toFun x := x ⟨min t T, by simp⟩ - ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * x ⟨T, by simp⟩
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring },
          fun ω ↦ by simp [Sum.elim_inl, brownianBridge_eq_min hT W t ω]⟩
      · exact ⟨{T},
          { toFun x := x ⟨T, by simp⟩
            map_add' _ _ := by simp
            map_smul' _ _ := by simp },
          by simp⟩
    · exact fun t ↦ (isGaussianProcess_brownianBridge hW T).aemeasurable t
    · exact fun _ ↦ hW.aemeasurable T
    · intro t _
      have := hW.isGaussianProcess.isProbabilityMeasure
      have heq : brownianBridge T W t =
          fun ω ↦ W (min t T) ω - ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * W T ω :=
        funext (brownianBridge_eq_min hT W t)
      have hL2 (u : ℝ≥0) : MemLp (W u) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
      have hc : MemLp (fun ω ↦ ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * W T ω) 2 P :=
        (hL2 T).const_mul _
      rw [heq, covariance_fun_sub_left (hL2 (min t T)) hc (hL2 T),
        covariance_const_mul_left, hW.covariance_eval, hW.covariance_eval,
        min_eq_left (min_le_right t T), min_self]
      push_cast; field_simp [hT_ne]; ring
  exact hind.comp measurable_id (measurable_pi_apply ())

/-- **Time-reversed Brownian bridge** of horizon `T : ℝ≥0`, defined by evaluating
`brownianBridge T W` at `T - min t T`. -/
def timeReversedBridge {Ω : Type*} (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  brownianBridge T W (T - min t T) ω

/-- Definitional unfolding of `timeReversedBridge`. -/
theorem timeReversedBridge_def {Ω : Type*} (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    timeReversedBridge T W t ω = brownianBridge T W (T - min t T) ω := by
  rfl

/-- At `t = 0`, `timeReversedBridge T W 0` vanishes identically. -/
@[simp]
theorem timeReversedBridge_zero {Ω : Type*} (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    timeReversedBridge T W 0 ω = 0 := by
  simp [timeReversedBridge_def]

/-- For `t ≥ T`, `timeReversedBridge T W t` equals `brownianBridge T W 0`. -/
theorem timeReversedBridge_of_ge {Ω : Type*} {T t : ℝ≥0} (ht : T ≤ t)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    timeReversedBridge T W t ω = brownianBridge T W 0 ω := by
  rw [timeReversedBridge_def, min_eq_right ht, tsub_self]

/-- Under `IsPreBrownianReal W P`, `timeReversedBridge T W` is a Gaussian process on `ℝ≥0`. -/
theorem isGaussianProcess_timeReversedBridge (hW : IsPreBrownianReal W P) (T : ℝ≥0) :
    IsGaussianProcess (timeReversedBridge T W) P :=
  (isGaussianProcess_brownianBridge hW T).comp_right (fun t ↦ T - min t T)

/-- Under `IsPreBrownianReal W P`, `timeReversedBridge T W` has zero expectation everywhere. -/
@[simp]
theorem integral_timeReversedBridge (hW : IsPreBrownianReal W P) (T t : ℝ≥0) :
    P[timeReversedBridge T W t] = 0 := by
  have heq : timeReversedBridge T W t = brownianBridge T W (T - min t T) :=
    funext (timeReversedBridge_def T W t)
  rw [heq, integral_brownianBridge hW T]

private lemma covariance_timeReversedBridge_eq (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) (s t : ℝ≥0) :
    cov[timeReversedBridge T W s, timeReversedBridge T W t; P] =
      cov[brownianBridge T W s, brownianBridge T W t; P] := by
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  let u : ℝ≥0 := min s T
  let v : ℝ≥0 := min t T
  have hu : u ≤ T := min_le_right s T
  have hv : v ≤ T := min_le_right t T
  have hs_eq : timeReversedBridge T W s = brownianBridge T W (T - u) :=
    funext (timeReversedBridge_def T W s)
  have ht_eq : timeReversedBridge T W t = brownianBridge T W (T - v) :=
    funext (timeReversedBridge_def T W t)
  rw [hs_eq, ht_eq, covariance_brownianBridge_of_le hW hT tsub_le_self tsub_le_self,
    covariance_brownianBridge hW T s t, ite_eq_right_iff.mpr fun h ↦ absurd h hT.ne']
  change min (((T - u : ℝ≥0) : ℝ)) (((T - v : ℝ≥0) : ℝ)) -
      ((T - u : ℝ≥0) : ℝ) * ((T - v : ℝ≥0) : ℝ) / (T : ℝ) =
    min (u : ℝ) (v : ℝ) - (u : ℝ) * (v : ℝ) / (T : ℝ)
  rw [NNReal.coe_sub hu, NNReal.coe_sub hv]
  rcases le_total u v with huv | hvu
  · have huv' : (u : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr huv
    rw [min_eq_right (sub_le_sub_left huv' (T : ℝ)), min_eq_left huv']
    field_simp [hT_ne]; ring
  · have hvu' : (v : ℝ) ≤ (u : ℝ) := NNReal.coe_le_coe.mpr hvu
    rw [min_eq_left (sub_le_sub_left hvu' (T : ℝ)), min_eq_right hvu']
    field_simp [hT_ne]; ring

/-- On `[0, T]` with `0 < T`, `timeReversedBridge T W` has covariance `min s t - s * t / T`. -/
theorem covariance_timeReversedBridge_of_le (hW : IsPreBrownianReal W P) {T s t : ℝ≥0}
    (hT : 0 < T) (hs : s ≤ T) (ht : t ≤ T) :
    cov[timeReversedBridge T W s, timeReversedBridge T W t; P] =
      min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) / (T : ℝ) := by
  rw [covariance_timeReversedBridge_eq hW hT s t, covariance_brownianBridge_of_le hW hT hs ht]

/-- **Time-reversal invariance of the Brownian bridge**: for `0 < T` and every `I : Finset ℝ≥0`,
the finite-dimensional marginals of `timeReversedBridge T W` and `brownianBridge T W` are
identically distributed under `P`. -/
theorem identDistrib_restrict_timeReversedBridge (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) (I : Finset ℝ≥0) :
    IdentDistrib (fun ω ↦ I.restrict (timeReversedBridge T W · ω))
      (fun ω ↦ I.restrict (brownianBridge T W · ω)) P P :=
  identDistrib_restrict_of_isGaussianProcess
    (isGaussianProcess_timeReversedBridge hW T) (isGaussianProcess_brownianBridge hW T)
    (fun t ↦ by rw [integral_timeReversedBridge hW T t, integral_brownianBridge hW T t])
    (fun s t ↦ covariance_timeReversedBridge_eq hW hT s t) I

/-- For `0 < T`, the two half-horizon increments of `brownianBridge T W` on `[0, T / 2]` and
`[T / 2, T]` have negative covariance `-(T : ℝ) / 4`. -/
theorem covariance_brownianBridge_increments_half (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) :
    cov[brownianBridge T W (T / 2) - brownianBridge T W 0,
      brownianBridge T W T - brownianBridge T W (T / 2); P] = -(T : ℝ) / 4 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have hhalf_le : T / 2 ≤ T := by
    rw [← NNReal.coe_le_coe]; push_cast; linarith [T.coe_nonneg]
  have h0_eq :
      brownianBridge T W (T / 2) - brownianBridge T W 0 =ᵐ[P] brownianBridge T W (T / 2) := by
    filter_upwards [ae_brownianBridge_zero hW T] with ω h0
    simp [h0]
  have hT_eq : brownianBridge T W T - brownianBridge T W (T / 2) =
      fun ω ↦ -brownianBridge T W (T / 2) ω := by
    ext ω; simp
  rw [TauCeti.covariance_congr_ae h0_eq .rfl, hT_eq, covariance_fun_neg_right,
    covariance_brownianBridge_of_le hW hT hhalf_le hhalf_le, min_self]
  push_cast; field_simp [hT_ne]; ring

/-- **Failure of independent increments for Brownian bridges**: for every `0 < T` and every
pre-Brownian motion `W` under `P`, `brownianBridge T W` does *not* have independent increments. -/
theorem not_hasIndepIncrements_brownianBridge (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) :
    ¬ HasIndepIncrements (brownianBridge T W) P := by
  intro hind
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hhalf1 : (0 : ℝ≥0) ≤ T / 2 := zero_le (a := T / 2)
  have hhalf2 : T / 2 ≤ T := by
    rw [← NNReal.coe_le_coe]; push_cast; linarith [T.coe_nonneg]
  have hind_sub := hind.indepFun_sub_sub hhalf1 hhalf2
  have hL2 (u : ℝ≥0) : MemLp (brownianBridge T W u) 2 P :=
    memLp_brownianBridge hW T u (by simp)
  have hcov0 : cov[brownianBridge T W (T / 2) - brownianBridge T W 0,
      brownianBridge T W T - brownianBridge T W (T / 2); P] = 0 :=
    hind_sub.covariance_eq_zero ((hL2 _).sub (hL2 _)) ((hL2 _).sub (hL2 _))
  rw [covariance_brownianBridge_increments_half hW hT] at hcov0
  linarith [NNReal.coe_pos.mpr hT]

end BridgeProperties

/-! ### Projective time-change duality -/

section ProjectiveDuality

/-- **Projective Brownian bridge** of horizon `T : ℝ≥0` driven by `W : ℝ≥0 → Ω → ℝ`, defined on
`[0, T)` by `(1 - t / T) * W (T * t / (T - t))` and clamped to `0` for `t ≥ T`. -/
def projectiveBridge {Ω : Type*} (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if h : t < T then
    (1 - (t : ℝ) / (T : ℝ)) *
      W ⟨(T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)),
        div_nonneg (mul_nonneg T.coe_nonneg t.coe_nonneg)
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h.le))⟩ ω
  else 0

/-- Definitional unfolding of `projectiveBridge`. -/
theorem projectiveBridge_def {Ω : Type*} (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    projectiveBridge T W t ω =
      if h : t < T then
        (1 - (t : ℝ) / (T : ℝ)) *
          W ⟨(T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)),
            div_nonneg (mul_nonneg T.coe_nonneg t.coe_nonneg)
              (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h.le))⟩ ω
      else 0 := by
  rfl

/-- For `t < T`, `projectiveBridge T W t ω` equals `(1 - t / T) * W (T * t / (T - t)) ω`. -/
theorem projectiveBridge_of_lt {Ω : Type*} {T t : ℝ≥0} (ht : t < T)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    projectiveBridge T W t ω =
      (1 - (t : ℝ) / (T : ℝ)) *
        W ⟨(T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)),
          div_nonneg (mul_nonneg T.coe_nonneg t.coe_nonneg)
            (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.le))⟩ ω := by
  rw [projectiveBridge_def, dite_eq_left_of_eq_true (eq_true ht)]

/-- For `t ≥ T`, `projectiveBridge T W t ω` vanishes identically. -/
@[simp, grind =]
theorem projectiveBridge_of_ge {Ω : Type*} {T t : ℝ≥0} (ht : T ≤ t)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    projectiveBridge T W t ω = 0 := by
  rw [projectiveBridge_def, dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))]

/-- At the horizon `t = T`, `projectiveBridge T W T` vanishes identically. -/
theorem projectiveBridge_self {Ω : Type*} (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    projectiveBridge T W T ω = 0 :=
  projectiveBridge_of_ge le_rfl W ω

/-- On degenerate horizon `T = 0`, `projectiveBridge 0 W` vanishes identically. -/
theorem projectiveBridge_zero_horizon {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    projectiveBridge 0 W t ω = 0 :=
  projectiveBridge_of_ge (zero_le (a := t)) W ω

section ProjectiveBridgeGaussian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Under `IsPreBrownianReal W P`, `projectiveBridge T W` is a Gaussian process on `ℝ≥0`. -/
theorem isGaussianProcess_projectiveBridge (hW : IsPreBrownianReal W P) (T : ℝ≥0) :
    IsGaussianProcess (projectiveBridge T W) P := by
  apply hW.isGaussianProcess.of_isGaussianProcess
  intro t
  by_cases ht : t < T
  · let u : ℝ≥0 := ⟨(T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)),
      div_nonneg (mul_nonneg T.coe_nonneg t.coe_nonneg)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.le))⟩
    exact ⟨{u},
      { toFun x := (1 - (t : ℝ) / (T : ℝ)) * x ⟨u, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring },
      fun ω ↦ by simp [projectiveBridge_of_lt ht, u]⟩
  · exact ⟨∅, 0, fun ω ↦ by simp [projectiveBridge_of_ge (le_of_not_gt ht)]⟩

/-- Under `IsPreBrownianReal W P`, `projectiveBridge T W` has zero expectation everywhere. -/
@[simp]
theorem integral_projectiveBridge (hW : IsPreBrownianReal W P) (T t : ℝ≥0) :
    P[projectiveBridge T W t] = 0 := by
  by_cases ht : t < T
  · let u : ℝ≥0 := ⟨(T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)),
      div_nonneg (mul_nonneg T.coe_nonneg t.coe_nonneg)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.le))⟩
    have heq : projectiveBridge T W t = fun ω ↦ (1 - (t : ℝ) / (T : ℝ)) * W u ω :=
      funext (projectiveBridge_of_lt ht W)
    rw [heq, integral_const_mul, hW.integral_eval u, mul_zero]
  · have heq : projectiveBridge T W t = 0 :=
      funext (projectiveBridge_of_ge (le_of_not_gt ht) W)
    simp [heq]

private lemma covariance_projectiveBridge_eq (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) (s t : ℝ≥0) :
    cov[projectiveBridge T W s, projectiveBridge T W t; P] =
      cov[brownianBridge T W s, brownianBridge T W t; P] := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  by_cases hs : s < T
  · by_cases ht : t < T
    · rw [covariance_brownianBridge_of_le hW hT hs.le ht.le]
      let us : ℝ≥0 := ⟨(T : ℝ) * (s : ℝ) / ((T : ℝ) - (s : ℝ)),
        div_nonneg (mul_nonneg T.coe_nonneg s.coe_nonneg)
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.le))⟩
      let ut : ℝ≥0 := ⟨(T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)),
        div_nonneg (mul_nonneg T.coe_nonneg t.coe_nonneg)
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.le))⟩
      have hus_val : (us : ℝ) = (T : ℝ) * (s : ℝ) / ((T : ℝ) - (s : ℝ)) := rfl
      have hut_val : (ut : ℝ) = (T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)) := rfl
      have hs_eq : projectiveBridge T W s = fun ω ↦ (1 - (s : ℝ) / (T : ℝ)) * W us ω :=
        funext (projectiveBridge_of_lt hs W)
      have ht_eq : projectiveBridge T W t = fun ω ↦ (1 - (t : ℝ) / (T : ℝ)) * W ut ω :=
        funext (projectiveBridge_of_lt ht W)
      rw [hs_eq, ht_eq, covariance_const_mul_left, covariance_const_mul_right, hW.covariance_eval]
      have hsub_s : 0 < (T : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
      have hsub_t : 0 < (T : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
      rcases le_total s t with hst | hts
      · have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
        have hus_le : (us : ℝ) ≤ (ut : ℝ) := by
          rw [hus_val, hut_val, div_le_div_iff₀ hsub_s hsub_t]
          nlinarith [mul_nonneg hT_pos.le (sub_nonneg.mpr hst'), T.coe_nonneg]
        rw [min_eq_left (NNReal.coe_le_coe.mp hus_le), min_eq_left hst', hus_val]
        field_simp [hT_ne, hsub_s.ne']
      · have hts' : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hts
        have hut_le : (ut : ℝ) ≤ (us : ℝ) := by
          rw [hus_val, hut_val, div_le_div_iff₀ hsub_t hsub_s]
          nlinarith [mul_nonneg hT_pos.le (sub_nonneg.mpr hts'), T.coe_nonneg]
        rw [min_eq_right (NNReal.coe_le_coe.mp hut_le), min_eq_right hts', hut_val]
        field_simp [hT_ne, hsub_t.ne']
    · have ht_ge : T ≤ t := le_of_not_gt ht
      have ht0 : projectiveBridge T W t = 0 := funext (projectiveBridge_of_ge ht_ge W)
      have htb0 : brownianBridge T W t = 0 := funext (brownianBridge_of_ge ht_ge W)
      simp [ht0, htb0]
  · have hs_ge : T ≤ s := le_of_not_gt hs
    have hs0 : projectiveBridge T W s = 0 := funext (projectiveBridge_of_ge hs_ge W)
    have hsb0 : brownianBridge T W s = 0 := funext (brownianBridge_of_ge hs_ge W)
    simp [hs0, hsb0]

/-- **Covariance kernel of the projective bridge**: for `0 < T` and `s, t ≤ T`,
`cov[projectiveBridge T W s, projectiveBridge T W t; P] = min s t - s * t / T`. -/
theorem covariance_projectiveBridge_of_le (hW : IsPreBrownianReal W P) {T s t : ℝ≥0}
    (hT : 0 < T) (hs : s ≤ T) (ht : t ≤ T) :
    cov[projectiveBridge T W s, projectiveBridge T W t; P] =
      min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) / (T : ℝ) := by
  rw [covariance_projectiveBridge_eq hW hT s t, covariance_brownianBridge_of_le hW hT hs ht]

/-- **Projective bridge finite-dimensional equivalence**: for `0 < T` and every `I : Finset ℝ≥0`,
the finite-dimensional marginals of `projectiveBridge T W` and `brownianBridge T W` are
identically distributed under `P`. -/
theorem identDistrib_restrict_projectiveBridge (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) (I : Finset ℝ≥0) :
    IdentDistrib (fun ω ↦ I.restrict (projectiveBridge T W · ω))
      (fun ω ↦ I.restrict (brownianBridge T W · ω)) P P :=
  identDistrib_restrict_of_isGaussianProcess
    (isGaussianProcess_projectiveBridge hW T) (isGaussianProcess_brownianBridge hW T)
    (fun t ↦ by rw [integral_projectiveBridge hW T t, integral_brownianBridge hW T t])
    (fun s t ↦ covariance_projectiveBridge_eq hW hT s t) I

private lemma continuous_projectiveBridge_of_tendsto {T : ℝ≥0} (hT : 0 < T) {ω : Ω}
    (hcont : Continuous (fun u ↦ W u ω))
    (hslln : Tendsto (fun u : ℝ≥0 ↦ W u ω / (u : ℝ)) atTop (𝓝 0)) :
    Continuous (fun t : ℝ≥0 ↦ projectiveBridge T W t ω) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ T with ht₀ | heq | ht₀
  · let g : ℝ≥0 → ℝ := fun t ↦ (1 - (t : ℝ) / (T : ℝ)) *
      W (Real.toNNReal ((T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)))) ω
    have hsub0 : (T : ℝ) - (t₀ : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (NNReal.coe_lt_coe.mpr ht₀))
    have hg_at : ContinuousAt g t₀ := by
      refine ContinuousAt.mul ?_ ?_
      · exact (continuous_const.sub (NNReal.continuous_coe.div_const (T : ℝ))).continuousAt
      · refine hcont.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp ?_)
        exact ((continuous_const.mul NNReal.continuous_coe).continuousAt).div
          ((continuous_const.sub NNReal.continuous_coe).continuousAt) hsub0
    refine hg_at.congr (Filter.eventually_of_mem (Iio_mem_nhds ht₀) fun t ht ↦ ?_)
    have hlt : t < T := ht
    have hnonneg : 0 ≤ (T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)) :=
      div_nonneg (mul_nonneg T.coe_nonneg t.coe_nonneg)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlt.le))
    have hto : Real.toNNReal ((T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ))) =
        ⟨(T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)), hnonneg⟩ :=
      NNReal.coe_injective (Real.coe_toNNReal _ hnonneg)
    change g t = projectiveBridge T W t ω
    rw [projectiveBridge_of_lt hlt]
    dsimp only [g]
    rw [hto]
  · subst t₀
    rw [ContinuousAt, projectiveBridge_self T W ω, Metric.tendsto_nhds]
    intro ε hε
    have hεT : 0 < ε / (2 * (T : ℝ)) := div_pos hε (mul_pos two_pos hT_pos)
    obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.mp hslln) (ε / (2 * (T : ℝ))) hεT
    let U' : ℝ := max (U : ℝ) 1
    have hU'_pos : 0 < U' := lt_of_lt_of_le one_pos (le_max_right _ _)
    let δ : ℝ := (T : ℝ) ^ 2 / ((T : ℝ) + U')
    filter_upwards [Metric.ball_mem_nhds T (by positivity : 0 < δ)] with t ht
    rw [Real.dist_eq, sub_zero]
    by_cases hlt : t < T
    · have ht_dist : (T : ℝ) - (t : ℝ) < δ := by
        have hd : |(t : ℝ) - (T : ℝ)| < δ := by simpa [NNReal.dist_eq, Real.dist_eq] using ht
        linarith [abs_lt.mp hd]
      have hsub_pos : 0 < (T : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
      let u_val : ℝ := (T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ))
      have hu_nonneg : 0 ≤ u_val :=
        div_nonneg (mul_nonneg T.coe_nonneg t.coe_nonneg) hsub_pos.le
      let u : ℝ≥0 := ⟨u_val, hu_nonneg⟩
      have hu_coe : (u : ℝ) = u_val := rfl
      have hu_gt : U' < u_val := by
        have h1 : ((T : ℝ) - (t : ℝ)) * ((T : ℝ) + U') < (T : ℝ) ^ 2 := by
          have := mul_lt_mul_of_pos_right ht_dist (add_pos hT_pos hU'_pos)
          simpa only [δ, div_mul_cancel₀ _ (add_pos hT_pos hU'_pos).ne'] using this
        exact (lt_div_iff₀ hsub_pos).mpr (by nlinarith)
      have hu_ge_U : U ≤ u := by
        rw [← NNReal.coe_le_coe]
        exact (le_max_left (U : ℝ) 1).trans hu_gt.le
      have hu_pos : 0 < (u : ℝ) := hu_coe.symm ▸ lt_trans hU'_pos hu_gt
      have hslln_u : |W u ω| / (u : ℝ) < ε / (2 * (T : ℝ)) := by
        have hd := hU u hu_ge_U
        rwa [Real.dist_eq, sub_zero, abs_div, abs_of_pos hu_pos] at hd
      have hid : projectiveBridge T W t ω = (t : ℝ) * (W u ω / (u : ℝ)) := by
        rw [projectiveBridge_of_lt hlt]
        change (1 - (t : ℝ) / (T : ℝ)) * W u ω = (t : ℝ) * (W u ω / (u : ℝ))
        rw [hu_coe]
        dsimp only [u_val]
        have hu_ne : (T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)) ≠ 0 :=
          (lt_trans hU'_pos hu_gt).ne'
        have ht_ne : (t : ℝ) ≠ 0 := fun ht0 ↦ by simp [ht0] at hu_ne
        field_simp [hT_pos.ne', hsub_pos.ne', hu_ne, ht_ne]
      rw [hid, abs_mul, abs_of_nonneg t.coe_nonneg, abs_div, abs_of_pos hu_pos]
      calc
        (t : ℝ) * (|W u ω| / (u : ℝ)) ≤ (T : ℝ) * (|W u ω| / (u : ℝ)) :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hlt.le) (by positivity)
        _ ≤ (T : ℝ) * (ε / (2 * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hslln_u.le hT_pos.le
        _ = ε / 2 := by field_simp [hT_pos.ne']
        _ < ε := half_lt_self hε
    · rw [projectiveBridge_of_ge (le_of_not_gt hlt), abs_zero]; exact hε
  · refine (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Ioi_mem_nhds ht₀) fun t ht ↦ ?_)
    exact (projectiveBridge_of_ge (le_of_lt ht) W ω).symm

/-- **Almost-sure path continuity of the projective bridge**: under `IsBrownianReal W P` with
strongly measurable coordinate evaluations and `0 < T`, `projectiveBridge T W` has `P`-almost
surely continuous sample paths on all of `ℝ≥0` (including across `t = T`). -/
theorem ae_continuous_projectiveBridge (hW : IsBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ projectiveBridge T W t ω) := by
  filter_upwards [hW.cont, hW.ae_tendsto_div_atTop_zero hmeas] with ω hcont hslln
  exact continuous_projectiveBridge_of_tendsto hT hcont hslln

end ProjectiveBridgeGaussian

/-- **Inverse projective Brownian transform** reconstructing a Brownian motion on `[0, ∞)` from the
standard Brownian bridge `brownianBridge T W` via
`(1 + u / T) * brownianBridge T W (T * u / (T + u))` for `0 < T` (and `0` when `T = 0`). -/
def projectiveBrownian {Ω : Type*} (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  if 0 < T then
    (1 + (u : ℝ) / (T : ℝ)) *
      brownianBridge T W ⟨(T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ)), by positivity⟩ ω
  else 0

/-- Definitional unfolding of `projectiveBrownian`. -/
theorem projectiveBrownian_def {Ω : Type*} (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    projectiveBrownian T W u ω =
      if 0 < T then
        (1 + (u : ℝ) / (T : ℝ)) *
          brownianBridge T W ⟨(T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ)), by positivity⟩ ω
      else 0 := by
  rfl

/-- For `0 < T`, `projectiveBrownian T W u ω` equals
`(1 + u / T) * brownianBridge T W (T * u / (T + u)) ω`. -/
theorem projectiveBrownian_of_pos {Ω : Type*} {T : ℝ≥0} (hT : 0 < T) (W : ℝ≥0 → Ω → ℝ)
    (u : ℝ≥0) (ω : Ω) :
    projectiveBrownian T W u ω =
      (1 + (u : ℝ) / (T : ℝ)) *
        brownianBridge T W ⟨(T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ)), by positivity⟩ ω := by
  rw [projectiveBrownian_def, ite_eq_left_iff.mpr fun h ↦ absurd hT h]

/-- On degenerate horizon `T = 0`, `projectiveBrownian 0 W` vanishes identically. -/
@[simp]
theorem projectiveBrownian_zero_horizon {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    projectiveBrownian 0 W u ω = 0 := by
  rw [projectiveBrownian_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]

section ProjectiveBrownianProperties

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Inverse projective duality (`IsPreBrownianReal`)**: for `0 < T`, `projectiveBrownian T W` is
a pre-Brownian motion on `ℝ≥0` under `P`. -/
theorem isPreBrownianReal_projectiveBrownian (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) :
    IsPreBrownianReal (projectiveBrownian T W) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  let τ : ℝ≥0 → ℝ≥0 := fun u ↦ ⟨(T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ)), by positivity⟩
  have hτ_val (u : ℝ≥0) : (τ u : ℝ) = (T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ)) := rfl
  have hτ_lt (u : ℝ≥0) : τ u < T := by
    rw [← NNReal.coe_lt_coe, hτ_val, div_lt_iff₀ (by positivity)]
    nlinarith [u.coe_nonneg]
  have hproc_eq : projectiveBrownian T W =
      fun (u : ℝ≥0) ω ↦ (1 + (u : ℝ) / (T : ℝ)) • ((brownianBridge T W ∘ τ) u ω) := by
    ext u ω; rw [projectiveBrownian_of_pos hT]; rfl
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun u ↦ ?_) (fun u v huv ↦ ?_)
  · rw [hproc_eq]
    exact ((isGaussianProcess_brownianBridge hW T).comp_right τ).smul _
  · have hu_eq : projectiveBrownian T W u =
        fun ω ↦ (1 + (u : ℝ) / (T : ℝ)) * brownianBridge T W (τ u) ω :=
      funext (projectiveBrownian_of_pos hT W u)
    rw [hu_eq, integral_const_mul, integral_brownianBridge hW T (τ u), mul_zero]
  · have hu_eq : projectiveBrownian T W u =
        fun ω ↦ (1 + (u : ℝ) / (T : ℝ)) * brownianBridge T W (τ u) ω :=
      funext (projectiveBrownian_of_pos hT W u)
    have hv_eq : projectiveBrownian T W v =
        fun ω ↦ (1 + (v : ℝ) / (T : ℝ)) * brownianBridge T W (τ v) ω :=
      funext (projectiveBrownian_of_pos hT W v)
    have hτ_mono : (τ u : ℝ) ≤ (τ v : ℝ) := by
      rw [hτ_val, hτ_val, div_le_div_iff₀ (by positivity) (by positivity)]
      have huv' : (u : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr huv
      nlinarith [mul_nonneg hT_pos.le (sub_nonneg.mpr huv'), T.coe_nonneg]
    rw [hu_eq, hv_eq, covariance_const_mul_left, covariance_const_mul_right,
      covariance_brownianBridge_of_le hW hT (hτ_lt u).le (hτ_lt v).le, min_eq_left hτ_mono,
      hτ_val u, hτ_val v]
    have hTu : (T : ℝ) + (u : ℝ) ≠ 0 := by positivity
    have hTv : (T : ℝ) + (v : ℝ) ≠ 0 := by positivity
    field_simp [hT_ne, hTu, hTv]; ring

/-- **Independence of `projectiveBrownian T W` from `W T`**: for `0 < T`, the reconstructed
Brownian motion `ω ↦ (u ↦ projectiveBrownian T W u ω)` is independent of `W T` under `P`. -/
theorem indepFun_projectiveBrownian_eval (hW : IsPreBrownianReal W P) {T : ℝ≥0} (hT : 0 < T) :
    IndepFun (fun ω u ↦ projectiveBrownian T W u ω) (W T) P := by
  let Φ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f u ↦
    (1 + (u : ℝ) / (T : ℝ)) * f ⟨(T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ)), by positivity⟩
  have hΦ : Measurable Φ :=
    Measurable.of_eval fun u ↦ (measurable_pi_apply _).const_mul _
  have heq : (fun ω u ↦ projectiveBrownian T W u ω) =
      Φ ∘ (fun ω t ↦ brownianBridge T W t ω) := by
    ext ω u; simp [projectiveBrownian_of_pos hT, Φ]
  rw [heq]
  exact (indepFun_brownianBridge_eval hW hT).comp hΦ measurable_id

/-- **Inverse projective duality (`IsBrownianReal`)**: if `W` is a Brownian motion under `P` and
`0 < T`, then `projectiveBrownian T W` is a Brownian motion under `P`. -/
theorem isBrownianReal_projectiveBrownian (hW : IsBrownianReal W P) {T : ℝ≥0} (hT : 0 < T) :
    IsBrownianReal (projectiveBrownian T W) P where
  toIsPreBrownianReal := isPreBrownianReal_projectiveBrownian hW.toIsPreBrownianReal hT
  cont := by
    have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    filter_upwards [ae_continuous_brownianBridge hW T] with ω hcont
    simp_rw [projectiveBrownian_of_pos hT]
    have hτ_cont : Continuous (fun u : ℝ≥0 ↦
        (⟨(T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ)), by positivity⟩ : ℝ≥0)) :=
      Continuous.nonnegMk
        ((continuous_const.mul NNReal.continuous_coe).div
          (continuous_const.add NNReal.continuous_coe)
          fun u ↦ (add_pos_of_pos_of_nonneg hT_pos u.coe_nonneg).ne') _
    exact (continuous_const.add (NNReal.continuous_coe.div_const (T : ℝ))).mul
      (hcont.comp hτ_cont)

end ProjectiveBrownianProperties

end ProjectiveDuality

/-! ### Domain-authentic `[Nontrivial]` witness via `gluedWienerProcess` on `stdWienerInfinitePi` -/

section Witnesses

/-- **Concrete `[Nontrivial]` witness on `ℕ → C(unitInterval, ℝ)`**: `gluedWienerProcess` under
`stdWienerInfinitePi` simultaneously witnesses `IsBrownianReal`, terminal independence and
non-independent increments of `brownianBridge`, almost-sure continuity of `projectiveBridge`, and
`IsBrownianReal` + terminal independence of `projectiveBrownian`. -/
theorem exists_brownianBridge_not_hasIndepIncrements_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ∃ (P : Measure (ℕ → C(unitInterval, ℝ))) (_ : IsProbabilityMeasure P)
        (W : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ),
        IsBrownianReal W P ∧
        (∀ t, StronglyMeasurable (W t)) ∧
        (∀ T : ℝ≥0, 0 < T →
          IsGaussianProcess (brownianBridge T W) P ∧
          IndepFun (fun ω t ↦ brownianBridge T W t ω) (W T) P ∧
          ¬ HasIndepIncrements (brownianBridge T W) P ∧
          (∀ᵐ ω ∂P, Continuous (fun t ↦ projectiveBridge T W t ω)) ∧
          IsBrownianReal (projectiveBrownian T W) P ∧
          IndepFun (fun ω u ↦ projectiveBrownian T W u ω) (W T) P) := by
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  have hmeas (t : ℝ≥0) : StronglyMeasurable (gluedWienerProcess t) :=
    (measurable_gluedWienerProcess t).stronglyMeasurable
  exact ⟨inferInstance, stdWienerInfinitePi, inferInstance, gluedWienerProcess, hB, hmeas,
    fun T hT ↦ ⟨isGaussianProcess_brownianBridge hB.toIsPreBrownianReal T,
      indepFun_brownianBridge_eval hB.toIsPreBrownianReal hT,
      not_hasIndepIncrements_brownianBridge hB.toIsPreBrownianReal hT,
      ae_continuous_projectiveBridge hB hmeas hT,
      isBrownianReal_projectiveBrownian hB hT,
      indepFun_projectiveBrownian_eval hB.toIsPreBrownianReal hT⟩⟩

end Witnesses

end ProbabilityTheory
