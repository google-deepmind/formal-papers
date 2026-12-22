module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.BrownianMotion.StrongMarkov

import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Multidimensional Brownian Exit Times, Slab Symmetry, and Strong Markov Property

This module develops foundational multidimensional Euclidean Brownian exit-time infrastructure,
exact symmetric slab exit probability, and the multidimensional strong Markov property:

1. **First exit times (`MeasureTheory.firstExitTime`) and bounded-domain finiteness**:
   defines `firstExitTime X U ω = sInf {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, t = r ∧ X r ω ∉ U}`, bridges
   it to `Function.hittingAfter (X · ω) Uᶜ 0`, proves positivity, pre-exit retention, monotonicity,
   and frontier attainment for continuous paths in open sets, stopping-time and Borel
   measurability, and almost-sure finiteness on bounded sets for multidimensional Brownian motion.
2. **Exact symmetric slab exit probability**:
   proves `P.real {ω | levelPassageTime (W i) R ω < levelPassageTime (fun t ω ↦ -W i t ω) R ω} =
   1 / 2` for `R > 0` (negation and parabolic scaling invariances for `IsPreBrownianVector` /
   `IsBrownianVector` live upstream in `TauCeti.Probability.BrownianMotion.Vector.Basic`).
3. **Multidimensional strong Markov property**:
   for `IsFilteredIndepPreBrownian ℱ W P` and an almost-surely finite `ℱ`-stopping time `τ`, proves
   that `fun i ↦ shiftedBrownian (W i) τ` satisfies `IsPreBrownianVector` and `IsBrownianVector`
   under `P`, and is independent of the stopped $\sigma$-algebra `hτ.measurableSpace`.
   Companion ball harmonic measure, ball exit law, and Lipschitz-domain exterior-cone exit bounds
   live in `PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit`.

## Main declarations

* `MeasureTheory.firstExitTime`, `MeasureTheory.firstExitTime_def`,
  `MeasureTheory.firstExitTime_apply`, `MeasureTheory.firstExitTime_eq_hittingAfter`,
  `MeasureTheory.firstExitTime_le_of_notMem`, `MeasureTheory.firstExitTime_eq_zero_of_notMem`,
  `MeasureTheory.mem_of_lt_firstExitTime`, `MeasureTheory.firstExitTime_mono`,
  `MeasureTheory.firstExitTime_univ`, `MeasureTheory.notMem_of_firstExitTime_lt_top`,
  `MeasureTheory.firstExitTime_pos_of_mem`, `MeasureTheory.mem_closure_of_le_firstExitTime`,
  `MeasureTheory.mem_frontier_of_firstExitTime_lt_top`,
  `MeasureTheory.firstExitTime_le_iff_of_isOpen`,
  `MeasureTheory.Adapted.isStoppingTime_firstExitTime`, `MeasureTheory.measurable_firstExitTime`.
* `ProbabilityTheory.continuous_euclideanDisplacedProcess`,
  `ProbabilityTheory.measurable_euclideanDisplacedProcess`,
  `ProbabilityTheory.adapted_euclideanDisplacedProcess`,
  `ProbabilityTheory.dist_euclideanDisplacedProcess_self`,
  `ProbabilityTheory.euclideanDisplacedProcess_zero_of_eq_zero`,
  `TauCeti.Probability.IsPreBrownianVector.ae_firstExitTime_lt_top_of_isBounded`,
  `TauCeti.Probability.IsBrownianVector.ae_firstExitTime_lt_top_of_isBounded`,
  `TauCeti.Probability.IsBrownianVector.exists_clean_filtered_version`.
* `ProbabilityTheory.IsBrownianReal.probReal_levelPassageTime_lt_neg_eq_half`,
  `TauCeti.Probability.IsBrownianVector.probReal_slab_hit_pos_before_neg_eq_half`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.isPreBrownianVector_shiftedBrownian`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.isBrownianVector_shiftedBrownian`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.indep_shiftedBrownian_stoppedMeasurableSpace`.

## References

* Marcus Michelen, Julian Sahasrabudhe, *Anti-concentration of random variables from zero-free
  regions*, arXiv:2102.07699 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
  TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. First Exit Time and Pathwise / Measurability Properties -/

namespace MeasureTheory

section FirstExitTimeBasic

variable {Ω E : Type*}

/-- **First exit time** of a continuous-time process `X : ℝ≥0 → Ω → E` from a subset `U : Set E`,
taking values in `WithTop ℝ≥0`:
`firstExitTime X U ω = sInf {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, t = r ∧ X r ω ∉ U}`. -/
noncomputable def firstExitTime (X : ℝ≥0 → Ω → E) (U : Set E) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, t = r ∧ X r ω ∉ U}

/-- Definitional unfolding of `MeasureTheory.firstExitTime`. -/
theorem firstExitTime_def (X : ℝ≥0 → Ω → E) (U : Set E) :
    firstExitTime X U = fun ω ↦ sInf {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, t = r ∧ X r ω ∉ U} := rfl

/-- Pointwise unfolding of `MeasureTheory.firstExitTime`. -/
@[simp, grind =]
theorem firstExitTime_apply (X : ℝ≥0 → Ω → E) (U : Set E) (ω : Ω) :
    firstExitTime X U ω = sInf {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, t = r ∧ X r ω ∉ U} := rfl

/-- `firstExitTime X U ω` coincides identically with `Function.hittingAfter (X · ω) Uᶜ 0`. -/
theorem firstExitTime_eq_hittingAfter (X : ℝ≥0 → Ω → E) (U : Set E) (ω : Ω) :
    firstExitTime X U ω = Function.hittingAfter (X · ω) Uᶜ 0 := by
  classical
  let S : Set ℝ≥0 := {r : ℝ≥0 | 0 ≤ r ∧ X r ω ∈ Uᶜ}
  have hset : {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, t = r ∧ X r ω ∉ U} =
      ((↑) : ℝ≥0 → WithTop ℝ≥0) '' S := by
    ext t
    simp only [S, mem_ofPred_eq, mem_image, mem_compl_iff, zero_le, true_and]
    exact ⟨fun ⟨r, hr, hnot⟩ ↦ ⟨r, hnot, hr.symm⟩, fun ⟨r, hnot, hr⟩ ↦ ⟨r, hr.symm, hnot⟩⟩
  rw [firstExitTime_apply, hset, Function.hittingAfter_def]
  change sInf (((↑) : ℝ≥0 → WithTop ℝ≥0) '' S) = if ∃ j, j ∈ S then ↑(sInf S) else ⊤
  split_ifs with h
  · exact (WithTop.coe_sInf' (s := S) ⟨h.choose, h.choose_spec⟩ ⟨0, fun _ hr ↦ hr.1⟩).symm
  · rw [sInf_eq_top]
    rintro _ ⟨r, hrS, rfl⟩
    exact absurd ⟨r, hrS⟩ h

/-- If `X r ω ∉ U` at time `r : ℝ≥0`, then `firstExitTime X U ω ≤ r`. -/
theorem firstExitTime_le_of_notMem {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω} {r : ℝ≥0}
    (hr : X r ω ∉ U) : firstExitTime X U ω ≤ (r : WithTop ℝ≥0) :=
  sInf_le ⟨r, rfl, hr⟩

/-- If `X 0 ω ∉ U`, then `firstExitTime X U ω = 0`. -/
theorem firstExitTime_eq_zero_of_notMem {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω}
    (h0 : X 0 ω ∉ U) : firstExitTime X U ω = 0 :=
  le_antisymm (firstExitTime_le_of_notMem h0) bot_le

/-- At every finite time strictly before `firstExitTime X U ω`, the path lies in `U`. -/
theorem mem_of_lt_firstExitTime {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω} {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) < firstExitTime X U ω) : X s ω ∈ U := by
  by_contra hnot
  exact hs.not_ge (firstExitTime_le_of_notMem hnot)

/-- Monotonicity of `firstExitTime` with respect to domain inclusion `U ⊆ V`. -/
theorem firstExitTime_mono {X : ℝ≥0 → Ω → E} {U V : Set E} (hUV : U ⊆ V) (ω : Ω) :
    firstExitTime X U ω ≤ firstExitTime X V ω := by
  rw [firstExitTime_eq_hittingAfter, firstExitTime_eq_hittingAfter]
  exact Function.hittingAfter_set_antitone (X · ω) 0 (compl_subset_compl.mpr hUV)

/-- `firstExitTime X univ ω = ⊤` identically, since no trajectory can exit `univ`. -/
theorem firstExitTime_univ (X : ℝ≥0 → Ω → E) (ω : Ω) : firstExitTime X univ ω = ⊤ := by
  simp [firstExitTime_apply]

end FirstExitTimeBasic

section FirstExitTimeTopology

variable {Ω E : Type*} [TopologicalSpace E]

/-- For a continuous sample path and an open set `U`, if `firstExitTime X U ω < ⊤`, then the state
at `(firstExitTime X U ω).untopD 0` lies outside `U`. -/
theorem notMem_of_firstExitTime_lt_top {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω}
    (hU : IsOpen U) (hcont : Continuous (X · ω)) (hτ : firstExitTime X U ω < ⊤) :
    X ((firstExitTime X U ω).untopD 0) ω ∉ U := by
  rw [firstExitTime_eq_hittingAfter] at hτ ⊢
  obtain ⟨u, hu_eq, _, hu_mem⟩ :=
    hU.isClosed_compl.exists_hittingAfter_eq_of_isRightContinuous hcont.isRightContinuous hτ.ne
  rw [hu_eq]
  exact hu_mem

/-- For a continuous sample path starting inside an open set `U`, `0 < firstExitTime X U ω`. -/
theorem firstExitTime_pos_of_mem {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω}
    (hU : IsOpen U) (hcont : Continuous (X · ω)) (h0 : X 0 ω ∈ U) :
    0 < firstExitTime X U ω := by
  by_contra hle
  have hzero : firstExitTime X U ω = 0 := le_antisymm (not_lt.mp hle) bot_le
  have hlt : firstExitTime X U ω < ⊤ := by rw [hzero]; exact WithTop.coe_lt_top 0
  have hnot := notMem_of_firstExitTime_lt_top hU hcont hlt
  rw [hzero] at hnot
  exact hnot h0

/-- For a continuous sample path starting in `closure U`, `X s ω ∈ closure U` for every time
`(s : WithTop ℝ≥0) ≤ firstExitTime X U ω`. -/
theorem mem_closure_of_le_firstExitTime {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω}
    (hcont : Continuous (X · ω)) (h0 : X 0 ω ∈ closure U) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ firstExitTime X U ω) :
    X s ω ∈ closure U := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with rfl | hs_pos
  · exact h0
  · have hlim : Tendsto (fun r ↦ X r ω) (𝓝[<] s) (𝓝 (X s ω)) :=
      hcont.continuousAt.continuousWithinAt.tendsto
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs_pos⟩
    refine isClosed_closure.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
    have hr' : r < s := mem_Iio.mp hr
    exact subset_closure (mem_of_lt_firstExitTime ((WithTop.coe_lt_coe.mpr hr').trans_le hs))

/-- For a continuous sample path starting inside an open set `U`, if `firstExitTime X U ω < ⊤`,
then `X ((firstExitTime X U ω).untopD 0) ω ∈ frontier U`. -/
theorem mem_frontier_of_firstExitTime_lt_top {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω}
    (hU : IsOpen U) (hcont : Continuous (X · ω)) (h0 : X 0 ω ∈ U)
    (hτ : firstExitTime X U ω < ⊤) :
    X ((firstExitTime X U ω).untopD 0) ω ∈ frontier U := by
  have hle : (((firstExitTime X U ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ firstExitTime X U ω := by
    cases h : firstExitTime X U ω with
    | top => exact absurd h hτ.ne
    | coe r => exact le_rfl
  rw [hU.frontier_eq]
  exact ⟨mem_closure_of_le_firstExitTime hcont (subset_closure h0) hle,
    notMem_of_firstExitTime_lt_top hU hcont hτ⟩

/-- Characterization `firstExitTime X U ω ≤ t ↔ ∃ u ≤ t, X u ω ∉ U` on continuous sample paths for
open `U`. -/
theorem firstExitTime_le_iff_of_isOpen {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω}
    (hU : IsOpen U) (hcont : Continuous (X · ω)) (t : ℝ≥0) :
    firstExitTime X U ω ≤ (t : WithTop ℝ≥0) ↔ ∃ u : ℝ≥0, u ≤ t ∧ X u ω ∉ U := by
  rw [firstExitTime_eq_hittingAfter,
    hU.isClosed_compl.hittingAfter_le_iff_of_isRightContinuous hcont.isRightContinuous]
  simp only [mem_Icc, zero_le, true_and, mem_compl_iff]

end FirstExitTimeTopology

section FirstExitTimeMeasurability

variable {Ω E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {mΩ : MeasurableSpace Ω}

/-- First exit from an open set `U` is an `ℱ`-stopping time for any everywhere-continuous
`ℱ`-adapted process `X`. -/
theorem Adapted.isStoppingTime_firstExitTime {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hX : Adapted ℱ X) (hcont : ∀ ω, Continuous (X · ω)) {U : Set E} (hU : IsOpen U) :
    IsStoppingTime ℱ (firstExitTime X U) := by
  have heq : firstExitTime X U = fun ω ↦ Function.hittingAfter (X · ω) Uᶜ 0 :=
    funext fun ω ↦ firstExitTime_eq_hittingAfter X U ω
  rw [heq]
  exact hX.isStoppingTime_hittingAfter_compl_of_isOpen hcont hU 0

/-- First exit from an open set `U` is Borel measurable whenever each `X t` is measurable and
sample paths are everywhere continuous. -/
@[fun_prop]
theorem measurable_firstExitTime {X : ℝ≥0 → Ω → E} (hmeas : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous (X · ω)) {U : Set E} (hU : IsOpen U) :
    Measurable (firstExitTime X U) := by
  let cℱ : Filtration ℝ≥0 mΩ :=
    { seq := fun _ ↦ mΩ, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  have hadp : Adapted cℱ X := fun t ↦ hmeas t
  have hst := hadp.isStoppingTime_firstExitTime hcont hU
  refine measurable_of_Iic fun a ↦ ?_
  cases a with
  | top =>
    have huniv : firstExitTime X U ⁻¹' Iic ⊤ = univ := by ext ω; simp
    rw [huniv]
    exact MeasurableSet.univ
  | coe t => exact hst t

end FirstExitTimeMeasurability

end MeasureTheory

/-! ### 2. Euclidean Displaced Brownian Paths and Bounded-Domain Exit Finiteness -/

namespace ProbabilityTheory

section DisplacedHelpers

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Sample-path continuity of `euclideanDisplacedProcess z W` from coordinate path continuity. -/
theorem continuous_euclideanDisplacedProcess (z : EuclideanSpace ℝ ι)
    {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : ∀ i, Continuous (W i · ω)) :
    Continuous (fun t ↦ euclideanDisplacedProcess z W t ω) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_const.add (hcont i))

/-- Coordinate-time measurability of `euclideanDisplacedProcess z W t`. -/
@[fun_prop]
theorem measurable_euclideanDisplacedProcess (z : EuclideanSpace ℝ ι)
    {W : ι → ℝ≥0 → Ω → ℝ} (hmeas : ∀ i t, Measurable (W i t)) (t : ℝ≥0) :
    Measurable (euclideanDisplacedProcess z W t) :=
  (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_const.add (hmeas i t))

/-- Adaptedness of `euclideanDisplacedProcess z W` to a filtration `ℱ`. -/
theorem adapted_euclideanDisplacedProcess {ℱ : Filtration ℝ≥0 mΩ} (z : EuclideanSpace ℝ ι)
    {W : ι → ℝ≥0 → Ω → ℝ} (hadp : ∀ i, Adapted ℱ (W i)) :
    Adapted ℱ (euclideanDisplacedProcess z W) := fun t ↦
  @Measurable.comp Ω (ι → ℝ) (EuclideanSpace ℝ ι) (ℱ t) _ _ _ _
    (WithLp.measurable_toLp 2 _)
    (@measurable_pi_iff Ω ι (fun _ ↦ ℝ) (ℱ t) _ |>.mpr fun i ↦
      (@measurable_const ℝ Ω _ (ℱ t) (z i)).add (hadp i t))

/-- Distance from `euclideanDisplacedProcess z W t ω` to its starting point `z` equals the norm of
the centered displaced process `euclideanDisplacedProcess 0 W t ω`. -/
@[simp]
theorem dist_euclideanDisplacedProcess_self [Fintype ι] (z : EuclideanSpace ℝ ι)
    (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    dist (euclideanDisplacedProcess z W t ω) z = ‖euclideanDisplacedProcess 0 W t ω‖ := by
  rw [dist_eq_norm]
  congr 1
  ext i
  simp

/-- If `W i 0 ω = 0` for every coordinate `i`, then `euclideanDisplacedProcess z W 0 ω = z`. -/
theorem euclideanDisplacedProcess_zero_of_eq_zero (z : EuclideanSpace ℝ ι)
    {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : ∀ i, W i 0 ω = 0) :
    euclideanDisplacedProcess z W 0 ω = z := by
  ext i
  simp [h0 i]

end DisplacedHelpers

end ProbabilityTheory

namespace TauCeti.Probability

section BoundedExitFiniteness

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}

private lemma tendsto_gaussianReal_Icc_atTop (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ gaussianReal 0 ((n : ℝ≥0) + 1) (Icc a b)) atTop (𝓝 0) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  let R : ℝ := max |a| |b|
  have hR_nonneg : 0 ≤ R := abs_nonneg a |>.trans (le_max_left _ _)
  have hsub (n : ℕ) :
      gaussianReal 0 ((n : ℝ≥0) + 1) (Icc a b) ≤
        gaussianReal 0 1 (Icc (-R / Real.sqrt ((n : ℝ) + 1)) (R / Real.sqrt ((n : ℝ) + 1))) := by
    have hv : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    have hsqrt : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hmap : (gaussianReal 0 ((n : ℝ≥0) + 1)).map
        (fun x : ℝ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹ * x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · apply Nonneg.ext
        change ((Real.sqrt ((n : ℝ) + 1))⁻¹) ^ 2 * (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) = 1
        push_cast
        rw [inv_pow, Real.sq_sqrt (by positivity)]
        exact inv_mul_cancel₀ (by positivity)
    rw [← hmap, Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
    refine measure_mono fun x hx ↦ ?_
    simp only [mem_Icc, mem_preimage] at hx ⊢
    have hxa : -R ≤ x := (neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hx.1)
    have hxb : x ≤ R := hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
    constructor
    · rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hxa (inv_nonneg.mpr hsqrt.le)
    · rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hxb (inv_nonneg.mpr hsqrt.le)
  have hanti : Antitone (fun n : ℕ ↦
      Icc (-R / Real.sqrt ((n : ℝ) + 1)) (R / Real.sqrt ((n : ℝ) + 1))) := by
    intro m n hmn x hx
    have hle : R / Real.sqrt ((n : ℝ) + 1) ≤ R / Real.sqrt ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left hR_nonneg (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hmn 1))
    simp only [mem_Icc, neg_div] at hx ⊢
    exact ⟨by linarith, by linarith⟩
  have hlim_zero : Tendsto (fun n : ℕ ↦ R / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.div_atTop hsq
  have hinter : (⋂ n : ℕ,
      Icc (-R / Real.sqrt ((n : ℝ) + 1)) (R / Real.sqrt ((n : ℝ) + 1))) = {0} := by
    ext x
    simp only [mem_iInter, mem_Icc, neg_div, mem_singleton_iff]
    constructor
    · intro hx
      have h1 : x ≤ 0 := ge_of_tendsto hlim_zero (Eventually.of_forall fun n ↦ (hx n).2)
      have h2 : 0 ≤ x := le_of_tendsto (by simpa using hlim_zero.neg)
        (Eventually.of_forall fun n ↦ (hx n).1)
      linarith
    · rintro rfl
      intro n
      have hnn : 0 ≤ R / Real.sqrt ((n : ℝ) + 1) := div_nonneg hR_nonneg (Real.sqrt_nonneg _)
      exact ⟨neg_nonpos.mpr hnn, hnn⟩
  have ht := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
    (fun _ ↦ measurableSet_Icc.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  rw [hinter, h0] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) hsub

/-- **Almost-sure finiteness of Brownian exit times from bounded sets**: for any nonempty finite
coordinate set `ι`, any `IsPreBrownianVector W P`, any initial point `z : EuclideanSpace ℝ ι`, and
any bounded set `U : Set (EuclideanSpace ℝ ι)`,
`∀ᵐ ω ∂P, firstExitTime (euclideanDisplacedProcess z W) U ω < ⊤`. -/
theorem IsPreBrownianVector.ae_firstExitTime_lt_top_of_isBounded [Finite ι] [Nonempty ι]
    (hW : IsPreBrownianVector W P) (z : EuclideanSpace ℝ ι)
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsBounded U) :
    ∀ᵐ ω ∂P, firstExitTime (euclideanDisplacedProcess z W) U ω < ⊤ := by
  cases nonempty_fintype ι
  have := hW.isProbabilityMeasure
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  obtain ⟨R, hRU⟩ := hU.subset_closedBall 0
  rw [ae_iff]
  have hle_n (n : ℕ) :
      P {ω | ¬ firstExitTime (euclideanDisplacedProcess z W) U ω < ⊤} ≤
        gaussianReal 0 ((n : ℝ≥0) + 1) (Icc (-R - z i₀) (R - z i₀)) := by
    let tn : ℝ≥0 := (n : ℝ≥0) + 1
    have hsub : {ω | ¬ firstExitTime (euclideanDisplacedProcess z W) U ω < ⊤} ⊆
        W i₀ tn ⁻¹' Icc (-R - z i₀) (R - z i₀) := by
      intro ω hω
      have hmem : euclideanDisplacedProcess z W tn ω ∈ U := by
        by_contra hnot
        exact hω ((firstExitTime_le_of_notMem hnot).trans_lt (WithTop.coe_lt_top tn))
      have hnorm : ‖euclideanDisplacedProcess z W tn ω‖ ≤ R := by
        simpa using hRU hmem
      have hcoord : |z i₀ + W i₀ tn ω| ≤ R := by
        simpa [Real.norm_eq_abs, euclideanDisplacedProcess_apply] using
          (PiLp.norm_apply_le (euclideanDisplacedProcess z W tn ω) i₀).trans hnorm
      rw [abs_le] at hcoord
      exact ⟨by linarith, by linarith⟩
    have hlaw := (hW.isPreBrownianReal i₀).hasLaw_eval tn
    calc P {ω | ¬ firstExitTime (euclideanDisplacedProcess z W) U ω < ⊤}
        ≤ P (W i₀ tn ⁻¹' Icc (-R - z i₀) (R - z i₀)) := measure_mono hsub
      _ = gaussianReal 0 tn (Icc (-R - z i₀) (R - z i₀)) := by
          rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc, hlaw.map_eq]
  exact le_antisymm
    (ge_of_tendsto (tendsto_gaussianReal_Icc_atTop (-R - z i₀) (R - z i₀))
      (Eventually.of_forall hle_n)) zero_le

/-- **Almost-sure finiteness of `IsBrownianVector` exit times from bounded sets**. -/
theorem IsBrownianVector.ae_firstExitTime_lt_top_of_isBounded [Finite ι] [Nonempty ι]
    (hW : IsBrownianVector W P) (z : EuclideanSpace ℝ ι)
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsBounded U) :
    ∀ᵐ ω ∂P, firstExitTime (euclideanDisplacedProcess z W) U ω < ⊤ :=
  hW.toIsPreBrownianVector.ae_firstExitTime_lt_top_of_isBounded z hU

private lemma exists_clean_brownian_coord {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ W' : ℝ≥0 → Ω → ℝ, IsBrownianReal W' P ∧ (∀ ω, Continuous (W' · ω)) ∧
      (∀ ω, W' 0 ω = 0) ∧ (∀ t, Measurable (W' t)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W' t ω := by
  classical
  let N₀ : Set Ω := toMeasurable P {ω | ¬ Continuous (B · ω)}
  have hN₀_null : P N₀ = 0 := (measure_toMeasurable _).trans (ae_iff.mp hB.cont)
  have hN₀_ae : ∀ᵐ ω ∂P, ω ∉ N₀ := compl_mem_ae_iff.mpr hN₀_null
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₀ then 0 else B t ω
  have hW₀_cont (ω : Ω) : Continuous (W₀ · ω) := by
    by_cases hω : ω ∈ N₀
    · simpa only [W₀, ite_eq_left hω] using continuous_const
    · have hc : Continuous (B · ω) := by
        by_contra hnc; exact hω (subset_toMeasurable P _ hnc)
      simpa only [W₀, ite_eq_right hω] using hc
  let f : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ W₀ t ω, hW₀_cont ω⟩
  have hf_ae : AEMeasurable f P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
      (hB.aemeasurable t).congr (hN₀_ae.mono fun ω hω ↦ (ite_eq_right hω).symm)
  let f' : Ω → C(ℝ≥0, ℝ) := hf_ae.mk f
  have hN₁_null : P (toMeasurable P {ω | f' ω 0 ≠ 0}) = 0 := by
    refine (measure_toMeasurable _).trans (ae_iff.mp ?_)
    filter_upwards [hN₀_ae, hB.eval_zero_ae_eq_zero, hf_ae.ae_eq_mk] with ω hω h0 hmk
    have hval : f ω 0 = f' ω 0 := congrFun (congrArg DFunLike.coe hmk) 0
    have hfw : f ω 0 = B 0 ω := ite_eq_right hω
    simpa only [not_not, ← hval, hfw] using h0
  let N₁ : Set Ω := toMeasurable P {ω | f' ω 0 ≠ 0}
  let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₁ then 0 else f' ω t
  have hW_cont (ω : Ω) : Continuous (W' · ω) := by
    by_cases hω : ω ∈ N₁
    · simpa only [W', ite_eq_left hω] using continuous_const
    · simpa only [W', ite_eq_right hω] using (f' ω).continuous
  have hW_zero (ω : Ω) : W' 0 ω = 0 := by
    by_cases hω : ω ∈ N₁
    · exact ite_eq_left hω
    · rw [show W' 0 ω = f' ω 0 from ite_eq_right hω]
      by_contra hne; exact hω (subset_toMeasurable P _ hne)
  have hW_meas (t : ℝ≥0) : Measurable (W' t) :=
    Measurable.ite (measurableSet_toMeasurable P _) measurable_const
      ((ContinuousMap.measurable_eval t).comp hf_ae.measurable_mk)
  have hBW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W' t ω := by
    filter_upwards [hN₀_ae, compl_mem_ae_iff.mpr hN₁_null, hf_ae.ae_eq_mk] with ω h0 h1 hmk t
    have hval : f ω t = f' ω t := congrFun (congrArg DFunLike.coe hmk) t
    have h1' : ω ∉ N₁ := h1
    change B t ω = if ω ∈ N₁ then 0 else f' ω t
    rw [ite_eq_right h1', ← hval]
    exact (ite_eq_right h0).symm
  exact ⟨W', ⟨hB.toIsPreBrownianReal.congr fun t ↦ hBW.mono fun _ h ↦ h t,
    Eventually.of_forall hW_cont⟩, hW_cont, hW_zero, hW_meas, hBW⟩

/-- Every countable-dimensional `IsBrownianVector W P` admits a `P`-indistinguishable version `W'`
with everywhere-continuous sample paths, `W' i 0 ω = 0`, measurable evaluations, and a filtration
`ℱ` under which `IsFilteredIndepPreBrownian ℱ W' P` holds. -/
theorem IsBrownianVector.exists_clean_filtered_version [Countable ι]
    (hW : IsBrownianVector W P) :
    ∃ (W' : ι → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ),
      IsBrownianVector W' P ∧ IsFilteredIndepPreBrownian ℱ W' P ∧
      (∀ i ω, Continuous (W' i · ω)) ∧ (∀ i ω, W' i 0 ω = 0) ∧
      (∀ i t, Measurable (W' i t)) ∧ ∀ᵐ ω ∂P, ∀ i t, W i t ω = W' i t ω := by
  choose W' hW'_bm hcont hzero hmeas hae using
    fun i ↦ exists_clean_brownian_coord (hW.isBrownianReal i)
  have hae_all : ∀ᵐ ω ∂P, ∀ i t, W i t ω = W' i t ω :=
    ae_all_iff.mpr hae
  have hind : iIndepFun (fun i ω t ↦ W' i t ω) P :=
    hW.toIsPreBrownianVector.iIndepFun.congr fun i ↦
      (hae i).mono fun ω hω ↦ funext fun t ↦ hω t
  have hW'_pre : IsPreBrownianVector W' P := ⟨fun i ↦ (hW'_bm i).toIsPreBrownianReal, hind⟩
  have hW'_ind : IsBrownianVector W' P := ⟨hW'_pre, fun i ↦ Eventually.of_forall (hcont i)⟩
  have hsm : ∀ t, StronglyMeasurable (fun ω i ↦ W' i t ω) := fun t ↦
    (measurable_pi_iff.mpr fun i ↦ hmeas i t).stronglyMeasurable
  exact ⟨W', Filtration.natural (fun u ω i ↦ W' i u ω) hsm, hW'_ind,
    hW'_pre.isFilteredIndepPreBrownian_natural hsm, hcont, hzero, hmeas, hae_all⟩

end BoundedExitFiniteness

end TauCeti.Probability

/-! ### 3. Exact Slab Symmetry -/

namespace ProbabilityTheory

section SlabSymmetry

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma map_continuousMap_eq_of_isBrownianReal {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsBrownianReal B₁ P) (hB₂ : IsBrownianReal B₂ P)
    (hcont₁ : ∀ ω, Continuous (B₁ · ω)) (hcont₂ : ∀ ω, Continuous (B₂ · ω))
    (hmeas₁ : ∀ t, Measurable (B₁ t)) (hmeas₂ : ∀ t, Measurable (B₂ t)) :
    P.map (fun ω ↦ (⟨fun t ↦ B₁ t ω, hcont₁ ω⟩ : C(ℝ≥0, ℝ))) =
      P.map (fun ω ↦ (⟨fun t ↦ B₂ t ω, hcont₂ ω⟩ : C(ℝ≥0, ℝ))) := by
  have := (hB₁.hasLaw_eval 0).isProbabilityMeasure
  let Φ₁ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ B₁ t ω, hcont₁ ω⟩
  let Φ₂ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ B₂ t ω, hcont₂ ω⟩
  have hΦ₁_meas : Measurable Φ₁ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hmeas₁ t
  have hΦ₂_meas : Measurable Φ₂ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hmeas₂ t
  have : IsProbabilityMeasure (P.map Φ₁) :=
    ⟨by rw [Measure.map_apply hΦ₁_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine (Measure.eq_iff_forall_finset_map_evalFinset_eq (P := P.map Φ₁) (Q := P.map Φ₂)).mpr
    fun I ↦ ?_
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) hΦ₁_meas,
    Measure.map_map (ContinuousMap.measurable_evalFinset I) hΦ₂_meas]
  have h1 : ContinuousMap.evalFinset I ∘ Φ₁ = fun ω ↦ I.restrict (fun t ↦ B₁ t ω) := by
    ext ω t
    simp [Φ₁, ContinuousMap.evalFinset_apply]
  have h2 : ContinuousMap.evalFinset I ∘ Φ₂ = fun ω ↦ I.restrict (fun t ↦ B₂ t ω) := by
    ext ω t
    simp [Φ₂, ContinuousMap.evalFinset_apply]
  rw [h1, h2]
  exact (hB₁.hasLaw I).map_eq.trans (hB₂.hasLaw I).map_eq.symm

/-- **Exact 1D Brownian symmetric slab exit probability**: for any `IsBrownianReal B P` and `R > 0`,
the probability that `B` hits `R` strictly before hitting `-R` equals `1 / 2`. -/
theorem IsBrownianReal.probReal_levelPassageTime_lt_neg_eq_half {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {R : ℝ} (hR : 0 < R) :
    P.real {ω | levelPassageTime B R ω < levelPassageTime (fun t ω ↦ -B t ω) R ω} = 1 / 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, hW_bm, hcont, hzero, hmeas, hae⟩ := exists_clean_brownian_coord hB
  let Wneg : ℝ≥0 → Ω → ℝ := fun t ω ↦ -W t ω
  have hWneg_bm : IsBrownianReal Wneg P := hW_bm.neg
  have hcont_neg : ∀ ω, Continuous (Wneg · ω) := fun ω ↦ (hcont ω).neg
  have hmeas_neg : ∀ t, Measurable (Wneg t) := fun t ↦ (hmeas t).neg
  have hae_ev :
      {ω | levelPassageTime B R ω < levelPassageTime (fun t ω ↦ -B t ω) R ω} =ᵐ[P]
        {ω | levelPassageTime W R ω < levelPassageTime Wneg R ω} := by
    filter_upwards [hae] with ω hω
    have h1 : levelPassageTime B R ω = levelPassageTime W R ω := by
      simp only [levelPassageTime_def, hω]
    have h2 : levelPassageTime (fun t ω ↦ -B t ω) R ω = levelPassageTime Wneg R ω := by
      simp only [levelPassageTime_def, Wneg, hω]
    change levelPassageTime B R ω < levelPassageTime (fun t ω ↦ -B t ω) R ω ↔
      levelPassageTime W R ω < levelPassageTime Wneg R ω
    rw [h1, h2]
  rw [measureReal_congr hae_ev]
  -- Define the hitting functional on `C(ℝ≥0, ℝ)` so symmetry follows from `P.map Φ = P.map Φneg`.
  let τposC : C(ℝ≥0, ℝ) → WithTop ℝ≥0 :=
    levelPassageTime (fun t (f : C(ℝ≥0, ℝ)) ↦ f t) R
  let τnegC : C(ℝ≥0, ℝ) → WithTop ℝ≥0 :=
    levelPassageTime (fun t (f : C(ℝ≥0, ℝ)) ↦ -f t) R
  have hτposC_meas : Measurable τposC :=
    measurable_levelPassageTime (fun t ↦ ContinuousMap.measurable_eval t) (fun f ↦ f.continuous) R
  have hτnegC_meas : Measurable τnegC :=
    measurable_levelPassageTime (fun t ↦ (ContinuousMap.measurable_eval t).neg)
      (fun f ↦ f.continuous.neg) R
  let A : Set C(ℝ≥0, ℝ) := {f | τposC f < τnegC f}
  have hA_meas : MeasurableSet A := measurableSet_lt hτposC_meas hτnegC_meas
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ W t ω, hcont ω⟩
  let Φneg : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ Wneg t ω, hcont_neg ω⟩
  have hΦ_meas : Measurable Φ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hmeas t
  have hΦneg_meas : Measurable Φneg :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hmeas_neg t
  have hmap_eq : P.map Φ = P.map Φneg :=
    map_continuousMap_eq_of_isBrownianReal hW_bm hWneg_bm hcont hcont_neg hmeas hmeas_neg
  have hpre_pos : Φ ⁻¹' A = {ω | levelPassageTime W R ω < levelPassageTime Wneg R ω} := rfl
  have hpre_neg : Φneg ⁻¹' A = {ω | levelPassageTime Wneg R ω < levelPassageTime W R ω} := by
    ext ω
    have h1 : τposC (Φneg ω) = levelPassageTime Wneg R ω := rfl
    have h2 : τnegC (Φneg ω) = levelPassageTime W R ω := by
      simp only [τnegC, levelPassageTime_def, Φneg, Wneg, ContinuousMap.coe_mk, neg_neg]
    change τposC (Φneg ω) < τnegC (Φneg ω) ↔
      levelPassageTime Wneg R ω < levelPassageTime W R ω
    rw [h1, h2]
  have hsymm : P.real {ω | levelPassageTime W R ω < levelPassageTime Wneg R ω} =
      P.real {ω | levelPassageTime Wneg R ω < levelPassageTime W R ω} := by
    rw [← hpre_pos, ← hpre_neg, ← map_measureReal_apply hΦ_meas hA_meas,
      ← map_measureReal_apply hΦneg_meas hA_meas, hmap_eq]
  -- Almost surely, `levelPassageTime W R ω < ⊤` and the two hitting times cannot coincide.
  let hsm : ∀ t, StronglyMeasurable (W t) := fun t ↦ (hmeas t).stronglyMeasurable
  have hW_filt := hW_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hsm
  have hfin_pos : ∀ᵐ ω ∂P, levelPassageTime W R ω < ⊤ := by
    have hprob := hW_filt.prob_levelPassageTime_driftedBrownian_lt_top hcont hzero
      (le_rfl : (0 : ℝ) ≤ 0) hR
    rw [driftedBrownian_zero_one] at hprob
    exact (mem_ae_iff_prob_eq_one
      (measurableSet_lt (measurable_levelPassageTime hmeas hcont R) measurable_const)).mpr hprob
  have hdisj : Disjoint {ω | levelPassageTime W R ω < levelPassageTime Wneg R ω}
      {ω | levelPassageTime Wneg R ω < levelPassageTime W R ω} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact lt_asymm (Set.mem_ofPred_eq.mp h1) (Set.mem_ofPred_eq.mp h2)
  have hunion_ae :
      ({ω | levelPassageTime W R ω < levelPassageTime Wneg R ω} ∪
        {ω | levelPassageTime Wneg R ω < levelPassageTime W R ω}) =ᵐ[P] univ := by
    filter_upwards [hfin_pos] with ω hfin
    refine iff_of_true ?_ (mem_univ ω)
    rcases lt_trichotomy (levelPassageTime W R ω) (levelPassageTime Wneg R ω) with hlt | heq | hgt
    · exact Or.inl hlt
    · exfalso
      have hfin_neg : levelPassageTime Wneg R ω < ⊤ := heq ▸ hfin
      have h1 := (levelPassageTime_spec_of_lt_top (hcont ω) (by rw [hzero ω]; exact hR.le) hfin).1
      have h2 := (levelPassageTime_spec_of_lt_top (hcont_neg ω)
        (by simp [Wneg, hzero ω, hR.le]) hfin_neg).1
      rw [← heq] at h2
      dsimp only [Wneg] at h2
      linarith
    · exact Or.inr hgt
  have hm2 : MeasurableSet {ω | levelPassageTime Wneg R ω < levelPassageTime W R ω} :=
    measurableSet_lt (measurable_levelPassageTime hmeas_neg hcont_neg R)
      (measurable_levelPassageTime hmeas hcont R)
  have hsum : P.real {ω | levelPassageTime W R ω < levelPassageTime Wneg R ω} +
      P.real {ω | levelPassageTime Wneg R ω < levelPassageTime W R ω} = 1 := by
    rw [← measureReal_union hdisj hm2, measureReal_congr hunion_ae, probReal_univ]
  linarith

end SlabSymmetry

end ProbabilityTheory

namespace TauCeti.Probability

/-- **Exact symmetric slab exit probability for multidimensional Brownian motion**: for
`IsBrownianVector W P`, any coordinate `i : ι`, and `R > 0`, the probability that coordinate `W i`
hits `R` strictly before `-R` equals `1 / 2`. -/
theorem IsBrownianVector.probReal_slab_hit_pos_before_neg_eq_half {ι Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianVector W P) (i : ι) {R : ℝ} (hR : 0 < R) :
    P.real {ω | levelPassageTime (W i) R ω < levelPassageTime (fun t ω ↦ -W i t ω) R ω} =
      1 / 2 :=
  (hW.isBrownianReal i).probReal_levelPassageTime_lt_neg_eq_half hR

end TauCeti.Probability

/-! ### 4. Multidimensional Strong Markov Property -/

namespace ProbabilityTheory

section MultidimStrongMarkov

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ}

private def smDyadPoint (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

private lemma smDyadPoint_strictMono (n : ℕ) : StrictMono (smDyadPoint n) := by
  intro a b hab
  dsimp only [smDyadPoint]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private lemma smDyadPoint_mono (n : ℕ) : Monotone (smDyadPoint n) :=
  (smDyadPoint_strictMono n).monotone

private lemma smDyadicCeilTime_mem_range_of_ne_top (n : ℕ) {u : WithTop ℝ≥0} (hu : u ≠ ⊤) :
    ∃ k : ℕ, dyadicCeilTime n u = (smDyadPoint n k : WithTop ℝ≥0) := by
  cases u with
  | top => exact absurd rfl hu
  | coe r => exact ⟨⌈r * 2 ^ n⌉₊, dyadicCeilTime_coe n r⟩

private lemma smDyadicCeilTime_untopD_tendsto (u : WithTop ℝ≥0) :
    Tendsto (fun n ↦ (dyadicCeilTime n u).untopD 0) atTop (𝓝 (u.untopD 0)) := by
  cases u with
  | top => simp
  | coe r =>
    have htend := tendsto_dyadicCeilTime (r : WithTop ℝ≥0)
    have hcont : ContinuousAt (WithTop.untopD 0) (r : WithTop ℝ≥0) := by
      have heq : (WithTop.untopD (0 : ℝ≥0)) =ᶠ[𝓝 (r : WithTop ℝ≥0)] WithTop.untopA := by
        filter_upwards [isOpen_ne.mem_nhds (WithTop.coe_ne_top (a := r))] with x hx
        cases x with
        | top => exact absurd rfl hx
        | coe _ => rfl
      exact (WithTop.tendsto_untopA (WithTop.coe_ne_top (a := r))).congr' heq.symm
    exact hcont.tendsto.comp htend

private lemma smDyadicCell_eq_diff {τ : Ω → WithTop ℝ≥0} (n k : ℕ) :
    {ω | dyadicCeilTime n (τ ω) = (smDyadPoint n (k + 1) : WithTop ℝ≥0)} =
      {ω | dyadicCeilTime n (τ ω) ≤ (smDyadPoint n (k + 1) : WithTop ℝ≥0)} \
        {ω | dyadicCeilTime n (τ ω) ≤ (smDyadPoint n k : WithTop ℝ≥0)} := by
  ext ω
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
  constructor
  · intro h
    rw [h]
    exact ⟨le_rfl, WithTop.coe_lt_coe.mpr (smDyadPoint_strictMono n (Nat.lt_succ_self k))⟩
  · rintro ⟨hle, hgt⟩
    have hne : τ ω ≠ ⊤ := by
      intro htop
      rw [htop, dyadicCeilTime_top] at hle
      exact WithTop.not_top_le_coe _ hle
    obtain ⟨j, hj⟩ := smDyadicCeilTime_mem_range_of_ne_top n hne
    rw [hj] at hle hgt ⊢
    have hj1 : j ≤ k + 1 := (smDyadPoint_strictMono n).le_iff_le.mp (WithTop.coe_le_coe.mp hle)
    have hj0 : k < j := (smDyadPoint_strictMono n).lt_iff_lt.mp (WithTop.coe_lt_coe.mp hgt)
    rw [show j = k + 1 by omega]

private lemma smMeasurableSet_inter_dyadicCell {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (n k : ℕ) :
    MeasurableSet[ℱ (smDyadPoint n k)]
      (A ∩ {ω | dyadicCeilTime n (τ ω) = (smDyadPoint n k : WithTop ℝ≥0)}) := by
  have hτn : IsStoppingTime ℱ (fun ω ↦ dyadicCeilTime n (τ ω)) := hτ.dyadicCeilTime n
  have hA' : MeasurableSet[hτn.measurableSpace] A :=
    hτ.measurableSpace_mono hτn (fun ω ↦ le_dyadicCeilTime n (τ ω)) A hA
  cases k with
  | zero =>
    have hz : {ω | dyadicCeilTime n (τ ω) = (smDyadPoint n 0 : WithTop ℝ≥0)} =
        {ω | dyadicCeilTime n (τ ω) ≤ (smDyadPoint n 0 : WithTop ℝ≥0)} := by
      ext ω; simp [smDyadPoint]
    rw [hz]
    exact hA'.2 (smDyadPoint n 0)
  | succ k =>
    rw [smDyadicCell_eq_diff, inter_sdiff_distrib_left]
    exact (hA'.2 (smDyadPoint n (k + 1))).diff
      (ℱ.mono (smDyadPoint_mono n (Nat.le_succ k)) _ (hA'.2 (smDyadPoint n k)))

private lemma smMeasurable_eval_dyadicCeil {Y : ℝ≥0 → Ω → ℝ}
    (hY_meas : ∀ s, Measurable (Y s)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (n : ℕ) (t : ℝ≥0) :
    Measurable (fun ω ↦ Y (t + (dyadicCeilTime n (τ ω)).untopD 0) ω) := by
  let E : ℕ → Set Ω := fun k ↦ {ω | dyadicCeilTime n (τ ω) = (smDyadPoint n k : WithTop ℝ≥0)}
  have hE_meas (k : ℕ) : MeasurableSet (E k) := by
    have h := smMeasurableSet_inter_dyadicCell hτ MeasurableSet.univ n k
    simpa only [univ_inter] using ℱ.le (smDyadPoint n k) _ h
  let f : Ω → ℝ := fun ω ↦ Y (t + (dyadicCeilTime n (τ ω)).untopD 0) ω
  intro s hs
  have hEq : f ⁻¹' s =
      ((⋃ k, E k)ᶜ ∩ Y t ⁻¹' s) ∪ ⋃ k, (E k ∩ Y (t + smDyadPoint n k) ⁻¹' s) := by
    ext ω
    by_cases hmem : ω ∈ ⋃ k, E k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      have hfk : ∀ j, ω ∈ E j → f ω = Y (t + smDyadPoint n j) ω := fun j hj ↦ by
        dsimp only [f]; rw [show dyadicCeilTime n (τ ω) = (smDyadPoint n j : WithTop ℝ≥0) from hj]
        rfl
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hmem, not_true_eq_false,
        false_and, false_or, mem_iUnion]
      exact ⟨fun hfs ↦ ⟨k, hk, by rwa [← hfk k hk]⟩, fun ⟨j, hj, hgj⟩ ↦ by rwa [hfk j hj]⟩
    · have htop : τ ω = ⊤ := by
        by_contra hne
        obtain ⟨k, hk⟩ := smDyadicCeilTime_mem_range_of_ne_top n hne
        exact hmem (mem_iUnion.mpr ⟨k, hk⟩)
      have hf0 : f ω = Y t ω := by simp [f, htop]
      have hno : ∀ j, ω ∉ E j := fun j hj ↦ hmem (mem_iUnion.mpr ⟨j, hj⟩)
      simp [hno, hf0]
  rw [hEq]
  exact ((MeasurableSet.iUnion hE_meas).compl.inter (hY_meas t hs)).union
    (MeasurableSet.iUnion fun k ↦ (hE_meas k).inter (hY_meas (t + smDyadPoint n k) hs))

private lemma measure_inter_multidim_increments_det (hW : IsFilteredIndepPreBrownian ℱ W P)
    (K : Finset ι) (u : ℝ≥0) :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), Monotone t →
      ∀ (C : Set Ω), MeasurableSet[ℱ u] C →
      ∀ (s : K × Fin m → Set ℝ), (∀ p, MeasurableSet (s p)) →
        P (C ∩ ⋂ p : K × Fin m,
            {ω | W p.1.val (t p.2.succ + u) ω - W p.1.val (t p.2.castSucc + u) ω ∈ s p}) =
          P C * ∏ p : K × Fin m, gaussianReal 0 (t p.2.succ - t p.2.castSucc) (s p)
  | 0, _, _, C, _, _, _ => by simp
  | m + 1, t, ht, C, hC, s, hs => by
    have := hW.isProbabilityMeasure
    let t' : Fin (m + 1) → ℝ≥0 := fun j ↦ t j.castSucc
    have ht' : Monotone t' := fun j k hjk ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hjk)
    let s' : K × Fin m → Set ℝ := fun p ↦ s (p.1, p.2.castSucc)
    have hs' : ∀ p, MeasurableSet (s' p) := fun p ↦ hs (p.1, p.2.castSucc)
    let D : Set Ω :=
      C ∩ ⋂ p : K × Fin m,
        {ω | W p.1.val (t' p.2.succ + u) ω - W p.1.val (t' p.2.castSucc + u) ω ∈ s' p}
    let u₁ : ℝ≥0 := t (Fin.last m).castSucc + u
    let u₂ : ℝ≥0 := t (Fin.last m).succ + u
    have hu₁₂ : u₁ ≤ u₂ := add_le_add (ht (Fin.castSucc_le_succ _)) le_rfl
    let lastEv : Set Ω :=
      ⋂ k : K, {ω | W k.val u₂ ω - W k.val u₁ ω ∈ s (k, Fin.last m)}
    have hsplit :
        C ∩ (⋂ p : K × Fin (m + 1),
          {ω | W p.1.val (t p.2.succ + u) ω - W p.1.val (t p.2.castSucc + u) ω ∈ s p}) =
        D ∩ lastEv := by
      ext ω
      simp only [D, lastEv, u₁, u₂, mem_inter_iff, mem_iInter, mem_ofPred_eq, t', s', Prod.forall,
        Fin.forall_fin_succ', Fin.castSucc_succ, forall_and]
      tauto
    have hD_meas : MeasurableSet[ℱ u₁] D := by
      refine (ℱ.mono le_add_self _ hC).inter (MeasurableSet.iInter fun p ↦ ?_)
      have h1 : t' p.2.succ + u ≤ u₁ :=
        add_le_add (ht (Fin.le_def.mpr (Nat.succ_le_of_lt p.2.isLt))) le_rfl
      have h2 : t' p.2.castSucc + u ≤ u₁ :=
        add_le_add (ht (Fin.le_def.mpr p.2.isLt.le)) le_rfl
      have hm1 : Measurable[ℱ u₁] (W p.1.val (t' p.2.succ + u)) :=
        ((hW.2.2.1 p.1.val) _).mono (ℱ.mono h1) le_rfl
      have hm2 : Measurable[ℱ u₁] (W p.1.val (t' p.2.castSucc + u)) :=
        ((hW.2.2.1 p.1.val) _).mono (ℱ.mono h2) le_rfl
      exact (hm1.sub hm2) (hs' p)
    obtain ⟨hind_coord, hind_filt⟩ := hW.2.2.2 hu₁₂
    have hlast_meas : MeasurableSet[.comap (fun ω i ↦ W i u₂ ω - W i u₁ ω) inferInstance]
        lastEv := by
      refine ⟨(fun (f : ι → ℝ) (k : K) ↦ f k.val) ⁻¹' Set.univ.pi (fun k : K ↦ s (k, Fin.last m)),
        (measurable_pi_iff.mpr fun k : K ↦ measurable_pi_apply k.val)
          (MeasurableSet.univ_pi fun k ↦ hs (k, Fin.last m)), ?_⟩
      ext ω; simp [lastEv]
    have hfactor : P (D ∩ lastEv) = P D * P lastEv := by
      rw [Indep_iff] at hind_filt
      rw [inter_comm, hind_filt lastEv D hlast_meas hD_meas, mul_comm]
    have hlast_prod : P lastEv =
        ∏ k : K, gaussianReal 0 (t (Fin.last m).succ - t (Fin.last m).castSucc)
          (s (k, Fin.last m)) := by
      have hindK : iIndepFun (fun (k : K) ω ↦ W k.val u₂ ω - W k.val u₁ ω) P :=
        hind_coord.precomp Subtype.val_injective
      change P (⋂ k : K, (fun ω ↦ W k.val u₂ ω - W k.val u₁ ω) ⁻¹' s (k, Fin.last m)) = _
      rw [hindK.meas_iInter (fun k ↦ ⟨s (k, Fin.last m), hs (k, Fin.last m), rfl⟩)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hsub : u₂ - u₁ = t (Fin.last m).succ - t (Fin.last m).castSucc :=
        add_tsub_add_eq_tsub_right _ _ _
      have hlaw := (hW.2.1 k.val).hasLaw_sub_of_le hu₁₂
      rw [hsub] at hlaw
      exact hlaw.measure_eq (hs (k, Fin.last m))
    have hPD := measure_inter_multidim_increments_det hW K u m t' ht' C hC s' hs'
    have hprod_eq :
        (∏ p : K × Fin m, gaussianReal 0 (t' p.2.succ - t' p.2.castSucc) (s' p)) *
        (∏ k : K, gaussianReal 0 (t (Fin.last m).succ - t (Fin.last m).castSucc)
          (s (k, Fin.last m))) =
        ∏ p : K × Fin (m + 1), gaussianReal 0 (t p.2.succ - t p.2.castSucc) (s p) := by
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Fin.prod_univ_castSucc]
      exact congrArg (· * _)
        (Finset.prod_congr rfl fun j _ ↦ by simp only [t', s', Fin.castSucc_succ])
    rw [hsplit, hfactor, hPD, hlast_prod, mul_assoc, hprod_eq]

private lemma map_restrict_multidim_shifted_increments_det
    (hW : IsFilteredIndepPreBrownian ℱ W P) (K : Finset ι) (u : ℝ≥0)
    {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t)
    {C : Set Ω} (hC : MeasurableSet[ℱ u] C) :
    (P.restrict C).map
        (fun ω (p : K × Fin m) ↦ W p.1.val (t p.2.succ + u) ω - W p.1.val (t p.2.castSucc + u) ω) =
      P C • Measure.pi (fun p : K × Fin m ↦ gaussianReal 0 (t p.2.succ - t p.2.castSucc)) := by
  have := hW.isProbabilityMeasure
  let Δ : Ω → K × Fin m → ℝ := fun ω p ↦
    W p.1.val (t p.2.succ + u) ω - W p.1.val (t p.2.castSucc + u) ω
  have hΔ_meas : Measurable Δ :=
    measurable_pi_iff.mpr fun p ↦
      (((hW.2.2.1 p.1.val) _).mono (ℱ.le _) le_rfl).sub
        (((hW.2.2.1 p.1.val) _).mono (ℱ.le _) le_rfl)
  let γ : K × Fin m → Measure ℝ := fun p ↦ gaussianReal 0 (t p.2.succ - t p.2.castSucc)
  by_cases hPC : P C = 0
  · simp [Measure.restrict_eq_zero.mpr hPC, hPC]
  · have hPC_top : P C ≠ ⊤ := measure_ne_top P C
    have hprob : IsProbabilityMeasure ((P C)⁻¹ • (P.restrict C)) :=
      ⟨by simp [ENNReal.inv_mul_cancel hPC hPC_top]⟩
    have hpi : ((P C)⁻¹ • (P.restrict C)).map Δ = Measure.pi γ := by
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hΔ_meas (MeasurableSet.univ_pi hs), smul_apply,
        Measure.restrict_apply (hΔ_meas (MeasurableSet.univ_pi hs)), smul_eq_mul, inter_comm]
      have hpre : Δ ⁻¹' Set.univ.pi s =
          ⋂ p : K × Fin m,
            {ω | W p.1.val (t p.2.succ + u) ω - W p.1.val (t p.2.castSucc + u) ω ∈ s p} := by
        ext ω; simp [Δ]
      rw [hpre, measure_inter_multidim_increments_det hW K u m t ht C hC s hs, ← mul_assoc,
        ENNReal.inv_mul_cancel hPC hPC_top, one_mul]
    refine Measure.ext fun S hS ↦ ?_
    have hS_eq := congrArg (fun ν : Measure (K × Fin m → ℝ) ↦ ν S) hpi
    rw [Measure.map_apply hΔ_meas hS, smul_apply, smul_eq_mul] at hS_eq ⊢
    rw [← hS_eq, ← mul_assoc, ENNReal.mul_inv_cancel hPC hPC_top, one_mul]

private lemma map_restrict_multidim_shiftedBrownian_increments
    (hW : IsFilteredIndepPreBrownian ℱ W P) (K : Finset ι)
    (hcont : ∀ i : K, ∀ᵐ ω ∂P, Continuous (W i.val · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map
        (fun ω (p : K × Fin m) ↦ shiftedBrownian (W p.1.val) τ (t p.2.succ) ω -
          shiftedBrownian (W p.1.val) τ (t p.2.castSucc) ω) =
      P A • Measure.pi (fun p : K × Fin m ↦ gaussianReal 0 (t p.2.succ - t p.2.castSucc)) := by
  have := hW.isProbabilityMeasure
  let γ : Measure (K × Fin m → ℝ) :=
    Measure.pi (fun p : K × Fin m ↦ gaussianReal 0 (t p.2.succ - t p.2.castSucc))
  let Δn : ℕ → Ω → K × Fin m → ℝ := fun n ω p ↦
    W p.1.val (t p.2.succ + (dyadicCeilTime n (τ ω)).untopD 0) ω -
      W p.1.val (t p.2.castSucc + (dyadicCeilTime n (τ ω)).untopD 0) ω
  let Δ : Ω → K × Fin m → ℝ := fun ω p ↦
    shiftedBrownian (W p.1.val) τ (t p.2.succ) ω - shiftedBrownian (W p.1.val) τ (t p.2.castSucc) ω
  have hW_meas : ∀ (k : K) s, Measurable (W k.val s) :=
    fun k s ↦ ((hW.2.2.1 k.val) s).mono (ℱ.le s) le_rfl
  have hΔn_meas (n : ℕ) : Measurable (Δn n) :=
    measurable_pi_iff.mpr fun p ↦
      (smMeasurable_eval_dyadicCeil (hW_meas p.1) hτ n (t p.2.succ)).sub
        (smMeasurable_eval_dyadicCeil (hW_meas p.1) hτ n (t p.2.castSucc))
  have hΔ_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Δn n ω) atTop (𝓝 (Δ ω)) := by
    filter_upwards [ae_all_iff.mpr hcont] with ω hω
    rw [tendsto_pi_nhds]
    intro p
    have htend := smDyadicCeilTime_untopD_tendsto (τ ω)
    have h1 : Tendsto (fun n ↦ W p.1.val (t p.2.succ + (dyadicCeilTime n (τ ω)).untopD 0) ω)
        atTop (𝓝 (W p.1.val (t p.2.succ + (τ ω).untopD 0) ω)) :=
      ((hω p.1).tendsto _).comp (tendsto_const_nhds.add htend)
    have h2 : Tendsto (fun n ↦ W p.1.val (t p.2.castSucc + (dyadicCeilTime n (τ ω)).untopD 0) ω)
        atTop (𝓝 (W p.1.val (t p.2.castSucc + (τ ω).untopD 0) ω)) :=
      ((hω p.1).tendsto _).comp (tendsto_const_nhds.add htend)
    have hsub : W p.1.val (t p.2.succ + (τ ω).untopD 0) ω -
        W p.1.val (t p.2.castSucc + (τ ω).untopD 0) ω = Δ ω p := by
      simp only [Δ, shiftedBrownian_apply]; ring
    simpa only [hsub] using h1.sub h2
  have hΔ_aemeas_A : AEMeasurable Δ (P.restrict A) :=
    (aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n ↦ (hΔn_meas n).aemeasurable) hΔ_tend).restrict
  have hint_eq (g : (K × Fin m → ℝ) →ᵇ ℝ) :
      ∫ x, g x ∂((P.restrict A).map Δ) = ∫ x, g x ∂(P A • γ) := by
    have hg_step (n : ℕ) : ∫ ω in A, g (Δn n ω) ∂P = P.real A * ∫ x, g x ∂γ := by
      let E : ℕ → Set Ω := fun k ↦ {ω | dyadicCeilTime n (τ ω) = (smDyadPoint n k : WithTop ℝ≥0)}
      have hE_disj : Pairwise (Function.onFun Disjoint E) := fun j k hjk ↦ by
        rw [Function.onFun, Set.disjoint_left]
        intro ω hωj hωk
        exact hjk ((smDyadPoint_strictMono n).injective
          (WithTop.coe_injective (hωj.symm.trans hωk)))
      have hAE_filt (k : ℕ) : MeasurableSet[ℱ (smDyadPoint n k)] (A ∩ E k) :=
        smMeasurableSet_inter_dyadicCell hτ hA n k
      have hAE_meas (k : ℕ) : MeasurableSet (A ∩ E k) := ℱ.le (smDyadPoint n k) _ (hAE_filt k)
      have hAE_disj : Pairwise (Function.onFun Disjoint fun k ↦ A ∩ E k) :=
        fun j k hjk ↦ (hE_disj hjk).mono inter_subset_right inter_subset_right
      have hA_ae : (A : Set Ω) =ᵐ[P] ⋃ k, (A ∩ E k) := by
        rw [← inter_iUnion]
        filter_upwards [hτ_fin] with ω hω
        obtain ⟨k, hk⟩ := smDyadicCeilTime_mem_range_of_ne_top n hω
        exact ⟨fun h ↦ ⟨h, mem_iUnion.mpr ⟨k, hk⟩⟩, fun h ↦ h.1⟩
      have hg_int : Integrable (fun ω ↦ g (Δn n ω)) P :=
        Integrable.of_bound (g.continuous.measurable.comp (hΔn_meas n)).aestronglyMeasurable ‖g‖
          (Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _)
      have hterm (k : ℕ) : ∫ ω in A ∩ E k, g (Δn n ω) ∂P = P.real (A ∩ E k) * ∫ x, g x ∂γ := by
        have hcongr : EqOn (fun ω ↦ g (Δn n ω))
            (fun ω ↦ g (fun p : K × Fin m ↦ W p.1.val (t p.2.succ + smDyadPoint n k) ω -
              W p.1.val (t p.2.castSucc + smDyadPoint n k) ω)) (A ∩ E k) := by
          intro ω hω
          have hk : dyadicCeilTime n (τ ω) = (smDyadPoint n k : WithTop ℝ≥0) := hω.2
          exact congrArg g (funext fun p ↦ by dsimp only [Δn]; rw [hk]; rfl)
        rw [setIntegral_congr_fun (hAE_meas k) hcongr]
        have hmap := map_restrict_multidim_shifted_increments_det hW K (smDyadPoint n k) t ht
          (hAE_filt k)
        have hmeas_k : Measurable (fun ω (p : K × Fin m) ↦
            W p.1.val (t p.2.succ + smDyadPoint n k) ω -
              W p.1.val (t p.2.castSucc + smDyadPoint n k) ω) :=
          measurable_pi_iff.mpr fun p ↦ (hW_meas p.1 _).sub (hW_meas p.1 _)
        rw [← integral_map hmeas_k.aemeasurable g.continuous.aestronglyMeasurable, hmap,
          integral_smul_measure]
        simp [Measure.real, smul_eq_mul, γ]
      rw [setIntegral_congr_set hA_ae, integral_iUnion hAE_meas hAE_disj hg_int.integrableOn]
      simp_rw [hterm, tsum_mul_right]
      congr 1
      have hsum_P : ∑' k, P (A ∩ E k) = P A := by
        rw [← measure_iUnion hAE_disj hAE_meas, measure_congr hA_ae]
      simp only [Measure.real, ← hsum_P]
      exact (ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top P _).symm
    have hlim : Tendsto (fun n ↦ ∫ ω in A, g (Δn n ω) ∂P) atTop (𝓝 (∫ ω in A, g (Δ ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
        (fun n ↦ (g.continuous.measurable.comp (hΔn_meas n)).aestronglyMeasurable)
        (integrable_const ‖g‖) (fun _ ↦ Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _) ?_
      filter_upwards [ae_restrict_of_ae hΔ_tend] with _ hω
      exact (g.continuous.tendsto _).comp hω
    have hEq_A : ∫ ω in A, g (Δ ω) ∂P = P.real A * ∫ x, g x ∂γ :=
      tendsto_nhds_unique hlim (by simp_rw [hg_step]; exact tendsto_const_nhds)
    rw [integral_map hΔ_aemeas_A g.continuous.aestronglyMeasurable, hEq_A, integral_smul_measure]
    simp [Measure.real, smul_eq_mul]
  have hfin1 : IsFiniteMeasure ((P.restrict A).map Δ) :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hΔ_aemeas_A MeasurableSet.univ]
      exact measure_lt_top _ _⟩
  have hfin2 : IsFiniteMeasure (P A • γ) := ⟨by simp⟩
  let μ₁ : FiniteMeasure (K × Fin m → ℝ) := ⟨(P.restrict A).map Δ, hfin1⟩
  let μ₂ : FiniteMeasure (K × Fin m → ℝ) := ⟨P A • γ, hfin2⟩
  exact congrArg Subtype.val (FiniteMeasure.ext_of_forall_integral_eq (μ := μ₁) (ν := μ₂) hint_eq)

private lemma telescoping_shiftedBrownian_eq {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {m : ℕ} (e : Fin (m + 1) → ℝ≥0) (he0 : e 0 = 0) (ω : Ω) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (∑ j : Fin m, if (j : ℕ) < k then
          shiftedBrownian Y τ (e j.succ) ω - shiftedBrownian Y τ (e j.castSucc) ω else 0) =
        shiftedBrownian Y τ (e ⟨k, Nat.lt_succ_of_le hk⟩) ω
  | 0, _ => by simp [he0]
  | k + 1, hk => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    let kFin : Fin m := ⟨k, hk⟩
    have hsplit : (∑ j : Fin m, if (j : ℕ) < k + 1 then
          shiftedBrownian Y τ (e j.succ) ω - shiftedBrownian Y τ (e j.castSucc) ω else 0) =
        (∑ j : Fin m, if (j : ℕ) < k then
          shiftedBrownian Y τ (e j.succ) ω - shiftedBrownian Y τ (e j.castSucc) ω else 0) +
        (shiftedBrownian Y τ (e kFin.succ) ω - shiftedBrownian Y τ (e kFin.castSucc) ω) := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hfilter : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k + 1) =
          insert kFin (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kFin]
        omega
      have hnotmem : kFin ∉ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k) := by simp [kFin]
      rw [hfilter, Finset.sum_insert hnotmem, add_comm]
    rw [hsplit, telescoping_shiftedBrownian_eq e he0 ω k hk']
    have hcs : kFin.castSucc = ⟨k, Nat.lt_succ_of_le hk'⟩ := rfl
    have hsc : kFin.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    rw [hcs, hsc]
    ring

/-- **Multidimensional strong Markov pre-Brownian property**: for `IsFilteredIndepPreBrownian ℱ W P`
with almost-surely continuous coordinate paths and an almost-surely finite `ℱ`-stopping time `τ`,
`fun i ↦ shiftedBrownian (W i) τ` satisfies `IsPreBrownianVector` under `P`. -/
theorem IsFilteredIndepPreBrownian.isPreBrownianVector_shiftedBrownian
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcont : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsPreBrownianVector (fun i ↦ shiftedBrownian (W i) τ) P := by
  classical
  have := hW.isProbabilityMeasure
  have hcoord : ∀ i, IsBrownianReal (shiftedBrownian (W i) τ) P := fun i ↦
    (hW.coord_isFilteredPreBrownianReal i).isBrownianReal_shiftedBrownian (hcont i) hτ hτ_fin
  have hgauss_grid (K : Finset ι) (I : Finset ℝ≥0) :
      ∃ (m : ℕ) (e : Fin (m + 1) ↪o ℝ≥0), e 0 = 0 ∧
        I ⊆ Finset.image e Finset.univ ∧
        HasLaw (fun ω (p : K × Fin m) ↦ shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
            shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω)
          (Measure.pi fun p : K × Fin m ↦ gaussianReal 0 (e p.2.succ - e p.2.castSucc)) P ∧
        iIndepFun (fun (p : K × Fin m) ω ↦ shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
            shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω) P := by
    let J : Finset ℝ≥0 := insert 0 I
    have h0J : (0 : ℝ≥0) ∈ J := Finset.mem_insert_self 0 I
    have hJ_pos : 0 < J.card := Finset.card_pos.mpr ⟨0, h0J⟩
    let m : ℕ := J.card - 1
    have hm : J.card = m + 1 := (Nat.sub_add_cancel hJ_pos).symm
    let e : Fin (m + 1) ↪o ℝ≥0 := J.orderEmbOfFin hm
    have he0 : e 0 = 0 := by
      have h0_range : (0 : ℝ≥0) ∈ Set.range e := by rw [J.range_orderEmbOfFin hm]; exact h0J
      obtain ⟨j, hj⟩ := Set.mem_range.mp h0_range
      exact le_antisymm (by simpa [hj] using e.monotone (Fin.zero_le j)) bot_le
    have hsubI : I ⊆ Finset.image e Finset.univ := by
      intro u hu
      rw [Finset.mem_image]
      have hmem : (u : ℝ≥0) ∈ Set.range e := by
        rw [J.range_orderEmbOfFin hm]; exact Finset.mem_insert_of_mem hu
      obtain ⟨j, hj⟩ := Set.mem_range.mp hmem
      exact ⟨j, Finset.mem_univ j, hj⟩
    let Δn : ℕ → Ω → K × Fin m → ℝ := fun n ω p ↦
      W p.1.val (e p.2.succ + (dyadicCeilTime n (τ ω)).untopD 0) ω -
        W p.1.val (e p.2.castSucc + (dyadicCeilTime n (τ ω)).untopD 0) ω
    have hW_meas : ∀ (k : K) s, Measurable (W k.val s) :=
      fun k s ↦ ((hW.2.2.1 k.val) s).mono (ℱ.le s) le_rfl
    have hΔ_ae : AEMeasurable (fun ω (p : K × Fin m) ↦
        shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
          shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω) P := by
      refine aemeasurable_of_tendsto_metrizable_ae atTop (f := Δn)
        (fun n ↦ (measurable_pi_iff.mpr fun (p : K × Fin m) ↦
          (smMeasurable_eval_dyadicCeil (hW_meas p.1) hτ n (e p.2.succ)).sub
            (smMeasurable_eval_dyadicCeil (hW_meas p.1) hτ n (e p.2.castSucc))).aemeasurable) ?_
      filter_upwards [ae_all_iff.mpr fun k : K ↦ hcont k.val] with ω hω
      rw [tendsto_pi_nhds]
      intro p
      have htend := smDyadicCeilTime_untopD_tendsto (τ ω)
      have h1 : Tendsto (fun n ↦ W p.1.val (e p.2.succ + (dyadicCeilTime n (τ ω)).untopD 0) ω)
          atTop (𝓝 (W p.1.val (e p.2.succ + (τ ω).untopD 0) ω)) :=
        ((hω p.1).tendsto _).comp (tendsto_const_nhds.add htend)
      have h2 : Tendsto (fun n ↦ W p.1.val (e p.2.castSucc + (dyadicCeilTime n (τ ω)).untopD 0) ω)
          atTop (𝓝 (W p.1.val (e p.2.castSucc + (τ ω).untopD 0) ω)) :=
        ((hω p.1).tendsto _).comp (tendsto_const_nhds.add htend)
      have hsub : W p.1.val (e p.2.succ + (τ ω).untopD 0) ω -
          W p.1.val (e p.2.castSucc + (τ ω).untopD 0) ω =
          shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
            shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω := by
        simp only [shiftedBrownian_apply]; ring
      simpa only [hsub] using h1.sub h2
    have hmap := map_restrict_multidim_shiftedBrownian_increments hW K (fun k ↦ hcont k.val)
      hτ hτ_fin e e.monotone MeasurableSet.univ
    have hlaw : HasLaw (fun ω (p : K × Fin m) ↦ shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
          shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω)
        (Measure.pi fun p : K × Fin m ↦ gaussianReal 0 (e p.2.succ - e p.2.castSucc)) P :=
      ⟨hΔ_ae, by simpa only [Measure.restrict_univ, measure_univ, one_smul] using hmap⟩
    have hind_p : iIndepFun (fun (p : K × Fin m) ω ↦
        shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
          shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω) P := by
      let Δp : K × Fin m → Ω → ℝ := fun p ω ↦
        shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
          shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω
      have hΔp_ae (p : K × Fin m) : AEMeasurable (Δp p) P :=
        (measurable_pi_apply p).comp_aemeasurable hlaw.aemeasurable
      have hΔp_map (p : K × Fin m) :
          P.map (Δp p) = gaussianReal 0 (e p.2.succ - e p.2.castSucc) := by
        have hmp := measurePreserving_eval
          (fun r : K × Fin m ↦ gaussianReal 0 (e r.2.succ - e r.2.castSucc)) p
        have h1 := hmp.map_eq
        rw [← hlaw.map_eq,
          AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply p).aemeasurable
            hlaw.aemeasurable] at h1
        exact h1
      rw [iIndepFun_iff_map_fun_eq_pi_map hΔp_ae]
      simpa only [hΔp_map] using hlaw.map_eq
    exact ⟨m, e, he0, hsubI, hlaw, hind_p⟩
  have hjoint : IsGaussianProcess
      (fun (q : (i : ι) × ℝ≥0) ω ↦ shiftedBrownian (W q.1) τ q.2 ω) P := by
    refine ⟨fun J ↦ ?_⟩
    let K : Finset ι := J.image Sigma.fst
    let I : Finset ℝ≥0 := J.image Sigma.snd
    obtain ⟨m, e, he0, hsubI, hlaw, hind_p⟩ := hgauss_grid K I
    have hgp_p : ∀ p : K × Fin m, HasGaussianLaw (fun ω ↦
        shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
          shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω) P := fun p ↦ by
      have hmp := measurePreserving_eval
        (fun r : K × Fin m ↦ gaussianReal 0 (e r.2.succ - e r.2.castSucc)) p
      have hmap_p : P.map (fun ω ↦ shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
          shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω) =
          gaussianReal 0 (e p.2.succ - e p.2.castSucc) := by
        have h1 := hmp.map_eq
        rw [← hlaw.map_eq,
          AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply p).aemeasurable
            hlaw.aemeasurable] at h1
        exact h1
      exact ⟨(measurable_pi_apply p).comp_aemeasurable hlaw.aemeasurable,
        by rw [hmap_p]; infer_instance⟩
    have hgauss_Δ : HasGaussianLaw (fun ω (p : K × Fin m) ↦
        shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
          shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω) P :=
      hind_p.hasGaussianLaw hgp_p
    let idx : J → Fin (m + 1) := fun q ↦
      (Finset.mem_image.mp (hsubI (Finset.mem_image_of_mem Sigma.snd q.property))).choose
    have hidx (q : J) : e (idx q) = q.val.2 :=
      (Finset.mem_image.mp (hsubI (Finset.mem_image_of_mem Sigma.snd q.property))).choose_spec.2
    let L : (K × Fin m → ℝ) →L[ℝ] (J → ℝ) :=
      { toFun x q := ∑ j : Fin m,
          if (j : ℕ) < (idx q).val then
            x (⟨q.val.1, Finset.mem_image_of_mem Sigma.fst q.property⟩, j)
          else 0
        map_add' _ _ := by
          ext q
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        map_smul' _ _ := by
          ext q
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        cont := continuous_pi fun q ↦ continuous_finsetSum _ fun j _ ↦ by
          by_cases h : (j : ℕ) < (idx q).val
          · simpa only [h, ↓reduceIte] using continuous_apply _
          · simpa only [h, ↓reduceIte] using continuous_const }
    have hL_eq : (fun ω ↦ J.restrict fun q ↦ shiftedBrownian (W q.1) τ q.2 ω) =
        L ∘ (fun ω (p : K × Fin m) ↦ shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
          shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω) := by
      ext ω q
      dsimp only [Finset.restrict_def, Function.comp_apply, L, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hidx q]
      exact (telescoping_shiftedBrownian_eq e he0 ω (idx q).val
        (Nat.le_of_lt_succ (idx q).isLt)).symm
    rw [hL_eq]
    exact hgauss_Δ.map L
  refine ⟨fun i ↦ (hcoord i).toIsPreBrownianReal,
    hjoint.iIndepFun_of_covariance_eq_zero (fun i t ↦ (hcoord i).aemeasurable t)
      fun i j hij s t ↦ ?_⟩
  let K : Finset ι := {i, j}
  let I : Finset ℝ≥0 := {s, t}
  obtain ⟨m, e, he0, hsubI, hlaw, hind_p⟩ := hgauss_grid K I
  let ki : K := ⟨i, by simp [K]⟩
  let kj : K := ⟨j, by simp [K]⟩
  let idxs : Fin (m + 1) := (Finset.mem_image.mp (hsubI (by simp [I] : s ∈ I))).choose
  have hidxs : e idxs = s := (Finset.mem_image.mp (hsubI (by simp [I] : s ∈ I))).choose_spec.2
  let idxt : Fin (m + 1) := (Finset.mem_image.mp (hsubI (by simp [I] : t ∈ I))).choose
  have hidxt : e idxt = t := (Finset.mem_image.mp (hsubI (by simp [I] : t ∈ I))).choose_spec.2
  let S₁ : Finset (K × Fin m) := Finset.univ.image (fun r : Fin m ↦ (ki, r))
  let S₂ : Finset (K × Fin m) := Finset.univ.image (fun r : Fin m ↦ (kj, r))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨r2, _, heq⟩ := Finset.mem_image.mp hp2
    exact hij (congrArg Subtype.val (Prod.mk.inj heq).1).symm
  have hind_blocks := hind_p.indepFun_finset₀ S₁ S₂ hdisj
    (fun p ↦ (measurable_pi_apply p).comp_aemeasurable hlaw.aemeasurable)
  let φ₁ : (S₁ → ℝ) → ℝ := fun x ↦
    ∑ r : Fin m, if (r : ℕ) < idxs.val then
      x ⟨(ki, r), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ else 0
  let φ₂ : (S₂ → ℝ) → ℝ := fun x ↦
    ∑ r : Fin m, if (r : ℕ) < idxt.val then
      x ⟨(kj, r), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ else 0
  have hφ₁_meas : Measurable φ₁ :=
    Finset.measurable_sum _ fun r _ ↦ by
      by_cases h : (r : ℕ) < idxs.val
      · simpa only [h, ↓reduceIte] using measurable_pi_apply _
      · simpa only [h, ↓reduceIte] using measurable_const
  have hφ₂_meas : Measurable φ₂ :=
    Finset.measurable_sum _ fun r _ ↦ by
      by_cases h : (r : ℕ) < idxt.val
      · simpa only [h, ↓reduceIte] using measurable_pi_apply _
      · simpa only [h, ↓reduceIte] using measurable_const
  have hind_ij : IndepFun (shiftedBrownian (W i) τ s) (shiftedBrownian (W j) τ t) P := by
    have h1 : shiftedBrownian (W i) τ s =
        φ₁ ∘ fun ω (p : S₁) ↦
          shiftedBrownian (W p.val.1.val) τ (e p.val.2.succ) ω -
            shiftedBrownian (W p.val.1.val) τ (e p.val.2.castSucc) ω := by
      ext ω
      dsimp only [Function.comp_apply, φ₁, ki]
      rw [← hidxs]
      exact (telescoping_shiftedBrownian_eq e he0 ω idxs.val (Nat.le_of_lt_succ idxs.isLt)).symm
    have h2 : shiftedBrownian (W j) τ t =
        φ₂ ∘ fun ω (p : S₂) ↦
          shiftedBrownian (W p.val.1.val) τ (e p.val.2.succ) ω -
            shiftedBrownian (W p.val.1.val) τ (e p.val.2.castSucc) ω := by
      ext ω
      dsimp only [Function.comp_apply, φ₂, kj]
      rw [← hidxt]
      exact (telescoping_shiftedBrownian_eq e he0 ω idxt.val (Nat.le_of_lt_succ idxt.isLt)).symm
    rw [h1, h2]
    exact hind_blocks.comp hφ₁_meas hφ₂_meas
  exact hind_ij.covariance_eq_zero
    ((hcoord i).toIsPreBrownianReal.hasLaw_eval s).hasGaussianLaw.memLp_two
    ((hcoord j).toIsPreBrownianReal.hasLaw_eval t).hasGaussianLaw.memLp_two

/-- **Multidimensional strong Markov Brownian property**: for `IsFilteredIndepPreBrownian ℱ W P`
with almost-surely continuous coordinate paths and an almost-surely finite `ℱ`-stopping time `τ`,
`fun i ↦ shiftedBrownian (W i) τ` satisfies `IsBrownianVector` under `P`. -/
theorem IsFilteredIndepPreBrownian.isBrownianVector_shiftedBrownian
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcont : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsBrownianVector (fun i ↦ shiftedBrownian (W i) τ) P :=
  ⟨hW.isPreBrownianVector_shiftedBrownian hcont hτ hτ_fin, fun i ↦
    ((hW.coord_isFilteredPreBrownianReal i).isBrownianReal_shiftedBrownian
      (hcont i) hτ hτ_fin).cont⟩

/-- **Multidimensional strong Markov independence**: if `W` satisfies
`IsFilteredIndepPreBrownian ℱ W P` with everywhere-continuous coordinate sample paths and `τ` is an
almost-surely finite `ℱ`-stopping time, then the entire shifted multidimensional process
`ω ↦ (i ↦ t ↦ shiftedBrownian (W i) τ t ω)` is independent of `hτ.measurableSpace`. -/
theorem IsFilteredIndepPreBrownian.indep_shiftedBrownian_stoppedMeasurableSpace
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcont : ∀ i ω, Continuous (W i · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    Indep (.comap (fun ω i t ↦ shiftedBrownian (W i) τ t ω) inferInstance)
      hτ.measurableSpace P := by
  classical
  have := hW.isProbabilityMeasure
  have hsh_meas : ∀ i t, Measurable (shiftedBrownian (W i) τ t) := fun i t ↦
    measurable_shiftedBrownian (fun s ↦ ((hW.2.2.1 i) s).mono (ℱ.le s) le_rfl) (hcont i) hτ t
  have hcomap_eq :
      MeasurableSpace.comap (fun ω i t ↦ shiftedBrownian (W i) τ t ω) inferInstance =
        ⨆ KI : Finset ι × Finset ℝ≥0,
          MeasurableSpace.comap
            (fun ω (p : KI.1 × KI.2) ↦ shiftedBrownian (W p.1.val) τ p.2.val ω) inferInstance := by
    apply le_antisymm
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun i ↦ ?_
      rw [MeasurableSpace.comap_comp, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun t ↦ ?_
      refine le_iSup_of_le (({i} : Finset ι), ({t} : Finset ℝ≥0)) ?_
      rw [MeasurableSpace.comap_comp]
      have heq : ((fun b : ℝ≥0 → ℝ ↦ b t) ∘ (fun b : ι → ℝ≥0 → ℝ ↦ b i) ∘
            fun ω j s ↦ shiftedBrownian (W j) τ s ω) =
          (fun x : ({i} : Finset ι) × ({t} : Finset ℝ≥0) → ℝ ↦
            x (⟨i, Finset.mem_singleton_self i⟩, ⟨t, Finset.mem_singleton_self t⟩)) ∘
            (fun ω (p : ({i} : Finset ι) × ({t} : Finset ℝ≥0)) ↦
              shiftedBrownian (W p.1.val) τ p.2.val ω) := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    · refine iSup_le fun KI ↦ ?_
      have heq : (fun ω (p : KI.1 × KI.2) ↦ shiftedBrownian (W p.1.val) τ p.2.val ω) =
          (fun (x : ι → ℝ≥0 → ℝ) (p : KI.1 × KI.2) ↦ x p.1.val p.2.val) ∘
            (fun ω i t ↦ shiftedBrownian (W i) τ t ω) := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_pi_iff.mpr fun p : KI.1 × KI.2 ↦
          (measurable_pi_apply p.2.val).comp (measurable_pi_apply p.1.val)).comap_le
  rw [hcomap_eq]
  refine indep_iSup_of_directed_le (fun KI ↦ ?_) (fun KI ↦ ?_) hτ.measurableSpace_le ?_
  · let K := KI.1
    let I := KI.2
    let J : Finset ℝ≥0 := insert 0 I
    have h0J : (0 : ℝ≥0) ∈ J := Finset.mem_insert_self 0 I
    have hJ_pos : 0 < J.card := Finset.card_pos.mpr ⟨0, h0J⟩
    let m : ℕ := J.card - 1
    have hm : J.card = m + 1 := (Nat.sub_add_cancel hJ_pos).symm
    let e : Fin (m + 1) ↪o ℝ≥0 := J.orderEmbOfFin hm
    have he0 : e 0 = 0 := by
      have h0_range : (0 : ℝ≥0) ∈ Set.range e := by rw [J.range_orderEmbOfFin hm]; exact h0J
      obtain ⟨j, hj⟩ := Set.mem_range.mp h0_range
      exact le_antisymm (by simpa [hj] using e.monotone (Fin.zero_le j)) bot_le
    let Δ : Ω → K × Fin m → ℝ := fun ω p ↦
      shiftedBrownian (W p.1.val) τ (e p.2.succ) ω -
        shiftedBrownian (W p.1.val) τ (e p.2.castSucc) ω
    have hΔ_meas : Measurable Δ :=
      measurable_pi_iff.mpr fun p ↦ (hsh_meas p.1.val _).sub (hsh_meas p.1.val _)
    have hΔ_indep : Indep (.comap Δ inferInstance) hτ.measurableSpace P := by
      rw [Indep_iff]
      rintro _ A ⟨S, hS, rfl⟩ hA
      have hmapA := map_restrict_multidim_shiftedBrownian_increments hW K
        (fun k ↦ Eventually.of_forall (hcont k.val)) hτ hτ_fin e e.monotone hA
      have hmapU := map_restrict_multidim_shiftedBrownian_increments hW K
        (fun k ↦ Eventually.of_forall (hcont k.val)) hτ hτ_fin e e.monotone MeasurableSet.univ
      rw [Measure.restrict_univ, measure_univ, one_smul] at hmapU
      have hleft : P (Δ ⁻¹' S ∩ A) = ((P.restrict A).map Δ) S := by
        rw [Measure.map_apply hΔ_meas hS, Measure.restrict_apply (hΔ_meas hS)]
      have hright : P (Δ ⁻¹' S) = (P.map Δ) S := (Measure.map_apply hΔ_meas hS).symm
      rw [hleft, hmapA, smul_apply, smul_eq_mul, hright, hmapU, mul_comm]
    let idx : I → Fin (m + 1) := fun u ↦
      (Set.mem_range.mp
        (by rw [J.range_orderEmbOfFin hm]; exact Finset.mem_insert_of_mem u.property)).choose
    have hidx (u : I) : e (idx u) = u.val :=
      (Set.mem_range.mp
        (by rw [J.range_orderEmbOfFin hm]; exact Finset.mem_insert_of_mem u.property)).choose_spec
    let L : (K × Fin m → ℝ) → (K × I → ℝ) := fun x p ↦
      ∑ j : Fin m, if (j : ℕ) < (idx p.2).val then x (p.1, j) else 0
    have hL_meas : Measurable L :=
      measurable_pi_iff.mpr fun p ↦
        Finset.measurable_sum _ fun j _ ↦ by
          by_cases hlt : (j : ℕ) < (idx p.2).val
          · simpa only [hlt, ↓reduceIte] using measurable_pi_apply (p.1, j)
          · simpa only [hlt, ↓reduceIte] using measurable_const
    have hcomp : (fun ω (p : K × I) ↦ shiftedBrownian (W p.1.val) τ p.2.val ω) = L ∘ Δ := by
      ext ω p
      dsimp only [Function.comp_apply, L]
      rw [← hidx p.2]
      exact (telescoping_shiftedBrownian_eq e he0 ω (idx p.2).val
        (Nat.le_of_lt_succ (idx p.2).isLt)).symm
    refine indep_of_indep_of_le_left hΔ_indep ?_
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hL_meas.comap_le
  · exact (measurable_pi_iff.mpr fun p : KI.1 × KI.2 ↦ hsh_meas p.1.val p.2.val).comap_le
  · intro KI₁ KI₂
    refine ⟨(KI₁.1 ∪ KI₂.1, KI₁.2 ∪ KI₂.2), ?_, ?_⟩
    · let π₁ : ((KI₁.1 ∪ KI₂.1 : Finset ι) × (KI₁.2 ∪ KI₂.2 : Finset ℝ≥0) → ℝ) →
          (KI₁.1 × KI₁.2 → ℝ) :=
        fun x p ↦ x (⟨p.1.val, Finset.mem_union_left _ p.1.property⟩, ⟨p.2.val,
            Finset.mem_union_left _ p.2.property⟩)
      have hπ₁ : Measurable π₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have heq₁ : (fun ω (p : KI₁.1 × KI₁.2) ↦ shiftedBrownian (W p.1.val) τ p.2.val ω) =
          π₁ ∘ (fun ω (p : (KI₁.1 ∪ KI₂.1 : Finset ι) × (KI₁.2 ∪ KI₂.2 : Finset ℝ≥0)) ↦
            shiftedBrownian (W p.1.val) τ p.2.val ω) := rfl
      dsimp only
      rw [heq₁, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hπ₁.comap_le
    · let π₂ : ((KI₁.1 ∪ KI₂.1 : Finset ι) × (KI₁.2 ∪ KI₂.2 : Finset ℝ≥0) → ℝ) →
          (KI₂.1 × KI₂.2 → ℝ) :=
        fun x p ↦ x (⟨p.1.val, Finset.mem_union_right _ p.1.property⟩,
          ⟨p.2.val, Finset.mem_union_right _ p.2.property⟩)
      have hπ₂ : Measurable π₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have heq₂ : (fun ω (p : KI₂.1 × KI₂.2) ↦ shiftedBrownian (W p.1.val) τ p.2.val ω) =
          π₂ ∘ (fun ω (p : (KI₁.1 ∪ KI₂.1 : Finset ι) × (KI₁.2 ∪ KI₂.2 : Finset ℝ≥0)) ↦
            shiftedBrownian (W p.1.val) τ p.2.val ω) := rfl
      dsimp only
      rw [heq₂, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hπ₂.comap_le

end MultidimStrongMarkov

end ProbabilityTheory

end
