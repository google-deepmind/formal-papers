module

public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Quantile

/-!
# Rüschendorf's Randomized Probability Integral Transform on the Real Line

When a real Borel probability measure `ν` possesses atoms, its cumulative distribution function
`cdf ν` jumps across `(Function.leftLim (cdf ν) x, cdf ν x)` at each atom `x`, preventing the
deterministic pushforward `X ↦ cdf ν (X)` from being uniform on `(0, 1]`. Rüschendorf's randomized
probability integral transform (or distributional transform)

`cdfIntegralTransform F x u = u * F x + (1 - u) * Function.leftLim F x`

interpolates linearly across every jump using an auxiliary variable `u ∈ [0, 1]`:

1. **Standard uniform `[0, 1]` / `(0, 1]` bridges**: almost-everywhere concentration of
   `TauCeti.Probability.uniformMeasure 0 1` on `Set.Icc 0 1` and sublevel evaluation
   `(uniformMeasure 0 1).real (Set.Iic v) = v` on `[0, 1]`.
2. **Measurability, jump interpolation, and deterministic sublevel bounds**: joint Borel
   measurability of `cdfIntegralTransform F` for monotone `F`, collapse to `F x` at continuity
   points, bracketing `Function.leftLim F x ≤ cdfIntegralTransform F x u ≤ F x` on `[0, 1]`,
   strict-monotone sublevel equivalence `cdfIntegralTransform F x u ≤ F b ↔ x ≤ b`, plateau
   collapse `F b = F x` when `b < x` and `0 < u`, and a two-atom plateau sharpness counterexample.
3. **Simultaneous almost-sure sublevel preservation**: for `X` with law `ν` and `U ∈ (0, 1)`
   almost surely (without independence), `X ω ≤ b ↔ cdfIntegralTransform (cdf ν) (X ω) (U ω) ≤
   cdf ν b` holds almost surely simultaneously for every `b : ℝ`.
4. **Rüschendorf's uniformity theorem and atomic Dirac benchmarks**: for independent `X` with law
   `ν` and `U` with law `TauCeti.Probability.uniformMeasure 0 1`, the joint sublevel identity
   `P.real {X ≤ x ∧ T(X, U) ≤ v} = min (cdf ν x) v`, the marginal identity
   `P.real {T(X, U) ≤ v} = v` for `v ∈ [0, 1]`, the exact pushforward law
   `HasLaw (fun ω ↦ cdfIntegralTransform (cdf ν) (X ω) (U ω)) (uniformMeasure 0 1) P`, and explicit
   purely atomic `Measure.dirac x₀` benchmarks.

## Main declarations

* `ProbabilityTheory.ae_mem_Icc_uniformMeasure_zero_one`,
  `ProbabilityTheory.measureReal_Iic_uniformMeasure_zero_one_of_mem_Icc`: bridges for the standard
  uniform law `TauCeti.Probability.uniformMeasure 0 1`.
* `ProbabilityTheory.cdfIntegralTransform`: Rüschendorf's randomized probability integral
  transform `u * F x + (1 - u) * Function.leftLim F x`.
* `ProbabilityTheory.measurable_cdfIntegralTransform_of_monotone`,
  `ProbabilityTheory.measurable_cdfIntegralTransform_cdf`,
  `ProbabilityTheory.leftLim_le_cdfIntegralTransform`,
  `ProbabilityTheory.cdfIntegralTransform_le_apply`,
  `ProbabilityTheory.cdfIntegralTransform_cdf_mem_Icc`: Borel measurability and range bounds.
* `ProbabilityTheory.cdfIntegralTransform_le_of_le`,
  `ProbabilityTheory.cdfIntegralTransform_le_iff_of_strictMono`,
  `ProbabilityTheory.eq_of_cdfIntegralTransform_le_of_lt`,
  `ProbabilityTheory.exists_cdf_plateau_cdfIntegralTransform_le_and_gt`: deterministic sublevel
  properties and two-atom plateau counterexample.
* `ProbabilityTheory.ae_forall_le_iff_cdfIntegralTransform_le_of_ae_mem_Ioo`,
  `ProbabilityTheory.ae_forall_le_iff_cdfIntegralTransform_le`: simultaneous almost-sure sublevel
  preservation across all thresholds `b : ℝ` without independence.
* `ProbabilityTheory.measureReal_le_and_cdfIntegralTransform_le`,
  `ProbabilityTheory.measureReal_cdfIntegralTransform_le`,
  `ProbabilityTheory.hasLaw_cdfIntegralTransform`,
  `ProbabilityTheory.cdfIntegralTransform_cdf_dirac`,
  `ProbabilityTheory.hasLaw_cdfIntegralTransform_dirac`,
  `ProbabilityTheory.hasLaw_cdfIntegralTransform_dirac_prod`: Rüschendorf's uniformity theorem and
  purely atomic Dirac benchmarks.

## References

* Gleb Smirnov, Roman Vershynin, *Thinning to improve two-sample discrepancy*, arXiv:2506.20932
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Standard uniform law bridges on `(0, 1]`, `[0, 1]`, and `(0, 1)` -/

section UniformBridges

private lemma uniformMeasure_zero_one_eq_restrict_Ioc :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioc, restrict_Ioc_eq_restrict_Icc,
    restrict_Ioo_eq_restrict_Icc]

private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1, u ∈ Ioo (0 : ℝ) 1 := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  exact ae_restrict_mem measurableSet_Ioo

/-- Almost every sample from `TauCeti.Probability.uniformMeasure 0 1` lies in the closed unit
interval `Set.Icc 0 1`. -/
theorem ae_mem_Icc_uniformMeasure_zero_one :
    ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1, u ∈ Icc (0 : ℝ) 1 :=
  ae_mem_Ioo_uniformMeasure_zero_one.mono fun _ hu ↦ Ioo_subset_Icc_self hu

/-- For every `v ∈ Set.Icc 0 1`, the standard uniform measure of `Set.Iic v` equals `v`. -/
theorem measureReal_Iic_uniformMeasure_zero_one_of_mem_Icc {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Iic v) = v := by
  rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  split_ifs with h0 h1
  · linarith [hv.1]
  · linarith [hv.2]
  · ring

private lemma uniformMeasure_zero_one_Iic_of_mem_Icc {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Iic v) = ENNReal.ofReal v := by
  rw [← ofReal_cdf, cdf_eq_real, measureReal_Iic_uniformMeasure_zero_one_of_mem_Icc hv]

end UniformBridges

/-! ### Randomized probability integral transform, measurability, and range bounds -/

section BasicAPI

/-- Rüschendorf's randomized probability integral transform (distributional transform)
`u * F x + (1 - u) * Function.leftLim F x`, interpolating linearly between the strict left-hand
limit `Function.leftLim F x` and the value `F x`. -/
def cdfIntegralTransform (F : ℝ → ℝ) (x u : ℝ) : ℝ :=
  u * F x + (1 - u) * leftLim F x

/-- Function-level unfolding of `ProbabilityTheory.cdfIntegralTransform`. -/
theorem cdfIntegralTransform_def (F : ℝ → ℝ) :
    cdfIntegralTransform F = fun x u ↦ u * F x + (1 - u) * leftLim F x :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.cdfIntegralTransform`. -/
@[simp, grind =]
theorem cdfIntegralTransform_apply (F : ℝ → ℝ) (x u : ℝ) :
    cdfIntegralTransform F x u = u * F x + (1 - u) * leftLim F x :=
  (rfl)

/-- At `u = 0`, `cdfIntegralTransform F x 0` equals the strict left-hand limit `leftLim F x`. -/
@[simp high]
theorem cdfIntegralTransform_zero_right (F : ℝ → ℝ) (x : ℝ) :
    cdfIntegralTransform F x 0 = leftLim F x := by
  simp

/-- At `u = 1`, `cdfIntegralTransform F x 1` equals `F x`. -/
@[simp high]
theorem cdfIntegralTransform_one_right (F : ℝ → ℝ) (x : ℝ) :
    cdfIntegralTransform F x 1 = F x := by
  simp

/-- Whenever `F` is continuous at `x`, `cdfIntegralTransform F x u` collapses to `F x` for every
`u : ℝ`. -/
theorem cdfIntegralTransform_of_continuousAt {F : ℝ → ℝ} {x : ℝ} (hF : ContinuousAt F x)
    (u : ℝ) : cdfIntegralTransform F x u = F x := by
  rw [cdfIntegralTransform_apply, hF.continuousWithinAt.leftLim_eq]
  ring

/-- The strict left-hand limit `Function.leftLim F` of any monotone nondecreasing function
`F : ℝ → ℝ` is monotone nondecreasing on `ℝ`. -/
theorem monotone_leftLim_of_monotone {F : ℝ → ℝ} (hF : Monotone F) : Monotone (leftLim F) :=
  hF.leftLim

/-- For any monotone nondecreasing `F : ℝ → ℝ`, `(x, u) ↦ cdfIntegralTransform F x u` is jointly
Borel measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_cdfIntegralTransform_of_monotone {F : ℝ → ℝ} (hF : Monotone F) :
    Measurable fun p : ℝ × ℝ ↦ cdfIntegralTransform F p.1 p.2 := by
  have hF_meas : Measurable F := hF.measurable
  have hL_meas : Measurable (leftLim F) := hF.leftLim.measurable
  exact (measurable_snd.mul (hF_meas.comp measurable_fst)).add
    ((measurable_const.sub measurable_snd).mul (hL_meas.comp measurable_fst))

/-- For any Borel measure `ν` on `ℝ`, `(x, u) ↦ cdfIntegralTransform (cdf ν) x u` is jointly Borel
measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_cdfIntegralTransform_cdf (ν : Measure ℝ) :
    Measurable fun p : ℝ × ℝ ↦ cdfIntegralTransform (cdf ν) p.1 p.2 :=
  measurable_cdfIntegralTransform_of_monotone (monotone_cdf ν)

/-- For monotone nondecreasing `F : ℝ → ℝ` and `0 ≤ u`, `leftLim F x ≤ cdfIntegralTransform F x u`.
-/
theorem leftLim_le_cdfIntegralTransform {F : ℝ → ℝ} (hF : Monotone F) (x : ℝ) {u : ℝ}
    (hu : 0 ≤ u) : leftLim F x ≤ cdfIntegralTransform F x u := by
  have hle : leftLim F x ≤ F x := hF.leftLim_le le_rfl
  calc
    leftLim F x = leftLim F x + 0 := (add_zero _).symm
    _ ≤ leftLim F x + u * (F x - leftLim F x) :=
      add_le_add_right (mul_nonneg hu (sub_nonneg.mpr hle)) _
    _ = cdfIntegralTransform F x u := by
      rw [cdfIntegralTransform_apply]
      ring

/-- For monotone nondecreasing `F : ℝ → ℝ` and `u ≤ 1`, `cdfIntegralTransform F x u ≤ F x`. -/
theorem cdfIntegralTransform_le_apply {F : ℝ → ℝ} (hF : Monotone F) (x : ℝ) {u : ℝ}
    (hu : u ≤ 1) : cdfIntegralTransform F x u ≤ F x := by
  have hle : leftLim F x ≤ F x := hF.leftLim_le le_rfl
  calc
    cdfIntegralTransform F x u = F x - (1 - u) * (F x - leftLim F x) := by
      rw [cdfIntegralTransform_apply]
      ring
    _ ≤ F x - 0 :=
      sub_le_sub_left (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hle)) _
    _ = F x := sub_zero _

/-- For any Borel measure `ν` on `ℝ`, `x : ℝ`, and `u ∈ Set.Icc 0 1`,
`cdfIntegralTransform (cdf ν) x u ∈ Set.Icc 0 1`. -/
theorem cdfIntegralTransform_cdf_mem_Icc (ν : Measure ℝ) (x : ℝ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : cdfIntegralTransform (cdf ν) x u ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ leftLim (cdf ν) x :=
    (cdf_nonneg ν (x - 1)).trans ((monotone_cdf ν).le_leftLim (by linarith))
  exact ⟨h0.trans (leftLim_le_cdfIntegralTransform (monotone_cdf ν) x hu.1),
    (cdfIntegralTransform_le_apply (monotone_cdf ν) x hu.2).trans (cdf_le_one ν x)⟩

end BasicAPI

/-! ### Deterministic sublevel bounds, strict monotonicity, and almost-sure preservation -/

section SublevelPreservation

/-- If `F : ℝ → ℝ` is monotone nondecreasing, `u ≤ 1`, and `x ≤ b`, then
`cdfIntegralTransform F x u ≤ F b`. -/
theorem cdfIntegralTransform_le_of_le {F : ℝ → ℝ} (hF : Monotone F) {x b u : ℝ} (hu : u ≤ 1)
    (hxb : x ≤ b) : cdfIntegralTransform F x u ≤ F b :=
  (cdfIntegralTransform_le_apply hF x hu).trans (hF hxb)

/-- If `F : ℝ → ℝ` is strictly increasing and `u ∈ Set.Icc 0 1`, then
`cdfIntegralTransform F x u ≤ F b ↔ x ≤ b` for all `x b : ℝ`. -/
theorem cdfIntegralTransform_le_iff_of_strictMono {F : ℝ → ℝ} (hF : StrictMono F) {x b u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : cdfIntegralTransform F x u ≤ F b ↔ x ≤ b := by
  refine ⟨fun hle ↦ le_of_not_gt fun hbx ↦ ?_, cdfIntegralTransform_le_of_le hF.monotone hu.2⟩
  have hmid1 : b < (b + x) / 2 := by linarith
  have hmid2 : (b + x) / 2 < x := by linarith
  have hlt : F b < cdfIntegralTransform F x u :=
    (hF hmid1).trans_le
      ((hF.monotone.le_leftLim hmid2).trans (leftLim_le_cdfIntegralTransform hF.monotone x hu.1))
  exact hlt.not_ge hle

/-- If `F : ℝ → ℝ` is monotone nondecreasing, `0 < u`, `b < x`, and
`cdfIntegralTransform F x u ≤ F b`, then `F` is constant across `[b, x]` (`F b = F x`). -/
theorem eq_of_cdfIntegralTransform_le_of_lt {F : ℝ → ℝ} (hF : Monotone F) {x b u : ℝ}
    (hu : 0 < u) (hbx : b < x) (hle : cdfIntegralTransform F x u ≤ F b) : F b = F x := by
  have hbl : F b ≤ leftLim F x := hF.le_leftLim hbx
  have hlx : leftLim F x ≤ F x := hF.leftLim_le le_rfl
  have hId : leftLim F x + u * (F x - leftLim F x) = cdfIntegralTransform F x u := by
    rw [cdfIntegralTransform_apply]
    ring
  have hnonneg : 0 ≤ u * (F x - leftLim F x) := mul_nonneg hu.le (sub_nonneg.mpr hlx)
  have hlb : leftLim F x ≤ F b := by linarith
  have hxl : F x ≤ leftLim F x := by nlinarith
  exact le_antisymm (hF hbx.le) (hxl.trans hlb)

/-- If `X` has Borel probability law `ν` under `P` and `U ∈ Set.Ioo 0 1` `P`-almost everywhere
(with no independence hypothesis between `X` and `U`), then `P`-almost surely
`X ω ≤ b ↔ cdfIntegralTransform (cdf ν) (X ω) (U ω) ≤ cdf ν b` holds simultaneously for every
threshold `b : ℝ`. -/
theorem ae_forall_le_iff_cdfIntegralTransform_le_of_ae_mem_Ioo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X U : Ω → ℝ} (hX : HasLaw X ν P) (hU : ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ b : ℝ, X ω ≤ b ↔ cdfIntegralTransform (cdf ν) (X ω) (U ω) ≤ cdf ν b := by
  have hplat_q : ∀ q : ℚ, ∀ᵐ ω ∂P, ¬ ((q : ℝ) < X ω ∧ cdf ν q = cdf ν (X ω)) := by
    intro q
    have hmeas : MeasurableSet {x : ℝ | (q : ℝ) < x ∧ cdf ν q = cdf ν x} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_eq_fun measurable_const (monotone_cdf ν).measurable)
    exact (ae_map_iff hX.aemeasurable hmeas.compl).mp
      (hX.map_eq.symm ▸ Measure.ae_not_of_lt_of_cdf_eq ν (q : ℝ))
  have hplat : ∀ᵐ ω ∂P, ∀ q : ℚ, ¬ ((q : ℝ) < X ω ∧ cdf ν q = cdf ν (X ω)) :=
    eventually_countable_forall.mpr hplat_q
  filter_upwards [hU, hplat] with ω hUω hplatω b
  refine ⟨cdfIntegralTransform_le_of_le (monotone_cdf ν) hUω.2.le, fun hle ↦ ?_⟩
  by_contra hbx
  have hlt : b < X ω := lt_of_not_ge hbx
  have hfb : cdf ν b = cdf ν (X ω) :=
    eq_of_cdfIntegralTransform_le_of_lt (monotone_cdf ν) hUω.1 hlt hle
  obtain ⟨q, hbq, hqx⟩ := exists_rat_btwn hlt
  have hfq : cdf ν q = cdf ν (X ω) :=
    le_antisymm (monotone_cdf ν hqx.le) (hfb ▸ monotone_cdf ν hbq.le)
  exact hplatω q ⟨hqx, hfq⟩

/-- If `X` has law `ν` under `P` and `U` has the standard uniform law
`TauCeti.Probability.uniformMeasure 0 1` under `P` (with no independence hypothesis between `X`
and `U`), then `P`-almost surely `X ω ≤ b ↔ cdfIntegralTransform (cdf ν) (X ω) (U ω) ≤ cdf ν b`
holds simultaneously for every threshold `b : ℝ`. -/
theorem ae_forall_le_iff_cdfIntegralTransform_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ} {X U : Ω → ℝ}
    (hX : HasLaw X ν P) (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, ∀ b : ℝ, X ω ≤ b ↔ cdfIntegralTransform (cdf ν) (X ω) (U ω) ≤ cdf ν b := by
  have hP : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν := hX.isProbabilityMeasure_iff.mp hP
  have hU_Ioo : ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1 :=
    (ae_map_iff hU.aemeasurable measurableSet_Ioo).mp
      (hU.map_eq.symm ▸ ae_mem_Ioo_uniformMeasure_zero_one)
  exact ae_forall_le_iff_cdfIntegralTransform_le_of_ae_mem_Ioo hX hU_Ioo

end SublevelPreservation

/-! ### Rüschendorf's uniformity theorem on the real line -/

section UniformityTheorem

private lemma measure_cdf_eq_zero_null (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ν {y : ℝ | cdf ν y = 0} = 0 := by
  have hplat : ∀ᵐ y ∂ν, ∀ q : ℚ, ¬ ((q : ℝ) < y ∧ cdf ν q = cdf ν y) :=
    eventually_countable_forall.mpr fun q ↦ Measure.ae_not_of_lt_of_cdf_eq ν (q : ℝ)
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hplat] with y hy h0
  obtain ⟨q, _, hqy⟩ := exists_rat_btwn (sub_lt_self y zero_lt_one)
  have hq0 : cdf ν q = 0 :=
    le_antisymm ((monotone_cdf ν hqy.le).trans_eq h0) (cdf_nonneg ν q)
  exact hy q ⟨hqy, hq0.trans h0.symm⟩

private lemma measureReal_singleton_eq_cdf_sub_leftLim (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q : ℝ) : ν.real {q} = cdf ν q - leftLim (cdf ν) q := by
  have hunion : Iio q ∪ {q} = Iic q := Iio_union_right
  have hdisj : Disjoint (Iio q) {q} := by simp
  have hadd : ν.real (Iio q) + ν.real {q} = ν.real (Iic q) := by
    rw [← measureReal_union (μ := ν) hdisj (measurableSet_singleton q), hunion]
  rw [← Measure.leftLim_cdf ν q, ← cdf_eq_real ν q] at hadd
  linarith

private lemma prob_eq_one_of_compl_null {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsProbabilityMeasure m] {s : Set α} (hs : MeasurableSet s) (hnull : m sᶜ = 0) :
    m s = 1 := by
  have h := measure_add_measure_compl (μ := m) hs
  rwa [hnull, add_zero, measure_univ] at h

private lemma prod_measureReal_joint_sublevel (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (ν.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : ℝ × ℝ | p.1 ≤ x ∧ cdfIntegralTransform (cdf ν) p.1 p.2 ≤ v} =
      min (cdf ν x) v := by
  set uMeas : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  set μ : Measure (ℝ × ℝ) := ν.prod uMeas
  set E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ x ∧ cdfIntegralTransform (cdf ν) p.1 p.2 ≤ v}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_cdfIntegralTransform_cdf ν) measurable_const)
  have huMeas_compl : uMeas (Ioo (0 : ℝ) 1)ᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      (ae_mem_Ioo_uniformMeasure_zero_one.mono fun _ hu hnot ↦ hnot hu)
  have huMeas_Ioo : uMeas (Ioo (0 : ℝ) 1) = 1 :=
    prob_eq_one_of_compl_null uMeas measurableSet_Ioo huMeas_compl
  have hstrip_null : μ (univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ) = 0 := by
    rw [Measure.prod_prod, huMeas_compl, mul_zero]
  have hE_congr : μ.real E = μ.real (E ∩ (univ ×ˢ Ioo (0 : ℝ) 1)) := by
    have hdiff : E \ (E ∩ (univ ×ˢ Ioo (0 : ℝ) 1)) ⊆ univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ := by
      rintro ⟨y, u⟩ ⟨hEy, hnot⟩
      exact ⟨trivial, fun hu ↦ hnot ⟨hEy, trivial, hu⟩⟩
    have hae : (E ∩ (univ ×ˢ Ioo (0 : ℝ) 1) : Set (ℝ × ℝ)) =ᵐ[μ] E :=
      ae_eq_set.mpr
        ⟨measure_mono_null (sdiff_eq_empty.mpr inter_subset_left ▸ empty_subset _) hstrip_null,
          measure_mono_null hdiff hstrip_null⟩
    exact (measureReal_congr hae).symm
  rw [hE_congr]
  rcases le_or_gt (cdf ν x) v with hxv | hvx
  · have hrect : E ∩ (univ ×ˢ Ioo (0 : ℝ) 1) = Iic x ×ˢ Ioo (0 : ℝ) 1 := by
      ext ⟨y, u⟩
      simp only [E, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, true_and]
      refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hyx, hu⟩ ↦ ⟨⟨hyx, ?_⟩, hu⟩⟩
      exact (cdfIntegralTransform_le_of_le (monotone_cdf ν) hu.2.le hyx).trans hxv
    rw [hrect, min_eq_left hxv, measureReal_def, Measure.prod_prod, huMeas_Ioo, mul_one,
      ← measureReal_def, cdf_eq_real]
  · rcases eq_or_lt_of_le hv.1 with rfl | hv0
    · have hsub : E ∩ (univ ×ˢ Ioo (0 : ℝ) 1) ⊆ {y : ℝ | cdf ν y = 0} ×ˢ Ioo (0 : ℝ) 1 := by
        rintro ⟨y, u⟩ ⟨⟨_, hle⟩, _, hu0, hu1⟩
        dsimp only at hle hu0 hu1
        refine ⟨?_, hu0, hu1⟩
        have h0l : 0 ≤ leftLim (cdf ν) y :=
          (cdf_nonneg ν (y - 1)).trans ((monotone_cdf ν).le_leftLim (by linarith))
        have h0f : 0 ≤ cdf ν y := cdf_nonneg ν y
        have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1.le
        have hnonneg2 : 0 ≤ (1 - u) * leftLim (cdf ν) y := mul_nonneg h1u h0l
        rw [cdfIntegralTransform_apply] at hle
        by_contra hne
        have hpos : 0 < cdf ν y := lt_of_le_of_ne h0f (Ne.symm hne)
        linarith [mul_pos hu0 hpos]
      have hnull : μ (E ∩ (univ ×ˢ Ioo (0 : ℝ) 1)) = 0 := by
        refine measure_mono_null hsub ?_
        rw [Measure.prod_prod, measure_cdf_eq_zero_null ν, zero_mul]
      rw [min_eq_right (cdf_nonneg ν x), measureReal_def, hnull, ENNReal.toReal_zero]
    · have hv1 : v < 1 := hvx.trans_le (cdf_le_one ν x)
      set q : ℝ := ν.quantile v
      have hqx : q ≤ x := (Measure.quantile_le_iff ν hv0 hv1).mpr hvx.le
      have hql : leftLim (cdf ν) q ≤ v := by
        rw [Measure.leftLim_cdf ν q]
        exact Measure.measureReal_Iio_quantile_le ν hv0
      have hvq : v ≤ cdf ν q := Measure.le_cdf_quantile ν hv1
      set A₁ : Set (ℝ × ℝ) := (E ∩ (univ ×ˢ Ioo (0 : ℝ) 1)) ∩ (Iio q ×ˢ Ioo (0 : ℝ) 1)
      set A₂ : Set (ℝ × ℝ) := (E ∩ (univ ×ˢ Ioo (0 : ℝ) 1)) ∩ ({q} ×ˢ Ioo (0 : ℝ) 1)
      set A₃ : Set (ℝ × ℝ) := (E ∩ (univ ×ˢ Ioo (0 : ℝ) 1)) ∩ (Ioc q x ×ˢ Ioo (0 : ℝ) 1)
      have hpart : E ∩ (univ ×ˢ Ioo (0 : ℝ) 1) = A₁ ∪ A₂ ∪ A₃ := by
        ext ⟨y, u⟩
        simp only [A₁, A₂, A₃, E, mem_union, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ,
          true_and, mem_Iio, mem_singleton_iff, mem_Ioc]
        refine ⟨fun ⟨⟨hyx, hle⟩, hu⟩ ↦ ?_, ?_⟩
        · rcases lt_trichotomy y q with hyq | rfl | hqy
          · exact Or.inl (Or.inl ⟨⟨⟨hyx, hle⟩, hu⟩, hyq, hu⟩)
          · exact Or.inl (Or.inr ⟨⟨⟨hyx, hle⟩, hu⟩, rfl, hu⟩)
          · exact Or.inr ⟨⟨⟨hyx, hle⟩, hu⟩, ⟨hqy, hyx⟩, hu⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hA_meas_base : MeasurableSet (E ∩ (univ ×ˢ Ioo (0 : ℝ) 1)) :=
        hE_meas.inter (MeasurableSet.univ.prod measurableSet_Ioo)
      have hA₂_meas : MeasurableSet A₂ :=
        hA_meas_base.inter ((measurableSet_singleton q).prod measurableSet_Ioo)
      have hA₃_meas : MeasurableSet A₃ :=
        hA_meas_base.inter (measurableSet_Ioc.prod measurableSet_Ioo)
      have hd12 : Disjoint A₁ A₂ :=
        Disjoint.mono inter_subset_right inter_subset_right
          (disjoint_left.mpr fun ⟨y, _⟩ hy1 hy2 ↦ hy1.1.ne hy2.1)
      have hd123 : Disjoint (A₁ ∪ A₂) A₃ := by
        refine disjoint_left.mpr fun ⟨y, _⟩ h12 h3 ↦ ?_
        rcases h12 with h1 | h2
        · exact (h1.2.1.trans h3.2.1.1).false
        · exact h3.2.1.1.ne' h2.2.1
      have hA₁_eq : A₁ = Iio q ×ˢ Ioo (0 : ℝ) 1 := by
        ext ⟨y, u⟩
        simp only [A₁, E, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_Iio]
        refine ⟨fun h ↦ h.2, fun ⟨hyq, hu⟩ ↦ ⟨⟨⟨hyq.le.trans hqx, ?_⟩, hu⟩, hyq, hu⟩⟩
        have hfy : cdf ν y < v := (Measure.lt_quantile_iff ν hv0 hv1).mp hyq
        exact (cdfIntegralTransform_le_apply (monotone_cdf ν) y hu.2.le).trans hfy.le
      have hA₁_val : μ.real A₁ = leftLim (cdf ν) q := by
        rw [hA₁_eq, measureReal_def, Measure.prod_prod, huMeas_Ioo, mul_one, ← measureReal_def,
          Measure.leftLim_cdf]
      have hA₃_val : μ.real A₃ = 0 := by
        have hsub3 : A₃ ⊆ {y : ℝ | q < y ∧ cdf ν q = cdf ν y} ×ˢ Ioo (0 : ℝ) 1 := by
          rintro ⟨y, u⟩ ⟨⟨⟨_, hle⟩, _, hu0, hu1⟩, ⟨hqy, _⟩, _⟩
          dsimp only at hle hu0 hu1 hqy
          refine ⟨⟨hqy, ?_⟩, hu0, hu1⟩
          have hv_lim : v ≤ leftLim (cdf ν) y := hvq.trans ((monotone_cdf ν).le_leftLim hqy)
          have hfy_le_v : cdf ν y ≤ v := by
            rw [cdfIntegralTransform_apply] at hle
            have h1u : 0 < 1 - u := sub_pos.mpr hu1
            nlinarith
          exact le_antisymm (monotone_cdf ν hqy.le) (hfy_le_v.trans hvq)
        have hnull3 : μ A₃ = 0 := by
          refine measure_mono_null hsub3 ?_
          rw [Measure.prod_prod, Measure.measure_plateau_eq_zero, zero_mul]
        simp [measureReal_def, hnull3]
      have hA₂_val : μ.real A₂ = v - leftLim (cdf ν) q := by
        set Δ : ℝ := cdf ν q - leftLim (cdf ν) q with hΔ_def
        have hΔ_eq : ν.real {q} = Δ := measureReal_singleton_eq_cdf_sub_leftLim ν q
        have hΔ_nonneg : 0 ≤ Δ := sub_nonneg.mpr ((monotone_cdf ν).leftLim_le le_rfl)
        rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔ_pos
        · have hq0 : ν {q} = 0 :=
            (measureReal_eq_zero_iff (μ := ν) (s := {q})).mp (hΔ_eq.trans hΔ0.symm)
          have hsub2 : A₂ ⊆ {q} ×ˢ Ioo (0 : ℝ) 1 := inter_subset_right
          have hnull2 : μ A₂ = 0 := by
            refine measure_mono_null hsub2 ?_
            rw [Measure.prod_prod, hq0, zero_mul]
          have hv_eq : v = leftLim (cdf ν) q := by
            have hfq_eq : cdf ν q = leftLim (cdf ν) q := by linarith [hΔ0]
            linarith [hql, hvq]
          simp [measureReal_def, hnull2, hv_eq]
        · set θ : ℝ := (v - leftLim (cdf ν) q) / Δ with hθ_def
          have hθ_mem : θ ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (sub_nonneg.mpr hql) hΔ_pos.le,
              (div_le_one hΔ_pos).mpr (sub_le_sub_right hvq _)⟩
          have hA₂_rect : A₂ = {q} ×ˢ (Ioo (0 : ℝ) 1 ∩ Iic θ) := by
            ext ⟨y, u⟩
            simp only [A₂, E, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, true_and,
              mem_singleton_iff, mem_Iic]
            refine ⟨fun ⟨⟨⟨_, hle⟩, _⟩, hyq, hu⟩ ↦ ⟨hyq, hu, ?_⟩,
              fun ⟨hyq, hu, huθ⟩ ↦ ⟨⟨⟨hyq ▸ hqx, ?_⟩, hu⟩, hyq, hu⟩⟩
            · rw [hyq, cdfIntegralTransform_apply] at hle
              rw [hθ_def, le_div_iff₀ hΔ_pos]
              linarith [hΔ_def]
            · have huΔ : u * Δ ≤ v - leftLim (cdf ν) q :=
                (le_div_iff₀ hΔ_pos).mp (hθ_def ▸ huθ)
              rw [hyq, cdfIntegralTransform_apply]
              linarith [hΔ_def]
          have huMeas_slice : uMeas (Ioo (0 : ℝ) 1 ∩ Iic θ) = ENNReal.ofReal θ := by
            have hdiff_null : uMeas (Iic θ \ (Ioo (0 : ℝ) 1 ∩ Iic θ)) = 0 := by
              refine measure_mono_null (fun u hu ↦ fun hmem ↦ hu.2 ⟨hmem, hu.1⟩) huMeas_compl
            have hae_slice : (Ioo (0 : ℝ) 1 ∩ Iic θ : Set ℝ) =ᵐ[uMeas] Iic θ :=
              ae_eq_set.mpr
                ⟨by simp [sdiff_eq_empty.mpr inter_subset_right], hdiff_null⟩
            rw [measure_congr hae_slice]
            exact uniformMeasure_zero_one_Iic_of_mem_Icc hθ_mem
          rw [hA₂_rect, measureReal_def, Measure.prod_prod, huMeas_slice, ENNReal.toReal_mul,
            ← measureReal_def, hΔ_eq, ENNReal.toReal_ofReal hθ_mem.1]
          exact mul_div_cancel₀ _ hΔ_pos.ne'
      rw [min_eq_right hvx.le, hpart, measureReal_union hd123 hA₃_meas,
        measureReal_union hd12 hA₂_meas, hA₁_val, hA₂_val, hA₃_val]
      ring

private lemma prod_measureReal_sublevel (ν : Measure ℝ) [IsProbabilityMeasure ν] {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    (ν.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : ℝ × ℝ | cdfIntegralTransform (cdf ν) p.1 p.2 ≤ v} = v := by
  set μ : Measure (ℝ × ℝ) := ν.prod (TauCeti.Probability.uniformMeasure 0 1)
  set S : ℕ → Set (ℝ × ℝ) := fun n ↦
    {p : ℝ × ℝ | p.1 ≤ (n : ℝ) ∧ cdfIntegralTransform (cdf ν) p.1 p.2 ≤ v}
  have hmono : Monotone S := fun m n hmn p hp ↦
    ⟨hp.1.trans (Nat.cast_le.mpr hmn), hp.2⟩
  have hunion : (⋃ n : ℕ, S n) = {p : ℝ × ℝ | cdfIntegralTransform (cdf ν) p.1 p.2 ≤ v} := by
    ext p
    simp only [S, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hp⟩ ↦ hp, fun hp ↦ ⟨⌈p.1⌉₊, Nat.le_ceil p.1, hp⟩⟩
  have htend_meas : Tendsto (fun n : ℕ ↦ μ.real (S n)) atTop (𝓝 (μ.real (⋃ n : ℕ, S n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hmono)
  have htend_val : Tendsto (fun n : ℕ ↦ μ.real (S n)) atTop (𝓝 v) := by
    have hfun : (fun n : ℕ ↦ μ.real (S n)) = fun n : ℕ ↦ min (cdf ν (n : ℝ)) v :=
      funext fun n ↦ prod_measureReal_joint_sublevel ν (n : ℝ) hv
    rw [hfun]
    have hcdf_nat : Tendsto (fun n : ℕ ↦ cdf ν (n : ℝ)) atTop (𝓝 1) :=
      (tendsto_cdf_atTop ν).comp tendsto_natCast_atTop_atTop
    have hmin_tend : Tendsto (fun n : ℕ ↦ min (cdf ν (n : ℝ)) v) atTop (𝓝 (min 1 v)) :=
      hcdf_nat.min (tendsto_const_nhds (x := v))
    rwa [min_eq_right hv.2] at hmin_tend
  rw [← hunion]
  exact tendsto_nhds_unique htend_meas htend_val

/-- **Rüschendorf's joint sublevel formula on the real line.** If `X` has law `ν` under `P`, `U`
has the standard uniform law `TauCeti.Probability.uniformMeasure 0 1` under `P`, and `X, U` are
independent under `P`, then for every `x : ℝ` and `v ∈ Set.Icc 0 1`,
`P.real {ω | X ω ≤ x ∧ cdfIntegralTransform (cdf ν) (X ω) (U ω) ≤ v} = min (cdf ν x) v`. -/
theorem measureReal_le_and_cdfIntegralTransform_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ} {X U : Ω → ℝ}
    (hX : HasLaw X ν P) (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hindep : IndepFun X U P) (x : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    P.real {ω | X ω ≤ x ∧ cdfIntegralTransform (cdf ν) (X ω) (U ω) ≤ v} = min (cdf ν x) v := by
  have hP : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν := hX.isProbabilityMeasure_iff.mp hP
  have hprod : HasLaw (fun ω ↦ (X ω, U ω)) (ν.prod (TauCeti.Probability.uniformMeasure 0 1)) P :=
    hindep.hasLaw_prod hX hU
  have hmeas : MeasurableSet
      {p : ℝ × ℝ | p.1 ≤ x ∧ cdfIntegralTransform (cdf ν) p.1 p.2 ≤ v} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_cdfIntegralTransform_cdf ν) measurable_const)
  exact (hprod.measureReal_eq hmeas).trans (prod_measureReal_joint_sublevel ν x hv)

/-- **Rüschendorf's marginal uniformity formula on `[0, 1]`.** If `X` has law `ν` under `P`, `U`
has the standard uniform law `TauCeti.Probability.uniformMeasure 0 1` under `P`, and `X, U` are
independent under `P`, then for every `v ∈ Set.Icc 0 1`,
`P.real {ω | cdfIntegralTransform (cdf ν) (X ω) (U ω) ≤ v} = v`. -/
theorem measureReal_cdfIntegralTransform_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ} {X U : Ω → ℝ}
    (hX : HasLaw X ν P) (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hindep : IndepFun X U P) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    P.real {ω | cdfIntegralTransform (cdf ν) (X ω) (U ω) ≤ v} = v := by
  have hP : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν := hX.isProbabilityMeasure_iff.mp hP
  have hprod : HasLaw (fun ω ↦ (X ω, U ω)) (ν.prod (TauCeti.Probability.uniformMeasure 0 1)) P :=
    hindep.hasLaw_prod hX hU
  have hmeas : MeasurableSet {p : ℝ × ℝ | cdfIntegralTransform (cdf ν) p.1 p.2 ≤ v} :=
    measurableSet_le (measurable_cdfIntegralTransform_cdf ν) measurable_const
  exact (hprod.measureReal_eq hmeas).trans (prod_measureReal_sublevel ν hv)

/-- **Rüschendorf's randomized probability integral transform uniformity theorem.** For any Borel
measure `ν` on `ℝ` and independent random variables `X, U : Ω → ℝ` under `P` such that `X` has law
`ν` and `U` has law `TauCeti.Probability.uniformMeasure 0 1`, the transformed variable
`ω ↦ cdfIntegralTransform (cdf ν) (X ω) (U ω)` has law
`TauCeti.Probability.uniformMeasure 0 1` under `P`. -/
theorem hasLaw_cdfIntegralTransform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ} {X U : Ω → ℝ}
    (hX : HasLaw X ν P) (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hindep : IndepFun X U P) :
    HasLaw (fun ω ↦ cdfIntegralTransform (cdf ν) (X ω) (U ω))
      (TauCeti.Probability.uniformMeasure 0 1) P := by
  have hP : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν := hX.isProbabilityMeasure_iff.mp hP
  have hprod : HasLaw (fun ω ↦ (X ω, U ω)) (ν.prod (TauCeti.Probability.uniformMeasure 0 1)) P :=
    hindep.hasLaw_prod hX hU
  set uMeas : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  set μ : Measure (ℝ × ℝ) := ν.prod uMeas
  let g : ℝ × ℝ → ℝ := fun p ↦ cdfIntegralTransform (cdf ν) p.1 p.2
  have hg_meas : Measurable g := measurable_cdfIntegralTransform_cdf ν
  have hg_law : HasLaw g uMeas μ := by
    refine ⟨hg_meas.aemeasurable, ?_⟩
    have hmap_prob : IsProbabilityMeasure (μ.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
    have huMeas_Icc_compl : uMeas (Icc (0 : ℝ) 1)ᶜ = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr
        (ae_mem_Icc_uniformMeasure_zero_one.mono fun _ hu hnot ↦ hnot hu)
    have hstrip_null : μ (univ ×ˢ (Icc (0 : ℝ) 1)ᶜ) = 0 := by
      rw [Measure.prod_prod, huMeas_Icc_compl, mul_zero]
    refine Measure.ext_of_Iic _ _ fun v ↦ ?_
    rcases lt_or_ge v 0 with hv0 | hv0
    · have hsub0 : g ⁻¹' Iic v ⊆ univ ×ˢ (Icc (0 : ℝ) 1)ᶜ := by
        rintro ⟨y, u⟩ hle
        exact ⟨trivial, fun hu ↦ ((cdfIntegralTransform_cdf_mem_Icc ν y hu).1.trans hle).not_gt hv0⟩
      have hmap0 : (μ.map g) (Iic v) = 0 := by
        rw [Measure.map_apply hg_meas measurableSet_Iic]
        exact measure_mono_null hsub0 hstrip_null
      have huMeas0 : uMeas (Iic v) = 0 := by
        rw [TauCeti.Probability.uniformMeasure_apply]
        have hinter : Iic v ∩ Ioc (0 : ℝ) 1 = ∅ :=
          eq_empty_of_forall_notMem fun u ⟨huv, hu0, _⟩ ↦ (hu0.trans_le huv).not_gt hv0
        simp [hinter]
      rw [hmap0, huMeas0]
    · rcases le_or_gt v 1 with hv1 | hv1
      · have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨hv0, hv1⟩
        have hval : (μ.map g).real (Iic v) = v := by
          rw [map_measureReal_apply hg_meas measurableSet_Iic]
          exact prod_measureReal_sublevel ν hv_mem
        rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.map g) _), ← measureReal_def, hval,
          uniformMeasure_zero_one_Iic_of_mem_Icc hv_mem]
      · have hsub1 : (g ⁻¹' Iic v)ᶜ ⊆ univ ×ˢ (Icc (0 : ℝ) 1)ᶜ := by
          rintro ⟨y, u⟩ hnot
          exact ⟨trivial, fun hu ↦
            hnot ((cdfIntegralTransform_cdf_mem_Icc ν y hu).2.trans hv1.le)⟩
        have hmap1 : (μ.map g) (Iic v) = 1 := by
          refine prob_eq_one_of_compl_null (μ.map g) measurableSet_Iic ?_
          rw [Measure.map_apply hg_meas measurableSet_Iic.compl]
          exact measure_mono_null hsub1 hstrip_null
        have huMeas1 : uMeas (Iic v) = 1 := by
          refine prob_eq_one_of_compl_null uMeas measurableSet_Iic ?_
          have huMeas_Ioc_compl : uMeas (Ioc (0 : ℝ) 1)ᶜ = 0 :=
            measure_eq_zero_iff_ae_notMem.mpr
              (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hu hnot ↦ hnot hu)
          have hsub_Ioc : (Iic v)ᶜ ⊆ (Ioc (0 : ℝ) 1)ᶜ :=
            fun _ hu hmem ↦ hu (hmem.2.trans hv1.le)
          exact measure_mono_null hsub_Ioc huMeas_Ioc_compl
        rw [hmap1, huMeas1]
  exact hg_law.fun_comp hprod

end UniformityTheorem

/-! ### Atomic Dirac benchmarks and two-atom plateau sharpness counterexample -/

section BenchmarksAndSharpness

/-- For a purely atomic Dirac measure `Measure.dirac x₀`, `cdfIntegralTransform` equals `0` below
`x₀`, `u` at the atom `x₀`, and `1` strictly above `x₀`. -/
theorem cdfIntegralTransform_cdf_dirac (x₀ x u : ℝ) :
    cdfIntegralTransform (cdf (Measure.dirac x₀)) x u =
      if x < x₀ then 0 else if x = x₀ then u else 1 := by
  rw [cdfIntegralTransform_apply, cdf_eq_real, Measure.leftLim_cdf]
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have h1 : x₀ ∉ Iic x := not_le.mpr hlt
    have h2 : x₀ ∉ Iio x := not_lt.mpr hlt.le
    simp [hlt, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iio, h1, h2]
  · simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iio]
  · have h1 : x₀ ∈ Iic x := hgt.le
    have h2 : x₀ ∈ Iio x := hgt
    simp [not_lt.mpr hgt.le, hgt.ne', measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iio, h1, h2]

/-- Purely atomic Dirac benchmark for `hasLaw_cdfIntegralTransform`: for any `U : Ω → ℝ` with law
`TauCeti.Probability.uniformMeasure 0 1` under `P` and any atom location `x₀ : ℝ`, the constant
variable `X = fun _ ↦ x₀` has law `Measure.dirac x₀`, is independent of `U`, and transforms under
`cdfIntegralTransform (cdf (Measure.dirac x₀))` onto `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem hasLaw_cdfIntegralTransform_dirac
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} (x₀ : ℝ)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ cdfIntegralTransform (cdf (Measure.dirac x₀)) x₀ (U ω))
      (TauCeti.Probability.uniformMeasure 0 1) P := by
  have hP : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hX : HasLaw (fun _ : Ω ↦ x₀) (Measure.dirac x₀) P :=
    hasLaw_dirac_of_ae_eq (Filter.EventuallyEq.rfl)
  exact hasLaw_cdfIntegralTransform hX hU (indepFun_const_left x₀ U)

/-- Product-space specialization of `hasLaw_cdfIntegralTransform` on the purely atomic product
probability space `(Measure.dirac x₀).prod (TauCeti.Probability.uniformMeasure 0 1)`. -/
theorem hasLaw_cdfIntegralTransform_dirac_prod (x₀ : ℝ) :
    HasLaw
      (fun p : ℝ × ℝ ↦ cdfIntegralTransform (cdf (Measure.dirac x₀)) p.1 p.2)
      (TauCeti.Probability.uniformMeasure 0 1)
      ((Measure.dirac x₀).prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  have hfst : HasLaw Prod.fst (Measure.dirac x₀)
      ((Measure.dirac x₀).prod (TauCeti.Probability.uniformMeasure 0 1)) :=
    measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd (TauCeti.Probability.uniformMeasure 0 1)
      ((Measure.dirac x₀).prod (TauCeti.Probability.uniformMeasure 0 1)) :=
    measurePreserving_snd.hasLaw
  have hindep : IndepFun Prod.fst Prod.snd
      ((Measure.dirac x₀).prod (TauCeti.Probability.uniformMeasure 0 1)) :=
    indepFun_prod measurable_id measurable_id
  exact hasLaw_cdfIntegralTransform hfst hsnd hindep

/-- **Two-atom plateau counterexample showing sharpness of strict monotonicity.** For the symmetric
two-atom probability measure `ν = (1 / 2) • δ_0 + (1 / 2) • δ_2` on `ℝ`, the points `b = 0 < 1 = x`
lie on the flat `1 / 2`-plateau of `cdf ν` and satisfy
`cdfIntegralTransform (cdf ν) x u ≤ cdf ν b` for every `u ∈ Set.Icc 0 1` despite `b < x`, showing
that `StrictMono F` in `cdfIntegralTransform_le_iff_of_strictMono` cannot be weakened to
`Monotone F`. -/
theorem exists_cdf_plateau_cdfIntegralTransform_le_and_gt :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∃ x b : ℝ, b < x ∧
        ∀ u ∈ Icc (0 : ℝ) 1, cdfIntegralTransform (cdf ν) x u ≤ cdf ν b := by
  let ν : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.add_halves 1]
    simp
  refine ⟨ν, hprob, 1, 0, zero_lt_one, fun u _ ↦ ?_⟩
  have hcdf0 : cdf ν 0 = 1 / 2 := by
    rw [cdf_eq_real, measureReal_def]
    have h0 : (0 : ℝ) ∈ Iic (0 : ℝ) := le_rfl
    have h2 : (2 : ℝ) ∉ Iic (0 : ℝ) := by norm_num
    simp [ν, Measure.dirac_apply' _ measurableSet_Iic, h0, h2]
  have hcdf1 : cdf ν 1 = 1 / 2 := by
    rw [cdf_eq_real, measureReal_def]
    have h0 : (0 : ℝ) ∈ Iic (1 : ℝ) := zero_le_one
    have h2 : (2 : ℝ) ∉ Iic (1 : ℝ) := by norm_num
    simp [ν, Measure.dirac_apply' _ measurableSet_Iic, h0, h2]
  have hlim1 : leftLim (cdf ν) 1 = 1 / 2 := by
    rw [Measure.leftLim_cdf, measureReal_def]
    have h0 : (0 : ℝ) ∈ Iio (1 : ℝ) := zero_lt_one
    have h2 : (2 : ℝ) ∉ Iio (1 : ℝ) := by norm_num
    simp [ν, Measure.dirac_apply' _ measurableSet_Iio, h0, h2]
  rw [cdfIntegralTransform_apply, hcdf1, hlim1, hcdf0]
  linarith

end BenchmarksAndSharpness

end ProbabilityTheory
