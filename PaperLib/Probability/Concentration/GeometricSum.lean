module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Shifted Geometric Distribution and Janson's Lower-Tail Inequality

This module introduces the 1-based (shifted) geometric distribution on `ℕ`—counting the number of
independent Bernoulli trials of success probability `p` up to and including the first success—and
proves Svante Janson's multiplicative lower-tail inequality for sums of independent heterogeneous
1-based geometric random variables under standard Lean axioms.

1. **Shifted geometric law on `ℕ`**: `ProbabilityTheory.shiftedGeometricMeasure` (`Nat.succ`
   pushforward of `geometricMeasure p`), boundary laws `Measure.dirac 1` at `p = 0` and `p = 1`,
   point masses `(1 - p) ^ n * p` at `n + 1`, survival/CDF formulas, memorylessness, mean `1 / p`,
   and negative-tilt exponential integrability and MGF `p * exp t / (1 - (1 - p) * exp t)`.
2. **Janson's lower-tail inequality**: `ProbabilityTheory.janson_geometric_sum_lower_tail` and
   `ProbabilityTheory.pi_shiftedGeometricMeasure_real_sum_le_mul_le_exp` on `Measure.pi`.
3. **Witnesses (under standard Lean axioms)**:
   `ProbabilityTheory.exists_nontrivial_janson_geometric_sum_witness` (heterogeneous `Fin 2 → ℕ`
   witness with `p = (1/2, 1/3)` at `l = 2/5` and `l = 1`) and
   `ProbabilityTheory.janson_geometric_sum_sharpness_witnesses` (monotonicity in `p_star` and
   sharpness of `l ≤ 1` and `p_star ≤ p i`).

## Main declarations

- `ProbabilityTheory.shiftedGeometricMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasureShiftedGeometricMeasure`
- `ProbabilityTheory.shiftedGeometricMeasure_zero`,
  `ProbabilityTheory.shiftedGeometricMeasure_one`,
  `ProbabilityTheory.shiftedGeometricMeasure_singleton_zero`,
  `ProbabilityTheory.shiftedGeometricMeasure_singleton`,
  `ProbabilityTheory.shiftedGeometricMeasure_real_singleton`,
  `ProbabilityTheory.shiftedGeometricMeasure_real_Ici`,
  `ProbabilityTheory.shiftedGeometricMeasure_real_Iic`,
  `ProbabilityTheory.shiftedGeometricMeasure_memoryless`
- `ProbabilityTheory.integrable_cast_shiftedGeometricMeasure`,
  `ProbabilityTheory.integral_id_map_cast_shiftedGeometricMeasure`,
  `ProbabilityTheory.integrable_exp_mul_id_map_cast_shiftedGeometricMeasure_of_neg`,
  `ProbabilityTheory.mgf_id_map_cast_shiftedGeometricMeasure_of_neg`
- `ProbabilityTheory.janson_geometric_sum_lower_tail`,
  `ProbabilityTheory.pi_shiftedGeometricMeasure_real_sum_le_mul_le_exp`
- `ProbabilityTheory.exists_nontrivial_janson_geometric_sum_witness`,
  `ProbabilityTheory.janson_geometric_sum_sharpness_witnesses`

## References

* S. Janson, *Tail bounds for sums of geometric and exponential variables*,
  Statistics & Probability Letters **135** (2018), 1–6.
* Ishaq Aden-Ali, Mikael Møller Høgsgaard, Kasper Green Larsen, Nikita Zhivotovskiy,
  *Majority-of-Three: The Simplest Optimal Learner?*, arXiv:2403.08831 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Shifted (1-Based) Geometric Distribution -/

/-- The 1-based (shifted) geometric measure on `ℕ` with success parameter `p : unitInterval`,
defined as the pushforward of `geometricMeasure p` along `Nat.succ`. For `p ≠ 0`, `{n + 1}` has
mass `(1 - p) ^ n * p`; at the totalized zero parameter `p = 0`, it equals `Measure.dirac 1`. -/
def shiftedGeometricMeasure (p : unitInterval) : Measure ℕ :=
  (geometricMeasure p).map Nat.succ

/-- Definitional unfolding of `shiftedGeometricMeasure`. -/
lemma shiftedGeometricMeasure_def (p : unitInterval) :
    shiftedGeometricMeasure p = (geometricMeasure p).map Nat.succ := by rfl

/-- Every shifted geometric measure is a probability measure. -/
instance instIsProbabilityMeasureShiftedGeometricMeasure (p : unitInterval) :
    IsProbabilityMeasure (shiftedGeometricMeasure p) := by
  rw [shiftedGeometricMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := Nat.succ)).aemeasurable).mpr inferInstance

/-- At the totalized zero parameter, the shifted geometric law is Dirac at `1`. -/
theorem shiftedGeometricMeasure_zero :
    shiftedGeometricMeasure 0 = Measure.dirac 1 := by
  rw [shiftedGeometricMeasure_def, TauCeti.Probability.geometricMeasure_zero,
    Measure.map_dirac' (Measurable.of_discrete (f := Nat.succ))]

/-- At success probability one, the shifted geometric law is concentrated at `1`. -/
theorem shiftedGeometricMeasure_one :
    shiftedGeometricMeasure 1 = Measure.dirac 1 := by
  rw [shiftedGeometricMeasure_def, TauCeti.Probability.geometricMeasure_one,
    Measure.map_dirac' (Measurable.of_discrete (f := Nat.succ))]

/-- A 1-based geometric random variable assigns zero probability to `0`. -/
@[simp]
theorem shiftedGeometricMeasure_singleton_zero (p : unitInterval) :
    shiftedGeometricMeasure p {0} = 0 := by
  rw [shiftedGeometricMeasure_def,
    Measure.map_apply (Measurable.of_discrete (f := Nat.succ)) (measurableSet_singleton 0)]
  have hpre : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext k; simp
  rw [hpre, measure_empty]

/-- Point mass of `shiftedGeometricMeasure p` at `n + 1` for `p ≠ 0`. -/
theorem shiftedGeometricMeasure_singleton {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    shiftedGeometricMeasure p {n + 1} = ENNReal.ofReal ((1 - (p : ℝ)) ^ n * (p : ℝ)) := by
  rw [shiftedGeometricMeasure_def,
    Measure.map_apply (Measurable.of_discrete (f := Nat.succ)) (measurableSet_singleton (n + 1))]
  have hpre : Nat.succ ⁻¹' ({n + 1} : Set ℕ) = {n} := by ext k; simp [Nat.succ_eq_add_one]
  rw [hpre, geometricMeasure_singleton hp n]

/-- Real point mass of `shiftedGeometricMeasure p` at `n + 1` for `p ≠ 0`. -/
theorem shiftedGeometricMeasure_real_singleton {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (shiftedGeometricMeasure p).real {n + 1} = (1 - (p : ℝ)) ^ n * (p : ℝ) := by
  rw [measureReal_def, shiftedGeometricMeasure_singleton hp n,
    ENNReal.toReal_ofReal (geometricMeasure_nonneg p n)]

private lemma preimage_succ_Ici (n : ℕ) :
    Nat.succ ⁻¹' {k : ℕ | n + 1 ≤ k} = {k : ℕ | n ≤ k} := by
  ext k; simp [Nat.succ_eq_add_one]

/-- Upper-tail probability `{k | n + 1 ≤ k}` of `shiftedGeometricMeasure p` for `p ≠ 0`. -/
theorem shiftedGeometricMeasure_real_Ici {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (shiftedGeometricMeasure p).real {k | n + 1 ≤ k} = (1 - (p : ℝ)) ^ n := by
  rw [shiftedGeometricMeasure_def,
    map_measureReal_apply (Measurable.of_discrete (f := Nat.succ)) MeasurableSet.of_discrete,
    preimage_succ_Ici]
  exact TauCeti.Probability.geometricMeasure_real_Ici hp n

/-- Cumulative distribution function `{k | k ≤ n + 1}` of `shiftedGeometricMeasure p` for
`p ≠ 0`. -/
theorem shiftedGeometricMeasure_real_Iic {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (shiftedGeometricMeasure p).real {k | k ≤ n + 1} = 1 - (1 - (p : ℝ)) ^ (n + 1) := by
  rw [shiftedGeometricMeasure_def,
    map_measureReal_apply (Measurable.of_discrete (f := Nat.succ)) MeasurableSet.of_discrete]
  have hpre : Nat.succ ⁻¹' {k : ℕ | k ≤ n + 1} = {k : ℕ | k ≤ n} := by
    ext k; simp [Nat.succ_eq_add_one]
  rw [hpre]
  exact TauCeti.Probability.geometricMeasure_real_Iic hp n

/-- Memoryless property of the 1-based geometric distribution for every `p : unitInterval`. -/
theorem shiftedGeometricMeasure_memoryless (p : unitInterval) (n m : ℕ) :
    (shiftedGeometricMeasure p).real {k | n + m + 1 ≤ k} =
      (shiftedGeometricMeasure p).real {k | n + 1 ≤ k} *
        (shiftedGeometricMeasure p).real {k | m + 1 ≤ k} := by
  rw [shiftedGeometricMeasure_def]
  simp only [map_measureReal_apply (Measurable.of_discrete (f := Nat.succ))
    MeasurableSet.of_discrete, preimage_succ_Ici]
  exact TauCeti.Probability.geometricMeasure_memoryless p n m

/-- The natural cast `ℕ → ℝ` is integrable with respect to `shiftedGeometricMeasure p`. -/
theorem integrable_cast_shiftedGeometricMeasure (p : unitInterval) :
    Integrable (Nat.cast : ℕ → ℝ) (shiftedGeometricMeasure p) := by
  have haesm : AEStronglyMeasurable (Nat.cast : ℕ → ℝ) (shiftedGeometricMeasure p) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
  rw [shiftedGeometricMeasure_def] at haesm ⊢
  rw [integrable_map_measure haesm (Measurable.of_discrete (f := Nat.succ)).aemeasurable]
  have hfun : ((Nat.cast : ℕ → ℝ) ∘ Nat.succ) = fun k : ℕ ↦ (k : ℝ) + 1 := by
    ext k; simp [Nat.succ_eq_add_one]
  rw [hfun]
  exact TauCeti.Probability.integrable_cast_geometricMeasure.add (integrable_const 1)

/-- The mean of the real cast of `shiftedGeometricMeasure p` for `p ≠ 0` is `1 / p`. -/
theorem integral_id_map_cast_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ∫ x : ℝ, x ∂((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) = 1 / (p : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := fun h ↦ hp (Subtype.ext h)
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hsucc : Measurable Nat.succ := Measurable.of_discrete
  have hid : AEStronglyMeasurable (fun x : ℝ ↦ x)
      ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by fun_prop
  have hid2 : AEStronglyMeasurable (fun x : ℝ ↦ x)
      ((geometricMeasure p).map ((Nat.cast : ℕ → ℝ) ∘ Nat.succ)) := by fun_prop
  rw [shiftedGeometricMeasure_def, Measure.map_map hcast hsucc,
    integral_map (hcast.comp hsucc).aemeasurable hid2]
  have hfun : (fun k : ℕ ↦ (((Nat.cast : ℕ → ℝ) ∘ Nat.succ) k : ℝ)) =
      fun k : ℕ ↦ (k : ℝ) + 1 := by ext k; simp [Nat.succ_eq_add_one]
  rw [hfun, integral_add TauCeti.Probability.integrable_cast_geometricMeasure
    (integrable_const 1)]
  have hmean : ∫ k : ℕ, (k : ℝ) ∂(geometricMeasure p) = (1 - (p : ℝ)) / (p : ℝ) := by
    have h := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p)
    rwa [integral_map hcast.aemeasurable hid] at h
  rw [hmean, integral_const, probReal_univ, smul_eq_mul, mul_one]
  field_simp [hp_ne]
  ring

private lemma exp_pole_lt_one (p : unitInterval) {t : ℝ} (ht : t < 0) :
    (1 - (p : ℝ)) * Real.exp t < 1 := by
  have h1 : (1 - (p : ℝ)) * Real.exp t ≤ 1 * Real.exp t := by gcongr; linarith [p.property.1]
  have h2 : Real.exp t < 1 := Real.exp_lt_one_iff.mpr ht
  linarith

/-- For negative tilts `t < 0`, `exp (t * x)` is integrable with respect to the real pushforward
of `shiftedGeometricMeasure p`. -/
theorem integrable_exp_mul_id_map_cast_shiftedGeometricMeasure_of_neg {p : unitInterval}
    (hp : p ≠ 0) {t : ℝ} (ht : t < 0) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x))
      ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hsucc : Measurable Nat.succ := Measurable.of_discrete
  have hgeom : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (geometricMeasure p) := by
    have h := (TauCeti.Probability.integrable_exp_mul_id_map_cast_geometricMeasure_iff hp t).mpr
      (exp_pole_lt_one p ht)
    rwa [integrable_map_measure (by fun_prop) hcast.aemeasurable] at h
  rw [shiftedGeometricMeasure_def, Measure.map_map hcast hsucc,
    integrable_map_measure (by fun_prop) (hcast.comp hsucc).aemeasurable]
  have hfun : (fun k : ℕ ↦ Real.exp (t * (((Nat.cast : ℕ → ℝ) ∘ Nat.succ) k))) =
      fun k : ℕ ↦ Real.exp t * Real.exp (t * (k : ℝ)) := by
    ext k
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    rw [mul_add, mul_one, Real.exp_add, mul_comm]
  change Integrable (fun k : ℕ ↦ Real.exp (t * (((Nat.cast : ℕ → ℝ) ∘ Nat.succ) k)))
    (geometricMeasure p)
  rw [hfun]
  exact hgeom.const_mul (Real.exp t)

/-- Moment-generating function of the real cast of `shiftedGeometricMeasure p` for `p ≠ 0` and
`t < 0`: `mgf id ((shiftedGeometricMeasure p).map Nat.cast) t` equals
`p * exp t / (1 - (1 - p) * exp t)`. -/
theorem mgf_id_map_cast_shiftedGeometricMeasure_of_neg {p : unitInterval} (hp : p ≠ 0)
    {t : ℝ} (ht : t < 0) :
    mgf id ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) t =
      (p : ℝ) * Real.exp t / (1 - (1 - (p : ℝ)) * Real.exp t) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hsucc : Measurable Nat.succ := Measurable.of_discrete
  have hmgf_geom : mgf (Nat.cast : ℕ → ℝ) (geometricMeasure p) t =
      (p : ℝ) / (1 - (1 - (p : ℝ)) * Real.exp t) := by
    rw [← mgf_id_map hcast.aemeasurable]
    exact TauCeti.Probability.mgf_id_map_cast_geometricMeasure hp (exp_pole_lt_one p ht)
  rw [shiftedGeometricMeasure_def, Measure.map_map hcast hsucc,
    mgf_id_map (hcast.comp hsucc).aemeasurable]
  have hcomp : (fun k : ℕ ↦ ((k.succ : ℕ) : ℝ)) = fun k : ℕ ↦ (k : ℝ) + 1 := by
    ext k; simp [Nat.succ_eq_add_one]
  change mgf ((Nat.cast : ℕ → ℝ) ∘ Nat.succ) (geometricMeasure p) t = _
  rw [show ((Nat.cast : ℕ → ℝ) ∘ Nat.succ) = fun k : ℕ ↦ (k : ℝ) + 1 from hcomp,
    mgf_add_const, mul_one, hmgf_geom, div_mul_eq_mul_div]

/-! ### 2. Janson's Geometric Sum Lower-Tail Inequality -/

private lemma mgf_cast_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {p : unitInterval} (hp : p ≠ 0) (hX : HasLaw X (shiftedGeometricMeasure p) μ)
    {t : ℝ} (ht : t < 0) :
    mgf (fun ω ↦ (X ω : ℝ)) μ t = (p : ℝ) * Real.exp t / (1 - (1 - (p : ℝ)) * Real.exp t) := by
  have hlaw_real : HasLaw (fun ω ↦ (X ω : ℝ))
      ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) μ :=
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp hX
  rw [← mgf_id_map hlaw_real.aemeasurable, hlaw_real.map_eq]
  exact mgf_id_map_cast_shiftedGeometricMeasure_of_neg hp ht

private lemma integrable_exp_mul_cast_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ} {p : unitInterval} (hp : p ≠ 0)
    (hX : HasLaw X (shiftedGeometricMeasure p) μ) {t : ℝ} (ht : t < 0) :
    Integrable (fun ω ↦ Real.exp (t * (X ω : ℝ))) μ := by
  have hlaw_real : HasLaw (fun ω ↦ (X ω : ℝ))
      ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) μ :=
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp hX
  exact hlaw_real.integrable_fun_comp
    (integrable_exp_mul_id_map_cast_shiftedGeometricMeasure_of_neg hp ht)

private lemma inv_one_add_mul_le_exp_mul_log {α l : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hl0 : 0 < l) :
    (1 + α * (l⁻¹ - 1))⁻¹ ≤ Real.exp (α * Real.log l) := by
  have hl_inv_pos : 0 < l⁻¹ := inv_pos.mpr hl0
  have hden_pos : 0 < 1 + α * (l⁻¹ - 1) := by
    rw [show 1 + α * (l⁻¹ - 1) = (1 - α) * 1 + α * l⁻¹ by ring]
    rcases hα0.eq_or_lt with h0 | hα_pos
    · rw [← h0]; norm_num
    · have ha : 0 ≤ (1 - α) * 1 := by linarith
      have hb : 0 < α * l⁻¹ := mul_pos hα_pos hl_inv_pos
      linarith
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (by simp : (1 : ℝ) ∈ Set.Ioi 0) hl_inv_pos (sub_nonneg.mpr hα1) hα0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one, Real.log_inv] at hconc
  rw [show (1 - α) + α * l⁻¹ = 1 + α * (l⁻¹ - 1) by ring] at hconc
  have hneg : -Real.log (1 + α * (l⁻¹ - 1)) ≤ α * Real.log l := by linarith
  calc
    (1 + α * (l⁻¹ - 1))⁻¹ = Real.exp (-Real.log (1 + α * (l⁻¹ - 1))) := by
      rw [Real.exp_neg, Real.exp_log hden_pos]
    _ ≤ Real.exp (α * Real.log l) := Real.exp_le_exp.mpr hneg

/-- **Janson's geometric sum lower-tail inequality**: for mutually independent 1-based geometric
random variables `X i` (`i ∈ s`) with parameters `p i ≥ p_star > 0` and any `0 < l ≤ 1`, writing
`M := ∑ i ∈ s, 1 / (p i : ℝ)` for the mean of the sum, the lower-tail probability
`μ.real {ω | ∑ i ∈ s, (X i ω : ℝ) ≤ l * M}` is bounded above by
`Real.exp (-p_star * M * (l - 1 - Real.log l))`. -/
theorem janson_geometric_sum_lower_tail {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℕ} {p : ι → unitInterval}
    {p_star l : ℝ} (hindep : iIndepFun X μ)
    (hlaw : ∀ i ∈ s, HasLaw (X i) (shiftedGeometricMeasure (p i)) μ)
    (hp_star : 0 < p_star) (hp_le : ∀ i ∈ s, p_star ≤ (p i : ℝ))
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    μ.real {ω | ∑ i ∈ s, (X i ω : ℝ) ≤ l * ∑ i ∈ s, (1 / (p i : ℝ))} ≤
      Real.exp (-p_star * (∑ i ∈ s, (1 / (p i : ℝ))) * (l - 1 - Real.log l)) := by
  rcases eq_or_lt_of_le hl1 with rfl | hl_lt1
  · simp only [sub_self, Real.log_one, mul_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  by_cases hs : s = ∅
  · subst hs
    simp only [Finset.sum_empty, mul_zero, zero_mul, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  set M : ℝ := ∑ i ∈ s, (1 / (p i : ℝ))
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i hi ↦ by
    have hpi : 0 < (p i : ℝ) := hp_star.trans_le (hp_le i hi)
    positivity
  have hl_inv_gt1 : 1 < l⁻¹ := one_lt_inv₀ hl0 |>.mpr hl_lt1
  set E : ℝ := 1 + p_star * (l⁻¹ - 1)
  have hE_gt1 : 1 < E := by
    have : 0 < p_star * (l⁻¹ - 1) := mul_pos hp_star (sub_pos.mpr hl_inv_gt1)
    linarith
  have hE_pos : 0 < E := zero_lt_one.trans hE_gt1
  set t : ℝ := -Real.log E
  have ht_neg : t < 0 := neg_lt_zero.mpr (Real.log_pos hE_gt1)
  have hcast_indep : iIndepFun (fun i ω ↦ (X i ω : ℝ)) μ :=
    hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ Measurable.of_discrete
  have haemeas : ∀ i ∈ s, AEMeasurable (fun ω ↦ (X i ω : ℝ)) μ := fun i hi ↦
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp_aemeasurable
      (hlaw i hi).aemeasurable
  have hp_ne : ∀ i ∈ s, p i ≠ 0 := fun i hi h0 ↦ by
    have := hp_le i hi; simp [h0] at this; linarith
  have hint_i : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * (X i ω : ℝ))) μ := fun i hi ↦
    integrable_exp_mul_cast_of_hasLaw_shiftedGeometric (hp_ne i hi) (hlaw i hi) ht_neg
  have hint_sum : Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, (X i ω : ℝ))) μ :=
    hcast_indep.integrable_exp_mul_fun_sum hint_i
  have hchernoff := measure_le_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ ∑ i ∈ s, (X i ω : ℝ))
    (l * M) ht_neg.le hint_sum
  have hfactor : ∀ i ∈ s,
      mgf (fun ω ↦ (X i ω : ℝ)) μ t ≤
        Real.exp (p_star * (1 / (p i : ℝ)) * Real.log l) := by
    intro i hi
    have hq_pos : 0 < (p i : ℝ) := hp_star.trans_le (hp_le i hi)
    have hexp_t : Real.exp t = E⁻¹ := by
      rw [show t = -Real.log E from rfl, Real.exp_neg, Real.exp_log hE_pos]
    rw [mgf_cast_of_hasLaw_shiftedGeometric (hp_ne i hi) (hlaw i hi) ht_neg, hexp_t]
    have hmgf_eq : (p i : ℝ) * E⁻¹ / (1 - (1 - (p i : ℝ)) * E⁻¹) =
        (1 + (p_star / (p i : ℝ)) * (l⁻¹ - 1))⁻¹ := by
      have hsub_pos : 0 < (p i : ℝ) + p_star * (l⁻¹ - 1) := by
        have : 0 < p_star * (l⁻¹ - 1) := mul_pos hp_star (sub_pos.mpr hl_inv_gt1)
        linarith
      have hden_eq : 1 - (1 - (p i : ℝ)) * E⁻¹ = ((p i : ℝ) + p_star * (l⁻¹ - 1)) / E := by
        dsimp [E]; field_simp [hE_pos.ne']; ring
      rw [hden_eq]
      field_simp [hE_pos.ne', hq_pos.ne', hsub_pos.ne']
    rw [hmgf_eq]
    have hbound := inv_one_add_mul_le_exp_mul_log
      (div_nonneg hp_star.le hq_pos.le) ((div_le_one hq_pos).mpr (hp_le i hi)) hl0
    rwa [show p_star / (p i : ℝ) * Real.log l = p_star * (1 / (p i : ℝ)) * Real.log l by ring]
      at hbound
  have hprod_le :
      mgf (fun ω ↦ ∑ i ∈ s, (X i ω : ℝ)) μ t ≤ Real.exp (p_star * M * Real.log l) := by
    rw [hcast_indep.mgf_sum_of_aemeasurable haemeas]
    calc
      ∏ i ∈ s, mgf (fun ω ↦ (X i ω : ℝ)) μ t
          ≤ ∏ i ∈ s, Real.exp (p_star * (1 / (p i : ℝ)) * Real.log l) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) hfactor
      _ = Real.exp (∑ i ∈ s, p_star * (1 / (p i : ℝ)) * Real.log l) := by rw [Real.exp_sum]
      _ = Real.exp (p_star * M * Real.log l) := by
        congr 1; dsimp [M]; rw [Finset.mul_sum, Finset.sum_mul]
  have hneg_t_le : -t * (l * M) ≤ -p_star * M * (l - 1) := by
    have hlogE : Real.log E ≤ E - 1 := Real.log_le_sub_one_of_pos hE_pos
    have hE_sub : E - 1 = p_star * (l⁻¹ - 1) := by dsimp [E]; ring
    rw [show -t = Real.log E from neg_neg (Real.log E)]
    calc
      Real.log E * (l * M) ≤ (E - 1) * (l * M) :=
        mul_le_mul_of_nonneg_right hlogE (mul_nonneg hl0.le hM_nonneg)
      _ = p_star * (l⁻¹ - 1) * (l * M) := by rw [hE_sub]
      _ = -p_star * M * (l - 1) := by field_simp [hl0.ne']; ring
  calc
    μ.real {ω | ∑ i ∈ s, (X i ω : ℝ) ≤ l * M}
        ≤ Real.exp (-t * (l * M)) * mgf (fun ω ↦ ∑ i ∈ s, (X i ω : ℝ)) μ t := hchernoff
    _ ≤ Real.exp (-p_star * M * (l - 1)) * Real.exp (p_star * M * Real.log l) :=
      mul_le_mul (Real.exp_le_exp.mpr hneg_t_le) hprod_le mgf_nonneg (Real.exp_pos _).le
    _ = Real.exp (-p_star * M * (l - 1 - Real.log l)) := by
      rw [← Real.exp_add]; congr 1; ring

/-- Finite-product specialization of Janson's geometric sum lower-tail inequality on
`Measure.pi fun i : ι ↦ shiftedGeometricMeasure (p i)`. -/
theorem pi_shiftedGeometricMeasure_real_sum_le_mul_le_exp {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {p_star l : ℝ} (hp_star : 0 < p_star)
    (hp_le : ∀ i : ι, p_star ≤ (p i : ℝ)) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    (Measure.pi fun i : ι ↦ shiftedGeometricMeasure (p i)).real
        {ω : ι → ℕ | ∑ i : ι, (ω i : ℝ) ≤ l * ∑ i : ι, (1 / (p i : ℝ))} ≤
      Real.exp (-p_star * (∑ i : ι, (1 / (p i : ℝ))) * (l - 1 - Real.log l)) := by
  have hindep : iIndepFun (fun i (ω : ι → ℕ) ↦ ω i)
      (Measure.pi fun i : ι ↦ shiftedGeometricMeasure (p i)) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ i ∈ (Finset.univ : Finset ι),
      HasLaw (fun (ω : ι → ℕ) ↦ ω i) (shiftedGeometricMeasure (p i))
        (Measure.pi fun j : ι ↦ shiftedGeometricMeasure (p j)) := fun i _ ↦
    (measurePreserving_eval (fun j : ι ↦ shiftedGeometricMeasure (p j)) i).hasLaw
  exact janson_geometric_sum_lower_tail hindep hlaw hp_star (fun i _ ↦ hp_le i) hl0 hl1

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

private lemma pi_fin2_real_const {p : Fin 2 → unitInterval} (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0)
    (k : ℕ) :
    (Measure.pi fun i : Fin 2 ↦ shiftedGeometricMeasure (p i)).real
        {(fun _ : Fin 2 ↦ k + 1)} =
      ((1 - (p 0 : ℝ)) ^ k * (p 0 : ℝ)) * ((1 - (p 1 : ℝ)) ^ k * (p 1 : ℝ)) := by
  have hset : ({(fun _ : Fin 2 ↦ k + 1)} : Set (Fin 2 → ℕ)) =
      Set.pi Set.univ fun _ : Fin 2 ↦ ({k + 1} : Set ℕ) := by ext ω; simp [funext_iff]
  rw [measureReal_def, hset, Measure.pi_pi]
  simp only [Fin.prod_univ_two, Fin.isValue]
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    shiftedGeometricMeasure_real_singleton hp0 k, shiftedGeometricMeasure_real_singleton hp1 k]

private lemma pi_fin1_real_sum_le {p0 : unitInterval} (hp0 : p0 ≠ 0) {c : ℝ} (n : ℕ)
    (hc : c = (n + 1 : ℝ)) :
    (Measure.pi fun _ : Fin 1 ↦ shiftedGeometricMeasure p0).real
        {ω : Fin 1 → ℕ | ∑ i : Fin 1, (ω i : ℝ) ≤ c} =
      1 - (1 - (p0 : ℝ)) ^ (n + 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ shiftedGeometricMeasure p0) 0
  have hpre : {ω : Fin 1 → ℕ | ∑ i : Fin 1, (ω i : ℝ) ≤ c} =
      Function.eval 0 ⁻¹' {k : ℕ | k ≤ n + 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue,
      Set.mem_preimage, Function.eval, hc]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  rw [hpre, measureReal_def, hmp.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet),
    ← measureReal_def, shiftedGeometricMeasure_real_Iic hp0 n]

/-- Explicit heterogeneous non-vacuity witness on `Fin 2 → ℕ` with parameters `p = (1/2, 1/3)` and
`p_star = 1/3`. At `l = 2/5` (`l * M = 2`), the exact tail probability equals `1/6`, satisfying
`0 < 1/6 < JansonBound < 1`. At the endpoint `l = 1` (`l * M = 5`), the tail probability lies
strictly in `[1/6, 1)` while Janson's upper bound equals `1`. -/
theorem exists_nontrivial_janson_geometric_sum_witness :
    ∃ (p : Fin 2 → unitInterval) (p_star l : ℝ),
      0 < p_star ∧ (∀ i : Fin 2, p_star ≤ (p i : ℝ)) ∧ 0 < l ∧ l < 1 ∧
      let μ := Measure.pi fun i : Fin 2 ↦ shiftedGeometricMeasure (p i)
      let M := ∑ i : Fin 2, (1 / (p i : ℝ))
      μ.real {ω : Fin 2 → ℕ | ∑ i : Fin 2, (ω i : ℝ) ≤ l * M} = 1 / 6 ∧
      1 / 6 < Real.exp (-p_star * M * (l - 1 - Real.log l)) ∧
      Real.exp (-p_star * M * (l - 1 - Real.log l)) < 1 ∧
      1 / 6 ≤ μ.real {ω : Fin 2 → ℕ | ∑ i : Fin 2, (ω i : ℝ) ≤ 1 * M} ∧
      μ.real {ω : Fin 2 → ℕ | ∑ i : Fin 2, (ω i : ℝ) ≤ 1 * M} < 1 ∧
      Real.exp (-p_star * M * ((1 : ℝ) - 1 - Real.log 1)) = 1 := by
  let p0 : unitInterval := ⟨1 / 2, by norm_num⟩
  let p1 : unitInterval := ⟨1 / 3, by norm_num⟩
  let p : Fin 2 → unitInterval := ![p0, p1]
  have hp0_ne : p 0 ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; norm_num [p, p0] at this
  have hp1_ne : p 1 ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; norm_num [p, p1] at this
  let μ : Measure (Fin 2 → ℕ) := Measure.pi fun i : Fin 2 ↦ shiftedGeometricMeasure (p i)
  have hle : ∀ i : Fin 2, (1 / 3 : ℝ) ≤ (p i : ℝ) := fun i ↦ by
    fin_cases i <;> norm_num [p, p0, p1]
  have hM : (∑ i : Fin 2, (1 / (p i : ℝ))) = 5 := by
    rw [Fin.sum_univ_two]; norm_num [p, p0, p1]
  have h_ae : ∀ i : Fin 2, ∀ᵐ ω ∂μ, (1 : ℕ) ≤ ω i := fun i ↦ by
    have hnull : μ {ω : Fin 2 → ℕ | ω i = 0} = 0 := by
      have hmp := measurePreserving_eval (fun j : Fin 2 ↦ shiftedGeometricMeasure (p j)) i
      rw [show {ω : Fin 2 → ℕ | ω i = 0} = Function.eval i ⁻¹' ({0} : Set ℕ) from rfl,
        hmp.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet)]
      exact shiftedGeometricMeasure_singleton_zero (p i)
    rw [ae_iff]; convert hnull using 2; ext ω; simp [Nat.one_le_iff_ne_zero]
  have h_pt11 : μ.real ({(fun _ : Fin 2 ↦ (1 : ℕ))} : Set (Fin 2 → ℕ)) = 1 / 6 := by
    rw [pi_fin2_real_const hp0_ne hp1_ne 0]; norm_num [p, p0, p1]
  have h_ev1 : μ.real {ω : Fin 2 → ℕ | ∑ i : Fin 2, (ω i : ℝ) ≤ (2 / 5 : ℝ) * 5} = 1 / 6 := by
    have hcongr : {ω : Fin 2 → ℕ | ∑ i : Fin 2, (ω i : ℝ) ≤ (2 / 5 : ℝ) * 5} =ᵐ[μ]
        ({(fun _ : Fin 2 ↦ (1 : ℕ))} : Set (Fin 2 → ℕ)) := by
      filter_upwards [h_ae 0, h_ae 1] with ω h0 h1
      simp only [Fin.sum_univ_two, Set.mem_singleton_iff, funext_iff,
        Fin.forall_fin_two]
      refine ⟨fun hsum ↦ ?_, fun ⟨h0eq, h1eq⟩ ↦ by rw [h0eq, h1eq]; norm_num⟩
      have hsum_nat : ω 0 + ω 1 ≤ 2 := by exact_mod_cast (by linarith : (ω 0 : ℝ) + ω 1 ≤ 2)
      omega
    rw [measureReal_congr hcongr, h_pt11]
  have h_exp_gt : (1 / 6 : ℝ) < Real.exp (-(1 / 3 : ℝ) * 5 * (2 / 5 - 1 - Real.log (2 / 5))) := by
    have hlog : Real.log (5 / 2 : ℝ) ≤ 3 / 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
    have hexp_arg : -(3 / 2 : ℝ) ≤ -(1 / 3 : ℝ) * 5 * (2 / 5 - 1 - Real.log (2 / 5)) := by
      rw [show Real.log (2 / 5 : ℝ) = -Real.log (5 / 2 : ℝ) by
        rw [show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]]
      linarith
    have hexp3_lt : Real.exp (3 / 2 : ℝ) < 6 := by
      have h3 : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
        rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
      have hexp_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 < 6 ^ 2 := by
        rw [h3]
        exact (pow_lt_pow_left₀ hexp_lt3 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have h16_lt : (1 / 6 : ℝ) < Real.exp (-(3 / 2 : ℝ)) := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
      exact hexp3_lt
    exact h16_lt.trans_le (Real.exp_le_exp.mpr hexp_arg)
  have h_exp_lt1 : Real.exp (-(1 / 3 : ℝ) * 5 * (2 / 5 - 1 - Real.log (2 / 5))) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num)]
  have h_end_ge : 1 / 6 ≤ μ.real {ω : Fin 2 → ℕ | ∑ i : Fin 2, (ω i : ℝ) ≤ 1 * 5} := by
    rw [← h_pt11]
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_singleton_iff] at hω; subst hω; norm_num [Fin.sum_univ_two]
  have h_end_lt1 : μ.real {ω : Fin 2 → ℕ | ∑ i : Fin 2, (ω i : ℝ) ≤ 1 * 5} < 1 := by
    have hsub : {(fun _ : Fin 2 ↦ (3 : ℕ))} ⊆
        {ω : Fin 2 → ℕ | ∑ i : Fin 2, (ω i : ℝ) ≤ 1 * 5}ᶜ := by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω; subst hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Fin.sum_univ_two]; norm_num
    have hpt33 : 0 < μ.real ({(fun _ : Fin 2 ↦ (3 : ℕ))} : Set (Fin 2 → ℕ)) := by
      rw [pi_fin2_real_const hp0_ne hp1_ne 2]; norm_num [p, p0, p1]
    have hcompl_pos : 0 < μ.real ({ω : Fin 2 → ℕ | ∑ i : Fin 2, (ω i : ℝ) ≤ 1 * 5}ᶜ) :=
      hpt33.trans_le (measureReal_mono hsub)
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hcompl_pos
    linarith
  refine ⟨p, 1 / 3, 2 / 5, by norm_num, hle, by norm_num, by norm_num, ?_⟩
  dsimp only; rw [hM]
  exact ⟨h_ev1, h_exp_gt, h_exp_lt1, h_end_ge, h_end_lt1, by simp⟩

/-- Sharpness and monotonicity witnesses for Janson's geometric sum lower-tail inequality:
1. Monotonicity in `p_star`: for `0 < p_star₁ < p_star₂ ≤ p i` and `0 < l < 1`, larger `p_star`
   yields a strictly smaller upper bound whenever the sum is nonempty.
2. Sharpness of `l ≤ 1`: for a single `Geom₁(1/2)` variable at `l = 4 > 1`, the true lower-tail
   probability `255/256` strictly exceeds the Janson formula `exp (-(3 - log 4))`.
3. Sharpness of `∀ i, p_star ≤ p i`: for a single `Geom₁(1/4)` variable at `l = 1/2` and
   `p_star = 4 > 1/4`, the true lower-tail probability `7/16` strictly exceeds the Janson
   formula. -/
theorem janson_geometric_sum_sharpness_witnesses :
    (∀ {ι : Type*} {s : Finset ι} {p : ι → unitInterval} {p_star₁ p_star₂ l : ℝ},
      s.Nonempty → 0 < p_star₁ → p_star₁ < p_star₂ → (∀ i ∈ s, p_star₂ ≤ (p i : ℝ)) →
      0 < l → l < 1 →
      Real.exp (-p_star₂ * (∑ i ∈ s, (1 / (p i : ℝ))) * (l - 1 - Real.log l)) <
        Real.exp (-p_star₁ * (∑ i ∈ s, (1 / (p i : ℝ))) * (l - 1 - Real.log l))) ∧
    (∃ (p : Fin 1 → unitInterval) (p_star l : ℝ),
      0 < p_star ∧ (∀ i : Fin 1, p_star ≤ (p i : ℝ)) ∧ 1 < l ∧
      Real.exp (-p_star * (∑ i : Fin 1, (1 / (p i : ℝ))) * (l - 1 - Real.log l)) <
        (Measure.pi fun i : Fin 1 ↦ shiftedGeometricMeasure (p i)).real
          {ω : Fin 1 → ℕ | ∑ i : Fin 1, (ω i : ℝ) ≤ l * ∑ i : Fin 1, (1 / (p i : ℝ))}) ∧
    (∃ (p : Fin 1 → unitInterval) (p_star l : ℝ),
      0 < p_star ∧ 0 < l ∧ l ≤ 1 ∧ (∃ i : Fin 1, (p i : ℝ) < p_star) ∧
      Real.exp (-p_star * (∑ i : Fin 1, (1 / (p i : ℝ))) * (l - 1 - Real.log l)) <
        (Measure.pi fun i : Fin 1 ↦ shiftedGeometricMeasure (p i)).real
          {ω : Fin 1 → ℕ | ∑ i : Fin 1, (ω i : ℝ) ≤ l * ∑ i : Fin 1, (1 / (p i : ℝ))}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι s p p_star₁ p_star₂ l hs hp1 hp12 hp2 hl0 hl1
    rw [Real.exp_lt_exp]
    have hM_pos : 0 < ∑ i ∈ s, (1 / (p i : ℝ)) := by
      rcases hs with ⟨i₀, hi₀⟩
      have hi₀_pos : 0 < (p i₀ : ℝ) := hp1.trans_le (hp12.le.trans (hp2 i₀ hi₀))
      exact Finset.sum_pos' (fun i _ ↦ div_nonneg zero_le_one (unitInterval.nonneg (p i)))
        ⟨i₀, hi₀, one_div_pos.mpr hi₀_pos⟩
    have hrate_pos : 0 < l - 1 - Real.log l := by
      linarith [Real.log_lt_sub_one_of_pos hl0 hl1.ne]
    have hmul : p_star₁ * (∑ i ∈ s, (1 / (p i : ℝ))) * (l - 1 - Real.log l) <
        p_star₂ * (∑ i ∈ s, (1 / (p i : ℝ))) * (l - 1 - Real.log l) := by gcongr
    linarith
  · let p0 : unitInterval := ⟨1 / 2, by norm_num⟩
    have hp0_ne : p0 ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; norm_num [p0] at this
    refine ⟨fun _ ↦ p0, 1 / 2, 4, by norm_num, fun _ ↦ by norm_num [p0], by norm_num, ?_⟩
    have hM : (∑ _ : Fin 1, (1 / (p0 : ℝ))) = 2 := by norm_num [p0]
    have hexp_bound : Real.exp (-(1 / 2 : ℝ) * 2 * (4 - 1 - Real.log 4)) < 1 / 2 := by
      rw [show -(1 / 2 : ℝ) * 2 * (4 - 1 - Real.log 4) = Real.log 4 - 3 by ring,
        Real.exp_sub, Real.exp_log (by norm_num)]
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have h8_lt_e3 : (8 : ℝ) < Real.exp 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * (1 : ℝ) by norm_num, exp_natCast_mul]
        calc
          (8 : ℝ) = 2 ^ 3 := by norm_num
          _ < (Real.exp 1) ^ 3 := by gcongr
      rw [div_lt_iff₀ (Real.exp_pos 3)]; linarith
    have hprob : (Measure.pi fun _ : Fin 1 ↦ shiftedGeometricMeasure p0).real
        {ω : Fin 1 → ℕ | ∑ i : Fin 1, (ω i : ℝ) ≤ 4 * 2} = 255 / 256 := by
      rw [pi_fin1_real_sum_le hp0_ne 7 (by norm_num)]; norm_num [p0]
    rw [hM, hprob]; linarith
  · let p0 : unitInterval := ⟨1 / 4, by norm_num⟩
    have hp0_ne : p0 ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; norm_num [p0] at this
    refine ⟨fun _ ↦ p0, 4, 1 / 2, by norm_num, by norm_num, by norm_num,
      ⟨0, by norm_num [p0]⟩, ?_⟩
    have hM : (∑ _ : Fin 1, (1 / (p0 : ℝ))) = 4 := by norm_num [p0]
    have hexp_bound : Real.exp (-(4 : ℝ) * 4 * (1 / 2 - 1 - Real.log (1 / 2))) < 7 / 16 := by
      rw [show -(4 : ℝ) * 4 * (1 / 2 - 1 - Real.log (1 / 2)) = 16 * (1 / 2 - Real.log 2) by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring]
      have hexp_half : Real.exp (1 / 2 : ℝ) ^ 2 < 3 := by
        rw [← exp_natCast_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
      have hratio : Real.exp (1 / 2 - Real.log 2) ^ 2 < 3 / 4 := by
        rw [Real.exp_sub, Real.exp_log (by norm_num), div_pow]; linarith
      rw [show (16 : ℝ) * (1 / 2 - Real.log 2) =
        ((8 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * (1 / 2 - Real.log 2)) by ring,
        exp_natCast_mul, exp_natCast_mul]
      exact (pow_lt_pow_left₀ hratio (by positivity) (by norm_num)).trans (by norm_num)
    have hprob : (Measure.pi fun _ : Fin 1 ↦ shiftedGeometricMeasure p0).real
        {ω : Fin 1 → ℕ | ∑ i : Fin 1, (ω i : ℝ) ≤ (1 / 2 : ℝ) * 4} = 7 / 16 := by
      rw [pi_fin1_real_sum_le hp0_ne 1 (by norm_num)]; norm_num [p0]
    rw [hM, hprob]; exact hexp_bound

end ProbabilityTheory
