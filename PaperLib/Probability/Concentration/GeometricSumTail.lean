module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Janson Upper-Tail Concentration for Sums of Geometric Random Variables

This module formalizes Janson's exponential upper-tail inequality (Janson 2018, Theorem 2.1) for
sums of independent 1-indexed geometric random variables with heterogeneous success parameters
$p_i \in (0, 1]$, together with its sequential waiting-time recurrence form, single-variable MGF
bounds on `ProbabilityTheory.geometricMeasure`, and non-vacuity and sharpness witnesses:

1. **Single-variable shifted geometric MGF bounds**: exact computation and pole condition for
   `mgf (fun n : ℕ ↦ (n : ℝ) + 1) (geometricMeasure p) t`, together with the weighted AM-GM /
   Bernoulli comparison bound `mgf_add_one_geometricMeasure_le_rpow`.
2. **Janson's upper-tail inequality for independent geometric sums**:
   `iIndepFun.integrable_exp_mul_sum_add_one_of_hasLaw_geometricMeasure`,
   `iIndepFun.mgf_sum_add_one_le_of_hasLaw_geometricMeasure`,
   `iIndepFun.measureReal_sum_add_one_ge_le_of_hasLaw_geometricMeasure` (1-indexed), and
   `iIndepFun.measureReal_sum_ge_le_of_hasLaw_geometricMeasure` (0-indexed).
3. **Sequential waiting recurrence form**: `geomWaitTail` for finite sequences of heterogeneous
   geometric waiting steps, monotonicity transfer `geomWaitTail_rec_le`, and Janson's tail bound
   `geomWaitTail_le_exp`.
4. **Sharpness and non-vacuity witnesses**: necessity of $\lambda \ge 1$
   (`not_jansonTail_of_lam_lt_one`) and a concrete two-coordinate fair geometric sum witness on
   `Fin 2 → ℕ` (`exists_nontrivial_geometricSumTail_witness`).

All results are proved under standard Lean axioms.

## References

* Samuel Baguley, Andreas Göbel, Nicolas Klodt, George Skretas, John Sylvester, et al.,
  *Temporal Exploration of Random Spanning Tree Models*, arXiv:2508.03361 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Single-variable shifted geometric MGF bounds -/

section GeometricMGF

private lemma one_sub_mul_le_one_sub_rpow {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (_hz0 : 0 ≤ z) (hz1 : z < 1) : (1 - z) ^ θ ≤ 1 - θ * z := by
  have hpow := Real.geom_mean_le_arith_mean2_weighted hθ0 (sub_nonneg.mpr hθ1)
    (sub_nonneg.mpr hz1.le) zero_le_one (add_sub_cancel θ 1)
  simp only [Real.one_rpow, mul_one] at hpow
  linarith

private lemma one_sub_mul_inv_le_one_sub_inv_rpow {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1) : (1 - θ * z)⁻¹ ≤ ((1 - z)⁻¹) ^ θ := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have h1tz : 0 < 1 - θ * z := by nlinarith
  have hle : (1 - z) ^ θ ≤ 1 - θ * z := one_sub_mul_le_one_sub_rpow hθ0 hθ1 hz0 hz1
  rw [Real.inv_rpow h1z.le, ← Real.rpow_neg h1z.le]
  calc
    (1 - θ * z)⁻¹ ≤ ((1 - z) ^ θ)⁻¹ := by
      rw [inv_le_inv₀ h1tz (Real.rpow_pos_of_pos h1z θ)]
      exact hle
    _ = (1 - z) ^ (-θ) := (Real.rpow_neg h1z.le θ).symm

/-- Exact exponential integrability criterion for 1-indexed geometric trials `(n : ℝ) + 1`
under `geometricMeasure p` with `p ≠ 0`. -/
theorem integrable_exp_mul_add_one_geometricMeasure_iff {p : unitInterval} (hp : p ≠ 0) (t : ℝ) :
    Integrable (fun n : ℕ ↦ Real.exp (t * ((n : ℝ) + 1))) (geometricMeasure p) ↔
      (1 - (p : ℝ)) * Real.exp t < 1 := by
  have h0 : Integrable (fun n : ℕ ↦ Real.exp (t * (n : ℝ))) (geometricMeasure p) ↔
      (1 - (p : ℝ)) * Real.exp t < 1 := by
    have hmap := TauCeti.Probability.integrable_exp_mul_id_map_cast_geometricMeasure_iff hp t
    have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
    have hcomp :
        Integrable (fun x : ℝ ↦ Real.exp (t * x)) ((geometricMeasure p).map Nat.cast) ↔
          Integrable (fun n : ℕ ↦ Real.exp (t * (n : ℝ))) (geometricMeasure p) := by
      simpa [Function.comp_def] using
        (integrable_map_measure (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable hm.aemeasurable)
    exact hcomp.symm.trans hmap
  rw [← h0]
  have heq : (fun n : ℕ ↦ Real.exp (t * ((n : ℝ) + 1))) =
      fun n : ℕ ↦ Real.exp t * Real.exp (t * (n : ℝ)) := by
    ext n
    rw [mul_add, mul_one, ← Real.exp_add, add_comm]
  rw [heq]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_pos t).ne') _

/-- Moment-generating function of 1-indexed geometric trials `(n : ℝ) + 1` under
`geometricMeasure p` (`p ≠ 0`) on its exact finiteness domain `(1 - p) * exp t < 1`. -/
theorem mgf_add_one_geometricMeasure {p : unitInterval} (hp : p ≠ 0) {t : ℝ}
    (ht : (1 - (p : ℝ)) * Real.exp t < 1) :
    mgf (fun n : ℕ ↦ (n : ℝ) + 1) (geometricMeasure p) t =
      (p : ℝ) * Real.exp t / (1 - (1 - (p : ℝ)) * Real.exp t) := by
  have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hcast : mgf (Nat.cast : ℕ → ℝ) (geometricMeasure p) t =
      mgf id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) t := by
    rw [mgf_id_map hm.aemeasurable]
  have hmgf0 : mgf (Nat.cast : ℕ → ℝ) (geometricMeasure p) t =
      (p : ℝ) / (1 - (1 - (p : ℝ)) * Real.exp t) := by
    rw [hcast, TauCeti.Probability.mgf_id_map_cast_geometricMeasure hp ht]
  rw [mgf_add_const, hmgf0, mul_one]
  ring

private lemma geom_mgf_formula_le_rpow {p p₀ t : ℝ} (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ p)
    (ht0 : 0 ≤ t) (ht_dom : 1 - Real.exp (-t) < p₀) :
    p * Real.exp t / (1 - (1 - p) * Real.exp t) ≤
      (1 - (1 - Real.exp (-t)) / p₀) ^ (-(p₀ / p)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le hp₀ hp₀_le
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  set z : ℝ := (1 - Real.exp (-t)) / p₀
  set θ : ℝ := p₀ / p
  have hz0 : 0 ≤ z := by
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0)
    exact div_nonneg (sub_nonneg.mpr h1) hp₀.le
  have hz1 : z < 1 := (div_lt_one hp₀).mpr ht_dom
  have hθ0 : 0 ≤ θ := div_nonneg hp₀.le hp_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hp_pos).mpr hp₀_le
  have hmgf_eq : p * Real.exp t / (1 - (1 - p) * Real.exp t) = (1 - θ * z)⁻¹ := by
    have hθz : θ * z = (1 - Real.exp (-t)) / p := by
      dsimp only [θ, z]
      field_simp [hp₀.ne', hp_pos.ne']
    have hden : 1 - (1 - p) * Real.exp t = p * Real.exp t * (1 - θ * z) := by
      rw [hθz]
      have hne : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [hp_pos.ne']
      linarith [hne]
    rw [hden]
    have hne1 : 1 - θ * z ≠ 0 := by nlinarith
    field_simp [hp_pos.ne', hexp_pos.ne', hne1]
  rw [hmgf_eq]
  have hineq := one_sub_mul_inv_le_one_sub_inv_rpow hθ0 hθ1 hz0 hz1
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  rwa [Real.inv_rpow h1z.le, ← Real.rpow_neg h1z.le] at hineq

/-- Key comparison bound in Janson's proof: for `0 < p₀ ≤ p ≤ 1` and `0 ≤ t` with
`1 - exp (-t) < p₀`, the 1-indexed geometric MGF satisfies
`mgf (fun n ↦ (n : ℝ) + 1) (geometricMeasure p) t ≤ (1 - (1 - exp (-t)) / p₀) ^ (-(p₀ / p))`. -/
theorem mgf_add_one_geometricMeasure_le_rpow {p : unitInterval} {p₀ t : ℝ} (hp₀ : 0 < p₀)
    (hp₀_le : p₀ ≤ (p : ℝ)) (ht0 : 0 ≤ t) (ht_dom : 1 - Real.exp (-t) < p₀) :
    mgf (fun n : ℕ ↦ (n : ℝ) + 1) (geometricMeasure p) t ≤
      (1 - (1 - Real.exp (-t)) / p₀) ^ (-(p₀ / (p : ℝ))) := by
  have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le hp₀ hp₀_le
  have hp_ne : p ≠ 0 := by
    intro h0
    subst h0
    simp at hp_pos
  have hinv : 1 - (p : ℝ) < Real.exp (-t) := by linarith [lt_of_lt_of_le ht_dom hp₀_le]
  have ht_dom' : (1 - (p : ℝ)) * Real.exp t < 1 := by
    have hmul := mul_lt_mul_of_pos_right hinv (Real.exp_pos t)
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  rw [mgf_add_one_geometricMeasure hp_ne ht_dom']
  exact geom_mgf_formula_le_rpow hp₀ hp₀_le ht0 ht_dom

end GeometricMGF

/-! ### 2. Janson's upper-tail inequality for independent geometric sums -/

section IndependentGeometricSums

private lemma one_sub_exp_neg_tilt_lt {p₀ lam : ℝ} (hp₀ : 0 < p₀) (hlam : 1 ≤ lam) :
    1 - Real.exp (-(p₀ * (1 - 1 / lam))) < p₀ := by
  set t : ℝ := p₀ * (1 - 1 / lam)
  have hlin : 1 - Real.exp (-t) ≤ t := by
    linarith [Real.add_one_le_exp (-t)]
  have hlt : t < p₀ := by
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    have hdiv_pos : 0 < 1 / lam := div_pos zero_lt_one hlam_pos
    nlinarith
  exact lt_of_le_of_lt hlin hlt

private lemma one_sub_div_inv_le_lam {p₀ lam : ℝ} (hp₀ : 0 < p₀) (hlam : 1 ≤ lam) :
    (1 - (1 - Real.exp (-(p₀ * (1 - 1 / lam)))) / p₀)⁻¹ ≤ lam := by
  set t : ℝ := p₀ * (1 - 1 / lam)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hnum : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hdiv_le : (1 - Real.exp (-t)) / p₀ ≤ 1 - 1 / lam := by
    rw [div_le_iff₀ hp₀]
    simpa [t, mul_comm] using hnum
  have hden_ge : 1 / lam ≤ 1 - (1 - Real.exp (-t)) / p₀ := by linarith
  have hden_pos : 0 < 1 - (1 - Real.exp (-t)) / p₀ :=
    lt_of_lt_of_le (div_pos zero_lt_one hlam_pos) hden_ge
  calc
    (1 - (1 - Real.exp (-t)) / p₀)⁻¹ ≤ (1 / lam)⁻¹ := by
      rw [inv_le_inv₀ hden_pos (div_pos zero_lt_one hlam_pos)]
      exact hden_ge
    _ = lam := by simp

/-- **Exponential integrability of independent geometric sums**: if `X : ι → Ω → ℕ` are
mutually independent with `HasLaw (X i) (geometricMeasure (p i)) μ` on `s : Finset ι` and
`0 < p₀ ≤ p i` for all `i ∈ s`, then `ω ↦ exp (t * ∑ i ∈ s, ((X i ω : ℝ) + 1))` is
`μ`-integrable whenever `1 - exp (-t) < p₀`. -/
theorem iIndepFun.integrable_exp_mul_sum_add_one_of_hasLaw_geometricMeasure {ι Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℕ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {p : ι → unitInterval}
    (h_law : ∀ i ∈ s, HasLaw (X i) (geometricMeasure (p i)) μ) {p₀ t : ℝ} (hp₀ : 0 < p₀)
    (hp₀_le : ∀ i ∈ s, p₀ ≤ (p i : ℝ)) (ht : 1 - Real.exp (-t) < p₀) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, ((X i ω : ℝ) + 1))) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ (X i ω : ℝ) + 1
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun _ n ↦ (n : ℝ) + 1) fun _ ↦ measurable_of_countable _
  refine hY_indep.integrable_exp_mul_fun_sum fun i hi ↦ ?_
  have hp_pos : 0 < (p i : ℝ) := lt_of_lt_of_le hp₀ (hp₀_le i hi)
  have hp_ne : p i ≠ 0 := by
    intro h0
    have h0' : (p i : ℝ) = 0 := by simp [h0]
    linarith
  have hdom : (1 - (p i : ℝ)) * Real.exp t < 1 := by
    have hlt : 1 - Real.exp (-t) < (p i : ℝ) := lt_of_lt_of_le ht (hp₀_le i hi)
    have hinv : 1 - (p i : ℝ) < Real.exp (-t) := by linarith
    have hmul := mul_lt_mul_of_pos_right hinv (Real.exp_pos t)
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hint_geom := (integrable_exp_mul_add_one_geometricMeasure_iff hp_ne t).mpr hdom
  have hint_map : Integrable (fun n : ℕ ↦ Real.exp (t * ((n : ℝ) + 1))) (μ.map (X i)) := by
    rwa [(h_law i hi).map_eq]
  have hcomp := (integrable_map_measure
    (measurable_of_countable (fun n : ℕ ↦ Real.exp (t * ((n : ℝ) + 1)))).aestronglyMeasurable
    (h_law i hi).aemeasurable).mp hint_map
  simpa [Y, Function.comp_def] using hcomp

/-- **MGF bound at the optimal Janson tilt**: for mutually independent
`X i ~ geometricMeasure (p i)` with `0 < p₀ ≤ p i` on `s` and `lam ≥ 1`, at tilt
`t = p₀ * (1 - 1 / lam)`, the MGF of the 1-indexed sum `∑ i ∈ s, ((X i ω : ℝ) + 1)` is at most
`exp (p₀ * (∑ i ∈ s, (p i)⁻¹) * log lam)`. -/
theorem iIndepFun.mgf_sum_add_one_le_of_hasLaw_geometricMeasure {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℕ} (h_indep : iIndepFun X μ) {s : Finset ι}
    {p : ι → unitInterval} (h_law : ∀ i ∈ s, HasLaw (X i) (geometricMeasure (p i)) μ)
    {p₀ lam : ℝ} (hp₀ : 0 < p₀) (hp₀_le : ∀ i ∈ s, p₀ ≤ (p i : ℝ)) (hlam : 1 ≤ lam) :
    mgf (fun ω ↦ ∑ i ∈ s, ((X i ω : ℝ) + 1)) μ (p₀ * (1 - 1 / lam)) ≤
      Real.exp (p₀ * (∑ i ∈ s, ((p i : ℝ))⁻¹) * Real.log lam) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set t : ℝ := p₀ * (1 - 1 / lam)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have ht0 : 0 ≤ t := mul_nonneg hp₀.le (sub_nonneg.mpr ((div_le_one hlam_pos).mpr hlam))
  have ht_lt : 1 - Real.exp (-t) < p₀ := one_sub_exp_neg_tilt_lt hp₀ hlam
  have h1z_le : (1 - (1 - Real.exp (-t)) / p₀)⁻¹ ≤ lam := one_sub_div_inv_le_lam hp₀ hlam
  have h1z_pos : 0 < 1 - (1 - Real.exp (-t)) / p₀ := sub_pos.mpr ((div_lt_one hp₀).mpr ht_lt)
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hf_meas : Measurable f := measurable_of_countable f
  let Y : ι → Ω → ℝ := fun i ω ↦ f (X i ω)
  have hY_indep : iIndepFun Y μ := h_indep.comp (fun _ ↦ f) fun _ ↦ hf_meas
  have hY_meas : ∀ i ∈ s, AEMeasurable (Y i) μ := fun i hi ↦
    hf_meas.aemeasurable.comp_aemeasurable (h_law i hi).aemeasurable
  have hprod : mgf (fun ω ↦ ∑ i ∈ s, Y i ω) μ t = ∏ i ∈ s, mgf (Y i) μ t := by
    simpa [Y, Finset.sum_apply] using hY_indep.mgf_sum_of_aemeasurable hY_meas (s := s) (t := t)
  change mgf (fun ω ↦ ∑ i ∈ s, Y i ω) μ t ≤ _
  rw [hprod]
  calc
    ∏ i ∈ s, mgf (Y i) μ t
        ≤ ∏ i ∈ s, lam ^ (p₀ / (p i : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦ ?_
          have hlawY : HasLaw (Y i) ((geometricMeasure (p i)).map f) μ :=
            (hasLaw_map hf_meas.aemeasurable).comp (h_law i hi)
          have hmgf_eq : mgf (Y i) μ t = mgf f (geometricMeasure (p i)) t := by
            rw [← mgf_id_map (hY_meas i hi), hlawY.map_eq, mgf_id_map hf_meas.aemeasurable]
          rw [hmgf_eq]
          have hle1 := mgf_add_one_geometricMeasure_le_rpow hp₀ (hp₀_le i hi) ht0 ht_lt
          have hp_pos : 0 < (p i : ℝ) := lt_of_lt_of_le hp₀ (hp₀_le i hi)
          have hle2 : (1 - (1 - Real.exp (-t)) / p₀) ^ (-(p₀ / (p i : ℝ))) ≤
              lam ^ (p₀ / (p i : ℝ)) := by
            rw [Real.rpow_neg h1z_pos.le, ← Real.inv_rpow h1z_pos.le]
            exact Real.rpow_le_rpow (inv_nonneg.mpr h1z_pos.le) h1z_le
              (div_nonneg hp₀.le hp_pos.le)
          exact hle1.trans hle2
    _ = ∏ i ∈ s, Real.exp (p₀ * ((p i : ℝ))⁻¹ * Real.log lam) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Real.rpow_def_of_pos hlam_pos, div_eq_mul_inv, mul_comm (Real.log lam)]
    _ = Real.exp (∑ i ∈ s, p₀ * ((p i : ℝ))⁻¹ * Real.log lam) := (Real.exp_sum _ _).symm
    _ = Real.exp (p₀ * (∑ i ∈ s, ((p i : ℝ))⁻¹) * Real.log lam) := by
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]

/-- **Janson's upper-tail inequality for sums of independent geometric variables (1-indexed)**:
for mutually independent `X : ι → Ω → ℕ` with `HasLaw (X i) (geometricMeasure (p i)) μ` on `s`,
lower bound `0 < p₀ ≤ p i` for all `i ∈ s`, and `lam ≥ 1`, let
`m = ∑ i ∈ s, (p i : ℝ)⁻¹` be the 1-indexed mean; then
`μ.real {ω | lam * m ≤ ∑ i ∈ s, ((X i ω : ℝ) + 1)} ≤ exp (-p₀ * m * (lam - 1 - Real.log lam))`.
-/
theorem iIndepFun.measureReal_sum_add_one_ge_le_of_hasLaw_geometricMeasure {ι Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℕ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {p : ι → unitInterval}
    (h_law : ∀ i ∈ s, HasLaw (X i) (geometricMeasure (p i)) μ) {p₀ lam : ℝ} (hp₀ : 0 < p₀)
    (hp₀_le : ∀ i ∈ s, p₀ ≤ (p i : ℝ)) (hlam : 1 ≤ lam) :
    μ.real {ω | lam * (∑ i ∈ s, ((p i : ℝ))⁻¹) ≤ ∑ i ∈ s, ((X i ω : ℝ) + 1)} ≤
      Real.exp (-p₀ * (∑ i ∈ s, ((p i : ℝ))⁻¹) * (lam - 1 - Real.log lam)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, ((p i : ℝ))⁻¹
  set t : ℝ := p₀ * (1 - 1 / lam)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have ht0 : 0 ≤ t := mul_nonneg hp₀.le (sub_nonneg.mpr ((div_le_one hlam_pos).mpr hlam))
  have ht_lt : 1 - Real.exp (-t) < p₀ := one_sub_exp_neg_tilt_lt hp₀ hlam
  have hint := h_indep.integrable_exp_mul_sum_add_one_of_hasLaw_geometricMeasure
    h_law hp₀ hp₀_le ht_lt
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := μ)
    (X := fun ω ↦ ∑ i ∈ s, ((X i ω : ℝ) + 1)) (lam * m) ht0 hint
  have hmgf := h_indep.mgf_sum_add_one_le_of_hasLaw_geometricMeasure h_law hp₀ hp₀_le hlam
  calc
    μ.real {ω | lam * m ≤ ∑ i ∈ s, ((X i ω : ℝ) + 1)}
        ≤ Real.exp (-t * (lam * m)) * Real.exp (p₀ * m * Real.log lam) :=
          hchernoff.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _))
    _ = Real.exp (-p₀ * m * (lam - 1 - Real.log lam)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [t]
          field_simp [hlam_pos.ne']
          ring

/-- **Janson's upper-tail inequality (0-indexed failure-count form)**: under the hypotheses of
`measureReal_sum_add_one_ge_le_of_hasLaw_geometricMeasure`,
`μ.real {ω | lam * (∑ i ∈ s, (p i : ℝ)⁻¹) - s.card ≤ ∑ i ∈ s, (X i ω : ℝ)} ≤
  exp (-p₀ * (∑ i ∈ s, (p i : ℝ)⁻¹) * (lam - 1 - Real.log lam))`. -/
theorem iIndepFun.measureReal_sum_ge_le_of_hasLaw_geometricMeasure {ι Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℕ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {p : ι → unitInterval}
    (h_law : ∀ i ∈ s, HasLaw (X i) (geometricMeasure (p i)) μ) {p₀ lam : ℝ} (hp₀ : 0 < p₀)
    (hp₀_le : ∀ i ∈ s, p₀ ≤ (p i : ℝ)) (hlam : 1 ≤ lam) :
    μ.real {ω | lam * (∑ i ∈ s, ((p i : ℝ))⁻¹) - s.card ≤ ∑ i ∈ s, (X i ω : ℝ)} ≤
      Real.exp (-p₀ * (∑ i ∈ s, ((p i : ℝ))⁻¹) * (lam - 1 - Real.log lam)) := by
  have heq :
      {ω | lam * (∑ i ∈ s, ((p i : ℝ))⁻¹) - s.card ≤ ∑ i ∈ s, (X i ω : ℝ)} =
        {ω | lam * (∑ i ∈ s, ((p i : ℝ))⁻¹) ≤ ∑ i ∈ s, ((X i ω : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact h_indep.measureReal_sum_add_one_ge_le_of_hasLaw_geometricMeasure
    h_law hp₀ hp₀_le hlam

end IndependentGeometricSums

/-! ### 3. Sequential geometric waiting-time recurrence and Janson tail -/

section SequentialWaiting

/-- Failure probability `ℙ[∑_{q ∈ qs} Geo(q) > n]` of completing a sequence of independent
(or sequentially dominating) 1-indexed geometric waiting steps with parameters `qs` within `n`
time steps. -/
def geomWaitTail : List ℝ → ℕ → ℝ
  | [], _ => 0
  | _ :: _, 0 => 1
  | q :: qs, n + 1 => q * geomWaitTail qs n + (1 - q) * geomWaitTail (q :: qs) n

@[simp]
theorem geomWaitTail_nil (n : ℕ) : geomWaitTail [] n = 0 := by
  cases n <;> rfl

@[simp]
theorem geomWaitTail_cons_zero (q : ℝ) (qs : List ℝ) : geomWaitTail (q :: qs) 0 = 1 := by
  rw [geomWaitTail]

theorem geomWaitTail_cons_succ (q : ℝ) (qs : List ℝ) (n : ℕ) :
    geomWaitTail (q :: qs) (n + 1) =
      q * geomWaitTail qs n + (1 - q) * geomWaitTail (q :: qs) n := by
  rw [geomWaitTail]

theorem geomWaitTail_nonneg {qs : List ℝ} (hq0 : ∀ q ∈ qs, 0 ≤ q) (hq1 : ∀ q ∈ qs, q ≤ 1)
    (n : ℕ) : 0 ≤ geomWaitTail qs n := by
  induction n generalizing qs with
  | zero =>
    cases qs with
    | nil => simp
    | cons _ _ => simp
  | succ n ih =>
    cases qs with
    | nil => simp
    | cons q qs =>
      have hq_mem : q ∈ q :: qs := List.mem_cons_self
      have hsub : ∀ r ∈ qs, _ := fun r hr ↦ List.mem_cons_of_mem q hr
      rw [geomWaitTail_cons_succ]
      have h1 : 0 ≤ geomWaitTail qs n := ih (fun r hr ↦ hq0 r (hsub r hr))
        (fun r hr ↦ hq1 r (hsub r hr))
      have h2 : 0 ≤ geomWaitTail (q :: qs) n := ih hq0 hq1
      have hq_ge : 0 ≤ q := hq0 q hq_mem
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr (hq1 q hq_mem)
      positivity

theorem geomWaitTail_le_one {qs : List ℝ} (hq0 : ∀ q ∈ qs, 0 ≤ q) (hq1 : ∀ q ∈ qs, q ≤ 1)
    (n : ℕ) : geomWaitTail qs n ≤ 1 := by
  induction n generalizing qs with
  | zero =>
    cases qs with
    | nil => simp
    | cons _ _ => simp
  | succ n ih =>
    cases qs with
    | nil => simp
    | cons q qs =>
      have hq_mem : q ∈ q :: qs := List.mem_cons_self
      have hsub : ∀ r ∈ qs, _ := fun r hr ↦ List.mem_cons_of_mem q hr
      rw [geomWaitTail_cons_succ]
      have h1 : geomWaitTail qs n ≤ 1 := ih (fun r hr ↦ hq0 r (hsub r hr))
        (fun r hr ↦ hq1 r (hsub r hr))
      have h2 : geomWaitTail (q :: qs) n ≤ 1 := ih hq0 hq1
      have hq_ge : 0 ≤ q := hq0 q hq_mem
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr (hq1 q hq_mem)
      nlinarith

theorem geomWaitTail_mono_cons {q : ℝ} {qs : List ℝ} (hq0 : ∀ r ∈ q :: qs, 0 ≤ r)
    (hq1 : ∀ r ∈ q :: qs, r ≤ 1) (n : ℕ) :
    geomWaitTail qs n ≤ geomWaitTail (q :: qs) n := by
  induction n generalizing q qs with
  | zero =>
    cases qs with
    | nil => simp
    | cons _ _ => simp
  | succ n ih =>
    cases qs with
    | nil =>
      rw [geomWaitTail_nil]
      exact geomWaitTail_nonneg hq0 hq1 (n + 1)
    | cons q' qs' =>
      have hsub : ∀ r ∈ q' :: qs', r ∈ q :: q' :: qs' := fun _ hr ↦ List.mem_cons_of_mem q hr
      have h_ih1 : geomWaitTail qs' n ≤ geomWaitTail (q' :: qs') n :=
        ih (fun r hr ↦ hq0 r (hsub r hr)) (fun r hr ↦ hq1 r (hsub r hr))
      have h_ih2 : geomWaitTail (q' :: qs') n ≤ geomWaitTail (q :: q' :: qs') n :=
        ih hq0 hq1
      have hq_ge : 0 ≤ q := hq0 q List.mem_cons_self
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr (hq1 q List.mem_cons_self)
      have hq'_ge : 0 ≤ q' := hq0 q' (hsub q' List.mem_cons_self)
      have h1q' : 0 ≤ 1 - q' := sub_nonneg.mpr (hq1 q' (hsub q' List.mem_cons_self))
      rw [geomWaitTail_cons_succ, geomWaitTail_cons_succ]
      have h_eq : q' * geomWaitTail qs' n + (1 - q') * geomWaitTail (q' :: qs') n ≤
          geomWaitTail (q' :: qs') n := by
        nlinarith
      have h_rhs : geomWaitTail (q' :: qs') n ≤
          q * geomWaitTail (q' :: qs') n + (1 - q) * geomWaitTail (q :: q' :: qs') n := by
        nlinarith
      exact h_eq.trans h_rhs

/-- Generic super-solution comparison principle for sequential waiting failure probabilities:
any sequence of non-negative quantities `u xs n` satisfying `u [] n = 0`, `u (_ :: _) 0 ≤ 1`,
and `u (x :: xs) (n + 1) ≤ p * u xs n + (1 - p) * u (x :: xs) n` with `q x ≤ p ≤ 1` and
`u xs n ≤ u (x :: xs) n` is bounded above by `geomWaitTail (xs.map q) n`. -/
theorem geomWaitTail_rec_le {α : Type*} (u : List α → ℕ → ℝ) (q : α → ℝ)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (h_nil : ∀ n, u [] n ≤ 0) (h_zero : ∀ xs, u xs 0 ≤ 1)
    (h_mono : ∀ x xs n, u xs n ≤ u (x :: xs) n)
    (h_step : ∀ x xs n, ∃ p : ℝ, q x ≤ p ∧ p ≤ 1 ∧
      u (x :: xs) (n + 1) ≤ p * u xs n + (1 - p) * u (x :: xs) n)
    (xs : List α) (n : ℕ) : u xs n ≤ geomWaitTail (xs.map q) n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact h_nil 0
    | cons x xs => exact h_zero (x :: xs)
  | succ n ih =>
    cases xs with
    | nil => exact h_nil (n + 1)
    | cons x xs =>
      rcases h_step x xs n with ⟨p, hqp, hp1, hle⟩
      have hu1 : u xs n ≤ geomWaitTail (xs.map q) n := ih xs
      have hu2 : u (x :: xs) n ≤ geomWaitTail ((x :: xs).map q) n := ih (x :: xs)
      have hp0 : 0 ≤ p := (hq0 x).trans hqp
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have h1 : p * u xs n + (1 - p) * u (x :: xs) n ≤
          q x * u xs n + (1 - q x) * u (x :: xs) n := by
        have hdiff := mul_le_mul_of_nonneg_right (sub_nonneg.mpr hqp)
          (sub_nonneg.mpr (h_mono x xs n))
        linarith
      have h2 : q x * u xs n + (1 - q x) * u (x :: xs) n ≤
          q x * geomWaitTail (xs.map q) n + (1 - q x) * geomWaitTail ((x :: xs).map q) n := by
        have hqx0 : 0 ≤ q x := hq0 x
        have h1qx0 : 0 ≤ 1 - q x := sub_nonneg.mpr (hq1 x)
        exact add_le_add (mul_le_mul_of_nonneg_left hu1 hqx0)
          (mul_le_mul_of_nonneg_left hu2 h1qx0)
      simpa only [List.map_cons, geomWaitTail_cons_succ] using hle.trans (h1.trans h2)

/-- Exponential MGF supermartingale bound for `geomWaitTail`: for `t ≥ 0` and `(1 - q) * exp t < 1`
on all `q ∈ qs`, `geomWaitTail qs n ≤ exp (-t * n) * ∏ q ∈ qs, q * exp t / (1 - (1 - q) * exp t)`.
-/
theorem geomWaitTail_le_exp_mgf {qs : List ℝ} (hq0 : ∀ q ∈ qs, 0 < q) (hq1 : ∀ q ∈ qs, q ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht_dom : ∀ q ∈ qs, (1 - q) * Real.exp t < 1) (n : ℕ) :
    geomWaitTail qs n ≤
      Real.exp (-t * n) * (qs.map fun q ↦ q * Real.exp t / (1 - (1 - q) * Real.exp t)).prod := by
  have factor_ge_one : ∀ {rs : List ℝ}, (∀ q ∈ rs, 0 < q) → (∀ q ∈ rs, (1 - q) * Real.exp t < 1) →
      ∀ q ∈ rs, 1 ≤ q * Real.exp t / (1 - (1 - q) * Real.exp t) := by
    intro rs hr0 hrdom q hq
    have h1 : 0 < 1 - (1 - q) * Real.exp t := sub_pos.mpr (hrdom q hq)
    rw [le_div_iff₀ h1]
    have hq_pos : 0 < q := hr0 q hq
    have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht0
    nlinarith
  induction n generalizing qs with
  | zero =>
    cases qs with
    | nil => simp
    | cons q qs =>
      simp only [geomWaitTail_cons_zero, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul,
        List.map_cons, List.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (factor_ge_one hq0 ht_dom q List.mem_cons_self)
        (List.one_le_prod fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
          exact factor_ge_one hq0 ht_dom r (List.mem_cons_of_mem q hr))
  | succ n ih =>
    cases qs with
    | nil =>
      simp only [geomWaitTail_nil, List.map_nil, List.prod_nil, mul_one]
      exact Real.exp_nonneg _
    | cons q qs =>
      have hsub : ∀ r ∈ qs, r ∈ q :: qs := fun _ hr ↦ List.mem_cons_of_mem q hr
      have ih1 := ih (fun r hr ↦ hq0 r (hsub r hr)) (fun r hr ↦ hq1 r (hsub r hr))
        (fun r hr ↦ ht_dom r (hsub r hr))
      have ih2 := ih hq0 hq1 ht_dom
      have hq_pos : 0 < q := hq0 q List.mem_cons_self
      have h1q_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr (hq1 q List.mem_cons_self)
      have hden_pos : 0 < 1 - (1 - q) * Real.exp t := sub_pos.mpr (ht_dom q List.mem_cons_self)
      set P : ℝ := (qs.map fun r ↦ r * Real.exp t / (1 - (1 - r) * Real.exp t)).prod
      set M : ℝ := q * Real.exp t / (1 - (1 - q) * Real.exp t)
      have hcomb : q * geomWaitTail qs n + (1 - q) * geomWaitTail (q :: qs) n ≤
          q * (Real.exp (-t * n) * P) + (1 - q) * (Real.exp (-t * n) * (M * P)) := by
        have ih2' : geomWaitTail (q :: qs) n ≤ Real.exp (-t * n) * (M * P) := by
          simpa only [List.map_cons, List.prod_cons] using ih2
        exact add_le_add (mul_le_mul_of_nonneg_left ih1 hq_pos.le)
          (mul_le_mul_of_nonneg_left ih2' h1q_nonneg)
      have halg : q * (Real.exp (-t * n) * P) + (1 - q) * (Real.exp (-t * n) * (M * P)) =
          Real.exp (-t * (n + 1 : ℕ)) * (M * P) := by
        have hexp_split : Real.exp (-t * (n + 1 : ℕ)) * Real.exp t = Real.exp (-t * n) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        have hstep : q * Real.exp t + (1 - q) * Real.exp t * M = M := by
          have hden_ne : 1 - (1 - q) * Real.exp t ≠ 0 := hden_pos.ne'
          dsimp only [M]
          rw [eq_div_iff hden_ne]
          have hmul : (1 - q) * Real.exp t * (q * Real.exp t / (1 - (1 - q) * Real.exp t)) *
              (1 - (1 - q) * Real.exp t) = (1 - q) * Real.exp t * (q * Real.exp t) := by
            rw [mul_assoc, div_mul_cancel₀ _ hden_ne]
          calc
            (q * Real.exp t +
                (1 - q) * Real.exp t * (q * Real.exp t / (1 - (1 - q) * Real.exp t))) *
                (1 - (1 - q) * Real.exp t)
                = q * Real.exp t * (1 - (1 - q) * Real.exp t) +
                    (1 - q) * Real.exp t * (q * Real.exp t / (1 - (1 - q) * Real.exp t)) *
                      (1 - (1 - q) * Real.exp t) := by ring
            _ = q * Real.exp t * (1 - (1 - q) * Real.exp t) +
                  (1 - q) * Real.exp t * (q * Real.exp t) := by rw [hmul]
            _ = q * Real.exp t := by ring
        calc
          q * (Real.exp (-t * n) * P) + (1 - q) * (Real.exp (-t * n) * (M * P))
              = Real.exp (-t * (n + 1 : ℕ)) *
                  ((q * Real.exp t + (1 - q) * Real.exp t * M) * P) := by
                  rw [← hexp_split]
                  ring
          _ = Real.exp (-t * (n + 1 : ℕ)) * (M * P) := by rw [hstep]
      rw [geomWaitTail_cons_succ]
      simpa only [List.map_cons, List.prod_cons] using hcomb.trans_eq halg

/-- **Janson's upper-tail bound for sequential geometric waiting**: if `0 < p₀ ≤ q ≤ 1` for all
`q ∈ qs`, `lam ≥ 1`, and `n ≥ lam * (qs.map (·⁻¹)).sum`, then
`geomWaitTail qs n ≤ exp (-p₀ * (qs.map (·⁻¹)).sum * (lam - 1 - Real.log lam))`. -/
theorem geomWaitTail_le_exp {qs : List ℝ} {p₀ lam : ℝ} (hp₀ : 0 < p₀) (hp₀_le : ∀ q ∈ qs, p₀ ≤ q)
    (hq1 : ∀ q ∈ qs, q ≤ 1) (hlam : 1 ≤ lam) {n : ℕ}
    (hn : lam * (qs.map (·⁻¹)).sum ≤ n) :
    geomWaitTail qs n ≤ Real.exp (-p₀ * (qs.map (·⁻¹)).sum * (lam - 1 - Real.log lam)) := by
  set m : ℝ := (qs.map (·⁻¹)).sum
  set t : ℝ := p₀ * (1 - 1 / lam)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have ht0 : 0 ≤ t := mul_nonneg hp₀.le (sub_nonneg.mpr ((div_le_one hlam_pos).mpr hlam))
  have ht_lt : 1 - Real.exp (-t) < p₀ := one_sub_exp_neg_tilt_lt hp₀ hlam
  have ht_dom : ∀ q ∈ qs, (1 - q) * Real.exp t < 1 := fun q hq ↦ by
    have hinv : 1 - q < Real.exp (-t) := by linarith [lt_of_lt_of_le ht_lt (hp₀_le q hq)]
    have hmul := mul_lt_mul_of_pos_right hinv (Real.exp_pos t)
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hmgf := geomWaitTail_le_exp_mgf (fun q hq ↦ lt_of_lt_of_le hp₀ (hp₀_le q hq)) hq1 ht0
    ht_dom n
  have h1z_le : (1 - (1 - Real.exp (-t)) / p₀)⁻¹ ≤ lam := one_sub_div_inv_le_lam hp₀ hlam
  have h1z_pos : 0 < 1 - (1 - Real.exp (-t)) / p₀ := sub_pos.mpr ((div_lt_one hp₀).mpr ht_lt)
  have hprod_aux : ∀ (rs : List ℝ), (∀ q ∈ rs, p₀ ≤ q) → (∀ q ∈ rs, (1 - q) * Real.exp t < 1) →
      (rs.map fun q ↦ q * Real.exp t / (1 - (1 - q) * Real.exp t)).prod ≤
        (rs.map fun q ↦ lam ^ (p₀ / q)).prod := by
    intro rs
    induction rs with
    | nil => intro _ _; simp
    | cons q rs ih =>
      intro hrp hrdom
      simp only [List.map_cons, List.prod_cons]
      have hq_mem : q ∈ q :: rs := List.mem_cons_self
      have hq_pos : 0 < q := lt_of_lt_of_le hp₀ (hrp q hq_mem)
      have hf1 : q * Real.exp t / (1 - (1 - q) * Real.exp t) ≤ lam ^ (p₀ / q) := by
        have hA := geom_mgf_formula_le_rpow hp₀ (hrp q hq_mem) ht0 ht_lt
        have hB : (1 - (1 - Real.exp (-t)) / p₀) ^ (-(p₀ / q)) ≤ lam ^ (p₀ / q) := by
          rw [Real.rpow_neg h1z_pos.le, ← Real.inv_rpow h1z_pos.le]
          exact Real.rpow_le_rpow (inv_nonneg.mpr h1z_pos.le) h1z_le
            (div_nonneg hp₀.le hq_pos.le)
        exact hA.trans hB
      have hp0 : 0 ≤ (rs.map fun r ↦ r * Real.exp t / (1 - (1 - r) * Real.exp t)).prod :=
        List.prod_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
          have hr_mem : r ∈ q :: rs := List.mem_cons_of_mem q hr
          have hr_pos : 0 < r := lt_of_lt_of_le hp₀ (hrp r hr_mem)
          have hden : 0 < 1 - (1 - r) * Real.exp t := sub_pos.mpr (hrdom r hr_mem)
          positivity
      have ih' := ih (fun r hr ↦ hrp r (List.mem_cons_of_mem q hr))
        (fun r hr ↦ hrdom r (List.mem_cons_of_mem q hr))
      exact mul_le_mul hf1 ih' hp0 (Real.rpow_nonneg hlam_pos.le _)
  have hprod_exp : ∀ (rs : List ℝ),
      (rs.map fun q ↦ Real.exp (p₀ * q⁻¹ * Real.log lam)).prod =
        Real.exp (rs.map fun q ↦ p₀ * q⁻¹ * Real.log lam).sum := by
    intro rs
    induction rs with
    | nil => simp
    | cons q rs ih => simp [Real.exp_add, ih]
  have hsum_lin : ∀ (rs : List ℝ),
      (rs.map fun q ↦ p₀ * q⁻¹ * Real.log lam).sum = p₀ * (rs.map (·⁻¹)).sum * Real.log lam := by
    intro rs
    induction rs with
    | nil => simp
    | cons q rs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  have hprod_le : (qs.map fun q ↦ q * Real.exp t / (1 - (1 - q) * Real.exp t)).prod ≤
      Real.exp (p₀ * m * Real.log lam) := by
    calc
      (qs.map fun q ↦ q * Real.exp t / (1 - (1 - q) * Real.exp t)).prod
          ≤ (qs.map fun q ↦ lam ^ (p₀ / q)).prod := hprod_aux qs hp₀_le ht_dom
      _ = (qs.map fun q ↦ Real.exp (p₀ * q⁻¹ * Real.log lam)).prod := by
            congr 1
            refine List.map_congr_left fun q _ ↦ ?_
            rw [Real.rpow_def_of_pos hlam_pos, div_eq_mul_inv, mul_comm (Real.log lam)]
      _ = Real.exp (qs.map fun q ↦ p₀ * q⁻¹ * Real.log lam).sum := hprod_exp qs
      _ = Real.exp (p₀ * m * Real.log lam) := by rw [hsum_lin qs]
  have hexp_n : Real.exp (-t * n) ≤ Real.exp (-t * (lam * m)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr ht0)
  calc
    geomWaitTail qs n ≤ Real.exp (-t * (lam * m)) * Real.exp (p₀ * m * Real.log lam) :=
        hmgf.trans (mul_le_mul hexp_n hprod_le
          (List.prod_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
            have hq_pos : 0 < q := lt_of_lt_of_le hp₀ (hp₀_le q hq)
            have hden : 0 < 1 - (1 - q) * Real.exp t := sub_pos.mpr (ht_dom q hq)
            positivity)
          (Real.exp_nonneg _))
    _ = Real.exp (-p₀ * m * (lam - 1 - Real.log lam)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [t]
          field_simp [hlam_pos.ne']
          ring

end SequentialWaiting

/-! ### 4. Sharpness and non-vacuity witnesses -/

section Witnesses

/-- **Sharpness of $\lambda \ge 1$ in Janson's inequality**: at $p = 1$ (where
$\mathrm{Geo}_1(1) = 1$ almost surely with mean $\mu = 1$) and $\lambda = 1 / 2 < 1$, the tail event
$\{X_0 + 1 \ge \lambda \mu\}$ has probability $1$, strictly exceeding Janson's bound
$\exp(-(\lambda - 1 - \log \lambda)) = e^{1/2} / 2 < 1$. -/
theorem not_jansonTail_of_lam_lt_one :
    ∃ (P : Measure (Fin 1 → ℕ)) (_ : IsProbabilityMeasure P)
      (X : Fin 1 → (Fin 1 → ℕ) → ℕ) (p : Fin 1 → unitInterval),
      iIndepFun X P ∧ (∀ i, HasLaw (X i) (geometricMeasure (p i)) P) ∧
      (∀ i, (1 : ℝ) ≤ (p i : ℝ)) ∧
      Real.exp (-(1 : ℝ) * (∑ i : Fin 1, ((p i : ℝ))⁻¹) *
        ((1 / 2 : ℝ) - 1 - Real.log (1 / 2))) <
        P.real {ω | (1 / 2 : ℝ) * (∑ i : Fin 1, ((p i : ℝ))⁻¹) ≤
          ∑ i : Fin 1, ((X i ω : ℝ) + 1)} := by
  let p : Fin 1 → unitInterval := fun _ ↦ 1
  let P : Measure (Fin 1 → ℕ) := Measure.pi (fun i : Fin 1 ↦ geometricMeasure (p i))
  have hP : IsProbabilityMeasure P := inferInstance
  let X : Fin 1 → (Fin 1 → ℕ) → ℕ := fun i ω ↦ ω i
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun i : Fin 1 ↦ geometricMeasure (p i)) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id
  have h_law : ∀ i, HasLaw (X i) (geometricMeasure (p i)) P := fun i ↦
    (measurePreserving_eval (fun i : Fin 1 ↦ geometricMeasure (p i)) i).hasLaw
  have hp1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  have huniv : {ω : Fin 1 → ℕ | (1 / 2 : ℝ) * (∑ i : Fin 1, ((p i : ℝ))⁻¹) ≤
      ∑ i : Fin 1, ((X i ω : ℝ) + 1)} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Set.mem_univ, iff_true, p, X, hp1]
    linarith [Nat.cast_nonneg (α := ℝ) (ω 0)]
  have hprob1 : P.real {ω | (1 / 2 : ℝ) * (∑ i : Fin 1, ((p i : ℝ))⁻¹) ≤
      ∑ i : Fin 1, ((X i ω : ℝ) + 1)} = 1 := by
    rw [huniv]
    simp [measureReal_def]
  have hrhs_lt : Real.exp (-(1 : ℝ) * (∑ i : Fin 1, ((p i : ℝ))⁻¹) *
      ((1 / 2 : ℝ) - 1 - Real.log (1 / 2))) < 1 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, p, hp1]
    rw [Real.exp_lt_one_iff]
    have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← exp_natCast_mul]
      norm_num
      exact Real.exp_one_lt_three.trans (by norm_num)
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp_lt
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    linarith
  exact ⟨P, hP, X, p, h_indep, h_law, fun _ ↦ by simp [p], hrhs_lt.trans_eq hprob1.symm⟩

/-- **Nontrivial two-coordinate geometric sum witness on `Fin 2 → ℕ`**: for two independent
geometric random variables with success probability $1 / 2$ (total 1-indexed mean $\mu = 4$),
Janson's inequality applies at $\lambda = 3 / 2$ to the genuinely nontrivial tail event
$\{X_0 + X_1 + 2 \ge 6\}$, whose exact probability is strictly positive. -/
theorem exists_nontrivial_geometricSumTail_witness :
    ∃ (P : Measure (Fin 2 → ℕ)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → (Fin 2 → ℕ) → ℕ) (p : Fin 2 → unitInterval),
      iIndepFun X P ∧ (∀ i, HasLaw (X i) (geometricMeasure (p i)) P) ∧
      (∀ i, (1 / 2 : ℝ) ≤ (p i : ℝ)) ∧
      0 < P.real {ω | (3 / 2 : ℝ) * (∑ i : Fin 2, ((p i : ℝ))⁻¹) ≤
        ∑ i : Fin 2, ((X i ω : ℝ) + 1)} ∧
      P.real {ω | (3 / 2 : ℝ) * (∑ i : Fin 2, ((p i : ℝ))⁻¹) ≤
        ∑ i : Fin 2, ((X i ω : ℝ) + 1)} ≤
          Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin 2, ((p i : ℝ))⁻¹) *
            ((3 / 2 : ℝ) - 1 - Real.log (3 / 2))) := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ q
  let P : Measure (Fin 2 → ℕ) := Measure.pi (fun i : Fin 2 ↦ geometricMeasure (p i))
  have hP : IsProbabilityMeasure P := inferInstance
  let X : Fin 2 → (Fin 2 → ℕ) → ℕ := fun i ω ↦ ω i
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun i : Fin 2 ↦ geometricMeasure (p i)) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id
  have h_law : ∀ i, HasLaw (X i) (geometricMeasure (p i)) P := fun i ↦
    (measurePreserving_eval (fun i : Fin 2 ↦ geometricMeasure (p i)) i).hasLaw
  have hq_ne : q ≠ 0 := by
    intro h0
    have : (q : ℝ) = 0 := by simp [h0]
    norm_num [q] at this
  let ω₀ : Fin 2 → ℕ := fun _ ↦ 2
  have hmem : ω₀ ∈ {ω : Fin 2 → ℕ | (3 / 2 : ℝ) * (∑ i : Fin 2, ((p i : ℝ))⁻¹) ≤
      ∑ i : Fin 2, ((X i ω : ℝ) + 1)} := by
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, p, q, X, ω₀]
    norm_num
  have hsub : ({ω₀} : Set (Fin 2 → ℕ)) ⊆
      {ω | (3 / 2 : ℝ) * (∑ i : Fin 2, ((p i : ℝ))⁻¹) ≤ ∑ i : Fin 2, ((X i ω : ℝ) + 1)} :=
    Set.singleton_subset_iff.mpr hmem
  have hpos_sing : 0 < P.real {ω₀} := by
    have hset : ({ω₀} : Set (Fin 2 → ℕ)) = Set.pi Set.univ fun _ : Fin 2 ↦ ({2} : Set ℕ) := by
      ext ω
      simp only [Set.mem_singleton_iff, Set.mem_univ_pi]
      constructor
      · rintro rfl i; rfl
      · intro h; ext i; exact h i
    rw [hset, measureReal_def]
    dsimp only [P]
    rw [Measure.pi_pi]
    simp only [Fin.prod_univ_two, p, geometricMeasure_singleton hq_ne]
    have hnn := geometricMeasure_nonneg q 2
    rw [← ENNReal.ofReal_mul hnn, ENNReal.toReal_ofReal (mul_nonneg hnn hnn)]
    have hval : (1 - (q : ℝ)) ^ 2 * (q : ℝ) = 1 / 8 := by norm_num [q]
    rw [hval]
    norm_num
  have hpos : 0 < P.real {ω | (3 / 2 : ℝ) * (∑ i : Fin 2, ((p i : ℝ))⁻¹) ≤
      ∑ i : Fin 2, ((X i ω : ℝ) + 1)} :=
    lt_of_lt_of_le hpos_sing (measureReal_mono hsub)
  have htail := h_indep.measureReal_sum_add_one_ge_le_of_hasLaw_geometricMeasure
    (s := Finset.univ) (p := p) (fun i _ ↦ h_law i) (p₀ := 1 / 2) (by norm_num)
    (fun i _ ↦ by norm_num [p, q]) (lam := 3 / 2) (by norm_num)
  exact ⟨P, hP, X, p, h_indep, h_law, fun i ↦ by norm_num [p, q], hpos, htail⟩

end Witnesses

end ProbabilityTheory

end
