module

public import PaperLib.Probability.Concentration.GeometricSum
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Shifted Geometric Distributions, Exponential Moments, and Maximal Tail Bounds

Probability theory for the shifted geometric distribution on `{1, 2, ...}` (the number of
independent Bernoulli trials of success probability `p ∈ (0, 1]` up to and including the first
success), its centered exponential moment inequalities, Carsten Witt's lower and upper tail bounds
for sums of shifted geometric variables, Nasrollah Etemadi's maximal inequality for partial sums
of independent real random variables, and uniform partial-sum concentration across families of
shifted geometric variables.

## Main declarations

- `ProbabilityTheory.isProbabilityMeasure_shiftedGeometricMeasure`,
  `ProbabilityTheory.shiftedGeometricMeasure_zero_singleton`,
  `ProbabilityTheory.shiftedGeometricMeasure_real_zero_singleton`,
  `ProbabilityTheory.shiftedGeometricMeasure_real_Ioi`:
  probability measure instance, zero-atom vanishing, and strict survival function `(1 - p) ^ k`
  for `ProbabilityTheory.shiftedGeometricMeasure` (imported from
  `PaperLib.Probability.Concentration.GeometricSum`).
- `ProbabilityTheory.integrable_rpow_cast_shiftedGeometricMeasure`,
  `ProbabilityTheory.integral_cast_shiftedGeometricMeasure`,
  `ProbabilityTheory.integral_cast_shiftedGeometricMeasure_half`:
  finite moments of all nonnegative orders and expectation `p⁻¹`.
- `ProbabilityTheory.integrable_exp_mul_sub_inv_shiftedGeometricMeasure`,
  `ProbabilityTheory.mgf_neg_sub_inv_shiftedGeometricMeasure_le`,
  `ProbabilityTheory.mgf_sub_inv_shiftedGeometricMeasure_le`,
  `ProbabilityTheory.mgf_neg_mul_sub_inv_shiftedGeometricMeasure_le`,
  `ProbabilityTheory.mgf_mul_sub_inv_shiftedGeometricMeasure_le`:
  centered lower-tail sub-Gaussian MGF bound for `t ≥ 0` and upper-tail MGF bound for
  `0 ≤ t ≤ p / 2`, together with `[0, 1]`-scaled versions.
- `ProbabilityTheory.measureReal_sum_shiftedGeometric_sub_le_neg_le`,
  `ProbabilityTheory.measureReal_sum_shiftedGeometric_sub_lt_neg_le`,
  `ProbabilityTheory.measureReal_sum_shiftedGeometric_sub_ge_le`,
  `ProbabilityTheory.measureReal_sum_shiftedGeometric_sub_gt_le`,
  `ProbabilityTheory.measureReal_sum_mul_shiftedGeometric_sub_le_neg_le`,
  `ProbabilityTheory.measureReal_sum_mul_shiftedGeometric_sub_ge_le`:
  Carsten Witt's lower and upper tail bounds for independent and predictably `[0, 1]`-weighted
  shifted geometric sums.
- `ProbabilityTheory.etemadi_maximal_inequality_fin_of_le`,
  `ProbabilityTheory.etemadi_maximal_inequality_of_le`,
  `ProbabilityTheory.etemadi_maximal_inequality`,
  `ProbabilityTheory.measureReal_exists_abs_sum_shiftedGeometric_sub_ge_le`:
  Nasrollah Etemadi's maximal inequality with constant `3` and uniform partial-sum concentration
  across an `n × w` array of independent shifted geometric variables.

## Source notes

None. All declarations are proved under standard Lean axioms.

## References

* Jason Gaitonde, Eva Tardos, *Virtues of Patience in Strategic Queuing Systems*,
  arXiv:2011.10205 (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

section MeasureAndMoments

private lemma unitInterval_coe_pos {p : unitInterval} (hp : p ≠ 0) : 0 < (p : ℝ) :=
  lt_of_le_of_ne p.property.1 (Subtype.coe_ne_coe.mpr hp).symm

/-- Every shifted geometric measure is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_shiftedGeometricMeasure (p : unitInterval) :
    IsProbabilityMeasure (shiftedGeometricMeasure p) :=
  ⟨by rw [shiftedGeometricMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem shiftedGeometricMeasure_zero_singleton (p : unitInterval) :
    shiftedGeometricMeasure p {0} = 0 := by
  rw [shiftedGeometricMeasure_def, Measure.map_apply (by fun_prop) (MeasurableSet.singleton 0)]
  have hpre : Nat.succ ⁻¹' {0} = ∅ := by ext k; simp
  simp [hpre]

@[simp]
theorem shiftedGeometricMeasure_real_zero_singleton (p : unitInterval) :
    (shiftedGeometricMeasure p).real {0} = 0 := by
  simp [Measure.real]

/-- Upper tail probability `(shiftedGeometricMeasure p).real (Set.Ioi k) = (1 - p) ^ k` for
`p ≠ 0`. -/
theorem shiftedGeometricMeasure_real_Ioi {p : unitInterval} (hp : p ≠ 0) (k : ℕ) :
    (shiftedGeometricMeasure p).real (Set.Ioi k) = (1 - (p : ℝ)) ^ k := by
  rw [shiftedGeometricMeasure_def, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have hpre : Nat.succ ⁻¹' Set.Ioi k = {n : ℕ | k ≤ n} := by
    ext n; simp only [mem_preimage, mem_Ioi, mem_ofPred]; omega
  rw [hpre, TauCeti.Probability.geometricMeasure_real_Ici hp k]

private lemma one_sub_mul_exp_lt_one {p : unitInterval} (hp : p ≠ 0) {t : ℝ}
    (ht : t ≤ (p : ℝ)) : (1 - (p : ℝ)) * Real.exp t < 1 := by
  have hp_pos : 0 < (p : ℝ) := unitInterval_coe_pos hp
  have h2 : 1 - (p : ℝ) < Real.exp (-(p : ℝ)) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hp_pos))]
  calc
    (1 - (p : ℝ)) * Real.exp t ≤ (1 - (p : ℝ)) * Real.exp (p : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (sub_nonneg.mpr p.property.2)
    _ < Real.exp (-(p : ℝ)) * Real.exp (p : ℝ) := mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma integrable_exp_mul_cast_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0)
    {t : ℝ} (ht : t ≤ (p : ℝ)) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (shiftedGeometricMeasure p) := by
  have hint_map := (TauCeti.Probability.integrable_exp_mul_id_map_cast_geometricMeasure_iff hp
    t).mpr (one_sub_mul_exp_lt_one hp ht)
  have hint_geom : Integrable ((fun x : ℝ ↦ Real.exp (t * x)) ∘ (Nat.cast : ℕ → ℝ))
      (geometricMeasure p) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).mp hint_map
  rw [shiftedGeometricMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  have heq : ((fun k : ℕ ↦ Real.exp (t * (k : ℝ))) ∘ Nat.succ) =
      fun n : ℕ ↦ Real.exp t * ((fun x : ℝ ↦ Real.exp (t * x)) ∘ (Nat.cast : ℕ → ℝ)) n := by
    ext n
    simp only [Function.comp_apply, Nat.cast_succ]
    rw [← Real.exp_add]; ring_nf
  rw [heq]
  exact hint_geom.const_mul (Real.exp t)

/-- Exponential integrability of the centered shifted geometric variable `(k : ℝ) - p⁻¹` for all
exponents `t ≤ p` when `p ≠ 0`. -/
theorem integrable_exp_mul_sub_inv_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) {t : ℝ}
    (ht : t ≤ (p : ℝ)) :
    Integrable (fun k : ℕ ↦ Real.exp (t * ((k : ℝ) - (p : ℝ)⁻¹)))
      (shiftedGeometricMeasure p) := by
  have heq : (fun k : ℕ ↦ Real.exp (t * ((k : ℝ) - (p : ℝ)⁻¹))) =
      fun k : ℕ ↦ Real.exp (-t * (p : ℝ)⁻¹) * Real.exp (t * (k : ℝ)) := by
    ext k; rw [← Real.exp_add]; ring_nf
  rw [heq]
  exact (integrable_exp_mul_cast_shiftedGeometricMeasure hp ht).const_mul _

/-- All real moments `(k : ℝ) ^ r` of nonnegative order `r ≥ 0` are integrable with respect to
`shiftedGeometricMeasure p` when `p ≠ 0`. -/
theorem integrable_rpow_cast_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (shiftedGeometricMeasure p) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval_coe_pos hp
  exact integrable_rpow_of_integrable_exp_mul (t := (p : ℝ) / 2) (by positivity)
    (integrable_exp_mul_cast_shiftedGeometricMeasure hp (by linarith))
    (integrable_exp_mul_cast_shiftedGeometricMeasure hp (by linarith)) hr

/-- The expectation of a `shiftedGeometricMeasure p` random variable with `p ≠ 0` equals `p⁻¹`. -/
theorem integral_cast_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ∫ k : ℕ, (k : ℝ) ∂shiftedGeometricMeasure p = (p : ℝ)⁻¹ := by
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt (unitInterval_coe_pos hp)
  have hgeom_int : Integrable (fun n : ℕ ↦ (n : ℝ)) (geometricMeasure p) :=
    TauCeti.Probability.integrable_cast_geometricMeasure
  have hgeom_mean : ∫ n : ℕ, (n : ℝ) ∂geometricMeasure p = (1 - (p : ℝ)) / (p : ℝ) := by
    have hmap := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p)
    rwa [integral_map (by fun_prop) (by fun_prop)] at hmap
  rw [shiftedGeometricMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  simp only [Nat.cast_succ]
  rw [integral_add hgeom_int (integrable_const 1), hgeom_mean, integral_const, probReal_univ,
    one_smul]
  field_simp [hp_ne]
  ring

/-- Concrete benchmark: a fair shifted geometric distribution (`p = 1 / 2`) has mean `2`. -/
theorem integral_cast_shiftedGeometricMeasure_half :
    ∫ k : ℕ, (k : ℝ) ∂shiftedGeometricMeasure ⟨1 / 2, by norm_num⟩ = 2 := by
  have hp : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := fun h ↦ by
    have hval := congrArg Subtype.val h; norm_num at hval
  rw [integral_cast_shiftedGeometricMeasure hp]
  norm_num

end MeasureAndMoments

section ExponentialMoments

private lemma integral_exp_mul_sub_inv_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0)
    {s : ℝ} (hs : s ≤ (p : ℝ)) :
    ∫ k : ℕ, Real.exp (s * ((k : ℝ) - (p : ℝ)⁻¹)) ∂shiftedGeometricMeasure p =
      Real.exp (s * (1 - (p : ℝ)⁻¹)) * ((p : ℝ) / (1 - (1 - (p : ℝ)) * Real.exp s)) := by
  rw [shiftedGeometricMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun n : ℕ ↦ Real.exp (s * (((n + 1 : ℕ) : ℝ) - (p : ℝ)⁻¹))) =
      fun n : ℕ ↦ Real.exp (s * (1 - (p : ℝ)⁻¹)) * Real.exp (s * (n : ℝ)) := by
    ext n; push_cast; rw [← Real.exp_add]; ring_nf
  rw [heq, integral_const_mul]
  have hmgf := TauCeti.Probability.mgf_id_map_cast_geometricMeasure hp
    (one_sub_mul_exp_lt_one hp hs)
  have hmgf_eq : mgf id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) s =
      ∫ n : ℕ, Real.exp (s * (n : ℝ)) ∂geometricMeasure p := by
    rw [mgf, integral_map (by fun_prop) (by fun_prop)]; rfl
  rw [← hmgf_eq, hmgf]

private lemma le_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h0 : ∀ x > 0, 0 ≤ f' x) {u : ℝ} (hu : 0 ≤ u) : f 0 ≤ f u := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont.continuousOn
      (fun x _ ↦ (hd x).hasDerivWithinAt) fun x hx ↦ h0 x (by rwa [interior_Ici] at hx)
  exact hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu

private lemma lower_mgf_aux {q u : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hu : 0 ≤ u) :
    1 - q ≤ Real.exp (u ^ 2 / 2 - q * u) - q * Real.exp (u ^ 2 / 2 - u) := by
  have hexp_d : ∀ x : ℝ, HasDerivAt (fun y ↦ Real.exp ((1 - q) * y))
      ((1 - q) * Real.exp ((1 - q) * x)) x := fun x ↦
    (((hasDerivAt_id x).const_mul (1 - q)).exp).congr_deriv (by simp [mul_comm])
  let ψ' : ℝ → ℝ := fun x ↦ Real.exp ((1 - q) * x) * (1 + (1 - q) * (x - q)) - q
  have hψ'_d : ∀ x : ℝ, HasDerivAt ψ'
      ((1 - q) * Real.exp ((1 - q) * x) * (2 + (1 - q) * (x - q))) x := fun x ↦ by
    have hlin : HasDerivAt (fun y ↦ 1 + (1 - q) * (y - q)) (1 - q) x := by
      simpa using (((hasDerivAt_id x).sub_const q).const_mul (1 - q)).const_add 1
    convert ((hexp_d x).mul hlin).sub_const q using 1; ring
  have hψ'_pos : ∀ x > 0, 0 ≤ ψ' x := fun x hx ↦ by
    have h0 : 0 ≤ ψ' 0 := by
      simp only [ψ', mul_zero, Real.exp_zero, one_mul, zero_sub]; nlinarith [sq_nonneg (1 - q)]
    refine h0.trans (le_of_hasDerivAt_nonneg_Ici hψ'_d (fun y hy ↦ ?_) hx.le)
    have h2 : 0 ≤ 2 + (1 - q) * (y - q) := by nlinarith
    have h1q : 0 ≤ 1 - q := by linarith
    positivity
  let ψ : ℝ → ℝ := fun x ↦ (x - q) * Real.exp ((1 - q) * x) - q * (x - 1)
  have hψ_d : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
    have hsub : HasDerivAt (fun y ↦ y - q) 1 x := by simpa using (hasDerivAt_id x).sub_const q
    have hlin : HasDerivAt (fun y ↦ q * (y - 1)) q x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul q
    convert (hsub.mul (hexp_d x)).sub hlin using 1; simp only [ψ']; ring
  have hψ_pos : ∀ x > 0, 0 ≤ ψ x := fun x hx ↦ by
    have h0 : ψ 0 = 0 := by simp [ψ]
    simpa [h0] using le_of_hasDerivAt_nonneg_Ici hψ_d hψ'_pos hx.le
  let φ : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2 / 2 - q * x) - q * Real.exp (x ^ 2 / 2 - x)
  have hφ_d : ∀ x : ℝ, HasDerivAt φ (Real.exp (x ^ 2 / 2 - x) * ψ x) x := fun x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have hq1 : HasDerivAt (fun y ↦ y ^ 2 / 2 - q * y) (x - q) x :=
      hp.sub (by simpa using (hasDerivAt_id x).const_mul q)
    have hq2 : HasDerivAt (fun y ↦ y ^ 2 / 2 - y) (x - 1) x := hp.sub (hasDerivAt_id x)
    refine (hq1.exp.sub (hq2.exp.const_mul q)).congr_deriv ?_
    have hsp : Real.exp (x ^ 2 / 2 - q * x) =
        Real.exp (x ^ 2 / 2 - x) * Real.exp ((1 - q) * x) := by rw [← Real.exp_add]; ring_nf
    dsimp only [ψ]
    rw [hsp]; ring
  have hφ0 : φ 0 = 1 - q := by simp [φ]
  simpa [hφ0] using le_of_hasDerivAt_nonneg_Ici hφ_d
    (fun x hx ↦ mul_nonneg (Real.exp_nonneg _) (hψ_pos x hx)) hu

private lemma upper_mgf_aux {q u : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hu₀ : 0 ≤ u)
    (hu₁ : u ≤ 1 / 2) :
    1 - q ≤ Real.exp (u ^ 2 + q * u) - q * Real.exp (u ^ 2 + u) := by
  let η : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2 + q * x) - q * Real.exp (x ^ 2 + x)
  let η' : ℝ → ℝ := fun x ↦
    Real.exp (x ^ 2 + q * x) * (2 * x + q - q * (2 * x + 1) * Real.exp ((1 - q) * x))
  have hη_d : ∀ x : ℝ, HasDerivAt η (η' x) x := fun x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hq1 : HasDerivAt (fun y ↦ y ^ 2 + q * y) (2 * x + q) x :=
      hp.add (by simpa using (hasDerivAt_id x).const_mul q)
    have hq2 : HasDerivAt (fun y ↦ y ^ 2 + y) (2 * x + 1) x := hp.add (hasDerivAt_id x)
    refine (hq1.exp.sub (hq2.exp.const_mul q)).congr_deriv ?_
    have hsp : Real.exp (x ^ 2 + x) =
        Real.exp (x ^ 2 + q * x) * Real.exp ((1 - q) * x) := by rw [← Real.exp_add]; ring_nf
    dsimp only [η']
    rw [hsp]; ring
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun x ↦ (hη_d x).continuousAt
  have hη_mono : MonotoneOn η (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2)) hη_cont.continuousOn
      (fun x _ ↦ (hη_d x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rcases hx with ⟨hx₀, hx₁⟩
    have hden : 0 < 1 - (1 - q) * x := by nlinarith
    have hexp_le : Real.exp ((1 - q) * x) ≤ 1 / (1 - (1 - q) * x) := by
      rw [le_div_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1 - q) * x))
        (Real.exp_nonneg ((1 - q) * x))
      have hrhs : Real.exp (-(1 - q) * x) * Real.exp ((1 - q) * x) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      linarith
    have hnum : 0 ≤ (2 * x + q) * (1 - (1 - q) * x) - q * (2 * x + 1) := by
      have hid : (2 * x + q) * (1 - (1 - q) * x) - q * (2 * x + 1) =
          x * (1 - q) * (2 - q - 2 * x) := by ring
      rw [hid]
      exact mul_nonneg (mul_nonneg hx₀.le (by linarith)) (by linarith)
    have hstep1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ q * (2 * x + 1))
    have hstep2 : q * (2 * x + 1) * (1 / (1 - (1 - q) * x)) ≤ 2 * x + q := by
      rw [mul_one_div, div_le_iff₀ hden]; linarith
    exact mul_nonneg (Real.exp_nonneg _) (by linarith)
  have hη0 : η 0 = 1 - q := by simp [η]
  simpa [hη0] using hη_mono ⟨le_rfl, by norm_num⟩ ⟨hu₀, hu₁⟩ hu₀

/-- **Lower-tail MGF bound for centered shifted geometric variables:** for `p ≠ 0` and any
`t ≥ 0`, `∫ k, exp (-t * (k - p⁻¹)) ∂shiftedGeometricMeasure p ≤ exp (t ^ 2 / (2 * p ^ 2))`. -/
theorem mgf_neg_sub_inv_shiftedGeometricMeasure_le {p : unitInterval} (hp : p ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ k : ℕ, Real.exp (-t * ((k : ℝ) - (p : ℝ)⁻¹)) ∂shiftedGeometricMeasure p ≤
      Real.exp (t ^ 2 / (2 * (p : ℝ) ^ 2)) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval_coe_pos hp
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hs : -t ≤ (p : ℝ) := by linarith
  rw [integral_exp_mul_sub_inv_shiftedGeometricMeasure hp hs]
  let q : ℝ := 1 - (p : ℝ)
  let u : ℝ := t / (p : ℝ)
  have haux := lower_mgf_aux (sub_nonneg.mpr p.property.2) (by linarith [p.property.1])
    (div_nonneg ht hp_pos.le : 0 ≤ u)
  have hden : 0 < 1 - q * Real.exp (-t) := by
    simpa only [q] using sub_pos.mpr (one_sub_mul_exp_lt_one hp hs)
  have ht_eq : t = (p : ℝ) * u := by simp only [u]; field_simp [hp_ne]
  have hexp_lhs : Real.exp (-t * (1 - (p : ℝ)⁻¹)) = Real.exp (q * u) := by
    congr 1; simp only [q, u]; field_simp [hp_ne]; ring
  have hexp_rhs : t ^ 2 / (2 * (p : ℝ) ^ 2) = u ^ 2 / 2 := by simp only [u]; field_simp [hp_ne]
  rw [hexp_lhs, hexp_rhs, mul_div_assoc', div_le_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left haux (Real.exp_nonneg (q * u))
  have hprod : Real.exp (q * u) *
      (Real.exp (u ^ 2 / 2 - q * u) - q * Real.exp (u ^ 2 / 2 - u)) =
      Real.exp (u ^ 2 / 2) * (1 - q * Real.exp (-t)) := by
    rw [mul_sub, ← Real.exp_add, ← mul_left_comm, ← Real.exp_add]
    have ha1 : q * u + (u ^ 2 / 2 - q * u) = u ^ 2 / 2 := by ring
    have ha2 : q * u + (u ^ 2 / 2 - u) = u ^ 2 / 2 + (-t) := by rw [ht_eq]; simp only [q]; ring
    rw [ha1, ha2, Real.exp_add]; ring
  have hp_eq : Real.exp (q * u) * (1 - q) = Real.exp (q * u) * (p : ℝ) := by simp only [q]; ring
  linarith

/-- **Upper-tail MGF bound for centered shifted geometric variables:** for `p ≠ 0` and
`0 ≤ t ≤ p / 2`, `∫ k, exp (t * (k - p⁻¹)) ∂shiftedGeometricMeasure p ≤ exp (t ^ 2 / p ^ 2)`. -/
theorem mgf_sub_inv_shiftedGeometricMeasure_le {p : unitInterval} (hp : p ≠ 0) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ (p : ℝ) / 2) :
    ∫ k : ℕ, Real.exp (t * ((k : ℝ) - (p : ℝ)⁻¹)) ∂shiftedGeometricMeasure p ≤
      Real.exp (t ^ 2 / (p : ℝ) ^ 2) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval_coe_pos hp
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hs : t ≤ (p : ℝ) := by linarith
  rw [integral_exp_mul_sub_inv_shiftedGeometricMeasure hp hs]
  let q : ℝ := 1 - (p : ℝ)
  let u : ℝ := t / (p : ℝ)
  have hu₁ : u ≤ 1 / 2 := by simp only [u]; rw [div_le_iff₀ hp_pos]; linarith
  have haux := upper_mgf_aux (sub_nonneg.mpr p.property.2) (by linarith)
    (div_nonneg ht₀ hp_pos.le) hu₁
  have hden : 0 < 1 - q * Real.exp t := by
    simpa only [q] using sub_pos.mpr (one_sub_mul_exp_lt_one hp hs)
  have ht_eq : t = (p : ℝ) * u := by simp only [u]; field_simp [hp_ne]
  have hexp_lhs : Real.exp (t * (1 - (p : ℝ)⁻¹)) = Real.exp (-q * u) := by
    congr 1; simp only [q, u]; field_simp [hp_ne]; ring
  have hexp_rhs : t ^ 2 / (p : ℝ) ^ 2 = u ^ 2 := by simp only [u]; field_simp [hp_ne]
  rw [hexp_lhs, hexp_rhs, mul_div_assoc', div_le_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left haux (Real.exp_nonneg (-q * u))
  have hprod : Real.exp (-q * u) *
      (Real.exp (u ^ 2 + q * u) - q * Real.exp (u ^ 2 + u)) =
      Real.exp (u ^ 2) * (1 - q * Real.exp t) := by
    rw [mul_sub, ← Real.exp_add, ← mul_left_comm, ← Real.exp_add]
    have ha1 : -q * u + (u ^ 2 + q * u) = u ^ 2 := by ring
    have ha2 : -q * u + (u ^ 2 + u) = u ^ 2 + t := by rw [ht_eq]; simp only [q]; ring
    rw [ha1, ha2, Real.exp_add]; ring
  have hp_eq : Real.exp (-q * u) * (1 - q) = Real.exp (-q * u) * (p : ℝ) := by simp only [q]; ring
  linarith

/-- Lower-tail MGF bound for a `[0, 1]`-scaled centered shifted geometric variable. -/
theorem mgf_neg_mul_sub_inv_shiftedGeometricMeasure_le {p : unitInterval} (hp : p ≠ 0) {c t : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    ∫ k : ℕ, Real.exp (-t * (c * ((k : ℝ) - (p : ℝ)⁻¹))) ∂shiftedGeometricMeasure p ≤
      Real.exp (t ^ 2 / (2 * (p : ℝ) ^ 2)) := by
  have heq : (fun k : ℕ ↦ Real.exp (-t * (c * ((k : ℝ) - (p : ℝ)⁻¹)))) =
      fun k : ℕ ↦ Real.exp (-(c * t) * ((k : ℝ) - (p : ℝ)⁻¹)) := by ext k; ring_nf
  rw [heq]
  refine (mgf_neg_sub_inv_shiftedGeometricMeasure_le hp (mul_nonneg hc.1 ht)).trans ?_
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
  have hct : c * t ≤ 1 * t := mul_le_mul_of_nonneg_right hc.2 ht
  nlinarith [mul_nonneg hc.1 ht]

/-- Upper-tail MGF bound for a `[0, 1]`-scaled centered shifted geometric variable. -/
theorem mgf_mul_sub_inv_shiftedGeometricMeasure_le {p : unitInterval} (hp : p ≠ 0) {c t : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (ht₀ : 0 ≤ t) (ht : t ≤ (p : ℝ) / 2) :
    ∫ k : ℕ, Real.exp (t * (c * ((k : ℝ) - (p : ℝ)⁻¹))) ∂shiftedGeometricMeasure p ≤
      Real.exp (t ^ 2 / (p : ℝ) ^ 2) := by
  have heq : (fun k : ℕ ↦ Real.exp (t * (c * ((k : ℝ) - (p : ℝ)⁻¹)))) =
      fun k : ℕ ↦ Real.exp ((c * t) * ((k : ℝ) - (p : ℝ)⁻¹)) := by ext k; ring_nf
  rw [heq]
  have hct_le : c * t ≤ (p : ℝ) / 2 := (mul_le_of_le_one_left ht₀ hc.2).trans ht
  refine (mgf_sub_inv_shiftedGeometricMeasure_le hp (mul_nonneg hc.1 ht₀) hct_le).trans ?_
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
  have hct : c * t ≤ 1 * t := mul_le_mul_of_nonneg_right hc.2 ht₀
  nlinarith [mul_nonneg hc.1 ht₀]

end ExponentialMoments

section WittTailBounds

/-- **Carsten Witt's lower-tail bound (`≤ -δ`) for independent shifted geometric sums:** if
`X : Fin n → Ω → ℕ` are mutually independent with law `shiftedGeometricMeasure p` (`p ≠ 0`), then
for every `δ > 0`,
`P.real {ω | (∑ i, X i ω) - n / p ≤ -δ} ≤ exp (-δ ^ 2 / (2 * (n / p ^ 2)))`. -/
theorem measureReal_sum_shiftedGeometric_sub_le_neg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℕ} {p : unitInterval}
    (hp : p ≠ 0) (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (shiftedGeometricMeasure p) P)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | (∑ i : Fin n, (X i ω : ℝ)) - (n : ℝ) / (p : ℝ) ≤ -δ} ≤
      Real.exp (-δ ^ 2 / (2 * ((n : ℝ) / (p : ℝ) ^ 2))) := by
  by_cases hn : n = 0
  · subst hn
    have hempty : {ω : Ω | (∑ i : Fin 0, (X i ω : ℝ)) - ((0 : ℕ) : ℝ) / (p : ℝ) ≤ -δ} = ∅ := by
      ext ω; simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_div, sub_zero,
        mem_ofPred, mem_empty_iff_false, iff_false]; linarith
    rw [hempty, measureReal_empty]; exact Real.exp_nonneg _
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hp_pos : 0 < (p : ℝ) := unitInterval_coe_pos hp
    let s : ℝ := (n : ℝ) / (p : ℝ) ^ 2
    have hs_pos : 0 < s := by positivity
    let t : ℝ := δ / s
    have ht : 0 ≤ t := div_nonneg hδ.le hs_pos.le
    let φ : ℕ → ℝ := fun k ↦ -((k : ℝ) - (p : ℝ)⁻¹)
    have hφ_meas : Measurable φ := by fun_prop
    let Y : Fin n → Ω → ℝ := fun i ω ↦ φ (X i ω)
    have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
    have hY_meas : ∀ i : Fin n, AEMeasurable (Y i) P :=
      fun i ↦ hφ_meas.comp_aemeasurable (hX i).aemeasurable
    have heq_f : (fun k : ℕ ↦ Real.exp (t * φ k)) =
        fun k : ℕ ↦ Real.exp (-t * ((k : ℝ) - (p : ℝ)⁻¹)) := by
      ext k; simp only [φ]; ring_nf
    have hY_int : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun ω ↦ Real.exp (t * Y i ω)) P := fun i _ ↦ by
      have hint0 : Integrable (fun k : ℕ ↦ Real.exp (t * φ k)) (shiftedGeometricMeasure p) := by
        rw [heq_f]; exact integrable_exp_mul_sub_inv_shiftedGeometricMeasure hp (by linarith)
      exact (hX i).integrable_comp hint0
    have hsum_int : Integrable (fun ω ↦ Real.exp (t * ∑ i : Fin n, Y i ω)) P :=
      hY_indep.integrable_exp_mul_fun_sum hY_int
    have hY_mgf : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        mgf (Y i) P t ≤ Real.exp (t ^ 2 / (2 * (p : ℝ) ^ 2)) := fun i _ ↦ by
      have hcomp := (hX i).integral_comp (f := fun k : ℕ ↦ Real.exp (t * φ k)) (by fun_prop)
      have heq : mgf (Y i) P t =
          ∫ k : ℕ, Real.exp (-t * ((k : ℝ) - (p : ℝ)⁻¹)) ∂shiftedGeometricMeasure p := by
        rw [mgf]; exact hcomp.trans (by rw [heq_f])
      rw [heq]; exact mgf_neg_sub_inv_shiftedGeometricMeasure_le hp ht
    have hset : {ω | (∑ i : Fin n, (X i ω : ℝ)) - (n : ℝ) / (p : ℝ) ≤ -δ} =
        {ω | δ ≤ ∑ i : Fin n, Y i ω} := by
      ext ω
      simp only [mem_ofPred, Y, φ, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
      constructor <;> intro h <;> linarith
    rw [hset]
    calc
      P.real {ω | δ ≤ ∑ i : Fin n, Y i ω} ≤
          Real.exp (-t * δ) * mgf (fun ω ↦ ∑ i : Fin n, Y i ω) P t :=
        measure_ge_le_exp_mul_mgf δ ht hsum_int
      _ = Real.exp (-t * δ) * ∏ i : Fin n, mgf (Y i) P t := by
        rw [hY_indep.mgf_sum_of_aemeasurable (fun i _ ↦ hY_meas i)]
      _ ≤ Real.exp (-t * δ) * ∏ _i : Fin n, Real.exp (t ^ 2 / (2 * (p : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) hY_mgf)
          (Real.exp_nonneg _)
      _ = Real.exp (-t * δ + s * t ^ 2 / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul,
          ← Real.exp_add]
        congr 1; simp only [s]; ring
      _ = Real.exp (-δ ^ 2 / (2 * s)) := by
        congr 1; simp only [t]; field_simp [ne_of_gt hs_pos]; ring

/-- Strict lower-tail bound (`< -δ`) for independent shifted geometric sums. -/
theorem measureReal_sum_shiftedGeometric_sub_lt_neg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℕ} {p : unitInterval}
    (hp : p ≠ 0) (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (shiftedGeometricMeasure p) P)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | (∑ i : Fin n, (X i ω : ℝ)) - (n : ℝ) / (p : ℝ) < -δ} ≤
      Real.exp (-δ ^ 2 / (2 * ((n : ℝ) / (p : ℝ) ^ 2))) :=
  (measureReal_mono fun _ h ↦ mem_ofPred.mpr (le_of_lt (mem_ofPred.mp h))).trans
    (measureReal_sum_shiftedGeometric_sub_le_neg_le hp hindep hX hδ)

/-- **Carsten Witt's upper-tail bound (`≥ δ`) for independent shifted geometric sums:** if
`X : Fin n → Ω → ℕ` are mutually independent with law `shiftedGeometricMeasure p` (`p ≠ 0`), then
for every `δ > 0`,
`P.real {ω | δ ≤ (∑ i, X i ω) - n / p} ≤ exp (-(δ / 4) * min (δ / (n / p ^ 2)) p)`. -/
theorem measureReal_sum_shiftedGeometric_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℕ} {p : unitInterval}
    (hp : p ≠ 0) (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (shiftedGeometricMeasure p) P)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ (∑ i : Fin n, (X i ω : ℝ)) - (n : ℝ) / (p : ℝ)} ≤
      Real.exp (-(δ / 4) * min (δ / ((n : ℝ) / (p : ℝ) ^ 2)) (p : ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    have hempty : {ω : Ω | δ ≤ (∑ i : Fin 0, (X i ω : ℝ)) - ((0 : ℕ) : ℝ) / (p : ℝ)} = ∅ := by
      ext ω; simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_div, sub_zero,
        mem_ofPred, mem_empty_iff_false, iff_false]; linarith
    rw [hempty, measureReal_empty]; exact Real.exp_nonneg _
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hp_pos : 0 < (p : ℝ) := unitInterval_coe_pos hp
    let s : ℝ := (n : ℝ) / (p : ℝ) ^ 2
    have hs_pos : 0 < s := by positivity
    let m : ℝ := min (δ / s) (p : ℝ)
    have hm_nonneg : 0 ≤ m := le_min (div_nonneg hδ.le hs_pos.le) hp_pos.le
    let t : ℝ := m / 2
    have ht₀ : 0 ≤ t := by positivity
    have ht₁ : t ≤ (p : ℝ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    let φ : ℕ → ℝ := fun k ↦ (k : ℝ) - (p : ℝ)⁻¹
    have hφ_meas : Measurable φ := by fun_prop
    let Z : Fin n → Ω → ℝ := fun i ω ↦ φ (X i ω)
    have hZ_indep : iIndepFun Z P := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
    have hZ_meas : ∀ i : Fin n, AEMeasurable (Z i) P :=
      fun i ↦ hφ_meas.comp_aemeasurable (hX i).aemeasurable
    have hZ_int : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun ω ↦ Real.exp (t * Z i ω)) P := fun i _ ↦
      (hX i).integrable_comp (integrable_exp_mul_sub_inv_shiftedGeometricMeasure hp (by linarith))
    have hsum_int : Integrable (fun ω ↦ Real.exp (t * ∑ i : Fin n, Z i ω)) P :=
      hZ_indep.integrable_exp_mul_fun_sum hZ_int
    have hZ_mgf : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        mgf (Z i) P t ≤ Real.exp (t ^ 2 / (p : ℝ) ^ 2) := fun i _ ↦ by
      have hcomp := (hX i).integral_comp (f := fun k : ℕ ↦ Real.exp (t * φ k)) (by fun_prop)
      rw [mgf]; exact hcomp.trans_le (mgf_sub_inv_shiftedGeometricMeasure_le hp ht₀ ht₁)
    have hset : {ω | δ ≤ (∑ i : Fin n, (X i ω : ℝ)) - (n : ℝ) / (p : ℝ)} =
        {ω | δ ≤ ∑ i : Fin n, Z i ω} := by
      ext ω
      simp only [mem_ofPred, Z, φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    rw [hset]
    calc
      P.real {ω | δ ≤ ∑ i : Fin n, Z i ω} ≤
          Real.exp (-t * δ) * mgf (fun ω ↦ ∑ i : Fin n, Z i ω) P t :=
        measure_ge_le_exp_mul_mgf δ ht₀ hsum_int
      _ = Real.exp (-t * δ) * ∏ i : Fin n, mgf (Z i) P t := by
        rw [hZ_indep.mgf_sum_of_aemeasurable (fun i _ ↦ hZ_meas i)]
      _ ≤ Real.exp (-t * δ) * ∏ _i : Fin n, Real.exp (t ^ 2 / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) hZ_mgf)
          (Real.exp_nonneg _)
      _ = Real.exp (s * t ^ 2 - t * δ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul,
          ← Real.exp_add]
        congr 1; simp only [s]; ring
      _ ≤ Real.exp (-(δ / 4) * m) := by
        refine Real.exp_le_exp.mpr ?_
        have hsm : s * m ≤ δ :=
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hs_pos.le).trans_eq
            (mul_div_cancel₀ δ hs_pos.ne')
        have hid : s * t ^ 2 - t * δ = (m / 4) * (s * m - 2 * δ) := by simp only [t]; ring
        rw [hid]; nlinarith

/-- Strict upper-tail bound (`> δ`) for independent shifted geometric sums. -/
theorem measureReal_sum_shiftedGeometric_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℕ} {p : unitInterval}
    (hp : p ≠ 0) (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (shiftedGeometricMeasure p) P)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ < (∑ i : Fin n, (X i ω : ℝ)) - (n : ℝ) / (p : ℝ)} ≤
      Real.exp (-(δ / 4) * min (δ / ((n : ℝ) / (p : ℝ) ^ 2)) (p : ℝ)) :=
  (measureReal_mono fun _ h ↦ mem_ofPred.mpr (le_of_lt (mem_ofPred.mp h))).trans
    (measureReal_sum_shiftedGeometric_sub_ge_le hp hindep hX hδ)

private lemma exp_mul_le_convex_comb {c x : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Real.exp (c * x) ≤ (1 - c) + c * Real.exp x := by
  simpa using convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ x) (sub_nonneg.mpr hc.2) hc.1 (by ring)

private lemma integrable_and_mgf_sum_mul_shiftedGeometric_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {W : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    {p : unitInterval} (hp : p ≠ 0) (hW_meas : ∀ k < n, AEMeasurable (W k) P)
    (hW_mem : ∀ k < n, ∀ ω, W k ω ∈ Icc (0 : ℝ) 1)
    (hG_law : ∀ k < n, HasLaw (G k) (shiftedGeometricMeasure p) P)
    (hindep : ∀ k < n,
      (fun ω ↦ (fun j : Fin (k + 1) ↦ W j.val ω, fun j : Fin k ↦ G j.val ω)) ⟂ᵢ[P] G k)
    {r B : ℝ} (hr : r ≤ (p : ℝ)) (hB_nonneg : 0 ≤ B)
    (hB : ∫ m : ℕ, Real.exp (r * ((m : ℝ) - (p : ℝ)⁻¹)) ∂shiftedGeometricMeasure p ≤ Real.exp B) :
    Integrable
        (fun ω ↦ Real.exp (r * ∑ k ∈ Finset.range n, W k ω * ((G k ω : ℝ) - (p : ℝ)⁻¹))) P ∧
      (∫ ω, Real.exp (r * ∑ k ∈ Finset.range n, W k ω * ((G k ω : ℝ) - (p : ℝ)⁻¹)) ∂P) ≤
        Real.exp ((n : ℝ) * B) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, Nat.cast_zero,
      zero_mul]
    exact ⟨integrable_const 1, by simp⟩
  | succ k ih =>
    obtain ⟨hint_k, hle_k⟩ := ih (fun j hj ↦ hW_meas j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hW_mem j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hG_law j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hindep j (Nat.lt_succ_of_lt hj))
    let Z : Ω → ℝ :=
      fun ω ↦ Real.exp (r * ∑ j ∈ Finset.range k, W j ω * ((G j ω : ℝ) - (p : ℝ)⁻¹))
    let ψ_exp : ℕ → ℝ := fun m ↦ Real.exp (r * ((m : ℝ) - (p : ℝ)⁻¹))
    have hψ_meas : Measurable ψ_exp := by dsimp only [ψ_exp]; fun_prop
    let E : Ω → ℝ := fun ω ↦ ψ_exp (G k ω)
    have hWk_mem : ∀ ω, W k ω ∈ Icc (0 : ℝ) 1 := hW_mem k (Nat.lt_succ_self k)
    have hGk_law : HasLaw (G k) (shiftedGeometricMeasure p) P := hG_law k (Nat.lt_succ_self k)
    let U : Ω → (Fin (k + 1) → ℝ) × (Fin k → ℕ) :=
      fun ω ↦ (fun j : Fin (k + 1) ↦ W j.val ω, fun j : Fin k ↦ G j.val ω)
    let Φ : (Fin (k + 1) → ℝ) × (Fin k → ℕ) → ℝ := fun u ↦
      Real.exp (r * ∑ j : Fin k, u.1 j.castSucc * ((u.2 j : ℝ) - (p : ℝ)⁻¹)) * u.1 (Fin.last k)
    have hΦ_meas : Measurable Φ := by dsimp only [Φ]; fun_prop
    have hZW_eq : (fun ω ↦ Z ω * W k ω) = Φ ∘ U := by
      ext ω
      simp only [Z, Φ, U, Function.comp_apply, Fin.val_castSucc, Fin.val_last,
        ← Fin.sum_univ_eq_sum_range]
    have hZW_indep_E : (fun ω ↦ Z ω * W k ω) ⟂ᵢ[P] E := by
      rw [hZW_eq]; exact (hindep k (Nat.lt_succ_self k)).comp hΦ_meas hψ_meas
    have hZ_meas : AEStronglyMeasurable Z P := hint_k.aestronglyMeasurable
    have hWk_aesm : AEStronglyMeasurable (W k) P :=
      (hW_meas k (Nat.lt_succ_self k)).aestronglyMeasurable
    have hZW_int : Integrable (fun ω ↦ Z ω * W k ω) P := by
      refine Integrable.mono' hint_k (hZ_meas.mul hWk_aesm)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hWk_mem ω).1]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (hWk_mem ω).2
    have hZ1W_int : Integrable (fun ω ↦ Z ω * (1 - W k ω)) P := by
      refine Integrable.mono' hint_k (hZ_meas.mul (aestronglyMeasurable_const.sub hWk_aesm))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have h1w : 0 ≤ 1 - W k ω := sub_nonneg.mpr (hWk_mem ω).2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h1w]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (by linarith [(hWk_mem ω).1])
    have hE_int : Integrable E P :=
      hGk_law.integrable_comp (integrable_exp_mul_sub_inv_shiftedGeometricMeasure hp hr)
    have hZWE_int : Integrable (fun ω ↦ (Z ω * W k ω) * E ω) P :=
      hZW_indep_E.integrable_mul hZW_int hE_int
    have hdom_int : Integrable (fun ω ↦ Z ω * (1 - W k ω) + (Z ω * W k ω) * E ω) P :=
      hZ1W_int.add hZWE_int
    let Znext : Ω → ℝ :=
      fun ω ↦ Real.exp (r * ∑ j ∈ Finset.range (k + 1), W j ω * ((G j ω : ℝ) - (p : ℝ)⁻¹))
    have hZnext_eq : ∀ ω, Znext ω = Z ω * Real.exp (W k ω * (r * ((G k ω : ℝ) - (p : ℝ)⁻¹))) := by
      intro ω; simp only [Znext, Z, Finset.sum_range_succ, mul_add, Real.exp_add]; congr 2; ring
    have hZnext_le : ∀ ω, Znext ω ≤ Z ω * (1 - W k ω) + (Z ω * W k ω) * E ω := fun ω ↦ by
      rw [hZnext_eq ω]
      have hconv := exp_mul_le_convex_comb (hWk_mem ω) (x := r * ((G k ω : ℝ) - (p : ℝ)⁻¹))
      simpa only [E, ψ_exp, mul_add, mul_assoc] using
        mul_le_mul_of_nonneg_left hconv (Real.exp_nonneg _)
    have hZnext_aesm : AEStronglyMeasurable Znext P := by
      have hg : AEMeasurable (fun ω ↦ (G k ω : ℝ) - (p : ℝ)⁻¹) P :=
        (show Measurable fun m : ℕ ↦ (m : ℝ) - (p : ℝ)⁻¹ by fun_prop).comp_aemeasurable
          hGk_law.aemeasurable
      have hstep :=
        ((hW_meas k (Nat.lt_succ_self k)).mul (hg.const_mul r)).exp.aestronglyMeasurable
      exact (hZ_meas.mul hstep).congr (Filter.Eventually.of_forall fun ω ↦ (hZnext_eq ω).symm)
    have hZnext_int : Integrable Znext P := by
      refine Integrable.mono' hdom_int hZnext_aesm (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hZnext_le ω
    refine ⟨hZnext_int, ?_⟩
    have hE_le : ∫ ω, E ω ∂P ≤ Real.exp B :=
      (hGk_law.integral_comp hψ_meas.aestronglyMeasurable).trans_le hB
    have hZW_nonneg : 0 ≤ ∫ ω, Z ω * W k ω ∂P :=
      integral_nonneg fun ω ↦ mul_nonneg (Real.exp_nonneg _) (hWk_mem ω).1
    have hZ1W_nonneg : 0 ≤ ∫ ω, Z ω * (1 - W k ω) ∂P :=
      integral_nonneg fun ω ↦ mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hWk_mem ω).2)
    calc
      ∫ ω, Znext ω ∂P ≤ ∫ ω, Z ω * (1 - W k ω) + (Z ω * W k ω) * E ω ∂P :=
        integral_mono hZnext_int hdom_int hZnext_le
      _ = (∫ ω, Z ω * (1 - W k ω) ∂P) + (∫ ω, Z ω * W k ω ∂P) * (∫ ω, E ω ∂P) := by
        rw [integral_add hZ1W_int hZWE_int,
          hZW_indep_E.integral_fun_mul_eq_mul_integral hZW_int.aestronglyMeasurable
            hE_int.aestronglyMeasurable]
      _ ≤ (∫ ω, Z ω * (1 - W k ω) ∂P) * Real.exp B + (∫ ω, Z ω * W k ω ∂P) * Real.exp B :=
        add_le_add (le_mul_of_one_le_right hZ1W_nonneg (Real.one_le_exp hB_nonneg))
          (mul_le_mul_of_nonneg_left hE_le hZW_nonneg)
      _ = (∫ ω, Z ω ∂P) * Real.exp B := by
        rw [← add_mul, ← integral_add hZ1W_int hZW_int]; congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      _ ≤ Real.exp ((k : ℝ) * B) * Real.exp B :=
        mul_le_mul_of_nonneg_right hle_k (Real.exp_nonneg _)
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * B) := by rw [← Real.exp_add]; push_cast; ring_nf

/-- **Predictably weighted lower-tail bound for shifted geometric variables:** if `W k` takes
values in `[0, 1]` and each `G k ~ shiftedGeometricMeasure p` (`p ≠ 0`) is independent of
`(W 0, ..., W k)` and `(G 0, ..., G (k - 1))`, then
`P.real {ω | ∑ k < n, W k ω * (G k ω - p⁻¹) ≤ -δ} ≤ exp (-δ ^ 2 / (2 * (n / p ^ 2)))`. -/
theorem measureReal_sum_mul_shiftedGeometric_sub_le_neg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {W : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    {p : unitInterval} (hp : p ≠ 0) (hW_meas : ∀ k < n, AEMeasurable (W k) P)
    (hW_mem : ∀ k < n, ∀ ω, W k ω ∈ Icc (0 : ℝ) 1)
    (hG_law : ∀ k < n, HasLaw (G k) (shiftedGeometricMeasure p) P)
    (hindep : ∀ k < n,
      (fun ω ↦ (fun j : Fin (k + 1) ↦ W j.val ω, fun j : Fin k ↦ G j.val ω)) ⟂ᵢ[P] G k)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∑ k ∈ Finset.range n, W k ω * ((G k ω : ℝ) - (p : ℝ)⁻¹) ≤ -δ} ≤
      Real.exp (-δ ^ 2 / (2 * ((n : ℝ) / (p : ℝ) ^ 2))) := by
  by_cases hn : n = 0
  · subst hn
    have hempty :
        {ω : Ω | ∑ k ∈ Finset.range 0, W k ω * ((G k ω : ℝ) - (p : ℝ)⁻¹) ≤ -δ} = ∅ := by
      ext ω; simp only [Finset.range_zero, Finset.sum_empty, mem_ofPred, mem_empty_iff_false,
        iff_false]; linarith
    rw [hempty, measureReal_empty]; exact Real.exp_nonneg _
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hp_pos : 0 < (p : ℝ) := unitInterval_coe_pos hp
    let s : ℝ := (n : ℝ) / (p : ℝ) ^ 2
    have hs_pos : 0 < s := by positivity
    let t : ℝ := δ / s
    have ht : 0 ≤ t := div_nonneg hδ.le hs_pos.le
    obtain ⟨hint, hmgf⟩ := integrable_and_mgf_sum_mul_shiftedGeometric_le hp hW_meas hW_mem
      hG_law hindep (r := -t) (B := t ^ 2 / (2 * (p : ℝ) ^ 2)) (by linarith) (by positivity)
      (mgf_neg_sub_inv_shiftedGeometricMeasure_le hp ht)
    let S : Ω → ℝ := fun ω ↦ -∑ k ∈ Finset.range n, W k ω * ((G k ω : ℝ) - (p : ℝ)⁻¹)
    have hS_int : Integrable (fun ω ↦ Real.exp (t * S ω)) P := by
      simpa only [S, mul_neg, neg_mul] using hint
    have hset : {ω | ∑ k ∈ Finset.range n, W k ω * ((G k ω : ℝ) - (p : ℝ)⁻¹) ≤ -δ} =
        {ω | δ ≤ S ω} := by
      ext ω; simp only [mem_ofPred, S]; constructor <;> intro h <;> linarith
    rw [hset]
    calc
      P.real {ω | δ ≤ S ω} ≤ Real.exp (-t * δ) * mgf S P t :=
        measure_ge_le_exp_mul_mgf δ ht hS_int
      _ ≤ Real.exp (-t * δ) * Real.exp ((n : ℝ) * (t ^ 2 / (2 * (p : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (by simpa only [mgf, S, mul_neg, neg_mul] using hmgf)
          (Real.exp_nonneg _)
      _ = Real.exp (-δ ^ 2 / (2 * s)) := by
        rw [← Real.exp_add]; congr 1; simp only [t, s]
        field_simp [ne_of_gt hs_pos, ne_of_gt hp_pos]; ring

/-- **Predictably weighted upper-tail bound for shifted geometric variables:** under the same
adapted `[0, 1]`-weight hypotheses, for every `δ > 0`,
`P.real {ω | δ ≤ ∑ k < n, W k ω * (G k ω - p⁻¹)} ≤ exp (-(δ / 4) * min (δ / (n / p ^ 2)) p)`. -/
theorem measureReal_sum_mul_shiftedGeometric_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {W : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    {p : unitInterval} (hp : p ≠ 0) (hW_meas : ∀ k < n, AEMeasurable (W k) P)
    (hW_mem : ∀ k < n, ∀ ω, W k ω ∈ Icc (0 : ℝ) 1)
    (hG_law : ∀ k < n, HasLaw (G k) (shiftedGeometricMeasure p) P)
    (hindep : ∀ k < n,
      (fun ω ↦ (fun j : Fin (k + 1) ↦ W j.val ω, fun j : Fin k ↦ G j.val ω)) ⟂ᵢ[P] G k)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ ∑ k ∈ Finset.range n, W k ω * ((G k ω : ℝ) - (p : ℝ)⁻¹)} ≤
      Real.exp (-(δ / 4) * min (δ / ((n : ℝ) / (p : ℝ) ^ 2)) (p : ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    have hempty :
        {ω : Ω | δ ≤ ∑ k ∈ Finset.range 0, W k ω * ((G k ω : ℝ) - (p : ℝ)⁻¹)} = ∅ := by
      ext ω; simp only [Finset.range_zero, Finset.sum_empty, mem_ofPred, mem_empty_iff_false,
        iff_false]; linarith
    rw [hempty, measureReal_empty]; exact Real.exp_nonneg _
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hp_pos : 0 < (p : ℝ) := unitInterval_coe_pos hp
    let s : ℝ := (n : ℝ) / (p : ℝ) ^ 2
    have hs_pos : 0 < s := by positivity
    let m : ℝ := min (δ / s) (p : ℝ)
    have hm_nonneg : 0 ≤ m := le_min (div_nonneg hδ.le hs_pos.le) hp_pos.le
    let t : ℝ := m / 2
    have ht₀ : 0 ≤ t := by positivity
    have ht₁ : t ≤ (p : ℝ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    obtain ⟨hint, hmgf⟩ := integrable_and_mgf_sum_mul_shiftedGeometric_le hp hW_meas hW_mem
      hG_law hindep (r := t) (B := t ^ 2 / (p : ℝ) ^ 2) (by linarith) (by positivity)
      (mgf_sub_inv_shiftedGeometricMeasure_le hp ht₀ ht₁)
    let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, W k ω * ((G k ω : ℝ) - (p : ℝ)⁻¹)
    calc
      P.real {ω | δ ≤ S ω} ≤ Real.exp (-t * δ) * mgf S P t :=
        measure_ge_le_exp_mul_mgf δ ht₀ hint
      _ ≤ Real.exp (-t * δ) * Real.exp ((n : ℝ) * (t ^ 2 / (p : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
      _ = Real.exp (s * t ^ 2 - t * δ) := by
        rw [← Real.exp_add]; congr 1; simp only [s]; ring
      _ ≤ Real.exp (-(δ / 4) * m) := by
        refine Real.exp_le_exp.mpr ?_
        have hsm : s * m ≤ δ :=
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hs_pos.le).trans_eq
            (mul_div_cancel₀ δ hs_pos.ne')
        have hid : s * t ^ 2 - t * δ = (m / 4) * (s * m - 2 * δ) := by simp only [t]; ring
        rw [hid]; nlinarith

end WittTailBounds

section EtemadiMaximal

/-- **Nasrollah Etemadi's maximal inequality (`Fin w` form with upper bound `B`):** if
`Y : Fin w → Ω → ℝ` are mutually independent a.e. measurable real random variables on a
probability space `(Ω, P)` and `P.real {ω | t ≤ |∑ j < k, Y j ω|} ≤ B` for every `k ≤ w`, then
`P.real {ω | ∃ k ≤ w, 3 * t ≤ |∑ j < k, Y j ω|} ≤ 3 * B`. -/
theorem etemadi_maximal_inequality_fin_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : ℕ} {Y : Fin w → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY : ∀ j, AEMeasurable (Y j) P) (t B : ℝ)
    (hB : ∀ k ≤ w, P.real {ω | t ≤ |∑ j : Fin w with j.val < k, Y j ω|} ≤ B) :
    P.real {ω | ∃ k ≤ w, 3 * t ≤ |∑ j : Fin w with j.val < k, Y j ω|} ≤ 3 * B := by
  classical
  have hB_nonneg : 0 ≤ B := measureReal_nonneg.trans (hB 0 (Nat.zero_le w))
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ j : Fin w with j.val < k, Y j ω
  let E : Set Ω := {ω | ∃ k ≤ w, 3 * t ≤ |S k ω|}
  by_cases hB_big : 1 / 3 ≤ B
  · exact measureReal_le_one.trans (by linarith)
  · push Not at hB_big
    let A : ℕ → Set Ω := fun k ↦ {ω | 3 * t ≤ |S k ω| ∧ ∀ j < k, |S j ω| < 3 * t}
    let D : ℕ → Set Ω := fun k ↦ {ω | 2 * t < |S w ω - S k ω|}
    let C : ℕ → Set Ω := fun k ↦ A k ∩ {ω | |S w ω - S k ω| ≤ 2 * t}
    have hE_eq : E = ⋃ k ∈ Finset.range (w + 1), A k := by
      ext ω
      simp only [E, A, Finset.mem_range, Nat.lt_succ_iff, mem_iUnion, mem_ofPred]
      refine ⟨fun h ↦ ?_, fun ⟨k, hk, h3t, _⟩ ↦ ⟨k, hk, h3t⟩⟩
      let k₀ := Nat.find h
      have hk₀ : k₀ ≤ w ∧ 3 * t ≤ |S k₀ ω| := Nat.find_spec h
      refine ⟨k₀, hk₀.1, hk₀.2, fun j hj ↦ ?_⟩
      have hnot := Nat.find_min h hj
      push Not at hnot
      exact hnot (le_trans (le_of_lt hj) hk₀.1)
    have hA_disj : PairwiseDisjoint (↑(Finset.range (w + 1)) : Set ℕ) A := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact (not_lt_of_ge h1.1) (h2.2 k₁ hlt)
      · exact hne rfl
      · exact (not_lt_of_ge h2.1) (h1.2 k₂ hgt)
    have hC_disj : PairwiseDisjoint (↑(Finset.range (w + 1)) : Set ℕ) C :=
      hA_disj.mono fun _ ↦ inter_subset_left
    have hS_aem : ∀ k, AEMeasurable (S k) P :=
      fun _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ hY j
    have hA_null : ∀ k ∈ Finset.range (w + 1), NullMeasurableSet (A k) P := fun k _ ↦ by
      have h1 : NullMeasurableSet {ω | 3 * t ≤ |S k ω|} P :=
        (hS_aem k).norm.nullMeasurableSet_preimage isClosed_Ici.measurableSet
      have h2 : NullMeasurableSet (⋂ j ∈ Finset.range k, {ω | |S j ω| < 3 * t}) P :=
        Finset.nullMeasurableSet_biInter (Finset.range k) fun j _ ↦
          (hS_aem j).norm.nullMeasurableSet_preimage isOpen_Iio.measurableSet
      have heq : A k = {ω | 3 * t ≤ |S k ω|} ∩ ⋂ j ∈ Finset.range k, {ω | |S j ω| < 3 * t} := by
        ext ω; simp [A]
      rw [heq]; exact h1.inter h2
    have hC_null : ∀ k ∈ Finset.range (w + 1), NullMeasurableSet (C k) P := fun k hk ↦ by
      have hdiff : NullMeasurableSet {ω | |S w ω - S k ω| ≤ 2 * t} P :=
        ((hS_aem w).sub (hS_aem k)).norm.nullMeasurableSet_preimage isClosed_Iic.measurableSet
      exact (hA_null k hk).inter hdiff
    have hAD_eq : ∀ k ≤ w, P.real (A k ∩ D k) = P.real (A k) * P.real (D k) := fun k _ ↦ by
      let J₁ : Finset (Fin w) := {j : Fin w | j.val < k}
      let J₂ : Finset (Fin w) := {j : Fin w | k ≤ j.val}
      have hdisj : Disjoint J₁ J₂ := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
      have hind_FG := hindep.indepFun_finset₀ J₁ J₂ hdisj hY
      let U_set : Set (J₁ → ℝ) := {x | 3 * t ≤ |∑ i : J₁, x i|} ∩
        ⋂ j ∈ Finset.range k, {x : J₁ → ℝ | |∑ i : J₁ with i.val.val < j, x i| < 3 * t}
      have hU_meas : MeasurableSet U_set := by
        refine (isClosed_Ici.measurableSet.preimage
          (show Measurable fun x : J₁ → ℝ ↦ |∑ i : J₁, x i| by fun_prop)).inter ?_
        exact Finset.measurableSet_biInter (Finset.range k) fun j _ ↦
          isOpen_Iio.measurableSet.preimage
            (show Measurable fun x : J₁ → ℝ ↦ |∑ i : J₁ with i.val.val < j, x i| by fun_prop)
      have hA_pre : A k = (fun ω (i : J₁) ↦ Y i.val ω) ⁻¹' U_set := by
        ext ω
        simp only [A, U_set, mem_preimage, mem_inter_iff, Finset.mem_range, mem_iInter,
          mem_ofPred, S]
        rw [Finset.sum_coe_sort J₁ (fun j ↦ Y j ω)]
        refine and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ ?_
        have hsum2 : (∑ i : J₁ with i.val.val < j, Y i.val ω) =
            ∑ m : Fin w with m.val < j, Y m ω := by
          refine Finset.sum_bij (fun i _ ↦ i.val)
            (fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact ⟨⟨m, by simp [J₁]; omega⟩, by simp [hm], rfl⟩
        rw [hsum2]
      let V_set : Set (J₂ → ℝ) := {y | 2 * t < |∑ i : J₂, y i|}
      have hV_meas : MeasurableSet V_set :=
        isOpen_Ioi.measurableSet.preimage
          (show Measurable fun y : J₂ → ℝ ↦ |∑ i : J₂, y i| by fun_prop)
      have hD_pre : D k = (fun ω (i : J₂) ↦ Y i.val ω) ⁻¹' V_set := by
        ext ω; simp only [D, V_set, mem_preimage, mem_ofPred, S]
        rw [Finset.sum_coe_sort J₂ (fun j ↦ Y j ω)]
        have huniv : ({j : Fin w | j.val < w} : Finset (Fin w)) = J₁ ∪ J₂ := by
          ext j
          simp only [J₁, J₂, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
            j.isLt, true_iff]
          exact lt_or_ge j.val k
        rw [huniv, Finset.sum_union hdisj, add_sub_cancel_left]
      have hmeas_inter := hind_FG.meas_inter ⟨U_set, hU_meas, hA_pre.symm⟩
        ⟨V_set, hV_meas, hD_pre.symm⟩
      simp only [Measure.real, hmeas_inter, ENNReal.toReal_mul]
    have hD_le : ∀ k ≤ w, P.real (D k) ≤ 2 * B := fun k hk ↦ by
      have hsub : D k ⊆ {ω | t ≤ |S w ω|} ∪ {ω | t ≤ |S k ω|} := fun ω hω ↦ by
        simp only [D, mem_ofPred, mem_union] at hω ⊢
        by_contra hnot; push Not at hnot
        have htri : |S w ω - S k ω| ≤ |S w ω| + |S k ω| := by
          simpa [sub_eq_add_neg] using abs_sub (S w ω) (S k ω)
        linarith
      calc
        P.real (D k) ≤ P.real ({ω | t ≤ |S w ω|} ∪ {ω | t ≤ |S k ω|}) := measureReal_mono hsub
        _ ≤ P.real {ω | t ≤ |S w ω|} + P.real {ω | t ≤ |S k ω|} := measureReal_union_le _ _
        _ ≤ B + B := add_le_add (hB w le_rfl) (hB k hk)
        _ = 2 * B := by ring
    have hC_union_sub : (⋃ k ∈ Finset.range (w + 1), C k) ⊆ {ω | t ≤ |S w ω|} := fun ω hω ↦ by
      simp only [C, A, Finset.mem_range, Nat.lt_succ_iff, mem_iUnion, mem_inter_iff,
        mem_ofPred] at hω ⊢
      rcases hω with ⟨k, _, ⟨h3t, _⟩, hdiff⟩
      have h := abs_sub_abs_le_abs_sub (S k ω) (S k ω - S w ω)
      rw [abs_sub_comm (S k ω) (S w ω), show S k ω - (S k ω - S w ω) = S w ω by ring] at h
      linarith [abs_nonneg (S w ω)]
    have hsum_C_le : ∑ k ∈ Finset.range (w + 1), P.real (C k) ≤ B := by
      have hdisj0 : Set.Pairwise (↑(Finset.range (w + 1)) : Set ℕ)
          (Function.onFun (AEDisjoint P) C) :=
        fun _ hi _ hj hne ↦ (hC_disj hi hj hne).aedisjoint
      rw [← measureReal_biUnion_finset₀ hdisj0 hC_null]
      exact (measureReal_mono hC_union_sub).trans (hB w le_rfl)
    have hsum_A_eq : P.real E = ∑ k ∈ Finset.range (w + 1), P.real (A k) := by
      have hdisj0 : Set.Pairwise (↑(Finset.range (w + 1)) : Set ℕ)
          (Function.onFun (AEDisjoint P) A) :=
        fun _ hi _ hj hne ↦ (hA_disj hi hj hne).aedisjoint
      rw [hE_eq, measureReal_biUnion_finset₀ hdisj0 hA_null]
    have hA_step : ∀ k ∈ Finset.range (w + 1),
        P.real (A k) ≤ P.real (C k) + P.real (A k) * (2 * B) := fun k hk ↦ by
      have hkw : k ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : A k ⊆ C k ∪ (A k ∩ D k) := fun ω hω ↦
        if hle : |S w ω - S k ω| ≤ 2 * t then Or.inl ⟨hω, hle⟩ else Or.inr ⟨hω, lt_of_not_ge hle⟩
      calc
        P.real (A k) ≤ P.real (C k ∪ (A k ∩ D k)) := measureReal_mono hsub
        _ ≤ P.real (C k) + P.real (A k ∩ D k) := measureReal_union_le _ _
        _ = P.real (C k) + P.real (A k) * P.real (D k) := by rw [hAD_eq k hkw]
        _ ≤ P.real (C k) + P.real (A k) * (2 * B) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hD_le k hkw) measureReal_nonneg) _
    have hE_bound : P.real E ≤ B + P.real E * (2 * B) := by
      calc
        P.real E = ∑ k ∈ Finset.range (w + 1), P.real (A k) := hsum_A_eq
        _ ≤ ∑ k ∈ Finset.range (w + 1), (P.real (C k) + P.real (A k) * (2 * B)) :=
          Finset.sum_le_sum hA_step
        _ = (∑ k ∈ Finset.range (w + 1), P.real (C k)) +
            (∑ k ∈ Finset.range (w + 1), P.real (A k)) * (2 * B) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ B + P.real E * (2 * B) := by rw [← hsum_A_eq]; linarith
    have hmul_le : P.real E * (1 / 3) ≤ B :=
      (mul_le_mul_of_nonneg_left (by linarith : (1 / 3 : ℝ) ≤ 1 - 2 * B) measureReal_nonneg).trans
        (by linarith)
    linarith

/-- **Nasrollah Etemadi's maximal inequality (`ℕ`-indexed sequence with upper bound `B`):** if
`Y : ℕ → Ω → ℝ` are mutually independent a.e. measurable real random variables on a probability
space `(Ω, P)` and `P.real {ω | t ≤ |∑ j ∈ Finset.range k, Y j ω|} ≤ B` for all `k ≤ w`, then
`P.real {ω | ∃ k ≤ w, 3 * t ≤ |∑ j ∈ Finset.range k, Y j ω|} ≤ 3 * B`. -/
theorem etemadi_maximal_inequality_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY : ∀ j, AEMeasurable (Y j) P) (w : ℕ) (t B : ℝ)
    (hB : ∀ k ≤ w, P.real {ω | t ≤ |∑ j ∈ Finset.range k, Y j ω|} ≤ B) :
    P.real {ω | ∃ k ≤ w, 3 * t ≤ |∑ j ∈ Finset.range k, Y j ω|} ≤ 3 * B := by
  have hsum_eq : ∀ (k : ℕ) (_ : k ≤ w) (ω : Ω),
      (∑ j : Fin w with j.val < k, Y j.val ω) = ∑ j ∈ Finset.range k, Y j ω := fun k hk ω ↦
    Finset.sum_bij (fun (j : Fin w) _ ↦ j.val)
      (fun _ hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
        exact hj)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
        by simp [Finset.mem_range.mp hm], rfl⟩)
      (fun _ _ ↦ rfl)
  have hind_fin : iIndepFun (fun j : Fin w ↦ Y j.val) P := hindep.precomp Fin.val_injective
  have hB' : ∀ k ≤ w, P.real {ω | t ≤ |∑ j : Fin w with j.val < k, Y j.val ω|} ≤ B :=
    fun k hk ↦ by
    have hset : {ω | t ≤ |∑ j : Fin w with j.val < k, Y j.val ω|} =
        {ω | t ≤ |∑ j ∈ Finset.range k, Y j ω|} := by
      ext ω; simp only [mem_ofPred, hsum_eq k hk ω]
    rw [hset]; exact hB k hk
  have hmain := etemadi_maximal_inequality_fin_of_le hind_fin (fun j ↦ hY j.val) t B hB'
  have hset_max : {ω | ∃ k ≤ w, 3 * t ≤ |∑ j ∈ Finset.range k, Y j ω|} =
      {ω | ∃ k ≤ w, 3 * t ≤ |∑ j : Fin w with j.val < k, Y j.val ω|} := by
    ext ω; simp only [mem_ofPred]
    exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hsum_eq k hk ω]
  rwa [hset_max]

/-- **Nasrollah Etemadi's maximal inequality:** for mutually independent a.e. measurable real
random variables `Y : ℕ → Ω → ℝ` on a probability space `(Ω, P)`,
`P.real {ω | ∃ k ≤ w, 3 * t ≤ |∑ j ∈ range k, Y j ω|} ≤ 3 * ⨆ k : Fin (w + 1), P.real ...`. -/
theorem etemadi_maximal_inequality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY : ∀ j, AEMeasurable (Y j) P) (w : ℕ) (t : ℝ) :
    P.real {ω | ∃ k ≤ w, 3 * t ≤ |∑ j ∈ Finset.range k, Y j ω|} ≤
      3 * ⨆ k : Fin (w + 1), P.real {ω | t ≤ |∑ j ∈ Finset.range k.val, Y j ω|} :=
  etemadi_maximal_inequality_of_le hindep hY w t _ fun k hk ↦
    le_ciSup
      (f := fun idx : Fin (w + 1) ↦ P.real {ω | t ≤ |∑ j ∈ Finset.range idx.val, Y j ω|})
      (Finite.bddAbove_range _) ⟨k, Nat.lt_succ_of_le hk⟩

/-- **Uniform maximal partial-sum concentration for an array of shifted geometric variables:** if
`G : Fin n → Fin w → Ω → ℕ` are mutually independent with `G i j ~ shiftedGeometricMeasure (p i)`
(`p i ≠ 0`) and `ε ∈ [0, 1]`, then the event
`{ω | ∃ i, ∃ k ≤ w, ε * w / p i ≤ |(∑ j < k, G i j ω) - k / p i|}` has probability at most
`6 * n * exp (-ε ^ 2 * w / 36)`. -/
theorem measureReal_exists_abs_sum_shiftedGeometric_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n w : ℕ} {G : Fin n → Fin w → Ω → ℕ}
    {p : Fin n → unitInterval} (hp : ∀ i, p i ≠ 0) (hindep : iIndepFun (Function.uncurry G) P)
    (hG : ∀ i j, HasLaw (G i j) (shiftedGeometricMeasure (p i)) P) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) :
    P.real {ω | ∃ (i : Fin n) (k : ℕ), k ≤ w ∧
      ε * (w : ℝ) / (p i : ℝ) ≤
        |(∑ j : Fin w with j.val < k, (G i j ω : ℝ)) - (k : ℝ) / (p i : ℝ)|} ≤
      6 * (n : ℝ) * Real.exp (-ε ^ 2 * (w : ℝ) / 36) := by
  by_cases hn : n = 0
  · subst hn
    have hempty : {ω : Ω | ∃ (i : Fin 0) (k : ℕ), k ≤ w ∧
        ε * (w : ℝ) / (p i : ℝ) ≤
          |(∑ j : Fin w with j.val < k, (G i j ω : ℝ)) - (k : ℝ) / (p i : ℝ)|} = ∅ := by
      ext ω; simp
    rw [hempty, measureReal_empty]; simp
  · have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    by_cases hwε : w = 0 ∨ ε = 0
    · have hexp_one : Real.exp (-ε ^ 2 * (w : ℝ) / 36) = 1 := by
        rcases hwε with rfl | rfl <;> simp
      rw [hexp_one, mul_one]; exact measureReal_le_one.trans (by linarith)
    · push Not at hwε
      rcases hwε with ⟨hw, hε_ne⟩
      have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)
      have hε_pos : 0 < ε := lt_of_le_of_ne hε.1 hε_ne.symm
      let B : ℝ := 2 * Real.exp (-ε ^ 2 * (w : ℝ) / 36)
      let E_i : Fin n → Set Ω := fun i ↦
        {ω | ∃ k ≤ w, ε * (w : ℝ) / (p i : ℝ) ≤
          |(∑ j : Fin w with j.val < k, (G i j ω : ℝ)) - (k : ℝ) / (p i : ℝ)|}
      have h_each : ∀ i : Fin n, P.real (E_i i) ≤ 3 * B := fun i ↦ by
        have hpi_pos : 0 < (p i : ℝ) := unitInterval_coe_pos (hp i)
        have hpi_ne : (p i : ℝ) ≠ 0 := ne_of_gt hpi_pos
        let t : ℝ := ε * (w : ℝ) / (3 * (p i : ℝ))
        have ht_pos : 0 < t := by positivity
        let φ : ℕ → ℝ := fun m ↦ (m : ℝ) - (p i : ℝ)⁻¹
        have hφ_meas : Measurable φ := by fun_prop
        let Y : Fin w → Ω → ℝ := fun j ω ↦ φ (G i j ω)
        have hind_Gi : iIndepFun (G i) P :=
          hindep.precomp (g := fun j : Fin w ↦ (i, j)) (Prod.mk_right_injective i)
        have hind_Y : iIndepFun Y P := hind_Gi.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
        have hY_meas : ∀ j : Fin w, AEMeasurable (Y j) P :=
          fun j ↦ hφ_meas.comp_aemeasurable (hG i j).aemeasurable
        have hcard_lt : ∀ k ≤ w, ({j : Fin w | j.val < k} : Finset (Fin w)).card = k :=
          fun k hk ↦ by
            have hbij : ({j : Fin w | j.val < k} : Finset (Fin w)).card = (Finset.range k).card :=
              Finset.card_bij (fun (j : Fin w) _ ↦ j.val)
                (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
                  by simp [Finset.mem_range.mp hm], rfl⟩)
            simpa using hbij
        have hsum_Y : ∀ k ≤ w, ∀ ω : Ω,
            (∑ j : Fin w with j.val < k, Y j ω) =
              (∑ j : Fin w with j.val < k, (G i j ω : ℝ)) - (k : ℝ) / (p i : ℝ) := fun k hk ω ↦ by
          simp only [Y, φ, Finset.sum_sub_distrib, Finset.sum_const, hcard_lt k hk, nsmul_eq_mul,
            div_eq_mul_inv]
        have hEi_eq : E_i i = {ω | ∃ k ≤ w, 3 * t ≤ |∑ j : Fin w with j.val < k, Y j ω|} := by
          ext ω; simp only [E_i, mem_ofPred]
          refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
          rw [hsum_Y k hk ω, show 3 * t = ε * (w : ℝ) / (p i : ℝ) by simp only [t]; field_simp]
        rw [hEi_eq]
        refine etemadi_maximal_inequality_fin_of_le hind_Y hY_meas t B fun k hk ↦ ?_
        by_cases hk0 : k = 0
        · subst hk0
          have hempty : {ω : Ω | t ≤ |∑ j : Fin w with j.val < 0, Y j ω|} = ∅ := by
            ext ω
            simp only [not_lt_zero, Finset.filter_false, Finset.sum_empty, abs_zero, mem_ofPred,
              mem_empty_iff_false, iff_false]
            linarith
          rw [hempty, measureReal_empty]; positivity
        · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          have hkw_real : (k : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hk
          let emb : Fin k → Fin w := fun m ↦ ⟨m.val, lt_of_lt_of_le m.isLt hk⟩
          have hemb_inj : Function.Injective emb :=
            fun _ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
          let Xk : Fin k → Ω → ℕ := fun m ↦ G i (emb m)
          have hind_Xk : iIndepFun Xk P := hind_Gi.precomp hemb_inj
          have hXk_law : ∀ m : Fin k, HasLaw (Xk m) (shiftedGeometricMeasure (p i)) P :=
            fun m ↦ hG i (emb m)
          have hsum_Xk : ∀ ω : Ω,
              (∑ j : Fin w with j.val < k, (G i j ω : ℝ)) = ∑ m : Fin k, (Xk m ω : ℝ) := fun ω ↦
            (Finset.sum_bij (fun (m : Fin k) _ ↦ emb m) (fun m _ ↦ by simp [emb, m.isLt])
              (fun _ _ _ _ h ↦ hemb_inj h)
              (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)).symm
          have hlow :=
            measureReal_sum_shiftedGeometric_sub_le_neg_le (hp i) hind_Xk hXk_law ht_pos
          have hhigh := measureReal_sum_shiftedGeometric_sub_ge_le (hp i) hind_Xk hXk_law ht_pos
          have hε2w : 0 ≤ ε ^ 2 * (w : ℝ) := mul_nonneg (sq_nonneg ε) hw_pos.le
          have hlow_exp : -t ^ 2 / (2 * ((k : ℝ) / (p i : ℝ) ^ 2)) ≤
              -ε ^ 2 * (w : ℝ) / 36 := by
            have hid : -t ^ 2 / (2 * ((k : ℝ) / (p i : ℝ) ^ 2)) =
                -(ε ^ 2 * (w : ℝ) ^ 2 / (18 * (k : ℝ))) := by
              simp only [t]; field_simp [hpi_ne, ne_of_gt hk_pos]; ring
            have hge : ε ^ 2 * (w : ℝ) / 36 ≤ ε ^ 2 * (w : ℝ) ^ 2 / (18 * (k : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hε2w]
            linarith
          have hhigh_exp :
              -(t / 4) * min (t / ((k : ℝ) / (p i : ℝ) ^ 2)) (p i : ℝ) ≤
                -ε ^ 2 * (w : ℝ) / 36 := by
            rcases le_total (t / ((k : ℝ) / (p i : ℝ) ^ 2)) (p i : ℝ) with hmin | hmin
            · rw [min_eq_left hmin]
              have hid : -(t / 4) * (t / ((k : ℝ) / (p i : ℝ) ^ 2)) =
                  -(ε ^ 2 * (w : ℝ) ^ 2 / (36 * (k : ℝ))) := by
                simp only [t]; field_simp [hpi_ne, ne_of_gt hk_pos]; ring
              have hge : ε ^ 2 * (w : ℝ) / 36 ≤ ε ^ 2 * (w : ℝ) ^ 2 / (36 * (k : ℝ)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hε2w]
              linarith
            · rw [min_eq_right hmin]
              have hid : -(t / 4) * (p i : ℝ) = -(ε * (w : ℝ) / 12) := by
                simp only [t]; field_simp [hpi_ne]; ring
              have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε.2]
              nlinarith
          have hsub_union : {ω : Ω | t ≤ |∑ j : Fin w with j.val < k, Y j ω|} ⊆
              {ω : Ω | (∑ m : Fin k, (Xk m ω : ℝ)) - (k : ℝ) / (p i : ℝ) ≤ -t} ∪
                {ω : Ω | t ≤ (∑ m : Fin k, (Xk m ω : ℝ)) - (k : ℝ) / (p i : ℝ)} := fun ω hω ↦ by
            simp only [mem_ofPred, mem_union, hsum_Y k hk ω, hsum_Xk ω, le_abs] at hω ⊢
            exact hω.elim Or.inr fun h2 ↦ Or.inl (by linarith)
          calc
            P.real {ω : Ω | t ≤ |∑ j : Fin w with j.val < k, Y j ω|} ≤
                P.real ({ω : Ω | (∑ m : Fin k, (Xk m ω : ℝ)) - (k : ℝ) / (p i : ℝ) ≤ -t} ∪
                  {ω : Ω | t ≤ (∑ m : Fin k, (Xk m ω : ℝ)) - (k : ℝ) / (p i : ℝ)}) :=
              measureReal_mono hsub_union
            _ ≤ P.real {ω : Ω | (∑ m : Fin k, (Xk m ω : ℝ)) - (k : ℝ) / (p i : ℝ) ≤ -t} +
                P.real {ω : Ω | t ≤ (∑ m : Fin k, (Xk m ω : ℝ)) - (k : ℝ) / (p i : ℝ)} :=
              measureReal_union_le _ _
            _ ≤ Real.exp (-t ^ 2 / (2 * ((k : ℝ) / (p i : ℝ) ^ 2))) +
                Real.exp (-(t / 4) * min (t / ((k : ℝ) / (p i : ℝ) ^ 2)) (p i : ℝ)) :=
              add_le_add hlow hhigh
            _ ≤ Real.exp (-ε ^ 2 * (w : ℝ) / 36) + Real.exp (-ε ^ 2 * (w : ℝ) / 36) :=
              add_le_add (Real.exp_le_exp.mpr hlow_exp) (Real.exp_le_exp.mpr hhigh_exp)
            _ = B := by simp only [B]; ring
      have hunion_eq :
          {ω | ∃ (i : Fin n) (k : ℕ), k ≤ w ∧
            ε * (w : ℝ) / (p i : ℝ) ≤
              |(∑ j : Fin w with j.val < k, (G i j ω : ℝ)) - (k : ℝ) / (p i : ℝ)|} =
            ⋃ i ∈ (Finset.univ : Finset (Fin n)), E_i i := by ext ω; simp [E_i]
      rw [hunion_eq]
      calc
        P.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), E_i i) ≤ ∑ i : Fin n, P.real (E_i i) :=
          measureReal_biUnion_finset_le Finset.univ E_i
        _ ≤ ∑ _i : Fin n, (3 * B) := Finset.sum_le_sum fun i _ ↦ h_each i
        _ = 6 * (n : ℝ) * Real.exp (-ε ^ 2 * (w : ℝ) / 36) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B]; ring

end EtemadiMaximal

end ProbabilityTheory
