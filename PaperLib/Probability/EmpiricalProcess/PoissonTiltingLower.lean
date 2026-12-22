module

public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Mode and Compound Poisson Tilting Lower Bounds

This module develops lower bounds for Poisson point masses and compound Poisson moderate
deviations via Cramér exponential tilting:

- **Poisson mode lower bound** (`ProbabilityTheory.poissonMeasure_self_ge_div_sqrt`): for
  `n ≥ 1`, `(poissonMeasure (n : ℝ≥0)).real {n} ≥ 1 / (8 * Real.sqrt n)`.
- **Compound Poisson moderate deviation lower bound**
  (`ProbabilityTheory.compoundPoissonMeasure_real_sub_ge_exp_lower`): for bounded jump laws under
  Cramér tilting and Chebyshev concentration of the tilted compound Poisson law,
  `(compoundPoissonMeasure r ν).real {s | (1 - ε) * √(2 r m₂ L) ≤ s - r m₁} ≥`
  `(1 / 2) * exp (-(1 - ε / 2) * L)`.

## Main declarations

- `ProbabilityTheory.poissonMeasure_self_ge_div_sqrt`
- `ProbabilityTheory.compoundPoissonMeasure_real_sub_ge_exp_lower`

## References

* Cheikh Tidiane Seck, Salha Mamane, *Strong uniform convergence rates of the linear wavelet
  estimator of a multivariate copula density*, arXiv:2303.05627 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Poisson mode lower bound -/

private theorem poissonMeasure_real_singleton_le_self (n : ℕ) :
    ∀ k : ℕ, (poissonMeasure (n : ℝ≥0)).real {k} ≤ (poissonMeasure (n : ℝ≥0)).real {n} := by
  have hratio (k : ℕ) :
      (poissonMeasure (n : ℝ≥0)).real {k + 1} =
        ((n : ℝ) / ((k : ℝ) + 1)) * (poissonMeasure (n : ℝ≥0)).real {k} := by
    simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ,
      NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
    field_simp
  have hmono_le : ∀ d k : ℕ, k + d ≤ n →
      (poissonMeasure (n : ℝ≥0)).real {k} ≤ (poissonMeasure (n : ℝ≥0)).real {k + d} := by
    intro d
    induction d with
    | zero => intro k _; simp
    | succ d ih =>
      intro k hkd
      have hk1 : k + d < n := by omega
      have hstep : (poissonMeasure (n : ℝ≥0)).real {k + d} ≤
          (poissonMeasure (n : ℝ≥0)).real {k + (d + 1)} := by
        rw [← Nat.add_assoc, hratio (k + d)]
        have hge1 : (1 : ℝ) ≤ (n : ℝ) / ((k + d : ℕ) + 1 : ℝ) :=
          (one_le_div (by positivity)).mpr (by exact_mod_cast hk1)
        simpa [Nat.cast_add] using mul_le_mul_of_nonneg_right hge1 measureReal_nonneg
      exact (ih k (by omega)).trans hstep
  have hmono_ge : ∀ d : ℕ,
      (poissonMeasure (n : ℝ≥0)).real {n + d} ≤ (poissonMeasure (n : ℝ≥0)).real {n} := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : (poissonMeasure (n : ℝ≥0)).real {n + (d + 1)} ≤
          (poissonMeasure (n : ℝ≥0)).real {n + d} := by
        rw [← Nat.add_assoc, hratio (n + d)]
        have hle1 : (n : ℝ) / ((n + d : ℕ) + 1 : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : n ≤ n + d + 1))
        simpa [Nat.cast_add] using mul_le_mul_of_nonneg_right hle1 measureReal_nonneg
      exact hstep.trans ih
  intro k
  rcases le_or_gt k n with hkn | hnk
  · simpa [Nat.add_sub_of_le hkn] using hmono_le (n - k) k (by omega)
  · simpa [Nat.add_sub_of_le hnk.le] using hmono_ge (k - n)

/-- **Poisson mode lower bound**: for every integer `n ≥ 1`, the Poisson law of rate `n` puts
mass at least `1 / (8 * √n)` on `{n}`. -/
theorem poissonMeasure_self_ge_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    1 / (8 * Real.sqrt (n : ℝ)) ≤ (poissonMeasure (n : ℝ≥0)).real {n} := by
  let μ : Measure ℕ := poissonMeasure (n : ℝ≥0)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let c : ℝ := 2 * Real.sqrt (n : ℝ)
  have hc_pos : 0 < c := by positivity
  have hmem2 : MemLp (Nat.cast : ℕ → ℝ) 2 μ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 <| by
      simpa [Real.rpow_two] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (n : ℝ≥0) 2
  have hcheb : μ {k : ℕ | c ≤ |(k : ℝ) - (n : ℝ)|} ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have h1 := meas_ge_le_variance_div_sq hmem2 hc_pos
    rw [TauCeti.Probability.integral_natCast_poissonMeasure,
      TauCeti.Probability.variance_natCast_poissonMeasure] at h1
    have hdiv : (n : ℝ) / c ^ 2 = 1 / 4 := by
      dsimp only [c]
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
      norm_num
    simpa [hdiv] using h1
  have hcheb_real : μ.real {k : ℕ | c ≤ |(k : ℝ) - (n : ℝ)|} ≤ 1 / 4 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hcheb
  let W : Set ℕ := {k : ℕ | |(k : ℝ) - (n : ℝ)| < c}
  have hW_ge : (3 / 4 : ℝ) ≤ μ.real W := by
    have h1 : μ.real W + μ.real Wᶜ = 1 := by
      rw [measureReal_add_measureReal_compl MeasurableSet.of_discrete]
      simp [measureReal_def]
    rw [show Wᶜ = {k : ℕ | c ≤ |(k : ℝ) - (n : ℝ)|} by ext k; simp [W, not_lt]] at h1
    linarith
  let M : ℕ := Nat.floor c
  have hM_le : (M : ℝ) ≤ c := Nat.floor_le hc_pos.le
  have hc_lt : c < (M : ℝ) + 1 := Nat.lt_floor_add_one c
  have hW_sub : W ⊆ (Finset.Icc (n - M) (n + M) : Set ℕ) := by
    intro k hk
    simp only [W, mem_ofPred_eq, abs_lt] at hk
    have hk1 : k ≤ n + M := Nat.lt_succ_iff.mp (by exact_mod_cast (by push_cast; linarith :
      (k : ℝ) < ((n + M + 1 : ℕ) : ℝ)))
    have hk2 : n ≤ k + M := Nat.lt_succ_iff.mp (by exact_mod_cast (by push_cast; linarith :
      (n : ℝ) < ((k + M + 1 : ℕ) : ℝ)))
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hW_le_sum : μ.real W ≤ ∑ k ∈ Finset.Icc (n - M) (n + M), μ.real {k} := by
    have h1 : μ.real W ≤ μ.real (Finset.Icc (n - M) (n + M) : Set ℕ) := measureReal_mono hW_sub
    have hset : (Finset.Icc (n - M) (n + M) : Set ℕ) =
        ⋃ k ∈ Finset.Icc (n - M) (n + M), ({k} : Set ℕ) := by ext k; simp
    have h2 : μ (Finset.Icc (n - M) (n + M) : Set ℕ) =
        ∑ k ∈ Finset.Icc (n - M) (n + M), μ {k} := by
      rw [hset, measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun _ _ => MeasurableSet.singleton _)]
    rw [measureReal_def, measureReal_def, h2,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)] at h1
    simpa [measureReal_def] using h1
  have hsum_le : ∑ k ∈ Finset.Icc (n - M) (n + M), μ.real {k} ≤
      ((Finset.Icc (n - M) (n + M)).card : ℝ) * μ.real {n} := by
    refine (Finset.sum_le_sum fun k _ => poissonMeasure_real_singleton_le_self n k).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, μ]
  have hcard_le : ((Finset.Icc (n - M) (n + M)).card : ℝ) ≤ 5 * Real.sqrt (n : ℝ) := by
    have hcard_nat : (Finset.Icc (n - M) (n + M)).card ≤ 2 * M + 1 := by
      rw [Nat.card_Icc]; omega
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn)
    calc ((Finset.Icc (n - M) (n + M)).card : ℝ)
      _ ≤ ((2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = 2 * (M : ℝ) + 1 := by push_cast; ring
      _ ≤ 4 * Real.sqrt (n : ℝ) + 1 := by dsimp [c] at hM_le; linarith
      _ ≤ 5 * Real.sqrt (n : ℝ) := by linarith
  have hmain : (3 / 4 : ℝ) ≤ 5 * Real.sqrt (n : ℝ) * μ.real {n} :=
    hW_ge.trans (hW_le_sum.trans
      (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le measureReal_nonneg)))
  have h1 : 1 / (8 * Real.sqrt (n : ℝ)) ≤ (3 / 4) / (5 * Real.sqrt (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact h1.trans ((div_le_iff₀ (by positivity)).2 (by linarith))

/-! ### Compound Poisson moderate deviation lower bound -/

private theorem memLp_id_of_ae_abs_le {ν : Measure ℝ} [IsFiniteMeasure ν] {B : ℝ}
    (hν : ∀ᵐ x ∂ν, |x| ≤ B) (p : ℝ≥0∞) : MemLp id p ν :=
  memLp_of_bounded (hν.mono fun _ hx => abs_le.mp hx) aestronglyMeasurable_id p

private theorem mul_exp_sub_one_ge {θ B x : ℝ} (hθ : 0 ≤ θ) (hx : |x| ≤ B) :
    θ * x ^ 2 * Real.exp (-(θ * B)) ≤ x * (Real.exp (θ * x) - 1) := by
  have hneg_le : -(θ * B) ≤ θ * x := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hθ]
  rcases le_or_gt 0 x with hx0 | hx0
  · have hexp_ge : θ * x ≤ Real.exp (θ * x) - 1 := by linarith [Real.add_one_le_exp (θ * x)]
    have hexp_le1 : Real.exp (-(θ * B)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [mul_nonneg hθ ((abs_nonneg x).trans hx)]
    have h1 : θ * x * Real.exp (-(θ * B)) ≤ θ * x :=
      mul_le_of_le_one_right (mul_nonneg hθ hx0) hexp_le1
    linarith [mul_le_mul_of_nonneg_left (h1.trans hexp_ge) hx0]
  · have hexp_neg : 1 - θ * x ≤ Real.exp (-(θ * x)) := by
      linarith [Real.add_one_le_exp (-(θ * x))]
    have hprod : (1 - θ * x) * Real.exp (θ * x) ≤ 1 := by
      calc (1 - θ * x) * Real.exp (θ * x)
        _ ≤ Real.exp (-(θ * x)) * Real.exp (θ * x) :=
            mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_mono : Real.exp (-(θ * B)) ≤ Real.exp (θ * x) := Real.exp_le_exp.mpr hneg_le
    have hnn : 0 ≤ -(θ * x) := by linarith [mul_nonneg hθ (neg_nonneg.mpr hx0.le)]
    have h1 := mul_le_mul_of_nonneg_left hexp_mono hnn
    rw [sub_mul, one_mul] at hprod
    have h2 : -(θ * x) * Real.exp (-(θ * B)) ≤ 1 - Real.exp (θ * x) := by linarith [h1, hprod]
    linarith [mul_le_mul_of_nonneg_left h2 (neg_nonneg.mpr hx0.le)]

private theorem one_sub_add_half_sq_ge_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  let h : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t, HasDerivAt h (-1 + t + Real.exp (-t)) t := by
    intro t
    have hd1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)
    have hd2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact (by ring : 0 - 1 + (2 : ℕ) * t ^ (2 - 1) / 2 - Real.exp (-t) * (-1) =
      -1 + t + Real.exp (-t)) ▸ (hd1.sub hd2)
  have hmono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have h0 : h 0 ≤ h y := hmono (by simp) (by simpa using hy) hy
  dsimp [h] at h0
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

private theorem one_add_mul_exp_neg_ge_one_sub_half_sq {z : ℝ} (hz : 0 ≤ z) :
    1 - z ^ 2 / 2 ≤ (1 + z) * Real.exp (-z) := by
  let k : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t) - 1 + t ^ 2 / 2
  have hderiv : ∀ t, HasDerivAt k (t * (1 - Real.exp (-t))) t := by
    intro t
    have ha := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    have hb := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hd1 := (ha.mul hb).sub (hasDerivAt_const t (1 : ℝ))
    have hd2 := (hasDerivAt_pow 2 t).div_const 2
    exact (by simp; ring :
      ((0 + 1) * Real.exp (-t) + (1 + t) * (Real.exp (-t) * (-1)) - 0) +
        (2 : ℕ) * t ^ (2 - 1) / 2 = t * (1 - Real.exp (-t))) ▸ (hd1.add hd2)
  have hmono : MonotoneOn k (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have hexp : Real.exp (-t) ≤ 1 := by
          rw [Real.exp_le_one_iff]; linarith [show 0 ≤ t from interior_subset ht]
        exact mul_nonneg (interior_subset ht) (by linarith))
  have h0 : k 0 ≤ k z := hmono (by simp) (by simpa using hz) hz
  dsimp [k] at h0
  simp only [add_zero, neg_zero, Real.exp_zero, mul_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h0
  linarith

private theorem exp_sub_one_sub_mul_exp_ge {θ B x : ℝ} (hθ : 0 ≤ θ) (hx : |x| ≤ B) :
    -(1 / 2 : ℝ) * θ ^ 2 * x ^ 2 * Real.exp (θ * B) ≤
      Real.exp (θ * x) - 1 - θ * x * Real.exp (θ * x) := by
  have hexp_ge1 : 1 ≤ Real.exp (θ * B) :=
    Real.one_le_exp (mul_nonneg hθ ((abs_nonneg x).trans hx))
  rcases le_or_gt 0 x with hx0 | hx0
  · have h1 := one_sub_add_half_sq_ge_exp_neg (mul_nonneg hθ hx0)
    have h2 : (Real.exp (-(θ * x))) * Real.exp (θ * x) ≤
        (1 - θ * x + (θ * x) ^ 2 / 2) * Real.exp (θ * x) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    have h3 : Real.exp (θ * x) ≤ Real.exp (θ * B) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hθ)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (θ * x) ^ 2 / 2)
    have h2' : 1 ≤ Real.exp (θ * x) - θ * x * Real.exp (θ * x) +
        (θ * x) ^ 2 / 2 * Real.exp (θ * x) := by
      linarith [h2, show (1 - θ * x + (θ * x) ^ 2 / 2) * Real.exp (θ * x) =
        Real.exp (θ * x) - θ * x * Real.exp (θ * x) + (θ * x) ^ 2 / 2 * Real.exp (θ * x) by ring]
    have h5 : (θ * x) ^ 2 / 2 * Real.exp (θ * B) =
        (1 / 2 : ℝ) * θ ^ 2 * x ^ 2 * Real.exp (θ * B) := by ring
    linarith
  · have hz : 0 ≤ -(θ * x) := by linarith [mul_nonneg hθ (neg_nonneg.mpr hx0.le)]
    have h1 := one_add_mul_exp_neg_ge_one_sub_half_sq hz
    have h2 : (-(θ * x)) ^ 2 / 2 ≤ (-(θ * x)) ^ 2 / 2 * Real.exp (θ * B) :=
      le_mul_of_one_le_right (by positivity) hexp_ge1
    have hEq1 : (1 + -(θ * x)) * Real.exp (-(-(θ * x))) =
        Real.exp (θ * x) - θ * x * Real.exp (θ * x) := by
      rw [neg_neg, add_mul, one_mul, neg_mul]
      ring
    have hEq2 : (-(θ * x)) ^ 2 / 2 * Real.exp (θ * B) =
        (1 / 2 : ℝ) * θ ^ 2 * x ^ 2 * Real.exp (θ * B) := by ring
    rw [hEq1] at h1
    rw [hEq2] at h2
    linarith

private theorem exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hexp : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hmul : 1 ≤ (1 + 2 * u) * (1 - u) := by
    have hsq : 0 ≤ u * (1 - 2 * u) := mul_nonneg hu0 (by linarith)
    linarith
  exact hexp.trans ((inv_le_iff_one_le_mul₀ hpos).mpr hmul)

private theorem integral_exp_mul_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (θ : ℝ) (hM_int : Integrable (fun x => Real.exp (θ * x)) ν) :
    0 < ∫ x, Real.exp (θ * x) ∂ν := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => (Real.exp_pos _).le) fun hzero => ?_
  obtain ⟨x, hx⟩ :=
    ((integral_eq_zero_iff_of_nonneg (fun _ => (Real.exp_pos _).le) hM_int).mp hzero.symm).exists
  exact (Real.exp_pos _).ne' hx

private theorem isProbabilityMeasure_tilt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (θ : ℝ) (hM_int : Integrable (fun x => Real.exp (θ * x)) ν) :
    let M := ∫ x, Real.exp (θ * x) ∂ν
    IsProbabilityMeasure
      (ν.withDensity (fun x => ENNReal.ofReal (M⁻¹ * Real.exp (θ * x)))) := by
  intro M
  have hM_pos : 0 < M := integral_exp_mul_pos ν θ hM_int
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (hM_int.const_mul M⁻¹)
    (Filter.Eventually.of_forall fun _ =>
      mul_nonneg (inv_nonneg.mpr hM_pos.le) (Real.exp_pos _).le)]
  rw [integral_const_mul, inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]

private theorem lintegral_convolutionPower_tilt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (θ M : ℝ) (hM_pos : 0 < M) :
    let ν_tilt := ν.withDensity (fun x => ENNReal.ofReal (M⁻¹ * Real.exp (θ * x)))
    ∀ (n : ℕ) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ x, f x ∂(ν_tilt.convolutionPower n) =
        ENNReal.ofReal (M⁻¹ ^ n) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) * f x ∂(ν.convolutionPower n) := by
  intro ν_tilt n
  have hM_inv_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr hM_pos.le
  have hw_meas :
      Measurable (fun x : ℝ => ENNReal.ofReal (M⁻¹ * Real.exp (θ * x))) := by fun_prop
  have h_tilt_lintegral : ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      ∫⁻ y, g y ∂ν_tilt =
        ENNReal.ofReal M⁻¹ * ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) * g y ∂ν := by
    intro g hg
    dsimp [ν_tilt]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable hg.aemeasurable]
    simp_rw [Pi.mul_apply, ENNReal.ofReal_mul hM_inv_nn, mul_assoc]
    rw [lintegral_const_mul _ (by fun_prop)]
  induction n with
  | zero => intro f hf; simp [Measure.convolutionPower_zero]
  | succ n ih =>
    intro f hf
    rw [Measure.lintegral_convolutionPower_succ _ n f hf]
    have hprod_meas :
        Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (θ * p.2)) * f (p.1 + p.2)) :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_snd))).mul (hf.comp measurable_add)
    have hg_meas :
        Measurable (fun x : ℝ => ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) * f (x + y) ∂ν) :=
      hprod_meas.lintegral_prod_right'
    have hstep1 :
        ∫⁻ x, ∫⁻ y, f (x + y) ∂ν_tilt ∂(ν_tilt.convolutionPower n) =
          ENNReal.ofReal M⁻¹ *
            ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) * f (x + y) ∂ν
              ∂(ν_tilt.convolutionPower n) := by
      have hcongr :
          (fun x : ℝ => ∫⁻ y, f (x + y) ∂ν_tilt) =
            fun x =>
              ENNReal.ofReal M⁻¹ * ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) * f (x + y) ∂ν := by
        funext x
        exact h_tilt_lintegral (fun y => f (x + y)) (hf.comp (measurable_const.add measurable_id))
      rw [hcongr, lintegral_const_mul _ hg_meas]
    rw [hstep1, ih _ hg_meas, ← mul_assoc, ← ENNReal.ofReal_mul hM_inv_nn, ← pow_succ']
    congr 1
    rw [Measure.lintegral_convolutionPower_succ _ n _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]

private theorem lintegral_compoundPoissonMeasure_tilt (r : ℝ≥0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (θ M : ℝ) (hM_pos : 0 < M) :
    let ν_tilt := ν.withDensity (fun x => ENNReal.ofReal (M⁻¹ * Real.exp (θ * x)))
    ∀ (h : ℝ → ℝ≥0∞), Measurable h →
      ∫⁻ s, ENNReal.ofReal (Real.exp ((r : ℝ) * (M - 1) - θ * s)) * h s
          ∂(TauCeti.Probability.compoundPoissonMeasure (r * M.toNNReal) ν_tilt) =
        ∫⁻ s, h s ∂(TauCeti.Probability.compoundPoissonMeasure r ν) := by
  intro ν_tilt h hh
  let r' : ℝ≥0 := r * M.toNNReal
  have hr' : (r' : ℝ) = (r : ℝ) * M := by simp [r', Real.coe_toNNReal M hM_pos.le]
  rw [TauCeti.Probability.lintegral_compoundPoissonMeasure,
    TauCeti.Probability.lintegral_compoundPoissonMeasure]
  have hinner (n : ℕ) :
      ∫⁻ s, ENNReal.ofReal (Real.exp ((r : ℝ) * (M - 1) - θ * s)) * h s
          ∂(ν_tilt.convolutionPower n) =
        ENNReal.ofReal (Real.exp ((r : ℝ) * (M - 1))) * ENNReal.ofReal (M⁻¹ ^ n) *
          ∫⁻ s, h s ∂(ν.convolutionPower n) := by
    have heq :
        (fun s : ℝ => ENNReal.ofReal (Real.exp ((r : ℝ) * (M - 1) - θ * s)) * h s) =
          fun s => ENNReal.ofReal (Real.exp ((r : ℝ) * (M - 1))) *
            (ENNReal.ofReal (Real.exp (-θ * s)) * h s) := by
      funext s
      rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      simp [neg_mul]
    rw [heq, lintegral_const_mul _ (by fun_prop)]
    have ht := lintegral_convolutionPower_tilt ν θ M hM_pos n
      (fun s => ENNReal.ofReal (Real.exp (-θ * s)) * h s) (by fun_prop)
    have hcancel :
        (fun s : ℝ => ENNReal.ofReal (Real.exp (θ * s)) *
          (ENNReal.ofReal (Real.exp (-θ * s)) * h s)) = h := by
      funext s
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    rw [ht, hcancel, ← mul_assoc]
  simp_rw [hinner]
  rw [poissonMeasure, lintegral_sum_measure, poissonMeasure, lintegral_sum_measure]
  congr 1; funext n
  rw [lintegral_smul_measure, lintegral_dirac, lintegral_smul_measure, lintegral_dirac]
  simp only [smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hr', mul_pow]
  calc Real.exp (-((r : ℝ) * M)) * ((r : ℝ) ^ n * M ^ n) / (n.factorial : ℝ) *
        Real.exp ((r : ℝ) * (M - 1)) * (M⁻¹) ^ n
    _ = (Real.exp (-((r : ℝ) * M)) * Real.exp ((r : ℝ) * (M - 1))) *
          ((r : ℝ) ^ n * (M ^ n * (M⁻¹) ^ n)) / (n.factorial : ℝ) := by ring
    _ = Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) := by
        rw [← Real.exp_add, ← mul_pow, mul_inv_cancel₀ hM_pos.ne', one_pow, mul_one]; ring_nf

/-- **Compound Poisson moderate deviation lower bound** via Cramér exponential tilting and
Chebyshev concentration of the tilted compound Poisson law. -/
theorem compoundPoissonMeasure_real_sub_ge_exp_lower
    {r : ℝ≥0} (hr : 0 < r) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 < B) (hν_bdd : ∀ᵐ x ∂ν, |x| ≤ B)
    (hm₂ : 0 < ∫ x, x ^ 2 ∂ν)
    {L ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hL : 0 < L)
    (hL_big : 200 / ε ^ 2 ≤ L)
    (hθB : (1 - ε / 2) * Real.sqrt (2 * L / ((r : ℝ) * ∫ x, x ^ 2 ∂ν)) * B ≤ ε / 20) :
    (1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L) ≤
      (TauCeti.Probability.compoundPoissonMeasure r ν).real
        {s : ℝ | (1 - ε) * Real.sqrt (2 * (r : ℝ) * (∫ x, x ^ 2 ∂ν) * L) ≤
          s - (r : ℝ) * ∫ x, x ∂ν} := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  let m₁ : ℝ := ∫ x, x ∂ν
  let m₂ : ℝ := ∫ x, x ^ 2 ∂ν
  have hm₂_pos : 0 < m₂ := hm₂
  let S : ℝ := Real.sqrt (2 * (r : ℝ) * m₂ * L)
  let θ : ℝ := (1 - ε / 2) * Real.sqrt (2 * L / ((r : ℝ) * m₂))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hθ_pos : 0 < θ := mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
  have hν_mem2 : MemLp id 2 ν := memLp_id_of_ae_abs_le hν_bdd 2
  have hν_int : Integrable id ν := hν_mem2.integrable one_le_two
  have hν_sq_int : Integrable (fun x : ℝ => x ^ 2) ν :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1 hν_mem2
  have hM_int : Integrable (fun x => Real.exp (θ * x)) ν := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Real.exp (θ * B)) ?_
    filter_upwards [hν_bdd] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hθ_pos.le)
  let M : ℝ := ∫ x, Real.exp (θ * x) ∂ν
  have hM_pos : 0 < M := integral_exp_mul_pos ν θ hM_int
  let ν_tilt : Measure ℝ := ν.withDensity (fun x => ENNReal.ofReal (M⁻¹ * Real.exp (θ * x)))
  have : IsProbabilityMeasure ν_tilt := isProbabilityMeasure_tilt ν θ hM_int
  let r' : ℝ≥0 := r * M.toNNReal
  have hr'_eq : (r' : ℝ) = (r : ℝ) * M := by simp [r', Real.coe_toNNReal M hM_pos.le]
  let Q : Measure ℝ := TauCeti.Probability.compoundPoissonMeasure r' ν_tilt
  have hν_tilt_bdd : ∀ᵐ x ∂ν_tilt, |x| ≤ B :=
    (ae_withDensity_iff (by fun_prop)).2 (hν_bdd.mono fun _ hx _ => hx)
  have hν_tilt_mem2 : MemLp id 2 ν_tilt := memLp_id_of_ae_abs_le hν_tilt_bdd 2
  have hQ_mem2 : MemLp id 2 Q :=
    TauCeti.Probability.memLp_two_id_compoundPoissonMeasure hν_tilt_mem2 r'
  have hint_tilt (f : ℝ → ℝ) :
      ∫ x, f x ∂ν_tilt = M⁻¹ * ∫ x, f x * Real.exp (θ * x) ∂ν := by
    dsimp only [ν_tilt]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    congr 1; ext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
    ring
  let μ_tilt : ℝ := ∫ s, s ∂Q
  have hμ_tilt_eq : μ_tilt = (r : ℝ) * ∫ x, x * Real.exp (θ * x) ∂ν := by
    have h1 : μ_tilt = (r' : ℝ) * ∫ x, x ∂ν_tilt := by
      simp [μ_tilt, Q, smul_eq_mul]
    rw [h1, hint_tilt (fun x => x), hr'_eq, ← mul_assoc, mul_assoc (r : ℝ) M M⁻¹,
      mul_inv_cancel₀ hM_pos.ne', mul_one]
  have hvar_tilt_le : variance id Q ≤ Real.exp (θ * B) * (r : ℝ) * m₂ := by
    have h1 : variance id Q = (r' : ℝ) * ∫ x, x ^ 2 ∂ν_tilt :=
      TauCeti.Probability.variance_id_compoundPoissonMeasure r'
    have hint_sq_exp : Integrable (fun x : ℝ => x ^ 2 * Real.exp (θ * x)) ν := by
      refine (hν_sq_int.const_mul (Real.exp (θ * B))).mono' (by fun_prop) ?_
      filter_upwards [hν_bdd] with x hx
      rw [Real.norm_of_nonneg (by positivity), mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hθ_pos.le)) (sq_nonneg x)
    have h3 : ∫ x, x ^ 2 * Real.exp (θ * x) ∂ν ≤ Real.exp (θ * B) * m₂ := by
      rw [← integral_const_mul]
      refine integral_mono_ae hint_sq_exp (hν_sq_int.const_mul (Real.exp (θ * B))) ?_
      filter_upwards [hν_bdd] with x hx
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hθ_pos.le)) (sq_nonneg x)
    rw [h1, hint_tilt (fun x => x ^ 2), hr'_eq, ← mul_assoc, mul_assoc (r : ℝ) M M⁻¹,
      mul_inv_cancel₀ hM_pos.ne', mul_one]
    exact (mul_le_mul_of_nonneg_left h3 hr_pos.le).trans_eq (by ring)
  have hxexp_int : Integrable (fun x : ℝ => x * Real.exp (θ * x)) ν := by
    refine (hν_int.norm.const_mul (Real.exp (θ * B))).mono' (by fun_prop) ?_
    filter_upwards [hν_bdd] with x hx
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hθ_pos.le))
      (norm_nonneg x)
  have hθB_le : θ * B ≤ ε / 20 := hθB
  have hexp_θB_le : Real.exp (θ * B) ≤ 1 + ε / 10 := by
    linarith [exp_le_one_add_two_mul (mul_nonneg hθ_pos.le hB.le) (by linarith : θ * B ≤ 1 / 2)]
  have hexp_neg_θB_ge : 1 - ε / 20 ≤ Real.exp (-(θ * B)) := by
    linarith [Real.add_one_le_exp (-(θ * B))]
  have hm₂r : 0 < (r : ℝ) * m₂ := mul_pos hr_pos hm₂_pos
  have hrθm₂ : (r : ℝ) * θ * m₂ = (1 - ε / 2) * S := by
    dsimp only [θ, S]
    have hmul : (r : ℝ) * m₂ * Real.sqrt (2 * L / ((r : ℝ) * m₂)) =
        Real.sqrt (2 * (r : ℝ) * m₂ * L) := by
      calc (r : ℝ) * m₂ * Real.sqrt (2 * L / ((r : ℝ) * m₂))
        _ = Real.sqrt (((r : ℝ) * m₂) ^ 2) * Real.sqrt (2 * L / ((r : ℝ) * m₂)) := by
            rw [Real.sqrt_sq hm₂r.le]
        _ = Real.sqrt (((r : ℝ) * m₂) ^ 2 * (2 * L / ((r : ℝ) * m₂))) := by
            rw [← Real.sqrt_mul (sq_nonneg _)]
        _ = Real.sqrt (2 * (r : ℝ) * m₂ * L) := by congr 1; field_simp [hr_pos.ne', hm₂_pos.ne']
    calc (r : ℝ) * ((1 - ε / 2) * Real.sqrt (2 * L / ((r : ℝ) * m₂))) * m₂
      _ = (1 - ε / 2) * ((r : ℝ) * m₂ * Real.sqrt (2 * L / ((r : ℝ) * m₂))) := by ring
      _ = (1 - ε / 2) * Real.sqrt (2 * (r : ℝ) * m₂ * L) := by rw [hmul]
  have hμ_diff_ge : (1 - ε / 2) * Real.exp (-(θ * B)) * S ≤ μ_tilt - (r : ℝ) * m₁ := by
    have hν_id' : Integrable (fun x : ℝ => x) ν := hν_int
    have hint_diff : Integrable (fun x : ℝ => x * (Real.exp (θ * x) - 1)) ν := by
      rw [show (fun x : ℝ => x * (Real.exp (θ * x) - 1)) = fun x => x * Real.exp (θ * x) - x by
        ext x; ring]
      exact hxexp_int.sub hν_id'
    have h1 : μ_tilt - (r : ℝ) * m₁ = (r : ℝ) * ∫ x, x * (Real.exp (θ * x) - 1) ∂ν := by
      rw [hμ_tilt_eq]; dsimp only [m₁]; rw [← mul_sub, ← integral_sub hxexp_int hν_id']
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have h2 : θ * Real.exp (-(θ * B)) * m₂ ≤ ∫ x, x * (Real.exp (θ * x) - 1) ∂ν := by
      have hleft : θ * Real.exp (-(θ * B)) * m₂ =
          ∫ x, θ * x ^ 2 * Real.exp (-(θ * B)) ∂ν := by
        dsimp only [m₂]; rw [← integral_const_mul]; congr 1; ext x; ring
      rw [hleft]
      exact integral_mono_ae ((hν_sq_int.const_mul θ).mul_const _) hint_diff
        (hν_bdd.mono fun x hx => mul_exp_sub_one_ge hθ_pos.le hx)
    rw [h1, show (1 - ε / 2) * Real.exp (-(θ * B)) * S =
      Real.exp (-(θ * B)) * ((1 - ε / 2) * S) by ring, ← hrθm₂]
    calc Real.exp (-(θ * B)) * ((r : ℝ) * θ * m₂)
      _ = (r : ℝ) * (θ * Real.exp (-(θ * B)) * m₂) := by ring
      _ ≤ (r : ℝ) * ∫ x, x * (Real.exp (θ * x) - 1) ∂ν := mul_le_mul_of_nonneg_left h2 hr_pos.le
  have hexp_tilt_diff_ge :
      -(1 - ε / 2) ^ 2 * Real.exp (θ * B) * L ≤ (r : ℝ) * (M - 1) - θ * μ_tilt := by
    have hint1 : Integrable (fun x : ℝ => Real.exp (θ * x) - 1) ν :=
      hM_int.sub (integrable_const 1)
    have hint2 : Integrable (fun x : ℝ => θ * x * Real.exp (θ * x)) ν := by
      simpa [mul_assoc] using hxexp_int.const_mul θ
    have h1 : (r : ℝ) * (M - 1) - θ * μ_tilt =
        (r : ℝ) * ∫ x, (Real.exp (θ * x) - 1 - θ * x * Real.exp (θ * x)) ∂ν := by
      rw [hμ_tilt_eq]
      have hM1 : M - 1 = ∫ x, (Real.exp (θ * x) - 1) ∂ν := by
        dsimp only [M]
        rw [integral_sub hM_int (integrable_const 1), integral_const, smul_eq_mul]
        simp [measureReal_def]
      have hconst : ∫ x, θ * x * Real.exp (θ * x) ∂ν = θ * ∫ x, x * Real.exp (θ * x) ∂ν := by
        simpa [mul_assoc] using integral_const_mul θ (fun x => x * Real.exp (θ * x))
      rw [hM1, integral_sub hint1 hint2, hconst]; ring
    have h2 : -(1 / 2 : ℝ) * θ ^ 2 * Real.exp (θ * B) * m₂ ≤
        ∫ x, (Real.exp (θ * x) - 1 - θ * x * Real.exp (θ * x)) ∂ν := by
      have hleft : -(1 / 2 : ℝ) * θ ^ 2 * Real.exp (θ * B) * m₂ =
          ∫ x, -(1 / 2 : ℝ) * θ ^ 2 * x ^ 2 * Real.exp (θ * B) ∂ν := by
        dsimp only [m₂]; rw [← integral_const_mul]; congr 1; ext x; ring
      rw [hleft]
      exact integral_mono_ae
        ((hν_sq_int.const_mul (-(1 / 2 : ℝ) * θ ^ 2)).mul_const (Real.exp (θ * B)))
        (hint1.sub hint2) (hν_bdd.mono fun x hx => exp_sub_one_sub_mul_exp_ge hθ_pos.le hx)
    have hθsq : (1 / 2 : ℝ) * (r : ℝ) * θ ^ 2 * m₂ = (1 - ε / 2) ^ 2 * L := by
      dsimp only [θ]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hL.le) hm₂r.le)]
      field_simp [hr_pos.ne', hm₂_pos.ne']
    rw [h1, show -(1 - ε / 2) ^ 2 * Real.exp (θ * B) * L =
      -((1 - ε / 2) ^ 2 * L) * Real.exp (θ * B) by ring, ← hθsq]
    calc -((1 / 2 : ℝ) * (r : ℝ) * θ ^ 2 * m₂) * Real.exp (θ * B)
      _ = (r : ℝ) * (-(1 / 2 : ℝ) * θ ^ 2 * Real.exp (θ * B) * m₂) := by ring
      _ ≤ (r : ℝ) * ∫ x, (Real.exp (θ * x) - 1 - θ * x * Real.exp (θ * x)) ∂ν :=
          mul_le_mul_of_nonneg_left h2 hr_pos.le
  let Δ : ℝ := (ε / 10) * S
  have hΔ_pos : 0 < Δ := by positivity
  let E : Set ℝ := {s : ℝ | (1 - ε) * S ≤ s - (r : ℝ) * m₁}
  let I : Set ℝ := {s : ℝ | |s - μ_tilt| < Δ}
  have hI_meas : MeasurableSet I := measurableSet_lt (by fun_prop) measurable_const
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  have hIE : I ⊆ E := by
    intro s hs
    simp only [I, E, mem_ofPred_eq, abs_lt] at hs ⊢
    have hcoeff : 1 - ε ≤ (1 - ε / 2) * (1 - ε / 20) - ε / 10 := by
      have hpos : 0 ≤ 7 / 20 * ε + 1 / 40 * ε ^ 2 := by positivity
      linarith
    have h1 : (1 - ε) * S ≤ (1 - ε / 2) * S * (1 - ε / 20) - Δ :=
      (mul_le_mul_of_nonneg_right hcoeff hS_pos.le).trans_eq (by dsimp [Δ]; ring)
    have h2 : (1 - ε / 2) * S * (1 - ε / 20) ≤ (1 - ε / 2) * S * Real.exp (-(θ * B)) :=
      mul_le_mul_of_nonneg_left hexp_neg_θB_ge (mul_nonneg (by linarith) hS_pos.le)
    have hμ' : (1 - ε / 2) * S * Real.exp (-(θ * B)) ≤ μ_tilt - (r : ℝ) * m₁ := by
      linarith [hμ_diff_ge, show (1 - ε / 2) * S * Real.exp (-(θ * B)) =
        (1 - ε / 2) * Real.exp (-(θ * B)) * S by ring]
    linarith
  have hθΔ : θ * Δ = 2 * (1 - ε / 2) * (ε / 10) * L := by
    dsimp only [θ, Δ, S]
    calc (1 - ε / 2) * Real.sqrt (2 * L / ((r : ℝ) * m₂)) *
          ((ε / 10) * Real.sqrt (2 * (r : ℝ) * m₂ * L))
      _ = (1 - ε / 2) * (ε / 10) *
            (Real.sqrt (2 * L / ((r : ℝ) * m₂)) * Real.sqrt (2 * (r : ℝ) * m₂ * L)) := by ring
      _ = (1 - ε / 2) * (ε / 10) *
            Real.sqrt (2 * L / ((r : ℝ) * m₂) * (2 * (r : ℝ) * m₂ * L)) := by
          rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (by norm_num) hL.le) hm₂r.le)]
      _ = (1 - ε / 2) * (ε / 10) * Real.sqrt ((2 * L) ^ 2) := by
          congr 2; field_simp [hr_pos.ne', hm₂_pos.ne']
      _ = 2 * (1 - ε / 2) * (ε / 10) * L := by rw [Real.sqrt_sq (by positivity)]; ring
  have hexp_on_I : ∀ s ∈ I,
      Real.exp (-(1 - ε / 2) * L) ≤ Real.exp ((r : ℝ) * (M - 1) - θ * s) := by
    intro s hs
    simp only [I, mem_ofPred_eq, abs_lt] at hs
    refine Real.exp_le_exp.mpr ?_
    have hs_ub : θ * s ≤ θ * (μ_tilt + Δ) := mul_le_mul_of_nonneg_left (by linarith) hθ_pos.le
    have h1 : (1 - ε / 2) ^ 2 * Real.exp (θ * B) ≤ (1 - ε / 2) ^ 2 * (1 + ε / 10) :=
      mul_le_mul_of_nonneg_left hexp_θB_le (sq_nonneg _)
    have hcoeff :
        (1 - ε / 2) ^ 2 * Real.exp (θ * B) + 2 * (1 - ε / 2) * (ε / 10) ≤ 1 - ε / 2 := by
      have hpos : 0 ≤ (1 - ε / 2) * (ε / 5 + ε ^ 2 / 20) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have hL_ineq : -(1 - ε / 2) * L ≤
        -((1 - ε / 2) ^ 2 * Real.exp (θ * B) + 2 * (1 - ε / 2) * (ε / 10)) * L :=
      mul_le_mul_of_nonneg_right (neg_le_neg hcoeff) hL.le
    linarith
  have hQ_I_ge : (1 / 2 : ℝ) ≤ Q.real I := by
    have hcheb : Q {s : ℝ | Δ ≤ |s - μ_tilt|} ≤ ENNReal.ofReal (variance id Q / Δ ^ 2) := by
      simpa [μ_tilt] using meas_ge_le_variance_div_sq hQ_mem2 hΔ_pos
    have hdiv_le : variance id Q / Δ ^ 2 ≤ 1 / 2 := by
      have hnum : variance id Q ≤ 2 * (r : ℝ) * m₂ :=
        hvar_tilt_le.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hr_pos.le) hm₂_pos.le)
      have hden : Δ ^ 2 = (ε ^ 2 / 50) * (r : ℝ) * m₂ * L := by
        dsimp only [Δ, S]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [div_le_iff₀ (by positivity : 0 < Δ ^ 2), hden]
      have h200 : 200 ≤ ε ^ 2 * L := by linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hL_big]
      have hmid : (1 / 2 : ℝ) * ((200 / 50 : ℝ) * (r : ℝ) * m₂) ≤
          (1 / 2 : ℝ) * ((ε ^ 2 / 50) * (r : ℝ) * m₂ * L) := by
        have hstep : 200 / 50 ≤ (ε ^ 2 * L) / 50 := div_le_div_of_nonneg_right h200 (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right hstep (mul_nonneg hr_pos.le hm₂_pos.le)
        linarith
      linarith
    have hcheb_real : Q.real {s : ℝ | Δ ≤ |s - μ_tilt|} ≤ 1 / 2 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb).trans hdiv_le
    have hadd : Q.real I + Q.real Iᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hI_meas]; simp [measureReal_def]
    rw [show Iᶜ = {s : ℝ | Δ ≤ |s - μ_tilt|} by ext s; simp [I, not_lt]] at hadd
    linarith
  have htilt_eq := lintegral_compoundPoissonMeasure_tilt r ν θ M hM_pos
    (E.indicator (1 : ℝ → ℝ≥0∞)) (measurable_one.indicator hE_meas)
  have hmeas_lhs :
      ∫⁻ s, ENNReal.ofReal (Real.exp ((r : ℝ) * (M - 1) - θ * s)) * E.indicator 1 s ∂Q =
        ∫⁻ s in E, ENNReal.ofReal (Real.exp ((r : ℝ) * (M - 1) - θ * s)) ∂Q := by
    rw [← lintegral_indicator hE_meas]; congr 1; ext s; by_cases hs : s ∈ E <;> simp [hs]
  have henn_ge :
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L)) ≤
        TauCeti.Probability.compoundPoissonMeasure r ν E := by
    calc ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L))
      _ = ENNReal.ofReal (Real.exp (-(1 - ε / 2) * L)) * ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [mul_comm (1 / 2 : ℝ), ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal (Real.exp (-(1 - ε / 2) * L)) * Q I := by
          gcongr
          rw [← ENNReal.ofReal_toReal (measure_ne_top Q I)]
          exact ENNReal.ofReal_le_ofReal hQ_I_ge
      _ = ∫⁻ _s in I, ENNReal.ofReal (Real.exp (-(1 - ε / 2) * L)) ∂Q := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ s in I, ENNReal.ofReal (Real.exp ((r : ℝ) * (M - 1) - θ * s)) ∂Q :=
          setLIntegral_mono' hI_meas fun s hs => ENNReal.ofReal_le_ofReal (hexp_on_I s hs)
      _ ≤ ∫⁻ s in E, ENNReal.ofReal (Real.exp ((r : ℝ) * (M - 1) - θ * s)) ∂Q :=
          lintegral_mono_set hIE
      _ = TauCeti.Probability.compoundPoissonMeasure r ν E := by
          rw [← hmeas_lhs, htilt_eq, lintegral_indicator_one hE_meas]
  calc (1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L)
    _ = (ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L))).toReal :=
        (ENNReal.toReal_ofReal (by positivity)).symm
    _ ≤ (TauCeti.Probability.compoundPoissonMeasure r ν).real E := by
        rw [measureReal_def]
        exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ E)).mpr henn_ge

end ProbabilityTheory
