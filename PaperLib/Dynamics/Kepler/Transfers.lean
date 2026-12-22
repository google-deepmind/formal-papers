module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Classical Coaxial Apsidal Orbital Transfers and Critical Radius Ratios

Classical impulsive transfer cost calculus for coaxial circular-to-circular Keplerian orbital
transfers, developing the Hohmann two-impulse transfer, exterior bi-elliptic three-impulse
transfers, bi-parabolic escape-return limits, Hoelker–Silber–Edelbaum critical radius ratios, and
symmetric bi-elliptic plane-change excursions.

## Main declarations

- `Dynamics.circularOrbitalSpeed`, `Dynamics.hohmannDeltaV`, `Dynamics.biEllipticDeltaV`,
  `Dynamics.biParabolicDeltaV`, `Dynamics.inclinationDeltaV`,
  `Dynamics.symmetricBiEllipticInclinationDeltaV`, `Dynamics.hohmannDeltaV_self`,
  `Dynamics.inclinationDeltaV_zero_right`, `Dynamics.hohmannDeltaV_eq_mul_unit`,
  `Dynamics.biEllipticDeltaV_eq_mul_unit`, `Dynamics.biParabolicDeltaV_eq_mul_unit`:
  classical circular orbital speed, Hohmann two-impulse transfer cost, exterior bi-elliptic
  three-impulse transfer cost, bi-parabolic limiting transfer cost, pure inclination-change
  impulse magnitude, and symmetric bi-elliptic inclination-change transfer cost, together with
  evaluation and scaling homogeneity identities.
- `Dynamics.biEllipticDeltaV_eq_hohmannDeltaV`, `Dynamics.tendsto_biEllipticDeltaV_atTop`:
  boundary reduction at $r_b = r_f$ and asymptotic convergence to the bi-parabolic limit as
  $r_b \to \infty$.
- `Dynamics.hasDerivAt_biEllipticDeltaV_unit`, `Dynamics.biEllipticSlopeQuad`,
  `Dynamics.biEllipticSlope_pos_iff`, `Dynamics.biEllipticSlope_eq_zero_iff`,
  `Dynamics.biEllipticSlope_neg_iff`: exact apoapsis-ratio derivative of the normalized
  bi-elliptic transfer cost and quadratic sign characterization.
- `Dynamics.hohmannBiParabolicRatio`, `Dynamics.hohmannBiParabolicRatio_spec`,
  `Dynamics.existsUnique_hohmannBiParabolicRatio`, `Dynamics.eq_hohmannBiParabolicRatio_of_unit_eq`,
  `Dynamics.biEllipticCriticalRatio`, `Dynamics.biEllipticCriticalRatio_spec`,
  `Dynamics.existsUnique_biEllipticCriticalRatio`, `Dynamics.eq_biEllipticCriticalRatio_of_cubic`,
  `Dynamics.hohmannDeltaV_lt_biParabolicDeltaV`, `Dynamics.biParabolicDeltaV_lt_hohmannDeltaV`,
  `Dynamics.hohmannDeltaV_lt_biEllipticDeltaV`,
  `Dynamics.exists_gt_forall_biEllipticDeltaV_lt_hohmannDeltaV`,
  `Dynamics.biEllipticDeltaV_lt_hohmannDeltaV`,
  `Dynamics.exists_gt_biEllipticDeltaV_eq_hohmannDeltaV`:
  Hoelker–Silber–Edelbaum critical radius ratios $\sigma_1 \in (11.938, 11.939)$ and
  $\sigma_2 \in (15.581, 15.582)$, their defining equations, rational enclosures, uniqueness on
  $(1, \infty)$, global/asymptotic Hohmann vs. bi-elliptic vs. bi-parabolic optimality regimes,
  and intermediate separatrix existence.
- `Dynamics.biParabolicDeltaV_lt_inclinationDeltaV`,
  `Dynamics.tendsto_symmetricBiEllipticInclinationDeltaV_atTop`,
  `Dynamics.exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt`,
  `Dynamics.exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt_pi`: equal-radius plane-change
  savings via large-apoapsis bi-elliptic excursions when $\sin(i / 2) > \sqrt{2} - 1$.

## References

* Keziban Saloglu, Ehsan Taheri, *Classification and Feasibility Assessment of Infinitely Many
  Iso-Impulse Three-Dimensional Trajectories*, arXiv:2501.01583 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

/-! ### Coaxial apsidal transfer cost definitions and scaling identities -/

/-- Circular orbital speed $v_{\mathrm{c}}(\mu, r) = \sqrt{\mu / r}$ for gravitational parameter
$\mu$ and orbital radius $r$. -/
noncomputable def circularOrbitalSpeed (mu r : ℝ) : ℝ :=
  Real.sqrt (mu / r)

lemma circularOrbitalSpeed_def (mu r : ℝ) :
    circularOrbitalSpeed mu r = Real.sqrt (mu / r) := by rfl

@[simp, grind =]
lemma circularOrbitalSpeed_zero_left (r : ℝ) : circularOrbitalSpeed 0 r = 0 := by
  simp [circularOrbitalSpeed_def]

@[simp, grind =]
lemma circularOrbitalSpeed_zero_right (mu : ℝ) : circularOrbitalSpeed mu 0 = 0 := by
  simp [circularOrbitalSpeed_def]

@[simp, grind =]
lemma circularOrbitalSpeed_one_one : circularOrbitalSpeed 1 1 = 1 := by
  simp [circularOrbitalSpeed_def]

lemma circularOrbitalSpeed_nonneg (mu r : ℝ) : 0 ≤ circularOrbitalSpeed mu r :=
  Real.sqrt_nonneg _

lemma circularOrbitalSpeed_pos {mu r : ℝ} (hmu : 0 < mu) (hr : 0 < r) :
    0 < circularOrbitalSpeed mu r :=
  Real.sqrt_pos.mpr (div_pos hmu hr)

/-- Hohmann two-impulse coaxial circular-to-circular transfer cost
$\Delta v_{\mathrm{H}}(\mu, r_0, r_f)$ from initial radius $r_0$ to final radius $r_f$. -/
noncomputable def hohmannDeltaV (mu r₀ r_f : ℝ) : ℝ :=
  (Real.sqrt (2 * r_f / (r₀ + r_f)) - 1) * Real.sqrt (mu / r₀) +
    (1 - Real.sqrt (2 * r₀ / (r₀ + r_f))) * Real.sqrt (mu / r_f)

lemma hohmannDeltaV_def (mu r₀ r_f : ℝ) :
    hohmannDeltaV mu r₀ r_f =
      (Real.sqrt (2 * r_f / (r₀ + r_f)) - 1) * Real.sqrt (mu / r₀) +
        (1 - Real.sqrt (2 * r₀ / (r₀ + r_f))) * Real.sqrt (mu / r_f) := by rfl

@[simp, grind =]
lemma hohmannDeltaV_zero_left (r₀ r_f : ℝ) : hohmannDeltaV 0 r₀ r_f = 0 := by
  simp [hohmannDeltaV_def]

@[simp, grind =]
lemma hohmannDeltaV_self {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (mu : ℝ) :
    hohmannDeltaV mu r₀ r₀ = 0 := by
  rcases eq_or_lt_of_le hr₀ with rfl | hpos
  · simp [hohmannDeltaV_def]
  · have h2 : 2 * r₀ / (r₀ + r₀) = 1 := by
      rw [← two_mul]
      exact div_self (mul_ne_zero two_ne_zero hpos.ne')
    simp [hohmannDeltaV_def, h2]

/-- Exterior bi-elliptic three-impulse coaxial circular-to-circular transfer cost
$\Delta v_{\mathrm{BE}}(\mu, r_0, r_f, r_b)$ from radius $r_0$ to radius $r_f$ through intermediate
apoapsis $r_b$. -/
noncomputable def biEllipticDeltaV (mu r₀ r_f r_b : ℝ) : ℝ :=
  (Real.sqrt (2 * r_b / (r₀ + r_b)) - 1) * Real.sqrt (mu / r₀) +
    (Real.sqrt (2 * r_f / (r_f + r_b)) - Real.sqrt (2 * r₀ / (r₀ + r_b))) *
      Real.sqrt (mu / r_b) +
    (Real.sqrt (2 * r_b / (r_f + r_b)) - 1) * Real.sqrt (mu / r_f)

lemma biEllipticDeltaV_def (mu r₀ r_f r_b : ℝ) :
    biEllipticDeltaV mu r₀ r_f r_b =
      (Real.sqrt (2 * r_b / (r₀ + r_b)) - 1) * Real.sqrt (mu / r₀) +
        (Real.sqrt (2 * r_f / (r_f + r_b)) - Real.sqrt (2 * r₀ / (r₀ + r_b))) *
          Real.sqrt (mu / r_b) +
        (Real.sqrt (2 * r_b / (r_f + r_b)) - 1) * Real.sqrt (mu / r_f) := by rfl

@[simp, grind =]
lemma biEllipticDeltaV_zero_left (r₀ r_f r_b : ℝ) :
    biEllipticDeltaV 0 r₀ r_f r_b = 0 := by
  simp [biEllipticDeltaV_def]

/-- Bi-parabolic limiting transfer cost
$\Delta v_{\mathrm{BP}}(\mu, r_0, r_f) = (\sqrt{2} - 1)(\sqrt{\mu / r_0} + \sqrt{\mu / r_f})$. -/
noncomputable def biParabolicDeltaV (mu r₀ r_f : ℝ) : ℝ :=
  (Real.sqrt 2 - 1) * (Real.sqrt (mu / r₀) + Real.sqrt (mu / r_f))

lemma biParabolicDeltaV_def (mu r₀ r_f : ℝ) :
    biParabolicDeltaV mu r₀ r_f =
      (Real.sqrt 2 - 1) * (Real.sqrt (mu / r₀) + Real.sqrt (mu / r_f)) := by rfl

@[simp, grind =]
lemma biParabolicDeltaV_zero_left (r₀ r_f : ℝ) : biParabolicDeltaV 0 r₀ r_f = 0 := by
  simp [biParabolicDeltaV_def]

lemma biParabolicDeltaV_comm (mu r₀ r_f : ℝ) :
    biParabolicDeltaV mu r₀ r_f = biParabolicDeltaV mu r_f r₀ := by
  rw [biParabolicDeltaV_def, biParabolicDeltaV_def, add_comm]

/-- Pure inclination-change impulse magnitude $\Delta v_{\mathrm{inc}}(v, i) = 2 v \sin(i / 2)$ for
orbital speed $v$ and inclination angle $i$. -/
noncomputable def inclinationDeltaV (v inc : ℝ) : ℝ :=
  2 * v * Real.sin (inc / 2)

lemma inclinationDeltaV_def (v inc : ℝ) :
    inclinationDeltaV v inc = 2 * v * Real.sin (inc / 2) := by rfl

@[simp, grind =]
lemma inclinationDeltaV_zero_left (inc : ℝ) : inclinationDeltaV 0 inc = 0 := by
  simp [inclinationDeltaV_def]

@[simp, grind =]
lemma inclinationDeltaV_zero_right (v : ℝ) : inclinationDeltaV v 0 = 0 := by
  simp [inclinationDeltaV_def]

/-- Total impulse cost of a symmetric three-impulse bi-elliptic excursion from circular radius
$r_0$ to apoapsis $r_b$, performing inclination change $\mathrm{inc}$ at apoapsis and returning to
circular radius $r_0$. -/
noncomputable def symmetricBiEllipticInclinationDeltaV (mu r₀ r_b inc : ℝ) : ℝ :=
  2 * (Real.sqrt (2 * r_b / (r₀ + r_b)) - 1) * circularOrbitalSpeed mu r₀ +
    2 * Real.sin (inc / 2) * Real.sqrt (2 * r₀ ^ 2 / (r_b * (r₀ + r_b))) *
      circularOrbitalSpeed mu r₀

lemma symmetricBiEllipticInclinationDeltaV_def (mu r₀ r_b inc : ℝ) :
    symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc =
      2 * (Real.sqrt (2 * r_b / (r₀ + r_b)) - 1) * circularOrbitalSpeed mu r₀ +
        2 * Real.sin (inc / 2) * Real.sqrt (2 * r₀ ^ 2 / (r_b * (r₀ + r_b))) *
          circularOrbitalSpeed mu r₀ := by rfl

@[simp, grind =]
lemma symmetricBiEllipticInclinationDeltaV_zero_left (r₀ r_b inc : ℝ) :
    symmetricBiEllipticInclinationDeltaV 0 r₀ r_b inc = 0 := by
  simp [symmetricBiEllipticInclinationDeltaV_def]

private lemma sqrt_div_scale {mu r₀ x : ℝ} (hmu : 0 ≤ mu) (hr₀ : 0 < r₀) (hx : 0 < x) :
    Real.sqrt (mu / x) = Real.sqrt (mu / r₀) * Real.sqrt (1 / (x / r₀)) := by
  rw [← Real.sqrt_mul (div_nonneg hmu hr₀.le)]
  congr 1
  field_simp [hr₀.ne', hx.ne']

private lemma ratio_div_scale {r₀ a b c : ℝ} (hr₀ : 0 < r₀) :
    2 * c / (a + b) = 2 * (c / r₀) / (a / r₀ + b / r₀) := by
  rw [← add_div, ← mul_div_assoc, div_div_div_cancel_right₀ hr₀.ne']

private lemma pos_of_div_pos {a b : ℝ} (hab : 0 < a / b) (hb : 0 < b) : 0 < a := by
  simpa [div_mul_cancel₀ _ hb.ne'] using mul_pos hab hb

/-- Scaling homogeneity of `hohmannDeltaV` with respect to gravitational parameter $\mu > 0$ and
initial radius $r_0 > 0$. -/
theorem hohmannDeltaV_eq_mul_unit {mu r₀ r_f : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hr_f : 0 < r_f) :
    hohmannDeltaV mu r₀ r_f = circularOrbitalSpeed mu r₀ * hohmannDeltaV 1 1 (r_f / r₀) := by
  rw [hohmannDeltaV_def, hohmannDeltaV_def, circularOrbitalSpeed_def,
    sqrt_div_scale hmu.le hr₀ hr_f]
  have h1 : 2 * r_f / (r₀ + r_f) = 2 * (r_f / r₀) / (1 + r_f / r₀) := by
    simpa [div_self hr₀.ne'] using ratio_div_scale (a := r₀) (b := r_f) (c := r_f) hr₀
  have h2 : 2 * r₀ / (r₀ + r_f) = 2 * 1 / (1 + r_f / r₀) := by
    simpa [div_self hr₀.ne'] using ratio_div_scale (a := r₀) (b := r_f) (c := r₀) hr₀
  rw [h1, h2]
  simp only [div_one, Real.sqrt_one, mul_one]
  ring

/-- Scaling homogeneity of `biEllipticDeltaV` with respect to gravitational parameter $\mu > 0$ and
initial radius $r_0 > 0$. -/
theorem biEllipticDeltaV_eq_mul_unit {mu r₀ r_f r_b : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hr_f : 0 < r_f) (hr_b : 0 < r_b) :
    biEllipticDeltaV mu r₀ r_f r_b =
      circularOrbitalSpeed mu r₀ * biEllipticDeltaV 1 1 (r_f / r₀) (r_b / r₀) := by
  rw [biEllipticDeltaV_def, biEllipticDeltaV_def, circularOrbitalSpeed_def,
    sqrt_div_scale hmu.le hr₀ hr_f, sqrt_div_scale hmu.le hr₀ hr_b]
  have h1 : 2 * r_b / (r₀ + r_b) = 2 * (r_b / r₀) / (1 + r_b / r₀) := by
    simpa [div_self hr₀.ne'] using ratio_div_scale (a := r₀) (b := r_b) (c := r_b) hr₀
  have h3 : 2 * r₀ / (r₀ + r_b) = 2 * 1 / (1 + r_b / r₀) := by
    simpa [div_self hr₀.ne'] using ratio_div_scale (a := r₀) (b := r_b) (c := r₀) hr₀
  rw [h1, ratio_div_scale (a := r_f) (b := r_b) (c := r_f) hr₀, h3,
    ratio_div_scale (a := r_f) (b := r_b) (c := r_b) hr₀]
  simp only [div_one, Real.sqrt_one, mul_one]
  ring

/-- Scaling homogeneity of `biParabolicDeltaV` with respect to gravitational parameter $\mu > 0$ and
initial radius $r_0 > 0$. -/
theorem biParabolicDeltaV_eq_mul_unit {mu r₀ r_f : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hr_f : 0 < r_f) :
    biParabolicDeltaV mu r₀ r_f =
      circularOrbitalSpeed mu r₀ * biParabolicDeltaV 1 1 (r_f / r₀) := by
  rw [biParabolicDeltaV_def, biParabolicDeltaV_def, circularOrbitalSpeed_def,
    sqrt_div_scale hmu.le hr₀ hr_f]
  simp only [div_one, Real.sqrt_one]
  ring

/-! ### Part (i): Boundary reduction and bi-parabolic asymptotic limit -/

/-- At intermediate apoapsis $r_b = r_f$, the exterior bi-elliptic three-impulse transfer cost
reduces to the two-impulse Hohmann transfer cost. -/
theorem biEllipticDeltaV_eq_hohmannDeltaV {mu r₀ r_f : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hr_f : r₀ < r_f) :
    biEllipticDeltaV mu r₀ r_f r_f = hohmannDeltaV mu r₀ r_f := by
  have hpos_f : 0 < r_f := hr₀.trans hr_f
  rw [biEllipticDeltaV_eq_mul_unit hmu hr₀ hpos_f hpos_f,
    hohmannDeltaV_eq_mul_unit hmu hr₀ hpos_f]
  congr 1
  have hσ : 0 < r_f / r₀ := div_pos hpos_f hr₀
  have h2 : 2 * (r_f / r₀) / (r_f / r₀ + r_f / r₀) = 1 := by
    rw [← two_mul]
    exact div_self (mul_ne_zero two_ne_zero hσ.ne')
  rw [biEllipticDeltaV_def, hohmannDeltaV_def, h2, Real.sqrt_one, sub_self, zero_mul, add_zero]

private lemma tendsto_two_mul_div_add_atTop (a : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ 2 * x / (a + x)) Filter.atTop (nhds 2) := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ 2 * (a / x + 1)⁻¹) Filter.atTop (nhds 2) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ a / x + 1) Filter.atTop (nhds (0 + 1)) :=
      Filter.Tendsto.add (tendsto_const_nhds.div_atTop Filter.tendsto_id) tendsto_const_nhds
    rw [zero_add] at h0
    simpa only [inv_one, mul_one] using (h0.inv₀ one_ne_zero).const_mul (2 : ℝ)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hne : x ≠ 0 := hx.ne'
  rw [← div_eq_mul_inv, div_add_one hne, div_div_eq_mul_div, mul_comm]

private lemma tendsto_const_div_add_atTop (a b : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ b / (a + x)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_left _ a Filter.tendsto_id)

private lemma tendsto_const_div_mul_add_atTop (a b : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ b / (x * (a + x))) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id
      (Filter.tendsto_atTop_add_const_left _ a Filter.tendsto_id))

/-- As the intermediate apoapsis $r_b \to \infty$, the exterior bi-elliptic three-impulse transfer
cost converges to the bi-parabolic limiting transfer cost. -/
theorem tendsto_biEllipticDeltaV_atTop {mu r₀ r_f : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hr_f : r₀ < r_f) :
    Filter.Tendsto (fun r_b ↦ biEllipticDeltaV mu r₀ r_f r_b) Filter.atTop
      (nhds (biParabolicDeltaV mu r₀ r_f)) := by
  have hpos_f : 0 < r_f := hr₀.trans hr_f
  have hlim_unit :
      Filter.Tendsto (fun r_b ↦ circularOrbitalSpeed mu r₀ *
        biEllipticDeltaV 1 1 (r_f / r₀) (r_b / r₀))
        Filter.atTop (nhds (biParabolicDeltaV mu r₀ r_f)) := by
    rw [biParabolicDeltaV_eq_mul_unit hmu hr₀ hpos_f]
    refine Filter.Tendsto.const_mul (circularOrbitalSpeed mu r₀) ?_
    have hdiv_top : Filter.Tendsto (fun r_b : ℝ ↦ r_b / r₀) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hr₀ Filter.tendsto_id
    change Filter.Tendsto ((fun x ↦ biEllipticDeltaV 1 1 (r_f / r₀) x) ∘ fun r_b ↦ r_b / r₀)
      Filter.atTop (nhds (biParabolicDeltaV 1 1 (r_f / r₀)))
    refine Filter.Tendsto.comp ?_ hdiv_top
    have h1 : Filter.Tendsto
        (fun x ↦ (Real.sqrt (2 * x / (1 + x)) - 1) * Real.sqrt (1 / 1))
        Filter.atTop (nhds ((Real.sqrt 2 - 1) * Real.sqrt (1 / 1))) :=
      (((tendsto_two_mul_div_add_atTop 1).sqrt).sub tendsto_const_nhds).mul tendsto_const_nhds
    have h2 : Filter.Tendsto
        (fun x ↦ (Real.sqrt (2 * (r_f / r₀) / (r_f / r₀ + x)) - Real.sqrt (2 * 1 / (1 + x))) *
          Real.sqrt (1 / x))
        Filter.atTop (nhds 0) := by
      have hm1 : Filter.Tendsto (fun x ↦ Real.sqrt (2 * (r_f / r₀) / (r_f / r₀ + x))) Filter.atTop
          (nhds 0) := by
        simpa only [Real.sqrt_zero] using
          (tendsto_const_div_add_atTop (r_f / r₀) (2 * (r_f / r₀))).sqrt
      have hm2 : Filter.Tendsto (fun x ↦ Real.sqrt (2 * 1 / (1 + x))) Filter.atTop (nhds 0) := by
        simpa only [Real.sqrt_zero] using (tendsto_const_div_add_atTop 1 (2 * 1)).sqrt
      have hm3 : Filter.Tendsto (fun x ↦ Real.sqrt (1 / x)) Filter.atTop (nhds 0) := by
        have hdiv : Filter.Tendsto (fun x : ℝ ↦ 1 / x) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop fun _ h ↦ h
        simpa only [Real.sqrt_zero] using hdiv.sqrt
      simpa only [sub_self, zero_mul] using (hm1.sub hm2).mul hm3
    have h3 : Filter.Tendsto
        (fun x ↦ (Real.sqrt (2 * x / (r_f / r₀ + x)) - 1) * Real.sqrt (1 / (r_f / r₀)))
        Filter.atTop (nhds ((Real.sqrt 2 - 1) * Real.sqrt (1 / (r_f / r₀)))) :=
      (((tendsto_two_mul_div_add_atTop (r_f / r₀)).sqrt).sub tendsto_const_nhds).mul
        tendsto_const_nhds
    have hsum := (h1.add h2).add h3
    rw [add_zero, ← mul_add, ← biParabolicDeltaV_def] at hsum
    simpa only [biEllipticDeltaV_def] using hsum
  refine hlim_unit.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r_b hr_b
  exact (biEllipticDeltaV_eq_mul_unit hmu hr₀ hpos_f hr_b).symm

/-! ### Part (ii): Exact apoapsis derivative and quadratic slope characterization -/

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have h32 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [Real.zero_rpow (by positivity), Real.sqrt_zero, mul_zero]
  · rw [h32, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Exact apoapsis-ratio derivative of the normalized exterior bi-elliptic transfer cost
$\gamma \mapsto \Delta v_{\mathrm{BE}}(1, 1, \sigma, \gamma)$ for $1 < \sigma < \gamma$. -/
theorem hasDerivAt_biEllipticDeltaV_unit {σ γ : ℝ} (hσ : 1 < σ) (hγ : σ < γ) :
    HasDerivAt (fun γ ↦ biEllipticDeltaV 1 1 σ γ)
      ((1 / (Real.sqrt 2 * γ ^ (3 / 2 : ℝ))) *
        ((1 + 3 * γ) / (1 + γ) ^ (3 / 2 : ℝ) - Real.sqrt (σ / (σ + γ)))) γ := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hγ0 : 0 < γ := hσ0.trans hγ
  have h1γ : 0 < 1 + γ := by linarith
  have hσγ : 0 < σ + γ := by linarith
  have hd_id : HasDerivAt (fun x : ℝ ↦ x) 1 γ := hasDerivAt_id γ
  have hd_1add : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 γ := hd_id.const_add 1
  have hd_σadd : HasDerivAt (fun x : ℝ ↦ σ + x) 1 γ := hd_id.const_add σ
  have hd_q1 : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x))
      ((2 * 1 * (1 + γ) - 2 * γ * 1) / (1 + γ) ^ 2) γ :=
    (hd_id.const_mul 2).div hd_1add h1γ.ne'
  have hd_s1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * x / (1 + x)))
      (1 / (2 * Real.sqrt (2 * γ / (1 + γ))) *
        ((2 * 1 * (1 + γ) - 2 * γ * 1) / (1 + γ) ^ 2)) γ :=
    (Real.hasDerivAt_sqrt (div_pos (by positivity) h1γ).ne').comp γ hd_q1
  have hd_q2 : HasDerivAt (fun x : ℝ ↦ 2 * σ / (σ + x))
      ((0 * (σ + γ) - 2 * σ * 1) / (σ + γ) ^ 2) γ :=
    (hasDerivAt_const γ (2 * σ)).div hd_σadd hσγ.ne'
  have hd_s2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * σ / (σ + x)))
      (1 / (2 * Real.sqrt (2 * σ / (σ + γ))) *
        ((0 * (σ + γ) - 2 * σ * 1) / (σ + γ) ^ 2)) γ :=
    (Real.hasDerivAt_sqrt (div_pos (by positivity) hσγ).ne').comp γ hd_q2
  have hd_q3 : HasDerivAt (fun x : ℝ ↦ 2 * 1 / (1 + x))
      ((0 * (1 + γ) - 2 * 1 * 1) / (1 + γ) ^ 2) γ :=
    (hasDerivAt_const γ (2 * (1 : ℝ))).div hd_1add h1γ.ne'
  have hd_s3 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * 1 / (1 + x)))
      (1 / (2 * Real.sqrt (2 * 1 / (1 + γ))) *
        ((0 * (1 + γ) - 2 * 1 * 1) / (1 + γ) ^ 2)) γ :=
    (Real.hasDerivAt_sqrt (div_pos (by positivity) h1γ).ne').comp γ hd_q3
  have hd_q4 : HasDerivAt (fun x : ℝ ↦ 1 / x)
      ((0 * γ - 1 * 1) / γ ^ 2) γ :=
    (hasDerivAt_const γ (1 : ℝ)).div hd_id hγ0.ne'
  have hd_s4 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 / x))
      (1 / (2 * Real.sqrt (1 / γ)) * ((0 * γ - 1 * 1) / γ ^ 2)) γ :=
    (Real.hasDerivAt_sqrt (div_pos zero_lt_one hγ0).ne').comp γ hd_q4
  have hd_q5 : HasDerivAt (fun x : ℝ ↦ 2 * x / (σ + x))
      ((2 * 1 * (σ + γ) - 2 * γ * 1) / (σ + γ) ^ 2) γ :=
    (hd_id.const_mul 2).div hd_σadd hσγ.ne'
  have hd_s5 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * x / (σ + x)))
      (1 / (2 * Real.sqrt (2 * γ / (σ + γ))) *
        ((2 * 1 * (σ + γ) - 2 * γ * 1) / (σ + γ) ^ 2)) γ :=
    (Real.hasDerivAt_sqrt (div_pos (by positivity) hσγ).ne').comp γ hd_q5
  have hd_term1 := (hd_s1.sub_const 1).mul_const (Real.sqrt (1 / 1))
  have hd_term2 := (hd_s2.sub hd_s3).mul hd_s4
  have hd_term3 := (hd_s5.sub_const 1).mul_const (Real.sqrt (1 / σ))
  have hd_sum := (hd_term1.add hd_term2).add hd_term3
  have hd_all : HasDerivAt (fun x ↦ biEllipticDeltaV 1 1 σ x) _ γ :=
    hd_sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ biEllipticDeltaV_def 1 1 σ x)
  refine hd_all.congr_deriv ?_
  dsimp only [Pi.sub_apply]
  rw [rpow_three_halves_eq_mul_sqrt hγ0.le, rpow_three_halves_eq_mul_sqrt h1γ.le]
  have hsq_2γ_1γ : Real.sqrt (2 * γ / (1 + γ)) = Real.sqrt 2 * Real.sqrt γ / Real.sqrt (1 + γ) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hsq_2σ_σγ : Real.sqrt (2 * σ / (σ + γ)) = Real.sqrt 2 * Real.sqrt σ / Real.sqrt (σ + γ) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hsq_2_1γ : Real.sqrt (2 * 1 / (1 + γ)) = Real.sqrt 2 / Real.sqrt (1 + γ) := by
    rw [mul_one, Real.sqrt_div (by positivity)]
  have hsq_1_γ : Real.sqrt (1 / γ) = 1 / Real.sqrt γ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsq_1_σ : Real.sqrt (1 / σ) = 1 / Real.sqrt σ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsq_2γ_σγ : Real.sqrt (2 * γ / (σ + γ)) = Real.sqrt 2 * Real.sqrt γ / Real.sqrt (σ + γ) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hsq_σ_σγ : Real.sqrt (σ / (σ + γ)) = Real.sqrt σ / Real.sqrt (σ + γ) := by
    rw [Real.sqrt_div hσ0.le]
  rw [hsq_2γ_1γ, hsq_2σ_σγ, hsq_2_1γ, hsq_1_γ, hsq_1_σ, hsq_2γ_σγ, hsq_σ_σγ]
  simp only [div_one, Real.sqrt_one, mul_one]
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hneγ : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
  have hneσ : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ0).ne'
  have hne1γ : Real.sqrt (1 + γ) ≠ 0 := (Real.sqrt_pos.mpr h1γ).ne'
  have hneσγ : Real.sqrt (σ + γ) ≠ 0 := (Real.sqrt_pos.mpr hσγ).ne'
  field_simp [hγ0.ne', hσ0.ne', h1γ.ne', hσγ.ne', hne2, hneγ, hneσ, hne1γ, hneσγ]
  ring_nf
  simp only [Real.sq_sqrt zero_le_two, Real.sq_sqrt hγ0.le, Real.sq_sqrt hσ0.le,
    Real.sq_sqrt h1γ.le]
  ring

/-- Quadratic polynomial $Q_\sigma(\gamma) = (9 - \sigma)\gamma^2 + 6(\sigma + 1)\gamma +
(3\sigma + 1)$ governing the sign of $\frac{\partial}{\partial \gamma}\Delta v_{\mathrm{BE}}(1, 1,
\sigma, \gamma)$. -/
def biEllipticSlopeQuad (σ γ : ℝ) : ℝ :=
  (9 - σ) * γ ^ 2 + 6 * (σ + 1) * γ + (3 * σ + 1)

lemma biEllipticSlopeQuad_def (σ γ : ℝ) :
    biEllipticSlopeQuad σ γ = (9 - σ) * γ ^ 2 + 6 * (σ + 1) * γ + (3 * σ + 1) := by rfl

@[simp, grind =]
lemma biEllipticSlopeQuad_zero_right (σ : ℝ) : biEllipticSlopeQuad σ 0 = 3 * σ + 1 := by
  simp [biEllipticSlopeQuad_def]

@[simp, grind =]
lemma biEllipticSlopeQuad_self (σ : ℝ) :
    biEllipticSlopeQuad σ σ = -(σ ^ 3 - 15 * σ ^ 2 - 9 * σ - 1) := by
  rw [biEllipticSlopeQuad_def]
  ring

private lemma sq_sub_sq_biElliptic_slope {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ((1 + 3 * γ) / (1 + γ) ^ (3 / 2 : ℝ)) ^ 2 - (Real.sqrt (σ / (σ + γ))) ^ 2 =
      γ * biEllipticSlopeQuad σ γ / ((1 + γ) ^ 3 * (σ + γ)) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hσγ : 0 < σ + γ := by linarith
  rw [rpow_three_halves_eq_mul_sqrt h1γ.le, div_pow, mul_pow, Real.sq_sqrt h1γ.le,
    Real.sq_sqrt (div_nonneg hσ.le hσγ.le), biEllipticSlopeQuad_def]
  field_simp [h1γ.ne', hσγ.ne']
  ring

/-- For $\sigma > 0$ and $\gamma > 0$, the normalized bi-elliptic derivative expression is strictly
positive if and only if `biEllipticSlopeQuad σ γ > 0`. -/
theorem biEllipticSlope_pos_iff {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    0 < (1 / (Real.sqrt 2 * γ ^ (3 / 2 : ℝ))) *
        ((1 + 3 * γ) / (1 + γ) ^ (3 / 2 : ℝ) - Real.sqrt (σ / (σ + γ))) ↔
      0 < biEllipticSlopeQuad σ γ := by
  have h1γ : 0 < 1 + γ := by linarith
  have hσγ : 0 < σ + γ := by linarith
  have hpref : 0 < 1 / (Real.sqrt 2 * γ ^ (3 / 2 : ℝ)) :=
    div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.rpow_pos_of_pos hγ _))
  let A := (1 + 3 * γ) / (1 + γ) ^ (3 / 2 : ℝ)
  let B := Real.sqrt (σ / (σ + γ))
  have hA : 0 < A := div_pos (by linarith) (Real.rpow_pos_of_pos h1γ _)
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos hσ hσγ)
  have hden : 0 < (1 + γ) ^ 3 * (σ + γ) := by positivity
  rw [mul_pos_iff_of_pos_left hpref, sub_pos]
  have hsq : B < A ↔ B ^ 2 < A ^ 2 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hsq, ← sub_pos, sq_sub_sq_biElliptic_slope hσ hγ, div_pos_iff_of_pos_right hden,
    mul_pos_iff_of_pos_left hγ]

/-- For $\sigma > 0$ and $\gamma > 0$, the normalized bi-elliptic derivative expression vanishes if
and only if `biEllipticSlopeQuad σ γ = 0`. -/
theorem biEllipticSlope_eq_zero_iff {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    (1 / (Real.sqrt 2 * γ ^ (3 / 2 : ℝ))) *
        ((1 + 3 * γ) / (1 + γ) ^ (3 / 2 : ℝ) - Real.sqrt (σ / (σ + γ))) = 0 ↔
      biEllipticSlopeQuad σ γ = 0 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hσγ : 0 < σ + γ := by linarith
  have hpref : 1 / (Real.sqrt 2 * γ ^ (3 / 2 : ℝ)) ≠ 0 :=
    (div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.rpow_pos_of_pos hγ _))).ne'
  let A := (1 + 3 * γ) / (1 + γ) ^ (3 / 2 : ℝ)
  let B := Real.sqrt (σ / (σ + γ))
  have hA : 0 < A := div_pos (by linarith) (Real.rpow_pos_of_pos h1γ _)
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos hσ hσγ)
  have hden : (1 + γ) ^ 3 * (σ + γ) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hpref, sub_eq_zero]
  have hsq : A = B ↔ A ^ 2 - B ^ 2 = 0 :=
    ⟨fun h ↦ by rw [h, sub_self], fun h ↦ by nlinarith⟩
  rw [hsq, sq_sub_sq_biElliptic_slope hσ hγ, div_eq_zero_iff, or_iff_left hden, mul_eq_zero,
    or_iff_right hγ.ne']

/-- For $\sigma > 0$ and $\gamma > 0$, the normalized bi-elliptic derivative expression is strictly
negative if and only if `biEllipticSlopeQuad σ γ < 0`. -/
theorem biEllipticSlope_neg_iff {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    (1 / (Real.sqrt 2 * γ ^ (3 / 2 : ℝ))) *
        ((1 + 3 * γ) / (1 + γ) ^ (3 / 2 : ℝ) - Real.sqrt (σ / (σ + γ))) < 0 ↔
      biEllipticSlopeQuad σ γ < 0 := by
  rcases lt_trichotomy (biEllipticSlopeQuad σ γ) 0 with hlt | heq | hgt
  · refine ⟨fun _ ↦ hlt, fun _ ↦ ?_⟩
    rcases lt_trichotomy
      ((1 / (Real.sqrt 2 * γ ^ (3 / 2 : ℝ))) *
        ((1 + 3 * γ) / (1 + γ) ^ (3 / 2 : ℝ) - Real.sqrt (σ / (σ + γ)))) 0 with h1 | h2 | h3
    · exact h1
    · exact absurd ((biEllipticSlope_eq_zero_iff hσ hγ).mp h2) hlt.ne
    · exact absurd ((biEllipticSlope_pos_iff hσ hγ).mp h3) (not_lt.mpr hlt.le)
  · constructor
    · intro hneg
      have hz := (biEllipticSlope_eq_zero_iff hσ hγ).mpr heq
      rw [hz] at hneg
      exact (lt_irrefl 0 hneg).elim
    · intro h
      rw [heq] at h
      exact (lt_irrefl 0 h).elim
  · refine ⟨fun hneg ↦ ?_, fun h ↦ (lt_asymm hgt h).elim⟩
    have hpos := (biEllipticSlope_pos_iff hσ hγ).mpr hgt
    exact (lt_asymm hneg hpos).elim

/-! ### Hoelker–Silber–Edelbaum critical radius ratios and global optimality regimes -/

private noncomputable def hohmannBiParabolicGap (u : ℝ) : ℝ :=
  (u ^ 2 - 1) / Real.sqrt (1 + u ^ 2) - (u + 1 - Real.sqrt 2)

private lemma hohmannDeltaV_sub_biParabolicDeltaV_unit {σ : ℝ} (hσ : 0 < σ) :
    hohmannDeltaV 1 1 σ - biParabolicDeltaV 1 1 σ =
      (Real.sqrt 2 / Real.sqrt σ) * hohmannBiParabolicGap (Real.sqrt σ) := by
  have h1σ : 0 < 1 + σ := by linarith
  have hneσ : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  have hne1σ : Real.sqrt (1 + σ) ≠ 0 := (Real.sqrt_pos.mpr h1σ).ne'
  rw [hohmannDeltaV_def, biParabolicDeltaV_def, hohmannBiParabolicGap]
  have hsq1 : Real.sqrt (2 * σ / (1 + σ)) = Real.sqrt 2 * Real.sqrt σ / Real.sqrt (1 + σ) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
  have hsq2 : Real.sqrt (2 * 1 / (1 + σ)) = Real.sqrt 2 / Real.sqrt (1 + σ) := by
    rw [mul_one, Real.sqrt_div zero_le_two]
  have hsq3 : Real.sqrt (1 / σ) = 1 / Real.sqrt σ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hsq1, hsq2, hsq3, Real.sq_sqrt hσ.le]
  simp only [div_one, Real.sqrt_one, mul_one]
  field_simp [hneσ, hne1σ]
  ring_nf
  simp only [Real.sq_sqrt zero_le_two, Real.sq_sqrt hσ.le]
  ring

private lemma hasDerivAt_hohmannBiParabolicGap {u : ℝ} :
    HasDerivAt hohmannBiParabolicGap ((u ^ 3 + 3 * u) / (1 + u ^ 2) ^ (3 / 2 : ℝ) - 1) u := by
  have h1u : 0 < 1 + u ^ 2 := by positivity
  have hd_u2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
    have hp := hasDerivAt_pow 2 u
    norm_num at hp
    exact hp
  have hd_num : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * u) u := hd_u2.sub_const 1
  have hd_1u2 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := hd_u2.const_add 1
  have hd_sq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (1 / (2 * Real.sqrt (1 + u ^ 2)) * (2 * u)) u :=
    (Real.hasDerivAt_sqrt h1u.ne').comp u hd_1u2
  have hd_quot := hd_num.div hd_sq (Real.sqrt_pos.mpr h1u).ne'
  have hd_lin : HasDerivAt (fun x : ℝ ↦ x + 1 - Real.sqrt 2) 1 u :=
    ((hasDerivAt_id u).add_const 1).sub_const (Real.sqrt 2)
  have hd_sub := hd_quot.sub hd_lin
  have hd_gap : HasDerivAt hohmannBiParabolicGap _ u :=
    hd_sub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hd_gap.congr_deriv ?_
  rw [rpow_three_halves_eq_mul_sqrt h1u.le]
  have hne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
  field_simp [h1u.ne', hne]
  have hcube : Real.sqrt (1 + u ^ 2) ^ 3 = (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt h1u.le]
  ring_nf
  simp only [hcube, Real.sq_sqrt h1u.le]
  ring

private lemma deriv_hohmannBiParabolicGap_pos {u : ℝ} (hu : 1 < u) :
    0 < (u ^ 3 + 3 * u) / (1 + u ^ 2) ^ (3 / 2 : ℝ) - 1 := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have h1u : 0 < 1 + u ^ 2 := by positivity
  have hden : 0 < (1 + u ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h1u _
  rw [sub_pos, lt_div_iff₀ hden, one_mul]
  have hsq : ((1 + u ^ 2) ^ (3 / 2 : ℝ)) ^ 2 < (u ^ 3 + 3 * u) ^ 2 := by
    rw [rpow_three_halves_eq_mul_sqrt h1u.le, mul_pow, Real.sq_sqrt h1u.le]
    have hdiff : (u ^ 3 + 3 * u) ^ 2 - (1 + u ^ 2) ^ 2 * (1 + u ^ 2) =
        (u ^ 2 - 1) * (3 * u ^ 2 + 9) + 8 := by ring
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith
    have hpos : 0 < (u ^ 2 - 1) * (3 * u ^ 2 + 9) + 8 := by positivity
    linarith
  have hrhs_pos : 0 < u ^ 3 + 3 * u := by positivity
  nlinarith

private lemma strictMonoOn_hohmannBiParabolicGap :
    StrictMonoOn hohmannBiParabolicGap (Set.Ici 1) := by
  have hcont : ContinuousOn hohmannBiParabolicGap (Set.Ici 1) := by
    intro u _
    exact hasDerivAt_hohmannBiParabolicGap.continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont ?_
  intro u hu
  rw [interior_Ici] at hu
  rw [hasDerivAt_hohmannBiParabolicGap.deriv]
  exact deriv_hohmannBiParabolicGap_pos hu

private lemma hohmannDeltaV_lt_biParabolicDeltaV_11938 :
    hohmannDeltaV 1 1 (11938 / 1000) < biParabolicDeltaV 1 1 (11938 / 1000) := by
  have hσ : (0 : ℝ) < 11938 / 1000 := by norm_num
  rw [← sub_neg, hohmannDeltaV_sub_biParabolicDeltaV_unit hσ]
  have hpref : 0 < Real.sqrt 2 / Real.sqrt (11938 / 1000) :=
    div_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr hσ)
  refine mul_neg_of_pos_of_neg hpref ?_
  rw [hohmannBiParabolicGap, Real.sq_sqrt hσ.le, sub_neg]
  have hu_low : (345514 / 100000 : ℝ) < Real.sqrt (11938 / 1000) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq2_high : Real.sqrt 2 < (577 / 408 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hrhs_bound : (345514 / 100000 : ℝ) + 1 - 577 / 408 <
      Real.sqrt (11938 / 1000) + 1 - Real.sqrt 2 := by linarith
  refine lt_trans ?_ hrhs_bound
  have h1σ : (0 : ℝ) < 1 + 11938 / 1000 := by norm_num
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr h1σ)]
  have hpos_lhs : (0 : ℝ) ≤ 11938 / 1000 - 1 := by norm_num
  have hpos_rhs : 0 < ((345514 / 100000 : ℝ) + 1 - 577 / 408) *
      Real.sqrt (1 + 11938 / 1000) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr h1σ)
  have hsq : ((11938 / 1000 : ℝ) - 1) ^ 2 <
      (((345514 / 100000 : ℝ) + 1 - 577 / 408) * Real.sqrt (1 + 11938 / 1000)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1σ.le]
    norm_num
  nlinarith

private lemma biParabolicDeltaV_lt_hohmannDeltaV_11939 :
    biParabolicDeltaV 1 1 (11939 / 1000) < hohmannDeltaV 1 1 (11939 / 1000) := by
  have hσ : (0 : ℝ) < 11939 / 1000 := by norm_num
  rw [← sub_pos, hohmannDeltaV_sub_biParabolicDeltaV_unit hσ]
  have hpref : 0 < Real.sqrt 2 / Real.sqrt (11939 / 1000) :=
    div_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr hσ)
  refine mul_pos hpref ?_
  rw [hohmannBiParabolicGap, Real.sq_sqrt hσ.le, sub_pos]
  have hu_high : Real.sqrt (11939 / 1000) < (3455286 / 1000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq2_low : (1393 / 985 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hrhs_bound : Real.sqrt (11939 / 1000) + 1 - Real.sqrt 2 <
      (3455286 / 1000000 : ℝ) + 1 - 1393 / 985 := by linarith
  refine lt_trans hrhs_bound ?_
  have h1σ : (0 : ℝ) < 1 + 11939 / 1000 := by norm_num
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr h1σ)]
  have hpos_lhs : 0 < ((3455286 / 1000000 : ℝ) + 1 - 1393 / 985) *
      Real.sqrt (1 + 11939 / 1000) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr h1σ)
  have hpos_rhs : (0 : ℝ) < 11939 / 1000 - 1 := by norm_num
  have hsq : (((3455286 / 1000000 : ℝ) + 1 - 1393 / 985) * Real.sqrt (1 + 11939 / 1000)) ^ 2 <
      ((11939 / 1000 : ℝ) - 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1σ.le]
    norm_num
  nlinarith

private lemma exists_hohmannBiParabolicRatio :
    ∃ σ ∈ Set.Ioo (11938 / 1000 : ℝ) (11939 / 1000 : ℝ),
      hohmannDeltaV 1 1 σ = biParabolicDeltaV 1 1 σ := by
  let f : ℝ → ℝ := fun σ ↦ hohmannDeltaV 1 1 σ - biParabolicDeltaV 1 1 σ
  have hcont : ContinuousOn f (Set.Icc (11938 / 1000 : ℝ) (11939 / 1000 : ℝ)) := by
    intro σ hσ
    have hσ0 : 0 < σ := by linarith [hσ.1]
    have h1σ : 0 < 1 + σ := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    have hc1 : ContinuousAt (fun x : ℝ ↦ 2 * x / (1 + x)) σ :=
      (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) h1σ.ne'
    have hc2 : ContinuousAt (fun x : ℝ ↦ 2 * (1 : ℝ) / (1 + x)) σ :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) h1σ.ne'
    have hc3 : ContinuousAt (fun x : ℝ ↦ (1 : ℝ) / x) σ :=
      continuousAt_const.div continuousAt_id hσ0.ne'
    have hch : ContinuousAt (fun x ↦ hohmannDeltaV 1 1 x) σ := by
      simp only [hohmannDeltaV_def]
      exact ((hc1.sqrt.sub continuousAt_const).mul continuousAt_const).add
        ((continuousAt_const.sub hc2.sqrt).mul hc3.sqrt)
    have hcbp : ContinuousAt (fun x ↦ biParabolicDeltaV 1 1 x) σ := by
      simp only [biParabolicDeltaV_def]
      exact continuousAt_const.mul (continuousAt_const.add hc3.sqrt)
    exact hch.sub hcbp
  have hfa : f (11938 / 1000) < 0 := sub_neg.mpr hohmannDeltaV_lt_biParabolicDeltaV_11938
  have hfb : 0 < f (11939 / 1000) := sub_pos.mpr biParabolicDeltaV_lt_hohmannDeltaV_11939
  obtain ⟨σ, hmem, hfσ⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hfa.le, hfb.le⟩
  refine ⟨σ, ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩, sub_eq_zero.mp hfσ⟩
  · rintro rfl
    exact hfa.ne hfσ
  · rintro rfl
    exact hfb.ne' hfσ

/-- The Hoelker–Silber–Edelbaum Hohmann/bi-parabolic critical radius ratio
$\sigma_1 \approx 11.938765$, defined as the unique radius ratio $\sigma > 1$ for which
$\Delta v_{\mathrm{H}}(1, 1, \sigma) = \Delta v_{\mathrm{BP}}(1, 1, \sigma)$. -/
noncomputable def hohmannBiParabolicRatio : ℝ :=
  exists_hohmannBiParabolicRatio.choose

/-- Rational enclosure $(11.938, 11.939)$ and defining Hohmann/bi-parabolic equality for
`hohmannBiParabolicRatio`. -/
theorem hohmannBiParabolicRatio_spec :
    (11.938 < hohmannBiParabolicRatio ∧ hohmannBiParabolicRatio < 11.939) ∧
      hohmannDeltaV 1 1 hohmannBiParabolicRatio =
        biParabolicDeltaV 1 1 hohmannBiParabolicRatio := by
  rw [hohmannBiParabolicRatio]
  obtain ⟨⟨hlow, hhigh⟩, heq⟩ := exists_hohmannBiParabolicRatio.choose_spec
  exact ⟨⟨by linarith, by linarith⟩, heq⟩

/-- Lower rational bound $11.938 < \sigma_1$ for `hohmannBiParabolicRatio`. -/
theorem hohmannBiParabolicRatio_gt : 11.938 < hohmannBiParabolicRatio :=
  hohmannBiParabolicRatio_spec.1.1

/-- Upper rational bound $\sigma_1 < 11.939$ for `hohmannBiParabolicRatio`. -/
theorem hohmannBiParabolicRatio_lt : hohmannBiParabolicRatio < 11.939 :=
  hohmannBiParabolicRatio_spec.1.2

lemma one_lt_hohmannBiParabolicRatio : 1 < hohmannBiParabolicRatio := by
  linarith [hohmannBiParabolicRatio_gt]

/-- At the critical radius ratio $\sigma_1$, the normalized Hohmann and bi-parabolic transfer costs
coincide. -/
theorem hohmannDeltaV_unit_hohmannBiParabolicRatio :
    hohmannDeltaV 1 1 hohmannBiParabolicRatio = biParabolicDeltaV 1 1 hohmannBiParabolicRatio :=
  hohmannBiParabolicRatio_spec.2

private lemma hohmannBiParabolicGap_sqrt_hohmannBiParabolicRatio :
    hohmannBiParabolicGap (Real.sqrt hohmannBiParabolicRatio) = 0 := by
  have hσ1 : 0 < hohmannBiParabolicRatio := zero_lt_one.trans one_lt_hohmannBiParabolicRatio
  have hpref : Real.sqrt 2 / Real.sqrt hohmannBiParabolicRatio ≠ 0 :=
    (div_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr hσ1)).ne'
  have h0 : hohmannDeltaV 1 1 hohmannBiParabolicRatio -
      biParabolicDeltaV 1 1 hohmannBiParabolicRatio = 0 :=
    sub_eq_zero.mpr hohmannDeltaV_unit_hohmannBiParabolicRatio
  rw [hohmannDeltaV_sub_biParabolicDeltaV_unit hσ1, mul_eq_zero, or_iff_right hpref] at h0
  exact h0

/-- Uniqueness of `hohmannBiParabolicRatio` on $(1, \infty)$: any $\sigma > 1$ with equal
normalized Hohmann and bi-parabolic transfer costs equals `hohmannBiParabolicRatio`. -/
theorem eq_hohmannBiParabolicRatio_of_unit_eq {σ : ℝ} (hσ : 1 < σ)
    (heq : hohmannDeltaV 1 1 σ = biParabolicDeltaV 1 1 σ) :
    σ = hohmannBiParabolicRatio := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hσ1_1 : 1 < hohmannBiParabolicRatio := one_lt_hohmannBiParabolicRatio
  have hσ1_0 : 0 < hohmannBiParabolicRatio := zero_lt_one.trans hσ1_1
  have hgap0 : hohmannBiParabolicGap (Real.sqrt σ) = 0 := by
    have hpref : Real.sqrt 2 / Real.sqrt σ ≠ 0 :=
      (div_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr hσ0)).ne'
    have hsub : hohmannDeltaV 1 1 σ - biParabolicDeltaV 1 1 σ = 0 := sub_eq_zero.mpr heq
    rw [hohmannDeltaV_sub_biParabolicDeltaV_unit hσ0, mul_eq_zero, or_iff_right hpref] at hsub
    exact hsub
  have hu_mem : Real.sqrt σ ∈ Set.Ici (1 : ℝ) :=
    Set.mem_Ici.mpr ((Real.le_sqrt zero_le_one hσ0.le).mpr (by linarith))
  have hu1_mem : Real.sqrt hohmannBiParabolicRatio ∈ Set.Ici (1 : ℝ) :=
    Set.mem_Ici.mpr ((Real.le_sqrt zero_le_one hσ1_0.le).mpr (by linarith))
  have hueq : Real.sqrt σ = Real.sqrt hohmannBiParabolicRatio :=
    strictMonoOn_hohmannBiParabolicGap.injOn hu_mem hu1_mem
      (hgap0.trans hohmannBiParabolicGap_sqrt_hohmannBiParabolicRatio.symm)
  exact (Real.sqrt_inj hσ0.le hσ1_0.le).mp hueq

/-- Existence and uniqueness of `hohmannBiParabolicRatio` in $(1, \infty)$. -/
theorem existsUnique_hohmannBiParabolicRatio :
    ∃! σ : ℝ, 1 < σ ∧ hohmannDeltaV 1 1 σ = biParabolicDeltaV 1 1 σ :=
  ⟨hohmannBiParabolicRatio,
    ⟨one_lt_hohmannBiParabolicRatio, hohmannDeltaV_unit_hohmannBiParabolicRatio⟩,
    fun _ ⟨h1, heq⟩ ↦ eq_hohmannBiParabolicRatio_of_unit_eq h1 heq⟩

/-- For radius ratio $1 < r_f / r_0 < \sigma_1$, the Hohmann transfer has strictly smaller cost
than the bi-parabolic limit. -/
theorem hohmannDeltaV_lt_biParabolicDeltaV {mu r₀ r_f : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (h1 : 1 < r_f / r₀)
    (hlt : r_f / r₀ < hohmannBiParabolicRatio) :
    hohmannDeltaV mu r₀ r_f < biParabolicDeltaV mu r₀ r_f := by
  have hσ0 : 0 < r_f / r₀ := zero_lt_one.trans h1
  have hr_f : 0 < r_f := pos_of_div_pos hσ0 hr₀
  rw [hohmannDeltaV_eq_mul_unit hmu hr₀ hr_f, biParabolicDeltaV_eq_mul_unit hmu hr₀ hr_f]
  refine mul_lt_mul_of_pos_left ?_ (circularOrbitalSpeed_pos hmu hr₀)
  rw [← sub_neg, hohmannDeltaV_sub_biParabolicDeltaV_unit hσ0]
  refine mul_neg_of_pos_of_neg
    (div_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr hσ0)) ?_
  rw [← hohmannBiParabolicGap_sqrt_hohmannBiParabolicRatio]
  exact strictMonoOn_hohmannBiParabolicGap
    (Set.mem_Ici.mpr ((Real.le_sqrt zero_le_one hσ0.le).mpr (by linarith)))
    (Set.mem_Ici.mpr ((Real.le_sqrt zero_le_one
      (zero_lt_one.trans one_lt_hohmannBiParabolicRatio).le).mpr
      (by linarith [one_lt_hohmannBiParabolicRatio])))
    (Real.sqrt_lt_sqrt hσ0.le hlt)

/-- For radius ratio $r_f / r_0 > \sigma_1$, the bi-parabolic limit has strictly smaller cost than
the Hohmann transfer. -/
theorem biParabolicDeltaV_lt_hohmannDeltaV {mu r₀ r_f : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hgt : hohmannBiParabolicRatio < r_f / r₀) :
    biParabolicDeltaV mu r₀ r_f < hohmannDeltaV mu r₀ r_f := by
  have h1 : 1 < r_f / r₀ := one_lt_hohmannBiParabolicRatio.trans hgt
  have hσ0 : 0 < r_f / r₀ := zero_lt_one.trans h1
  have hr_f : 0 < r_f := pos_of_div_pos hσ0 hr₀
  have hσ1_0 : 0 < hohmannBiParabolicRatio := zero_lt_one.trans one_lt_hohmannBiParabolicRatio
  rw [hohmannDeltaV_eq_mul_unit hmu hr₀ hr_f, biParabolicDeltaV_eq_mul_unit hmu hr₀ hr_f]
  refine mul_lt_mul_of_pos_left ?_ (circularOrbitalSpeed_pos hmu hr₀)
  rw [← sub_pos, hohmannDeltaV_sub_biParabolicDeltaV_unit hσ0]
  refine mul_pos (div_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr hσ0)) ?_
  rw [← hohmannBiParabolicGap_sqrt_hohmannBiParabolicRatio]
  exact strictMonoOn_hohmannBiParabolicGap
    (Set.mem_Ici.mpr ((Real.le_sqrt zero_le_one hσ1_0.le).mpr
      (by linarith [one_lt_hohmannBiParabolicRatio])))
    (Set.mem_Ici.mpr ((Real.le_sqrt zero_le_one hσ0.le).mpr (by linarith)))
    (Real.sqrt_lt_sqrt hσ1_0.le hgt)

private def biEllipticCubic (σ : ℝ) : ℝ :=
  σ ^ 3 - 15 * σ ^ 2 - 9 * σ - 1

private lemma biEllipticCubic_neg_of_le_fifteen {σ : ℝ} (h1 : 1 < σ) (h15 : σ ≤ 15) :
    biEllipticCubic σ < 0 := by
  rw [biEllipticCubic]
  have h : σ ^ 3 - 15 * σ ^ 2 - 9 * σ - 1 = σ ^ 2 * (σ - 15) - 9 * σ - 1 := by ring
  rw [h]
  have hnonpos : σ ^ 2 * (σ - 15) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) (by linarith)
  linarith

private lemma strictMonoOn_biEllipticCubic :
    StrictMonoOn biEllipticCubic (Set.Ici 11) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [biEllipticCubic, biEllipticCubic]
  have hdiff : (b ^ 3 - 15 * b ^ 2 - 9 * b - 1) - (a ^ 3 - 15 * a ^ 2 - 9 * a - 1) =
      (b - a) * ((b - 11) ^ 2 + (a + b - 22) * (a + 7) + 24) := by ring
  have h1 : 0 ≤ (b - 11) ^ 2 := sq_nonneg (b - 11)
  have h2 : 0 ≤ (a + b - 22) * (a + 7) := mul_nonneg (by linarith) (by linarith)
  have hpos : 0 < (b - a) * ((b - 11) ^ 2 + (a + b - 22) * (a + 7) + 24) :=
    mul_pos (by linarith) (by linarith)
  linarith

private lemma exists_biEllipticCriticalRatio :
    ∃ σ ∈ Set.Ioo (15581 / 1000 : ℝ) (15582 / 1000 : ℝ),
      σ ^ 3 - 15 * σ ^ 2 - 9 * σ - 1 = 0 := by
  have hcont : ContinuousOn biEllipticCubic (Set.Icc (15581 / 1000 : ℝ) (15582 / 1000 : ℝ)) := by
    have hc : Continuous biEllipticCubic := by
      unfold biEllipticCubic
      exact (((continuous_pow 3).sub (continuous_const.mul (continuous_pow 2))).sub
        (continuous_const.mul continuous_id)).sub continuous_const
    exact hc.continuousOn
  have hfa : biEllipticCubic (15581 / 1000) < 0 := by
    rw [biEllipticCubic]
    norm_num
  have hfb : 0 < biEllipticCubic (15582 / 1000) := by
    rw [biEllipticCubic]
    norm_num
  obtain ⟨σ, hmem, hfσ⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hfa.le, hfb.le⟩
  refine ⟨σ, ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩, hfσ⟩
  · rintro rfl
    exact hfa.ne hfσ
  · rintro rfl
    exact hfb.ne' hfσ

/-- The Hoelker–Silber–Edelbaum universal bi-elliptic critical radius ratio
$\sigma_2 \approx 15.581718$, defined as the unique real root $\sigma > 1$ of
$\sigma^3 - 15\sigma^2 - 9\sigma - 1 = 0$. -/
noncomputable def biEllipticCriticalRatio : ℝ :=
  exists_biEllipticCriticalRatio.choose

/-- Rational enclosure $(15.581, 15.582)$ and cubic defining equation for
`biEllipticCriticalRatio`. -/
theorem biEllipticCriticalRatio_spec :
    (15.581 < biEllipticCriticalRatio ∧ biEllipticCriticalRatio < 15.582) ∧
      biEllipticCriticalRatio ^ 3 - 15 * biEllipticCriticalRatio ^ 2 -
        9 * biEllipticCriticalRatio - 1 = 0 := by
  rw [biEllipticCriticalRatio]
  obtain ⟨⟨hlow, hhigh⟩, heq⟩ := exists_biEllipticCriticalRatio.choose_spec
  exact ⟨⟨by linarith, by linarith⟩, heq⟩

/-- Lower rational bound $15.581 < \sigma_2$ for `biEllipticCriticalRatio`. -/
theorem biEllipticCriticalRatio_gt : 15.581 < biEllipticCriticalRatio :=
  biEllipticCriticalRatio_spec.1.1

/-- Upper rational bound $\sigma_2 < 15.582$ for `biEllipticCriticalRatio`. -/
theorem biEllipticCriticalRatio_lt : biEllipticCriticalRatio < 15.582 :=
  biEllipticCriticalRatio_spec.1.2

lemma hohmannBiParabolicRatio_lt_biEllipticCriticalRatio :
    hohmannBiParabolicRatio < biEllipticCriticalRatio := by
  linarith [hohmannBiParabolicRatio_lt, biEllipticCriticalRatio_gt]

lemma one_lt_biEllipticCriticalRatio : 1 < biEllipticCriticalRatio := by
  linarith [biEllipticCriticalRatio_gt]

/-- Cubic polynomial identity $\sigma_2^3 - 15\sigma_2^2 - 9\sigma_2 - 1 = 0$ satisfied by
`biEllipticCriticalRatio`. -/
theorem biEllipticCriticalRatio_cubic :
    biEllipticCriticalRatio ^ 3 - 15 * biEllipticCriticalRatio ^ 2 -
      9 * biEllipticCriticalRatio - 1 = 0 :=
  biEllipticCriticalRatio_spec.2

/-- Uniqueness of `biEllipticCriticalRatio` on $(1, \infty)$: any $\sigma > 1$ satisfying
$\sigma^3 - 15\sigma^2 - 9\sigma - 1 = 0$ equals `biEllipticCriticalRatio`. -/
theorem eq_biEllipticCriticalRatio_of_cubic {σ : ℝ} (hσ : 1 < σ)
    (hcub : σ ^ 3 - 15 * σ ^ 2 - 9 * σ - 1 = 0) :
    σ = biEllipticCriticalRatio := by
  by_cases h15 : σ ≤ 15
  · exfalso
    exact (biEllipticCubic_neg_of_le_fifteen hσ h15).ne hcub
  · push Not at h15
    have hmem : σ ∈ Set.Ici (11 : ℝ) := Set.mem_Ici.mpr (by linarith)
    have hmem2 : biEllipticCriticalRatio ∈ Set.Ici (11 : ℝ) :=
      Set.mem_Ici.mpr (by linarith [biEllipticCriticalRatio_gt])
    exact strictMonoOn_biEllipticCubic.injOn hmem hmem2
      (hcub.trans biEllipticCriticalRatio_cubic.symm)

/-- Existence and uniqueness of `biEllipticCriticalRatio` in $(1, \infty)$. -/
theorem existsUnique_biEllipticCriticalRatio :
    ∃! σ : ℝ, 1 < σ ∧ σ ^ 3 - 15 * σ ^ 2 - 9 * σ - 1 = 0 :=
  ⟨biEllipticCriticalRatio,
    ⟨one_lt_biEllipticCriticalRatio, biEllipticCriticalRatio_cubic⟩,
    fun _ ⟨h1, hcub⟩ ↦ eq_biEllipticCriticalRatio_of_cubic h1 hcub⟩

private lemma continuousAt_biEllipticDeltaV {mu r₀ r_f r_b : ℝ}
    (hr₀b : r₀ + r_b ≠ 0) (hrfb : r_f + r_b ≠ 0) (hrb : r_b ≠ 0) :
    ContinuousAt (fun x ↦ biEllipticDeltaV mu r₀ r_f x) r_b := by
  have hc1 : ContinuousAt (fun x : ℝ ↦ 2 * x / (r₀ + x)) r_b :=
    (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) hr₀b
  have hc2 : ContinuousAt (fun x : ℝ ↦ 2 * r_f / (r_f + x)) r_b :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) hrfb
  have hc3 : ContinuousAt (fun x : ℝ ↦ 2 * r₀ / (r₀ + x)) r_b :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) hr₀b
  have hc4 : ContinuousAt (fun x : ℝ ↦ mu / x) r_b :=
    continuousAt_const.div continuousAt_id hrb
  have hc5 : ContinuousAt (fun x : ℝ ↦ 2 * x / (r_f + x)) r_b :=
    (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) hrfb
  simp only [biEllipticDeltaV_def]
  exact (((hc1.sqrt.sub continuousAt_const).mul continuousAt_const).add
    ((hc2.sqrt.sub hc3.sqrt).mul hc4.sqrt)).add
    ((hc5.sqrt.sub continuousAt_const).mul continuousAt_const)

private lemma continuousOn_biEllipticDeltaV_unit {σ : ℝ} (hσ : 1 < σ) :
    ContinuousOn (fun γ ↦ biEllipticDeltaV 1 1 σ γ) (Set.Ici σ) := by
  intro γ hγ
  rw [Set.mem_Ici] at hγ
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hγ0 : 0 < γ := lt_of_lt_of_le hσ0 hγ
  exact (continuousAt_biEllipticDeltaV (by linarith) (by linarith) hγ0.ne').continuousWithinAt

private lemma gt_min_biEllipticDeltaV_unit {σ γ : ℝ} (hσ : 1 < σ) (hγ : σ < γ) :
    min (hohmannDeltaV 1 1 σ) (biParabolicDeltaV 1 1 σ) < biEllipticDeltaV 1 1 σ γ := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hbound : hohmannDeltaV 1 1 σ = biEllipticDeltaV 1 1 σ σ :=
    (biEllipticDeltaV_eq_hohmannDeltaV zero_lt_one zero_lt_one hσ).symm
  have hlim : Filter.Tendsto (fun x ↦ biEllipticDeltaV 1 1 σ x) Filter.atTop
      (nhds (biParabolicDeltaV 1 1 σ)) :=
    tendsto_biEllipticDeltaV_atTop zero_lt_one zero_lt_one hσ
  by_cases h9 : σ ≤ 9
  · have hmono : StrictMonoOn (fun x ↦ biEllipticDeltaV 1 1 σ x) (Set.Ici σ) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici σ) (continuousOn_biEllipticDeltaV_unit hσ) ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_biEllipticDeltaV_unit hσ hx).deriv]
      have hx0 : 0 < x := hσ0.trans hx
      rw [biEllipticSlope_pos_iff hσ0 hx0, biEllipticSlopeQuad_def]
      have hterm1 : 0 ≤ (9 - σ) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
      linarith [mul_pos (by linarith : 0 < 6 * (σ + 1)) hx0]
    have hlt : hohmannDeltaV 1 1 σ < biEllipticDeltaV 1 1 σ γ := by
      rw [hbound]
      exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hγ.le) hγ
    exact lt_of_le_of_lt (min_le_left _ _) hlt
  · push Not at h9
    let d := Real.sqrt (9 * (σ + 1) ^ 2 + (σ - 9) * (3 * σ + 1))
    have hden : 0 < σ - 9 := by linarith
    have hd_arg : 0 < 9 * (σ + 1) ^ 2 + (σ - 9) * (3 * σ + 1) := by positivity
    let γ₀ : ℝ := (3 * (σ + 1) + d) / (σ - 9)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hd_arg
    have hγ₀_pos : 0 < γ₀ := div_pos (by positivity) hden
    have hquad_factor : ∀ x : ℝ,
        biEllipticSlopeQuad σ x =
          (σ - 9) * (γ₀ - x) * (x + (d - 3 * (σ + 1)) / (σ - 9)) := by
      intro x
      have hsq_d : d ^ 2 = 9 * (σ + 1) ^ 2 + (σ - 9) * (3 * σ + 1) := Real.sq_sqrt hd_arg.le
      rw [biEllipticSlopeQuad_def]
      have h1 : (σ - 9) * (γ₀ - x) = 3 * (σ + 1) + d - x * (σ - 9) := by
        dsimp only [γ₀]
        field_simp [hden.ne']
      have h2 : (σ - 9) * (x + (d - 3 * (σ + 1)) / (σ - 9)) =
          x * (σ - 9) + d - 3 * (σ + 1) := by
        have hdiv : (σ - 9) * ((d - 3 * (σ + 1)) / (σ - 9)) = d - 3 * (σ + 1) :=
          mul_div_cancel₀ _ hden.ne'
        linarith
      apply mul_right_cancel₀ hden.ne'
      calc
        ((9 - σ) * x ^ 2 + 6 * (σ + 1) * x + (3 * σ + 1)) * (σ - 9)
          = (9 * (σ + 1) ^ 2 + (σ - 9) * (3 * σ + 1)) - (x * (σ - 9) - 3 * (σ + 1)) ^ 2 := by ring
        _ = d ^ 2 - (x * (σ - 9) - 3 * (σ + 1)) ^ 2 := by rw [← hsq_d]
        _ = (3 * (σ + 1) + d - x * (σ - 9)) * (x * (σ - 9) + d - 3 * (σ + 1)) := by ring
        _ = ((σ - 9) * (γ₀ - x)) * ((σ - 9) * (x + (d - 3 * (σ + 1)) / (σ - 9))) := by
              rw [← h1, ← h2]
        _ = (σ - 9) * (γ₀ - x) * (x + (d - 3 * (σ + 1)) / (σ - 9)) * (σ - 9) := by ring
    have hsecond_pos : ∀ x : ℝ, 0 < x → 0 < x + (d - 3 * (σ + 1)) / (σ - 9) := by
      intro x hx
      have hnum_pos : 0 < d - 3 * (σ + 1) := by
        dsimp only [d]
        rw [sub_pos, Real.lt_sqrt (by positivity)]
        have hpos_prod : 0 < (σ - 9) * (3 * σ + 1) := mul_pos hden (by positivity)
        linarith
      exact add_pos hx (div_pos hnum_pos hden)
    by_cases hle : γ ≤ γ₀
    · have hσ_lt_γ₀ : σ < γ₀ := lt_of_lt_of_le hγ hle
      have hmono : StrictMonoOn (fun x ↦ biEllipticDeltaV 1 1 σ x) (Set.Icc σ γ₀) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc σ γ₀)
          ((continuousOn_biEllipticDeltaV_unit hσ).mono Set.Icc_subset_Ici_self) ?_
        intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_biEllipticDeltaV_unit hσ hx.1).deriv]
        have hx0 : 0 < x := hσ0.trans hx.1
        rw [biEllipticSlope_pos_iff hσ0 hx0, hquad_factor x]
        exact mul_pos (mul_pos hden (by linarith [hx.2])) (hsecond_pos x hx0)
      have hlt : hohmannDeltaV 1 1 σ < biEllipticDeltaV 1 1 σ γ := by
        rw [hbound]
        exact hmono (Set.left_mem_Icc.mpr hσ_lt_γ₀.le) ⟨hγ.le, hle⟩ hγ
      exact lt_of_le_of_lt (min_le_left _ _) hlt
    · push Not at hle
      let m := max σ γ₀
      have hm_lt_γ : m < γ := max_lt hγ hle
      have hanti : StrictAntiOn (fun x ↦ biEllipticDeltaV 1 1 σ x) (Set.Ici m) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici m)
          ((continuousOn_biEllipticDeltaV_unit hσ).mono (Set.Ici_subset_Ici.mpr (le_max_left _ _)))
          ?_
        intro x hx
        rw [interior_Ici] at hx
        have hσx : σ < x := lt_of_le_of_lt (le_max_left _ _) hx
        have hγ₀x : γ₀ < x := lt_of_le_of_lt (le_max_right _ _) hx
        have hx0 : 0 < x := hσ0.trans hσx
        rw [(hasDerivAt_biEllipticDeltaV_unit hσ hσx).deriv]
        rw [biEllipticSlope_neg_iff hσ0 hx0, hquad_factor x]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hden (by linarith))
          (hsecond_pos x hx0)
      have hlt_γ1 : biEllipticDeltaV 1 1 σ (γ + 1) < biEllipticDeltaV 1 1 σ γ :=
        hanti (Set.mem_Ici.mpr hm_lt_γ.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
      have hle_lim : biParabolicDeltaV 1 1 σ ≤ biEllipticDeltaV 1 1 σ (γ + 1) := by
        refine le_of_tendsto hlim ?_
        filter_upwards [Filter.eventually_ge_atTop (γ + 1)] with x hx
        rcases eq_or_lt_of_le hx with rfl | hgt
        · exact le_rfl
        · exact (hanti (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hgt).le
      exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt hle_lim hlt_γ1)

/-- Part (ii)(c): when $1 < r_f / r_0 < \sigma_1$, the Hohmann transfer strictly outperforms every
exterior bi-elliptic transfer with intermediate apoapsis $r_b > r_f$. -/
theorem hohmannDeltaV_lt_biEllipticDeltaV {mu r₀ r_f r_b : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (h1 : 1 < r_f / r₀)
    (hlt : r_f / r₀ < hohmannBiParabolicRatio) (hr_b : r_f < r_b) :
    hohmannDeltaV mu r₀ r_f < biEllipticDeltaV mu r₀ r_f r_b := by
  have hσ0 : 0 < r_f / r₀ := zero_lt_one.trans h1
  have hr_f : 0 < r_f := by
    have := mul_pos hσ0 hr₀
    rwa [div_mul_cancel₀ _ hr₀.ne'] at this
  have hr_b_pos : 0 < r_b := hr_f.trans hr_b
  have hγ : r_f / r₀ < r_b / r₀ := (div_lt_div_iff_of_pos_right hr₀).mpr hr_b
  have hbp : hohmannDeltaV 1 1 (r_f / r₀) < biParabolicDeltaV 1 1 (r_f / r₀) := by
    simpa [circularOrbitalSpeed_one_one] using
      hohmannDeltaV_lt_biParabolicDeltaV zero_lt_one zero_lt_one
        (by simpa using h1) (by simpa using hlt)
  have hmin : min (hohmannDeltaV 1 1 (r_f / r₀)) (biParabolicDeltaV 1 1 (r_f / r₀)) =
      hohmannDeltaV 1 1 (r_f / r₀) := min_eq_left hbp.le
  have hunit := gt_min_biEllipticDeltaV_unit h1 hγ
  rw [hmin] at hunit
  rw [hohmannDeltaV_eq_mul_unit hmu hr₀ hr_f, biEllipticDeltaV_eq_mul_unit hmu hr₀ hr_f hr_b_pos]
  exact mul_lt_mul_of_pos_left hunit (circularOrbitalSpeed_pos hmu hr₀)

/-- Part (ii)(d): when $r_f / r_0 > \sigma_1$, there exists a threshold $R > r_f$ above which every
exterior bi-elliptic transfer with apoapsis $r_b > R$ strictly outperforms the Hohmann transfer. -/
theorem exists_gt_forall_biEllipticDeltaV_lt_hohmannDeltaV {mu r₀ r_f : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hgt : hohmannBiParabolicRatio < r_f / r₀) :
    ∃ R > r_f, ∀ r_b > R, biEllipticDeltaV mu r₀ r_f r_b < hohmannDeltaV mu r₀ r_f := by
  have h1 : 1 < r_f / r₀ := one_lt_hohmannBiParabolicRatio.trans hgt
  have hr₀_lt_rf : r₀ < r_f := (one_lt_div hr₀).mp h1
  have hbp_lt : biParabolicDeltaV mu r₀ r_f < hohmannDeltaV mu r₀ r_f :=
    biParabolicDeltaV_lt_hohmannDeltaV hmu hr₀ hgt
  have hlim := tendsto_biEllipticDeltaV_atTop hmu hr₀ hr₀_lt_rf
  have hev : ∀ᶠ r_b in Filter.atTop, biEllipticDeltaV mu r₀ r_f r_b < hohmannDeltaV mu r₀ r_f :=
    hlim.eventually (gt_mem_nhds hbp_lt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  refine ⟨max R₀ (r_f + 1), by linarith [le_max_right R₀ (r_f + 1)], fun r_b hrb ↦ ?_⟩
  exact hR₀ r_b (le_trans (le_max_left R₀ (r_f + 1)) hrb.le)

/-- Part (ii)(e): when $r_f / r_0 > \sigma_2$, every exterior bi-elliptic transfer with intermediate
apoapsis $r_b > r_f$ strictly outperforms the Hohmann transfer. -/
theorem biEllipticDeltaV_lt_hohmannDeltaV {mu r₀ r_f r_b : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hgt : biEllipticCriticalRatio < r_f / r₀)
    (hr_b : r_f < r_b) :
    biEllipticDeltaV mu r₀ r_f r_b < hohmannDeltaV mu r₀ r_f := by
  let σ := r_f / r₀
  have hσ_gt : biEllipticCriticalRatio < σ := hgt
  have hσ15 : 15.581 < σ := biEllipticCriticalRatio_gt.trans hσ_gt
  have hσ1 : 1 < σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hr_f : 0 < r_f := by
    have := mul_pos hσ0 hr₀
    rwa [div_mul_cancel₀ _ hr₀.ne'] at this
  have hr_b_pos : 0 < r_b := hr_f.trans hr_b
  have hγ : σ < r_b / r₀ := (div_lt_div_iff_of_pos_right hr₀).mpr hr_b
  have hcub_pos : 0 < σ ^ 3 - 15 * σ ^ 2 - 9 * σ - 1 := by
    have h0 := biEllipticCriticalRatio_cubic
    have hlt := strictMonoOn_biEllipticCubic
      (Set.mem_Ici.mpr (by linarith [biEllipticCriticalRatio_gt]))
      (Set.mem_Ici.mpr (by linarith)) hσ_gt
    rw [biEllipticCubic, biEllipticCubic, h0] at hlt
    exact hlt
  have hanti : StrictAntiOn (fun x ↦ biEllipticDeltaV 1 1 σ x) (Set.Ici σ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici σ) (continuousOn_biEllipticDeltaV_unit hσ1) ?_
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : 0 < x := hσ0.trans hx
    rw [(hasDerivAt_biEllipticDeltaV_unit hσ1 hx).deriv, biEllipticSlope_neg_iff hσ0 hx0]
    have hq_self : biEllipticSlopeQuad σ σ < 0 := by
      rw [biEllipticSlopeQuad_self]
      linarith
    have hq_diff : biEllipticSlopeQuad σ x - biEllipticSlopeQuad σ σ =
        (x - σ) * ((9 - σ) * (x + σ) + 6 * (σ + 1)) := by
      rw [biEllipticSlopeQuad_def, biEllipticSlopeQuad_def]
      ring
    have hslope_neg : (9 - σ) * (x + σ) + 6 * (σ + 1) < 0 := by
      have hx_gt : 2 * σ < x + σ := by linarith
      have h9σ : 9 - σ < 0 := by linarith
      have hmul : (9 - σ) * (x + σ) < (9 - σ) * (2 * σ) :=
        mul_lt_mul_of_neg_left hx_gt h9σ
      have hquad_σ : (9 - σ) * (2 * σ) + 6 * (σ + 1) < 0 := by
        nlinarith [hσ15]
      linarith
    have hdiff_neg : biEllipticSlopeQuad σ x - biEllipticSlopeQuad σ σ < 0 := by
      rw [hq_diff]
      exact mul_neg_of_pos_of_neg (by linarith) hslope_neg
    linarith
  have hunit : biEllipticDeltaV 1 1 σ (r_b / r₀) < hohmannDeltaV 1 1 σ := by
    rw [← biEllipticDeltaV_eq_hohmannDeltaV zero_lt_one zero_lt_one hσ1]
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hγ.le) hγ
  rw [biEllipticDeltaV_eq_mul_unit hmu hr₀ hr_f hr_b_pos, hohmannDeltaV_eq_mul_unit hmu hr₀ hr_f]
  exact mul_lt_mul_of_pos_left hunit (circularOrbitalSpeed_pos hmu hr₀)

/-- Intermediate separatrix existence: in the transitional regime
$\sigma_1 < r_f / r_0 < \sigma_2$, there exists a crossover apoapsis $r_b > r_f$ where the
exterior bi-elliptic transfer cost exactly equals the Hohmann transfer cost. -/
theorem exists_gt_biEllipticDeltaV_eq_hohmannDeltaV {mu r₀ r_f : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hgt : hohmannBiParabolicRatio < r_f / r₀)
    (hlt : r_f / r₀ < biEllipticCriticalRatio) :
    ∃ r_b > r_f, biEllipticDeltaV mu r₀ r_f r_b = hohmannDeltaV mu r₀ r_f := by
  let σ := r_f / r₀
  have hσ1 : 1 < σ := one_lt_hohmannBiParabolicRatio.trans hgt
  have hσ0 : 0 < σ := zero_lt_one.trans hσ1
  have hr₀_lt_rf : r₀ < r_f := (one_lt_div hr₀).mp hσ1
  have hr_f : 0 < r_f := hr₀.trans hr₀_lt_rf
  have hcub_neg : σ ^ 3 - 15 * σ ^ 2 - 9 * σ - 1 < 0 := by
    have h0 := biEllipticCriticalRatio_cubic
    have h11 : 11 ≤ σ := by linarith [hohmannBiParabolicRatio_gt, hgt]
    have hm := strictMonoOn_biEllipticCubic (Set.mem_Ici.mpr h11)
      (Set.mem_Ici.mpr (by linarith [biEllipticCriticalRatio_gt])) hlt
    rw [biEllipticCubic, biEllipticCubic, h0] at hm
    exact hm
  have hq_pos : 0 < biEllipticSlopeQuad σ σ := by
    rw [biEllipticSlopeQuad_self]
    linarith
  have hq_cont : Continuous (fun x ↦ biEllipticSlopeQuad σ x) := by
    unfold biEllipticSlopeQuad
    exact ((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const
  have hev_pos : ∀ᶠ x in nhds σ, 0 < biEllipticSlopeQuad σ x :=
    hq_cont.continuousAt.eventually (lt_mem_nhds hq_pos)
  rw [Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ, hδ, hball⟩ := hev_pos
  let γ₁ := σ + δ / 2
  have hσ_lt_γ₁ : σ < γ₁ := by dsimp [γ₁]; linarith
  have hmono : StrictMonoOn (fun x ↦ biEllipticDeltaV 1 1 σ x) (Set.Icc σ γ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc σ γ₁)
      ((continuousOn_biEllipticDeltaV_unit hσ1).mono Set.Icc_subset_Ici_self) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hσ0.trans hx.1
    rw [(hasDerivAt_biEllipticDeltaV_unit hσ1 hx.1).deriv, biEllipticSlope_pos_iff hσ0 hx0]
    refine hball ?_
    rw [Real.dist_eq, abs_of_pos (by linarith [hx.1])]
    dsimp [γ₁] at hx
    linarith [hx.2]
  have hval_gt_unit : hohmannDeltaV 1 1 σ < biEllipticDeltaV 1 1 σ γ₁ := by
    rw [← biEllipticDeltaV_eq_hohmannDeltaV zero_lt_one zero_lt_one hσ1]
    exact hmono (Set.left_mem_Icc.mpr hσ_lt_γ₁.le) (Set.right_mem_Icc.mpr hσ_lt_γ₁.le) hσ_lt_γ₁
  let r₁ := γ₁ * r₀
  have hr_f_lt_r₁ : r_f < r₁ := by
    dsimp [r₁]
    have hmul := mul_lt_mul_of_pos_right hσ_lt_γ₁ hr₀
    rwa [div_mul_cancel₀ _ hr₀.ne'] at hmul
  have hr₁_pos : 0 < r₁ := hr_f.trans hr_f_lt_r₁
  have hval_gt : hohmannDeltaV mu r₀ r_f < biEllipticDeltaV mu r₀ r_f r₁ := by
    rw [hohmannDeltaV_eq_mul_unit hmu hr₀ hr_f, biEllipticDeltaV_eq_mul_unit hmu hr₀ hr_f hr₁_pos]
    have hr₁_div : r₁ / r₀ = γ₁ := mul_div_cancel_right₀ γ₁ hr₀.ne'
    rw [hr₁_div]
    exact mul_lt_mul_of_pos_left hval_gt_unit (circularOrbitalSpeed_pos hmu hr₀)
  obtain ⟨R, _, hR_lt⟩ := exists_gt_forall_biEllipticDeltaV_lt_hohmannDeltaV hmu hr₀ hgt
  let r₂ := max R r₁ + 1
  have hr₁_le_r₂ : r₁ ≤ r₂ := by dsimp [r₂]; linarith [le_max_right R r₁]
  have hval_lt : biEllipticDeltaV mu r₀ r_f r₂ < hohmannDeltaV mu r₀ r_f :=
    hR_lt r₂ (by dsimp [r₂]; linarith [le_max_left R r₁])
  have hcont_be : ContinuousOn (fun x ↦ biEllipticDeltaV mu r₀ r_f x) (Set.Icc r₁ r₂) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hr₁_pos hx.1
    exact (continuousAt_biEllipticDeltaV (add_pos hr₀ hx_pos).ne' (add_pos hr_f hx_pos).ne'
      hx_pos.ne').continuousWithinAt
  obtain ⟨r_b, hmem, heq⟩ :=
    intermediate_value_Icc' hr₁_le_r₂ hcont_be ⟨hval_lt.le, hval_gt.le⟩
  exact ⟨r_b, lt_of_lt_of_le hr_f_lt_r₁ hmem.1, heq⟩

/-! ### Part (iii): Equal-radius inclined plane change vs. bi-elliptic excursion -/

/-- For inclination $i \in (0, \pi]$ satisfying $\sin(i / 2) > \sqrt{2} - 1$, the equal-radius
bi-parabolic escape-and-return limit has strictly smaller impulse cost than a single-impulse pure
inclination change at circular speed. -/
theorem biParabolicDeltaV_lt_inclinationDeltaV {mu r₀ inc : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hinc : inc ∈ Set.Ioc 0 Real.pi)
    (hsin : Real.sqrt 2 - 1 < Real.sin (inc / 2)) :
    biParabolicDeltaV mu r₀ r₀ < inclinationDeltaV (circularOrbitalSpeed mu r₀) inc := by
  have hvc : 0 < circularOrbitalSpeed mu r₀ := circularOrbitalSpeed_pos hmu hr₀
  have hsin_pos : 0 < Real.sin (inc / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hinc.1) (by linarith [hinc.2, Real.pi_pos])
  rw [biParabolicDeltaV_def, inclinationDeltaV_def, ← circularOrbitalSpeed_def]
  nlinarith

/-- As the intermediate apoapsis $r_b \to \infty$, the symmetric three-impulse bi-elliptic
inclination-change transfer cost converges to the equal-radius bi-parabolic cost
$\Delta v_{\mathrm{BP}}(\mu, r_0, r_0)$. -/
theorem tendsto_symmetricBiEllipticInclinationDeltaV_atTop {mu r₀ inc : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) :
    Filter.Tendsto (fun r_b ↦ symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc) Filter.atTop
      (nhds (biParabolicDeltaV mu r₀ r₀)) := by
  have hvc : 0 < circularOrbitalSpeed mu r₀ := circularOrbitalSpeed_pos hmu hr₀
  have hlim_div : Filter.Tendsto
      (fun r_b ↦ symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc / circularOrbitalSpeed mu r₀)
      Filter.atTop (nhds (2 * (Real.sqrt 2 - 1))) := by
    have h1 : Filter.Tendsto
        (fun r_b ↦ 2 * (Real.sqrt (2 * r_b / (r₀ + r_b)) - 1))
        Filter.atTop (nhds (2 * (Real.sqrt 2 - 1))) :=
      (((tendsto_two_mul_div_add_atTop r₀).sqrt).sub tendsto_const_nhds).const_mul 2
    have h2 : Filter.Tendsto
        (fun r_b ↦ 2 * Real.sin (inc / 2) * Real.sqrt (2 * r₀ ^ 2 / (r_b * (r₀ + r_b))))
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun r_b ↦ Real.sqrt (2 * r₀ ^ 2 / (r_b * (r₀ + r_b)))) Filter.atTop
          (nhds 0) := by
        simpa only [Real.sqrt_zero] using (tendsto_const_div_mul_add_atTop r₀ (2 * r₀ ^ 2)).sqrt
      simpa only [mul_zero] using hsq.const_mul (2 * Real.sin (inc / 2))
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' (Filter.Eventually.of_forall fun r_b ↦ ?_)
    dsimp only
    rw [symmetricBiEllipticInclinationDeltaV_def]
    field_simp [hvc.ne']
  have hmul := hlim_div.mul_const (circularOrbitalSpeed mu r₀)
  have hbp : 2 * (Real.sqrt 2 - 1) * circularOrbitalSpeed mu r₀ = biParabolicDeltaV mu r₀ r₀ := by
    rw [biParabolicDeltaV_def, circularOrbitalSpeed_def]
    ring
  rw [hbp] at hmul
  refine hmul.congr' (Filter.Eventually.of_forall fun r_b ↦ ?_)
  exact div_mul_cancel₀ _ hvc.ne'

/-- For inclination $i \in (0, \pi]$ satisfying $\sin(i / 2) > \sqrt{2} - 1$, there exists a
threshold radius $R > r_0$ such that every symmetric three-impulse bi-elliptic inclination-change
excursion with apoapsis $r_b > R$ has total impulse strictly smaller than a direct circular-orbit
plane change. -/
theorem exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt {mu r₀ inc : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hinc : inc ∈ Set.Ioc 0 Real.pi)
    (hsin : Real.sqrt 2 - 1 < Real.sin (inc / 2)) :
    ∃ R > r₀, ∀ r_b > R,
      symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc <
        inclinationDeltaV (circularOrbitalSpeed mu r₀) inc := by
  have hlt := biParabolicDeltaV_lt_inclinationDeltaV hmu hr₀ hinc hsin
  have hlim := tendsto_symmetricBiEllipticInclinationDeltaV_atTop (inc := inc) hmu hr₀
  have hev := hlim.eventually (gt_mem_nhds hlt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  refine ⟨max R₀ (r₀ + 1), by linarith [le_max_right R₀ (r₀ + 1)], fun r_b hrb ↦ ?_⟩
  exact hR₀ r_b (le_trans (le_max_left R₀ (r₀ + 1)) hrb.le)

/-- Concrete non-vacuity check: at inclination $i = \pi$, one has $i \in (0, \pi]$ and
$\sin(i / 2) = 1 > \sqrt{2} - 1$, so large-apoapsis bi-elliptic plane changes strictly outperform a
single circular-orbit plane reversal. -/
theorem exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt_pi {mu r₀ : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) :
    ∃ R > r₀, ∀ r_b > R,
      symmetricBiEllipticInclinationDeltaV mu r₀ r_b Real.pi <
        inclinationDeltaV (circularOrbitalSpeed mu r₀) Real.pi := by
  refine exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt hmu hr₀
    ⟨Real.pi_pos, le_rfl⟩ ?_
  rw [Real.sin_pi_div_two]
  have hsq2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' zero_lt_two]
    norm_num
  linarith

end Dynamics
end
