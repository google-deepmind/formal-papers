module

public import PaperLib.Dynamics.Kepler.Anomaly
public import PaperLib.Dynamics.Kepler.Conic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Perifocal Elliptic Orbits, Global Periodic Initial-Value Solutions, and Impulse Monotonicity

Coordinate-free perifocal elliptic Kepler trajectories on real inner-product spaces, global smooth
periodic solutions of the bound non-collinear Kepler initial-value problem, and orbital-period
monotonicity, unique target-period inversion, three-dimensional non-opposing angular-momentum
positivity, and separating sharpness results along collinear impulse segments.

## Main declarations

- `Dynamics.keplerMeanMotion`, `Dynamics.keplerMeanMotion_pos`,
  `Dynamics.keplerMeanMotion_mul_keplerPeriodOfSma`,
  `Dynamics.keplerPeriodOfSma_eq_two_pi_div_keplerMeanMotion`: Keplerian mean motion
  $n(\mu, a) = \sqrt{\mu / a^3}$ and period reciprocity.
- `Dynamics.perifocalKeplerOrbit`, `Dynamics.norm_perifocalKeplerOrbit`,
  `Dynamics.hasDerivAt_perifocalKeplerOrbit`, `Dynamics.deriv_perifocalKeplerOrbit`,
  `Dynamics.isKeplerSolutionOn_perifocalKeplerOrbit`, `Dynamics.visVivaEnergy_perifocalKeplerOrbit`,
  `Dynamics.keplerSemiMajorAxis_perifocalKeplerOrbit`,
  `Dynamics.keplerStatePeriod_perifocalKeplerOrbit`, `Dynamics.perifocalKeplerOrbit_periodic`,
  `Dynamics.deriv_perifocalKeplerOrbit_periodic`: perifocal elliptic Kepler curves, radial bounds,
  velocity, global ODE satisfaction, orbital invariants, and periodicity.
- `Dynamics.exists_periodic_isKeplerSolutionOn_of_visVivaEnergy_neg`, `Dynamics.boundKeplerOrbit`,
  `Dynamics.isKeplerSolutionOn_boundKeplerOrbit`, `Dynamics.boundKeplerOrbit_zero`,
  `Dynamics.deriv_boundKeplerOrbit_zero`, `Dynamics.boundKeplerOrbit_add_int_mul_period`,
  `Dynamics.deriv_boundKeplerOrbit_add_int_mul_period`: global periodic Keplerian trajectories
  solving $(r(0), \dot{r}(0)) = (r_0, v_0)$ for bound non-collinear states.
- `Dynamics.continuousOn_keplerStatePeriod_add_smul`,
  `Dynamics.strictMonoOn_keplerStatePeriod_add_smul_of_inner_nonneg`,
  `Dynamics.bijOn_keplerStatePeriod_add_smul_Ioo_of_inner_nonneg`,
  `Dynamics.existsUnique_mem_Ioo_keplerStatePeriod_eq_of_inner_nonneg`,
  `Dynamics.keplerStatePeriod_add_smul_eq_iff`,
  `Dynamics.strictAntiOn_keplerStatePeriod_add_smul_of_inner_add_nonpos`,
  `Dynamics.bijOn_keplerStatePeriod_add_smul_Ioo_of_inner_add_nonpos`,
  `Dynamics.existsUnique_mem_Ioo_keplerStatePeriod_eq_of_inner_add_nonpos`: prograde and retrograde
  period monotonicity, open-interval bijectivity, and unique target-period quadratic root.
- `Dynamics.keplerAngularMomentum3D_add_smul_ne_zero`,
  `Dynamics.isKeplerSolutionOn_boundKeplerOrbit_add_smul`,
  `Dynamics.keplerStatePeriod_add_smul_lt_min_endpoints`,
  `Dynamics.not_monotoneOn_keplerStatePeriod_add_smul`,
  `Dynamics.not_antitoneOn_keplerStatePeriod_add_smul`,
  `Dynamics.norm_laplaceRungeLenz_eq_one_of_visVivaEnergy_eq_zero`: three-dimensional non-opposing
  impulse angular-momentum positivity and separating sharpness phenomena.

## References

* Keziban Saloglu, Ehsan Taheri, *Classification and Feasibility Assessment of Infinitely Many
  Iso-Impulse Three-Dimensional Trajectories*, arXiv:2501.01583 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace

/-! ### Keplerian mean motion -/

section MeanMotion

/-- Keplerian mean motion $n(\mu, a) = \sqrt{\mu / a^3}$ for parameter $\mu$ and semi-major axis
$a$. -/
noncomputable def keplerMeanMotion (mu a : ℝ) : ℝ := Real.sqrt (mu / a ^ 3)

lemma keplerMeanMotion_def (mu a : ℝ) : keplerMeanMotion mu a = Real.sqrt (mu / a ^ 3) := by rfl

@[simp, grind =] lemma keplerMeanMotion_zero_left (a : ℝ) : keplerMeanMotion 0 a = 0 := by
  simp [keplerMeanMotion_def]

@[simp, grind =] lemma keplerMeanMotion_zero_right (mu : ℝ) : keplerMeanMotion mu 0 = 0 := by
  simp [keplerMeanMotion_def]

/-- Strict positivity of `Dynamics.keplerMeanMotion` for $\mu > 0$ and $a > 0$. -/
theorem keplerMeanMotion_pos {mu a : ℝ} (hmu : 0 < mu) (ha : 0 < a) : 0 < keplerMeanMotion mu a :=
  by rw [keplerMeanMotion_def]; exact Real.sqrt_pos.mpr (div_pos hmu (pow_pos ha 3))

/-- Squared mean-motion identity $n(\mu, a)^2 = \mu / a^3$ for $\mu \ge 0$ and $a \ge 0$. -/
theorem keplerMeanMotion_sq {mu a : ℝ} (hmu : 0 ≤ mu) (ha : 0 ≤ a) :
    keplerMeanMotion mu a ^ 2 = mu / a ^ 3 := by
  rw [keplerMeanMotion_def, Real.sq_sqrt (div_nonneg hmu (pow_nonneg ha 3))]

/-- Product reciprocity $n(\mu, a) T_{\mathrm{sma}}(\mu, a) = 2\pi$ for $\mu > 0$ and $a > 0$. -/
theorem keplerMeanMotion_mul_keplerPeriodOfSma {mu a : ℝ} (hmu : 0 < mu) (ha : 0 < a) :
    keplerMeanMotion mu a * keplerPeriodOfSma mu a = 2 * Real.pi := by
  rw [keplerMeanMotion_def, keplerPeriodOfSma_def,
    show Real.sqrt (mu / a ^ 3) * (2 * Real.pi * Real.sqrt (a ^ 3 / mu)) =
      2 * Real.pi * (Real.sqrt (mu / a ^ 3) * Real.sqrt (a ^ 3 / mu)) by ring,
    ← Real.sqrt_mul (div_nonneg hmu.le (pow_nonneg ha.le 3)),
    show mu / a ^ 3 * (a ^ 3 / mu) = 1 by field_simp [hmu.ne', ha.ne'], Real.sqrt_one, mul_one]

/-- Orbital period $T_{\mathrm{sma}}(\mu, a) = 2\pi / n(\mu, a)$ for $\mu > 0$ and $a > 0$. -/
theorem keplerPeriodOfSma_eq_two_pi_div_keplerMeanMotion {mu a : ℝ} (hmu : 0 < mu) (ha : 0 < a) :
    keplerPeriodOfSma mu a = 2 * Real.pi / keplerMeanMotion mu a := by
  rw [eq_div_iff (keplerMeanMotion_pos hmu ha).ne', mul_comm,
    keplerMeanMotion_mul_keplerPeriodOfSma hmu ha]

end MeanMotion

/-! ### Perifocal elliptic Kepler orbits -/

section PerifocalOrbitAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Perifocal elliptic Kepler curve
$r_{\mu, a, e, M_0, p, q}(t) = a(\cos E(t) - e) p + a\sqrt{1 - e^2} \sin E(t)\, q$, where
$E(t) = E_e(n(\mu, a) t + M_0)$. -/
noncomputable def perifocalKeplerOrbit (mu a e M₀ : ℝ) (p q : E) (t : ℝ) : E :=
  (a * (Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀)) - e)) • p +
    (a * Real.sqrt (1 - e ^ 2) *
      Real.sin (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))) • q

lemma perifocalKeplerOrbit_def (mu a e M₀ : ℝ) (p q : E) (t : ℝ) :
    perifocalKeplerOrbit mu a e M₀ p q t =
      (a * (Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀)) - e)) • p +
        (a * Real.sqrt (1 - e ^ 2) *
          Real.sin (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))) • q := by rfl

@[simp, grind =] lemma perifocalKeplerOrbit_zero_sma (mu e M₀ : ℝ) (p q : E) (t : ℝ) :
    perifocalKeplerOrbit mu 0 e M₀ p q t = 0 := by simp [perifocalKeplerOrbit_def]

/-- At $e = 0$ and $M_0 = 0$, `Dynamics.perifocalKeplerOrbit` reduces to
`Dynamics.circularKeplerOrbit`. -/
@[simp, grind =] theorem perifocalKeplerOrbit_zero_ecc_zero_phase (mu a : ℝ) (p q : E) (t : ℝ) :
    perifocalKeplerOrbit mu a 0 0 p q t = circularKeplerOrbit mu a p q t := by
  simp [perifocalKeplerOrbit_def, circularKeplerOrbit_def, keplerMeanMotion_def]

/-- **Periodicity of the perifocal elliptic Kepler position** with period
$T_{\mathrm{sma}}(\mu, a)$ ($\mu > 0$, $a > 0$, $e \in [0, 1)$). -/
theorem perifocalKeplerOrbit_periodic {mu a e : ℝ} (hmu : 0 < mu) (ha : 0 < a)
    (he0 : 0 ≤ e) (he1 : e < 1) (M₀ : ℝ) (p q : E) (t : ℝ) (k : ℤ) :
    perifocalKeplerOrbit mu a e M₀ p q (t + k * keplerPeriodOfSma mu a) =
      perifocalKeplerOrbit mu a e M₀ p q t := by
  have hM : keplerMeanMotion mu a * (t + k * keplerPeriodOfSma mu a) + M₀ =
      (keplerMeanMotion mu a * t + M₀) + k * (2 * Real.pi) := by
    rw [← keplerMeanMotion_mul_keplerPeriodOfSma hmu ha]; ring
  rw [perifocalKeplerOrbit_def, perifocalKeplerOrbit_def, hM,
    keplerEccentricAnomaly_add_int_mul_two_pi he0 he1, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

end PerifocalOrbitAlgebra

section PerifocalOrbitCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise velocity derivative of `Dynamics.perifocalKeplerOrbit` for $e \in [0, 1)$. -/
theorem hasDerivAt_perifocalKeplerOrbit {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (mu a M₀ : ℝ) (p q : E) (t : ℝ) :
    HasDerivAt (perifocalKeplerOrbit mu a e M₀ p q)
      ((a * keplerMeanMotion mu a /
          (1 - e * Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀)))) •
        (-Real.sin (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀)) • p +
          (Real.sqrt (1 - e ^ 2) *
            Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))) • q)) t := by
  set n : ℝ := keplerMeanMotion mu a; set M : ℝ := n * t + M₀
  set E₀ : ℝ := keplerEccentricAnomaly e M; set d : ℝ := 1 - e * Real.cos E₀
  have hM := (((hasDerivAt_id t).const_mul n).add_const M₀).congr_deriv (mul_one n)
  have hE : HasDerivAt (fun s : ℝ ↦ keplerEccentricAnomaly e (n * s + M₀)) (n / d) t :=
    ((hasDerivAt_keplerEccentricAnomaly he0 he1 M).comp t hM).congr_deriv (by dsimp [E₀, d]; ring)
  have hc₁ := ((hE.cos.sub_const e).const_mul a).congr_deriv (show a * (-Real.sin E₀ * (n / d)) =
    -(a * n / d) * Real.sin E₀ by ring)
  have hc₂ := (hE.sin.const_mul (a * Real.sqrt (1 - e ^ 2))).congr_deriv
    (show a * Real.sqrt (1 - e ^ 2) * (Real.cos E₀ * (n / d)) =
      (a * n / d) * (Real.sqrt (1 - e ^ 2) * Real.cos E₀) by ring)
  refine ((hc₁.smul_const p).add (hc₂.smul_const q)).congr_deriv ?_
  dsimp only [n, M, E₀, d]; module

/-- Velocity formula for `Dynamics.perifocalKeplerOrbit` at time $t \in \mathbb{R}$ ($e \in
[0, 1)$). -/
theorem deriv_perifocalKeplerOrbit {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (mu a M₀ : ℝ) (p q : E) (t : ℝ) :
    deriv (perifocalKeplerOrbit mu a e M₀ p q) t =
      (a * keplerMeanMotion mu a /
          (1 - e * Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀)))) •
        (-Real.sin (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀)) • p +
          (Real.sqrt (1 - e ^ 2) *
            Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))) • q) :=
  (hasDerivAt_perifocalKeplerOrbit he0 he1 mu a M₀ p q t).deriv

private lemma hasDerivAt_sin_div_one_sub_mul_cos {e θ : ℝ} (hd : 1 - e * Real.cos θ ≠ 0) :
    HasDerivAt (fun x ↦ Real.sin x / (1 - e * Real.cos x))
      ((Real.cos θ - e) / (1 - e * Real.cos θ) ^ 2) θ := by
  refine ((Real.hasDerivAt_sin θ).div
    ((hasDerivAt_const θ (1 : ℝ)).sub ((Real.hasDerivAt_cos θ).const_mul e)) hd).congr_deriv ?_
  dsimp only [Pi.sub_apply]; congr 1; linear_combination -e * Real.cos_sq_add_sin_sq θ

private lemma hasDerivAt_cos_div_one_sub_mul_cos {e θ : ℝ} (hd : 1 - e * Real.cos θ ≠ 0) :
    HasDerivAt (fun x ↦ Real.cos x / (1 - e * Real.cos x))
      (-Real.sin θ / (1 - e * Real.cos θ) ^ 2) θ := by
  refine ((Real.hasDerivAt_cos θ).div
    ((hasDerivAt_const θ (1 : ℝ)).sub ((Real.hasDerivAt_cos θ).const_mul e)) hd).congr_deriv ?_
  dsimp only [Pi.sub_apply]; congr 1; ring

private lemma hasDerivAt_deriv_perifocalKeplerOrbit {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (mu a M₀ : ℝ) (p q : E) (t : ℝ) :
    HasDerivAt (deriv (perifocalKeplerOrbit mu a e M₀ p q))
      (-(keplerMeanMotion mu a ^ 2 /
          (1 - e * Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))) ^ 3) •
        perifocalKeplerOrbit mu a e M₀ p q t) t := by
  set n := keplerMeanMotion mu a; set Ef := fun s ↦ keplerEccentricAnomaly e (n * s + M₀)
  have hd_ne : 1 - e * Real.cos (Ef t) ≠ 0 := one_sub_mul_cos_ne_zero he0 he1 (Ef t)
  rw [show deriv (perifocalKeplerOrbit mu a e M₀ p q) = fun s ↦
      (-(a * n * (Real.sin (Ef s) / (1 - e * Real.cos (Ef s))))) • p +
        (a * n * Real.sqrt (1 - e ^ 2) * (Real.cos (Ef s) / (1 - e * Real.cos (Ef s)))) • q by
    funext s; rw [deriv_perifocalKeplerOrbit he0 he1 mu a M₀ p q s]; dsimp only [n, Ef]; module]
  have hM := (((hasDerivAt_id t).const_mul n).add_const M₀).congr_deriv (mul_one n)
  have hE : HasDerivAt Ef (n / (1 - e * Real.cos (Ef t))) t :=
    ((hasDerivAt_keplerEccentricAnomaly he0 he1 (n * t + M₀)).comp t hM).congr_deriv (by ring)
  have hc₁ := (((hasDerivAt_sin_div_one_sub_mul_cos hd_ne).comp t hE).const_mul (a * n)).neg
  have hc₂ := ((hasDerivAt_cos_div_one_sub_mul_cos hd_ne).comp t hE).const_mul
    (a * n * Real.sqrt (1 - e ^ 2))
  refine ((hc₁.smul_const p).add (hc₂.smul_const q)).congr_deriv ?_
  rw [perifocalKeplerOrbit_def]; dsimp only [n, Ef]
  rw [div_mul_div_comm, div_mul_div_comm,
    show (1 - e * Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))) ^ 2 *
      (1 - e * Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))) =
      (1 - e * Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))) ^ 3 by ring]
  module

/-- **Periodicity of the perifocal elliptic Kepler velocity** with period
$T_{\mathrm{sma}}(\mu, a)$ ($\mu > 0$, $a > 0$, $e \in [0, 1)$). -/
theorem deriv_perifocalKeplerOrbit_periodic {mu a e : ℝ} (hmu : 0 < mu) (ha : 0 < a)
    (he0 : 0 ≤ e) (he1 : e < 1) (M₀ : ℝ) (p q : E) (t : ℝ) (k : ℤ) :
    deriv (perifocalKeplerOrbit mu a e M₀ p q) (t + k * keplerPeriodOfSma mu a) =
      deriv (perifocalKeplerOrbit mu a e M₀ p q) t := by
  have hshift : (fun s ↦ perifocalKeplerOrbit mu a e M₀ p q (s + k * keplerPeriodOfSma mu a)) =
      perifocalKeplerOrbit mu a e M₀ p q :=
    funext fun s ↦ perifocalKeplerOrbit_periodic hmu ha he0 he1 M₀ p q s k
  rw [← deriv_comp_add_const (perifocalKeplerOrbit mu a e M₀ p q) (k * keplerPeriodOfSma mu a) t,
    hshift]

end PerifocalOrbitCalculus

section PerifocalOrbitInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_orthog_linComb {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) (c₁ c₂ : ℝ) : ‖c₁ • p + c₂ • q‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hpq, mul_zero, mul_zero,
    mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hp, hq, mul_one,
    mul_one, sq_abs, sq_abs]

private lemma one_sub_sq_nonneg {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) : 0 ≤ 1 - e ^ 2 := by nlinarith

/-- **Orbital radius along a perifocal elliptic Kepler orbit**: for orthonormal $p, q \in E$,
$a \ge 0$, and $e \in [0, 1)$, $\|r(t)\| = a(1 - e \cos E(t))$. -/
theorem norm_perifocalKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0)
    {a e : ℝ} (ha : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e < 1) (mu M₀ t : ℝ) :
    ‖perifocalKeplerOrbit mu a e M₀ p q t‖ =
      a * (1 - e * Real.cos (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))) := by
  set E₀ := keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀)
  have hd_pos : 0 < 1 - e * Real.cos E₀ := one_sub_mul_cos_pos he0 he1 E₀
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ha hd_pos.le)).mp ?_
  rw [perifocalKeplerOrbit_def, norm_sq_orthog_linComb hp hq hpq]
  dsimp only [E₀]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (one_sub_sq_nonneg he0 he1)]
  linear_combination a ^ 2 * (1 - e ^ 2) *
    Real.cos_sq_add_sin_sq (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))

/-- **Periapsis lower bound** $a(1 - e) \le \|r(t)\|$ along `Dynamics.perifocalKeplerOrbit`
($a \ge 0$, $e \in [0, 1)$, $p, q$ orthonormal). -/
theorem mul_one_sub_le_norm_perifocalKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {a e : ℝ} (ha : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e < 1) (mu M₀ t : ℝ) :
    a * (1 - e) ≤ ‖perifocalKeplerOrbit mu a e M₀ p q t‖ := by
  rw [norm_perifocalKeplerOrbit hp hq hpq ha he0 he1 mu M₀ t]
  exact mul_le_mul_of_nonneg_left (le_one_sub_mul_cos he0 _) ha

/-- **Strict collision-freeness** $0 < \|r(t)\|$ along `Dynamics.perifocalKeplerOrbit` ($a > 0$,
$e \in [0, 1)$, $p, q$ orthonormal). -/
theorem norm_perifocalKeplerOrbit_pos {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0)
    {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (mu M₀ t : ℝ) :
    0 < ‖perifocalKeplerOrbit mu a e M₀ p q t‖ :=
  lt_of_lt_of_le (mul_pos ha (sub_pos.mpr he1))
    (mul_one_sub_le_norm_perifocalKeplerOrbit hp hq hpq ha.le he0 he1 mu M₀ t)

/-- **Global perifocal elliptic Keplerian solution**: for orthonormal $p, q \in E$, $\mu > 0$,
$a > 0$, and $e \in [0, 1)$, `Dynamics.perifocalKeplerOrbit mu a e M₀ p q` solves the Kepler ODE
on $\mathbb{R}$. -/
theorem isKeplerSolutionOn_perifocalKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {mu a e : ℝ} (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (M₀ : ℝ) : IsKeplerSolutionOn mu (perifocalKeplerOrbit mu a e M₀ p q) Set.univ := by
  rw [isKeplerSolutionOn_iff]
  intro t _
  refine ⟨norm_ne_zero_iff.mp (norm_perifocalKeplerOrbit_pos hp hq hpq ha he0 he1 mu M₀ t).ne',
    (hasDerivAt_perifocalKeplerOrbit he0 he1 mu a M₀ p q t).differentiableAt,
    (hasDerivAt_deriv_perifocalKeplerOrbit he0 he1 mu a M₀ p q t).congr_deriv ?_⟩
  rw [keplerAccel_def, norm_perifocalKeplerOrbit hp hq hpq ha.le he0 he1 mu M₀ t,
    keplerMeanMotion_sq hmu.le ha.le]; congr 1
  have hd := one_sub_mul_cos_ne_zero he0 he1
    (keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀))
  field_simp [ha.ne', hd]

/-- **Specific mechanical energy** $\mathcal{E}_\mu(r(t), \dot{r}(t)) = -\mu / (2 a)$ along
`Dynamics.perifocalKeplerOrbit` ($\mu > 0$, $a > 0$, $e \in [0, 1)$, $p, q$ orthonormal). -/
theorem visVivaEnergy_perifocalKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {mu a e : ℝ} (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (M₀ t : ℝ) : visVivaEnergy mu (perifocalKeplerOrbit mu a e M₀ p q t)
      (deriv (perifocalKeplerOrbit mu a e M₀ p q) t) = -mu / (2 * a) := by
  let E₀ := keplerEccentricAnomaly e (keplerMeanMotion mu a * t + M₀)
  have hd : 1 - e * Real.cos E₀ ≠ 0 := one_sub_mul_cos_ne_zero he0 he1 E₀
  have hvel_sq : ‖deriv (perifocalKeplerOrbit mu a e M₀ p q) t‖ ^ 2 =
      mu * (1 + e * Real.cos E₀) / (a * (1 - e * Real.cos E₀)) := by
    rw [deriv_perifocalKeplerOrbit he0 he1 mu a M₀ p q t]
    change ‖(a * keplerMeanMotion mu a / (1 - e * Real.cos E₀)) •
      (-Real.sin E₀ • p + (Real.sqrt (1 - e ^ 2) * Real.cos E₀) • q)‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_orthog_linComb hp hq hpq, neg_sq,
      mul_pow, Real.sq_sqrt (one_sub_sq_nonneg he0 he1),
      show Real.sin E₀ ^ 2 + (1 - e ^ 2) * Real.cos E₀ ^ 2 =
        (1 - e * Real.cos E₀) * (1 + e * Real.cos E₀) by
        linear_combination Real.cos_sq_add_sin_sq E₀,
      div_pow, mul_pow, keplerMeanMotion_sq hmu.le ha.le]
    field_simp [ha.ne', hd]
  rw [visVivaEnergy_def, hvel_sq, norm_perifocalKeplerOrbit hp hq hpq ha.le he0 he1 mu M₀ t]
  change (mu * (1 + e * Real.cos E₀) / (a * (1 - e * Real.cos E₀))) / 2 -
    mu / (a * (1 - e * Real.cos E₀)) = -mu / (2 * a)
  field_simp [ha.ne', hd]; ring

/-- **Semi-major axis** $a_\mu(r(t), \dot{r}(t)) = a$ along `Dynamics.perifocalKeplerOrbit`
($\mu > 0$, $a > 0$, $e \in [0, 1)$, $p, q$ orthonormal). -/
theorem keplerSemiMajorAxis_perifocalKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {mu a e : ℝ} (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (M₀ t : ℝ) : keplerSemiMajorAxis mu (perifocalKeplerOrbit mu a e M₀ p q t)
      (deriv (perifocalKeplerOrbit mu a e M₀ p q) t) = a := by
  rw [keplerSemiMajorAxis_def, visVivaEnergy_perifocalKeplerOrbit hp hq hpq hmu ha he0 he1 M₀ t]
  field_simp [hmu.ne', ha.ne']

/-- **State orbital period** $T_\mu(r(t), \dot{r}(t)) = T_{\mathrm{sma}}(\mu, a)$ along
`Dynamics.perifocalKeplerOrbit` ($\mu > 0$, $a > 0$, $e \in [0, 1)$, $p, q$ orthonormal). -/
theorem keplerStatePeriod_perifocalKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {mu a e : ℝ} (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (M₀ t : ℝ) : keplerStatePeriod mu (perifocalKeplerOrbit mu a e M₀ p q t)
      (deriv (perifocalKeplerOrbit mu a e M₀ p q) t) = keplerPeriodOfSma mu a := by
  rw [keplerStatePeriod_def,
    keplerSemiMajorAxis_perifocalKeplerOrbit hp hq hpq hmu ha he0 he1 M₀ t]

/-- **Mean-motion form of state orbital period** $T_\mu(r(t), \dot{r}(t)) = 2\pi / n(\mu, a)$ along
`Dynamics.perifocalKeplerOrbit` ($\mu > 0$, $a > 0$, $e \in [0, 1)$, $p, q$ orthonormal). -/
theorem keplerStatePeriod_perifocalKeplerOrbit_eq_div {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {mu a e : ℝ} (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (M₀ t : ℝ) : keplerStatePeriod mu (perifocalKeplerOrbit mu a e M₀ p q t)
      (deriv (perifocalKeplerOrbit mu a e M₀ p q) t) = 2 * Real.pi / keplerMeanMotion mu a := by
  rw [keplerStatePeriod_perifocalKeplerOrbit hp hq hpq hmu ha he0 he1 M₀ t,
    keplerPeriodOfSma_eq_two_pi_div_keplerMeanMotion hmu ha]

end PerifocalOrbitInnerProduct

/-! ### Global periodic initial-value solutions for bound non-collinear states -/

section BoundPeriodicIVP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_cos_eq_and_sin_eq {c₀ s₀ : ℝ} (h : c₀ ^ 2 + s₀ ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c₀ ∧ Real.sin θ = s₀ := by
  have hc_sq : c₀ ^ 2 ≤ 1 := by linarith [sq_nonneg s₀]
  have hs_sq : 1 - c₀ ^ 2 = s₀ ^ 2 := by linarith
  by_cases hs : 0 ≤ s₀
  · exact ⟨Real.arccos c₀, Real.cos_arccos (by nlinarith) (by nlinarith),
      by rw [Real.sin_arccos, hs_sq, Real.sqrt_sq hs]⟩
  · push Not at hs
    exact ⟨-Real.arccos c₀, by rw [Real.cos_neg, Real.cos_arccos (by nlinarith) (by nlinarith)],
      by rw [Real.sin_neg, Real.sin_arccos, hs_sq, Real.sqrt_sq_eq_abs, abs_of_neg hs, neg_neg]⟩

private lemma laplaceRungeLenz_eq_of_sma {mu : ℝ} (hmu : 0 < mu) {r₀ v₀ : E}
    (hE : visVivaEnergy mu r₀ v₀ < 0) : laplaceRungeLenz mu r₀ v₀ =
      (1 / ‖r₀‖ - 1 / keplerSemiMajorAxis mu r₀ v₀) • r₀ - (⟪r₀, v₀⟫_ℝ / mu) • v₀ := by
  have ha := keplerSemiMajorAxis_pos hmu hE
  have hr₀ := norm_ne_zero_iff.mpr (ne_zero_of_visVivaEnergy_neg hE)
  have hEv := visVivaEnergy_eq_neg_div_two_keplerSemiMajorAxis hmu hE
  rw [visVivaEnergy_def] at hEv; rw [laplaceRungeLenz_def]; congr 2
  field_simp [hmu.ne', ha.ne', hr₀] at hEv ⊢; linarith

private lemma keplerAngularMomentumSq_eq_mul_one_sub_ecc_sq {mu : ℝ} (hmu : 0 < mu) {r₀ v₀ : E}
    (hE : visVivaEnergy mu r₀ v₀ < 0) : keplerAngularMomentumSq r₀ v₀ =
      mu * keplerSemiMajorAxis mu r₀ v₀ * (1 - ‖laplaceRungeLenz mu r₀ v₀‖ ^ 2) := by
  have ha := keplerSemiMajorAxis_pos hmu hE
  have hid := norm_laplaceRungeLenz_sq_sub_one hmu.ne' (ne_zero_of_visVivaEnergy_neg hE) v₀
  rw [visVivaEnergy_eq_neg_div_two_keplerSemiMajorAxis hmu hE] at hid
  field_simp [hmu.ne', ha.ne'] at hid ⊢; linarith

private lemma inner_right_laplaceRungeLenz (mu : ℝ) (r₀ v₀ : E) :
    ⟪v₀, laplaceRungeLenz mu r₀ v₀⟫_ℝ = -(⟪r₀, v₀⟫_ℝ / ‖r₀‖) := by
  rw [laplaceRungeLenz_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v₀ r₀]
  by_cases hmu : mu = 0
  · subst hmu; simp [div_eq_inv_mul]
  · field_simp [hmu]; ring

private lemma norm_planar_rot_sq {r₀ v₀ u : E} {α β : ℝ} (hu : u = α • r₀ + β • v₀) :
    ‖⟪r₀, u⟫_ℝ • v₀ - ⟪v₀, u⟫_ℝ • r₀‖ ^ 2 = keplerAngularMomentumSq r₀ v₀ * ‖u‖ ^ 2 := by
  have hr_u : ⟪r₀, u⟫_ℝ = α * ‖r₀‖ ^ 2 + β * ⟪r₀, v₀⟫_ℝ := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hv_u : ⟪v₀, u⟫_ℝ = α * ⟪r₀, v₀⟫_ℝ + β * ‖v₀‖ ^ 2 := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v₀ r₀]
  have hu_sq : ‖u‖ ^ 2 = α ^ 2 * ‖r₀‖ ^ 2 + 2 * α * β * ⟪r₀, v₀⟫_ℝ + β ^ 2 * ‖v₀‖ ^ 2 := by
    rw [hu, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_comm r₀ v₀,
    keplerAngularMomentumSq_def, hr_u, hv_u, hu_sq]; ring

private lemma linComb_two_basis (c₁ c₂ α β A B : ℝ) (r₀ v₀ : E) :
    c₁ • (α • r₀ - β • v₀) + c₂ • (A • v₀ + B • r₀) =
      (c₁ * α + c₂ * B) • r₀ + (c₂ * A - c₁ * β) • v₀ := by module

private lemma exists_perifocal_zero_ecc {mu : ℝ} (hmu : 0 < mu) {r₀ v₀ : E}
    (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0)
    (he : ‖laplaceRungeLenz mu r₀ v₀‖ = 0) :
    ∃ (e M₀ : ℝ) (p q : E), 0 ≤ e ∧ e < 1 ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p, q⟫_ℝ = 0 ∧
      perifocalKeplerOrbit mu (keplerSemiMajorAxis mu r₀ v₀) e M₀ p q 0 = r₀ ∧
      deriv (perifocalKeplerOrbit mu (keplerSemiMajorAxis mu r₀ v₀) e M₀ p q) 0 = v₀ := by
  set a := keplerSemiMajorAxis mu r₀ v₀
  have ha : 0 < a := keplerSemiMajorAxis_pos hmu hE
  have hr_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr (ne_zero_of_visVivaEnergy_neg hE)
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr (by simpa using hli.ne_zero (1 : Fin 2))
  have hlin : (1 / ‖r₀‖ - 1 / a) • r₀ + (-(⟪r₀, v₀⟫_ℝ / mu)) • v₀ = 0 := by
    have he_eq : (1 / ‖r₀‖ - 1 / a) • r₀ - (⟪r₀, v₀⟫_ℝ / mu) • v₀ = 0 := by
      rw [← laplaceRungeLenz_eq_of_sma hmu hE, norm_eq_zero.mp he]
    rw [← he_eq]; module
  obtain ⟨hcoef_r, hcoef_v⟩ := LinearIndependent.pair_iff.mp hli _ _ hlin
  have hr_eq_a : ‖r₀‖ = a := by
    have : 1 / ‖r₀‖ = 1 / a := sub_eq_zero.mp hcoef_r
    field_simp [hr_pos.ne', ha.ne'] at this; linarith
  have hrv_zero : ⟪r₀, v₀⟫_ℝ = 0 :=
    (div_eq_zero_iff.mp (neg_eq_zero.mp hcoef_v)).resolve_right hmu.ne'
  have hv_eq : ‖v₀‖ = a * keplerMeanMotion mu a := by
    have hH : keplerAngularMomentumSq r₀ v₀ = mu * a * (1 - ‖laplaceRungeLenz mu r₀ v₀‖ ^ 2) :=
      keplerAngularMomentumSq_eq_mul_one_sub_ecc_sq hmu hE
    rw [he, keplerAngularMomentumSq_def, hr_eq_a, hrv_zero] at hH
    refine (sq_eq_sq₀ hv_pos.le (mul_nonneg ha.le (keplerMeanMotion_pos hmu ha).le)).mp ?_
    rw [mul_pow, keplerMeanMotion_sq hmu.le ha.le]; field_simp [ha.ne']; nlinarith
  refine ⟨0, 0, ‖r₀‖⁻¹ • r₀, ‖v₀‖⁻¹ • v₀, le_rfl, zero_lt_one,
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne'],
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'],
    by rw [real_inner_smul_left, real_inner_smul_right, hrv_zero, mul_zero, mul_zero],
    by rw [perifocalKeplerOrbit_zero_ecc_zero_phase, circularKeplerOrbit_zero, smul_smul,
      ← hr_eq_a, mul_inv_cancel₀ hr_pos.ne', one_smul], ?_⟩
  rw [deriv_perifocalKeplerOrbit le_rfl zero_lt_one, mul_zero, zero_add,
    keplerEccentricAnomaly_zero_right, Real.cos_zero, Real.sin_zero, zero_mul, sub_zero, div_one,
    neg_zero, zero_smul, zero_add, show Real.sqrt (1 - (0 : ℝ) ^ 2) * 1 = 1 by norm_num,
    one_smul, ← hv_eq, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]

private lemma exists_perifocal_pos_ecc {mu : ℝ} (hmu : 0 < mu) {r₀ v₀ : E}
    (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0)
    (he_ne : ‖laplaceRungeLenz mu r₀ v₀‖ ≠ 0) :
    ∃ (e M₀ : ℝ) (p q : E), 0 ≤ e ∧ e < 1 ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p, q⟫_ℝ = 0 ∧
      perifocalKeplerOrbit mu (keplerSemiMajorAxis mu r₀ v₀) e M₀ p q 0 = r₀ ∧
      deriv (perifocalKeplerOrbit mu (keplerSemiMajorAxis mu r₀ v₀) e M₀ p q) 0 = v₀ := by
  set a := keplerSemiMajorAxis mu r₀ v₀; set eVec := laplaceRungeLenz mu r₀ v₀; set e := ‖eVec‖
  set H := Real.sqrt (keplerAngularMomentumSq r₀ v₀); set w := ⟪r₀, eVec⟫_ℝ • v₀ - ⟪v₀, eVec⟫_ℝ • r₀
  set c₀ := e⁻¹ * (1 - ‖r₀‖ / a); set s₀ := ⟪r₀, v₀⟫_ℝ / (e * Real.sqrt (mu * a))
  have ha : 0 < a := keplerSemiMajorAxis_pos hmu hE
  have hr₀ : r₀ ≠ 0 := ne_zero_of_visVivaEnergy_neg hE
  have hr_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀
  have he_pos : 0 < e := lt_of_le_of_ne (norm_nonneg eVec) he_ne.symm
  have he1 : e < 1 := (visVivaEnergy_neg_iff_norm_laplaceRungeLenz_lt_one hmu.ne' hli).mp hE
  have hH_sq_pos := keplerAngularMomentumSq_pos_iff_linearIndependent.mpr hli
  have hH_pos : 0 < H := Real.sqrt_pos.mpr hH_sq_pos
  have hH_sq : keplerAngularMomentumSq r₀ v₀ = mu * a * (1 - e ^ 2) :=
    keplerAngularMomentumSq_eq_mul_one_sub_ecc_sq hmu hE
  have hH_eq : H = Real.sqrt (mu * a) * Real.sqrt (1 - e ^ 2) := by
    dsimp only [H]; rw [hH_sq, Real.sqrt_mul (mul_nonneg hmu.le ha.le)]
  have heVec_exp : eVec = (1 / ‖r₀‖ - 1 / a) • r₀ - (⟪r₀, v₀⟫_ℝ / mu) • v₀ :=
    laplaceRungeLenz_eq_of_sma hmu hE
  have hw_norm : ‖w‖ = e * H := (sq_eq_sq₀ (norm_nonneg w) (mul_pos he_pos hH_pos).le).mp <| by
    have he_lin : eVec = (1 / ‖r₀‖ - 1 / a) • r₀ + (-(⟪r₀, v₀⟫_ℝ / mu)) • v₀ := by
      rw [heVec_exp]; module
    rw [norm_planar_rot_sq he_lin, mul_pow, Real.sq_sqrt hH_sq_pos.le, mul_comm]
  have hrv_sq : ⟪r₀, v₀⟫_ℝ ^ 2 = ‖r₀‖ ^ 2 * (mu * (2 / ‖r₀‖ - 1 / a)) - mu * a * (1 - e ^ 2) := by
    have hEv : visVivaEnergy mu r₀ v₀ = -mu / (2 * a) :=
      visVivaEnergy_eq_neg_div_two_keplerSemiMajorAxis hmu hE
    rw [visVivaEnergy_def] at hEv
    have hv_sq : ‖v₀‖ ^ 2 = mu * (2 / ‖r₀‖ - 1 / a) := by
      field_simp [hmu.ne', ha.ne', hr_pos.ne'] at hEv ⊢; linarith
    have hH_def := keplerAngularMomentumSq_def r₀ v₀; rw [hH_sq, hv_sq] at hH_def; linarith
  have hdet : (a * (1 - e ^ 2) - ‖r₀‖) * (1 / ‖r₀‖ - 1 / a) + ⟪r₀, v₀⟫_ℝ ^ 2 / (mu * ‖r₀‖) =
      e ^ 2 := by rw [hrv_sq]; field_simp [hmu.ne', ha.ne', hr_pos.ne']; ring
  obtain ⟨E₀, hcos, hsin⟩ := exists_cos_eq_and_sin_eq (c₀ := c₀) (s₀ := s₀) <| by
    dsimp [c₀, s₀]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hmu.le ha.le), hrv_sq]
    field_simp [he_pos.ne', hmu.ne', ha.ne', hr_pos.ne']; ring
  have hE_zero : keplerEccentricAnomaly e (keplerMeanMotion mu a * 0 + keplerMeanAnomaly e E₀) =
      E₀ := by rw [mul_zero, zero_add, keplerEccentricAnomaly_keplerMeanAnomaly he_pos.le he1]
  have hw_exp : w = (a * (1 - e ^ 2) - ‖r₀‖) • v₀ + (⟪r₀, v₀⟫_ℝ / ‖r₀‖) • r₀ := by
    have hr_e : ⟪r₀, eVec⟫_ℝ = a * (1 - e ^ 2) - ‖r₀‖ := by
      rw [inner_laplaceRungeLenz_left hmu.ne' hr₀ v₀, hH_sq]; field_simp [hmu.ne']
    dsimp only [w]; rw [hr_e, inner_right_laplaceRungeLenz mu r₀ v₀]; module
  have hrt_pos : 0 < Real.sqrt (1 - e ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hmua_pos : 0 < Real.sqrt (mu * a) := Real.sqrt_pos.mpr (mul_pos hmu ha)
  refine ⟨e, keplerMeanAnomaly e E₀, e⁻¹ • eVec, (e * H)⁻¹ • w, he_pos.le, he1,
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le), inv_mul_cancel₀ he_pos.ne'],
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos he_pos hH_pos).le), hw_norm,
      inv_mul_cancel₀ (mul_pos he_pos hH_pos).ne'],
    by dsimp only [w]; rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm eVec v₀,
      real_inner_comm eVec r₀]; ring, ?_, ?_⟩
  · rw [perifocalKeplerOrbit_def, hE_zero, hcos, hsin, smul_smul, smul_smul, hw_exp, heVec_exp,
      linComb_two_basis,
      show a * (c₀ - e) * e⁻¹ = (a * (1 - e ^ 2) - ‖r₀‖) / e ^ 2 by
        dsimp only [c₀]; field_simp [he_pos.ne', ha.ne']; ring,
      show a * Real.sqrt (1 - e ^ 2) * s₀ * (e * H)⁻¹ = ⟪r₀, v₀⟫_ℝ / (e ^ 2 * mu) by
        rw [hH_eq]; dsimp only [s₀]
        field_simp [he_pos.ne', hrt_pos.ne', hmua_pos.ne', hmu.ne', ha.ne']
        rw [Real.sq_sqrt (mul_nonneg ha.le hmu.le)]; ring,
      show (a * (1 - e ^ 2) - ‖r₀‖) / e ^ 2 * (1 / ‖r₀‖ - 1 / a) +
        ⟪r₀, v₀⟫_ℝ / (e ^ 2 * mu) * (⟪r₀, v₀⟫_ℝ / ‖r₀‖) = 1 by
        field_simp [he_pos.ne', hmu.ne', ha.ne', hr_pos.ne'] at hdet ⊢; linarith,
      show ⟪r₀, v₀⟫_ℝ / (e ^ 2 * mu) * (a * (1 - e ^ 2) - ‖r₀‖) -
        (a * (1 - e ^ 2) - ‖r₀‖) / e ^ 2 * (⟪r₀, v₀⟫_ℝ / mu) = 0 by ring,
      one_smul, zero_smul, add_zero]
  · rw [deriv_perifocalKeplerOrbit he_pos.le he1, hE_zero, hcos, hsin]
    have h1ec : 1 - e * c₀ = ‖r₀‖ / a := by dsimp only [c₀]; field_simp [he_pos.ne', ha.ne']; ring
    have han_mua : a * keplerMeanMotion mu a * a = Real.sqrt (mu * a) :=
      (sq_eq_sq₀ (mul_nonneg (mul_nonneg ha.le (keplerMeanMotion_pos hmu ha).le) ha.le)
        hmua_pos.le).mp <| by
        rw [Real.sq_sqrt (mul_nonneg hmu.le ha.le), mul_pow, mul_pow,
          keplerMeanMotion_sq hmu.le ha.le]; field_simp [ha.ne']
    rw [show a * keplerMeanMotion mu a / (1 - e * c₀) = Real.sqrt (mu * a) / ‖r₀‖ by
        rw [h1ec, div_div_eq_mul_div, han_mua],
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hw_exp, heVec_exp, linComb_two_basis,
      show Real.sqrt (mu * a) / ‖r₀‖ * -s₀ * e⁻¹ = -(⟪r₀, v₀⟫_ℝ / (e ^ 2 * ‖r₀‖)) by
        dsimp only [s₀]; field_simp [he_pos.ne', hr_pos.ne', hmua_pos.ne'],
      show Real.sqrt (mu * a) / ‖r₀‖ * (Real.sqrt (1 - e ^ 2) * c₀) * (e * H)⁻¹ =
        (1 / ‖r₀‖ - 1 / a) / e ^ 2 by
        rw [hH_eq]; dsimp only [c₀]
        field_simp [he_pos.ne', hr_pos.ne', ha.ne', hmua_pos.ne', hrt_pos.ne'],
      show -(⟪r₀, v₀⟫_ℝ / (e ^ 2 * ‖r₀‖)) * (1 / ‖r₀‖ - 1 / a) +
        (1 / ‖r₀‖ - 1 / a) / e ^ 2 * (⟪r₀, v₀⟫_ℝ / ‖r₀‖) = 0 by ring,
      show (1 / ‖r₀‖ - 1 / a) / e ^ 2 * (a * (1 - e ^ 2) - ‖r₀‖) -
        -(⟪r₀, v₀⟫_ℝ / (e ^ 2 * ‖r₀‖)) * (⟪r₀, v₀⟫_ℝ / mu) = 1 by
        field_simp [he_pos.ne', hmu.ne', ha.ne', hr_pos.ne'] at hdet ⊢; linarith,
      zero_smul, one_smul, zero_add]

/-- **Global periodic initial-value theorem for bound non-collinear Kepler states**: for $\mu > 0$,
linearly independent $r_0, v_0 \in E$, and $\mathcal{E}_\mu(r_0, v_0) < 0$, there exists a global
Keplerian solution $r : \mathbb{R} \to E$ on $\mathbb{R}$ satisfying $r(0) = r_0$,
$\dot{r}(0) = v_0$, and periodicity of both $r$ and $\dot{r}$ with period $T_\mu(r_0, v_0)$. -/
theorem exists_periodic_isKeplerSolutionOn_of_visVivaEnergy_neg {mu : ℝ} (hmu : 0 < mu)
    {r₀ v₀ : E} (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0) :
    ∃ r : ℝ → E, IsKeplerSolutionOn mu r Set.univ ∧ r 0 = r₀ ∧ deriv r 0 = v₀ ∧
      ∀ (t : ℝ) (k : ℤ),
        r (t + k * keplerStatePeriod mu r₀ v₀) = r t ∧
          deriv r (t + k * keplerStatePeriod mu r₀ v₀) = deriv r t := by
  have ha := keplerSemiMajorAxis_pos hmu hE
  obtain ⟨e, M₀, p, q, he0, he1, hp, hq, hpq, hr0, hv0⟩ :=
    if he : ‖laplaceRungeLenz mu r₀ v₀‖ = 0 then exists_perifocal_zero_ecc hmu hli hE he
    else exists_perifocal_pos_ecc hmu hli hE he
  refine ⟨perifocalKeplerOrbit mu (keplerSemiMajorAxis mu r₀ v₀) e M₀ p q,
    isKeplerSolutionOn_perifocalKeplerOrbit hp hq hpq hmu ha he0 he1 M₀, hr0, hv0, fun t k ↦ ?_⟩
  rw [keplerStatePeriod_def]
  exact ⟨perifocalKeplerOrbit_periodic hmu ha he0 he1 M₀ p q t k,
    deriv_perifocalKeplerOrbit_periodic hmu ha he0 he1 M₀ p q t k⟩

/-- Canonical global periodic Keplerian trajectory solving $(r(0), \dot{r}(0)) = (r_0, v_0)$ for
$\mu > 0$, linearly independent $r_0, v_0 \in E$, and $\mathcal{E}_\mu(r_0, v_0) < 0$ (totalized
to the constant curve $r_0$ outside this bound non-collinear domain). -/
noncomputable def boundKeplerOrbit (mu : ℝ) (r₀ v₀ : E) : ℝ → E :=
  if 0 < mu ∧ 0 < keplerAngularMomentumSq r₀ v₀ ∧ visVivaEnergy mu r₀ v₀ < 0 then
    Classical.epsilon fun r : ℝ → E ↦
      IsKeplerSolutionOn mu r Set.univ ∧ r 0 = r₀ ∧ deriv r 0 = v₀ ∧
        ∀ (t : ℝ) (k : ℤ),
          r (t + k * keplerStatePeriod mu r₀ v₀) = r t ∧
            deriv r (t + k * keplerStatePeriod mu r₀ v₀) = deriv r t
  else fun _ ↦ r₀

lemma boundKeplerOrbit_def (mu : ℝ) (r₀ v₀ : E) :
    boundKeplerOrbit mu r₀ v₀ =
      if 0 < mu ∧ 0 < keplerAngularMomentumSq r₀ v₀ ∧ visVivaEnergy mu r₀ v₀ < 0 then
        Classical.epsilon fun r : ℝ → E ↦
          IsKeplerSolutionOn mu r Set.univ ∧ r 0 = r₀ ∧ deriv r 0 = v₀ ∧
            ∀ (t : ℝ) (k : ℤ),
              r (t + k * keplerStatePeriod mu r₀ v₀) = r t ∧
                deriv r (t + k * keplerStatePeriod mu r₀ v₀) = deriv r t
      else fun _ ↦ r₀ := by rfl

private lemma boundKeplerOrbit_spec {mu : ℝ} {r₀ v₀ : E} (hmu : 0 < mu)
    (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0) :
    IsKeplerSolutionOn mu (boundKeplerOrbit mu r₀ v₀) Set.univ ∧
      boundKeplerOrbit mu r₀ v₀ 0 = r₀ ∧ deriv (boundKeplerOrbit mu r₀ v₀) 0 = v₀ ∧
      ∀ (t : ℝ) (k : ℤ),
        boundKeplerOrbit mu r₀ v₀ (t + k * keplerStatePeriod mu r₀ v₀) =
          boundKeplerOrbit mu r₀ v₀ t ∧
        deriv (boundKeplerOrbit mu r₀ v₀) (t + k * keplerStatePeriod mu r₀ v₀) =
          deriv (boundKeplerOrbit mu r₀ v₀) t := by
  simp only [boundKeplerOrbit_def, hmu, keplerAngularMomentumSq_pos_iff_linearIndependent.mpr hli,
    hE, and_self, ↓reduceIte]
  exact Classical.epsilon_spec (exists_periodic_isKeplerSolutionOn_of_visVivaEnergy_neg hmu hli hE)

/-- **Global Keplerian ODE satisfaction** for `Dynamics.boundKeplerOrbit`. -/
theorem isKeplerSolutionOn_boundKeplerOrbit {mu : ℝ} {r₀ v₀ : E} (hmu : 0 < mu)
    (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0) :
    IsKeplerSolutionOn mu (boundKeplerOrbit mu r₀ v₀) Set.univ :=
  (boundKeplerOrbit_spec hmu hli hE).1

/-- Initial position `boundKeplerOrbit mu r₀ v₀ 0 = r₀` for all parameters. -/
@[simp, grind =] theorem boundKeplerOrbit_zero (mu : ℝ) (r₀ v₀ : E) :
    boundKeplerOrbit mu r₀ v₀ 0 = r₀ := by
  by_cases h : 0 < mu ∧ 0 < keplerAngularMomentumSq r₀ v₀ ∧ visVivaEnergy mu r₀ v₀ < 0
  · exact (boundKeplerOrbit_spec h.1
      (keplerAngularMomentumSq_pos_iff_linearIndependent.mp h.2.1) h.2.2).2.1
  · simp [boundKeplerOrbit_def, h]

/-- Initial velocity `deriv (boundKeplerOrbit mu r₀ v₀) 0 = v₀` on bound non-collinear states. -/
@[simp, grind =] theorem deriv_boundKeplerOrbit_zero {mu : ℝ} {r₀ v₀ : E} (hmu : 0 < mu)
    (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0) :
    deriv (boundKeplerOrbit mu r₀ v₀) 0 = v₀ := (boundKeplerOrbit_spec hmu hli hE).2.2.1

/-- Position periodicity of `Dynamics.boundKeplerOrbit` with period `keplerStatePeriod mu r₀ v₀`. -/
theorem boundKeplerOrbit_add_int_mul_period {mu : ℝ} {r₀ v₀ : E} (hmu : 0 < mu)
    (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0) (t : ℝ) (k : ℤ) :
    boundKeplerOrbit mu r₀ v₀ (t + k * keplerStatePeriod mu r₀ v₀) = boundKeplerOrbit mu r₀ v₀ t :=
  ((boundKeplerOrbit_spec hmu hli hE).2.2.2 t k).1

/-- Velocity periodicity of `Dynamics.boundKeplerOrbit` with period `keplerStatePeriod mu r₀ v₀`. -/
theorem deriv_boundKeplerOrbit_add_int_mul_period {mu : ℝ} {r₀ v₀ : E} (hmu : 0 < mu)
    (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0) (t : ℝ) (k : ℤ) :
    deriv (boundKeplerOrbit mu r₀ v₀) (t + k * keplerStatePeriod mu r₀ v₀) =
      deriv (boundKeplerOrbit mu r₀ v₀) t := ((boundKeplerOrbit_spec hmu hli hE).2.2.2 t k).2

/-- Conservation of specific mechanical energy along `Dynamics.boundKeplerOrbit`. -/
theorem visVivaEnergy_boundKeplerOrbit {mu : ℝ} {r₀ v₀ : E} (hmu : 0 < mu)
    (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0) (t : ℝ) :
    visVivaEnergy mu (boundKeplerOrbit mu r₀ v₀ t) (deriv (boundKeplerOrbit mu r₀ v₀) t) =
      visVivaEnergy mu r₀ v₀ := by
  rw [(isKeplerSolutionOn_boundKeplerOrbit hmu hli hE).visVivaEnergy_eq_of_convex convex_univ
      (Set.mem_univ t) (Set.mem_univ 0), boundKeplerOrbit_zero,
    deriv_boundKeplerOrbit_zero hmu hli hE]

/-- Conservation of semi-major axis along `Dynamics.boundKeplerOrbit`. -/
theorem keplerSemiMajorAxis_boundKeplerOrbit {mu : ℝ} {r₀ v₀ : E} (hmu : 0 < mu)
    (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0) (t : ℝ) :
    keplerSemiMajorAxis mu (boundKeplerOrbit mu r₀ v₀ t) (deriv (boundKeplerOrbit mu r₀ v₀) t) =
      keplerSemiMajorAxis mu r₀ v₀ := by
  rw [keplerSemiMajorAxis_def, keplerSemiMajorAxis_def, visVivaEnergy_boundKeplerOrbit hmu hli hE t]

/-- Conservation of state orbital period along `Dynamics.boundKeplerOrbit`. -/
theorem keplerStatePeriod_boundKeplerOrbit {mu : ℝ} {r₀ v₀ : E} (hmu : 0 < mu)
    (hli : LinearIndependent ℝ ![r₀, v₀]) (hE : visVivaEnergy mu r₀ v₀ < 0) (t : ℝ) :
    keplerStatePeriod mu (boundKeplerOrbit mu r₀ v₀ t) (deriv (boundKeplerOrbit mu r₀ v₀) t) =
      keplerStatePeriod mu r₀ v₀ := by
  rw [keplerStatePeriod_def, keplerStatePeriod_def,
    keplerSemiMajorAxis_boundKeplerOrbit hmu hli hE t]

end BoundPeriodicIVP

/-! ### Monotonicity and root uniqueness along collinear impulse segments -/

section IntervalBijectionHelpers

private lemma bijOn_Ioo_of_continuousOn_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hmono : StrictMonoOn f (Set.Icc a b)) :
    Set.BijOn f (Set.Ioo a b) (Set.Ioo (f a) (f b)) := by
  refine ⟨fun x hx ↦ ⟨hmono ⟨le_rfl, hab.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1,
    hmono ⟨hx.1.le, hx.2.le⟩ ⟨hab.le, le_rfl⟩ hx.2⟩,
    (hmono.mono Set.Ioo_subset_Icc_self).injOn, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hcont ⟨hy.1.le, hy.2.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; exact hy.1.ne hfx),
    lt_of_le_of_ne hx.2 (by rintro rfl; exact hy.2.ne' hfx)⟩, hfx⟩

private lemma bijOn_Ioo_of_continuousOn_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hanti : StrictAntiOn f (Set.Icc a b)) :
    Set.BijOn f (Set.Ioo a b) (Set.Ioo (f b) (f a)) := by
  have hneg := bijOn_Ioo_of_continuousOn_of_strictMonoOn hab hcont.neg
    (fun x hx y hy hxy ↦ neg_lt_neg (hanti hx hy hxy))
  refine ⟨fun x hx ↦ ⟨neg_lt_neg_iff.mp (hneg.mapsTo hx).2, neg_lt_neg_iff.mp (hneg.mapsTo hx).1⟩,
    fun x hx y hy hxy ↦ hneg.injOn hx hy (congrArg Neg.neg hxy), fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hfx⟩ := hneg.surjOn ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩
  exact ⟨x, hx, neg_injective hfx⟩

private lemma existsUnique_of_bijOn {α β : Type*} {f : α → β} {s : Set α} {t : Set β}
    (hb : Set.BijOn f s t) {y : β} (hy : y ∈ t) : ∃! x, x ∈ s ∧ f x = y := by
  obtain ⟨x, hx, hfx⟩ := hb.surjOn hy
  exact ⟨x, ⟨hx, hfx⟩, fun z ⟨hz, hfz⟩ ↦ hb.injOn hz hx (hfz.trans hfx.symm)⟩

end IntervalBijectionHelpers

section SegmentMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuity of `α ↦ visVivaEnergy mu r (v₀ + α • dv)` on $\mathbb{R}$. -/
theorem continuous_visVivaEnergy_add_smul (mu : ℝ) (r v₀ dv : E) :
    Continuous (fun α : ℝ ↦ visVivaEnergy mu r (v₀ + α • dv)) := by
  rw [funext (visVivaEnergy_add_smul mu r v₀ dv)]; fun_prop

/-- **Continuity of orbital period along a bound collinear velocity segment**: if
$\mathcal{E}_\mu(r, v_0) < 0$ and $\mathcal{E}_\mu(r, v_0 + \Delta v) < 0$, then
$\alpha \mapsto T_\mu(r, v_0 + \alpha \Delta v)$ is continuous on $[0, 1]$. -/
theorem continuousOn_keplerStatePeriod_add_smul (mu : ℝ) {r v₀ dv : E}
    (hE₀ : visVivaEnergy mu r v₀ < 0) (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0) :
    ContinuousOn (fun α : ℝ ↦ keplerStatePeriod mu r (v₀ + α • dv)) (Set.Icc 0 1) := by
  have hsma : ContinuousOn (fun α : ℝ ↦ keplerSemiMajorAxis mu r (v₀ + α • dv)) (Set.Icc 0 1) := by
    rw [show (fun α : ℝ ↦ keplerSemiMajorAxis mu r (v₀ + α • dv)) =
        fun α ↦ -mu / (2 * visVivaEnergy mu r (v₀ + α • dv)) from
      funext fun α ↦ keplerSemiMajorAxis_def mu r (v₀ + α • dv)]
    exact continuousOn_const.div
      (continuousOn_const.mul (continuous_visVivaEnergy_add_smul mu r v₀ dv).continuousOn)
      fun α hα ↦ mul_ne_zero two_ne_zero (visVivaEnergy_add_smul_neg hE₀ hE₁ hα).ne
  rw [show (fun α : ℝ ↦ keplerStatePeriod mu r (v₀ + α • dv)) =
      fun α ↦ 2 * Real.pi * Real.sqrt (keplerSemiMajorAxis mu r (v₀ + α • dv) ^ 3 / mu) from
    funext fun α ↦ by rw [keplerStatePeriod_def, keplerPeriodOfSma_def]]
  exact continuousOn_const.mul
    (Real.continuous_sqrt.comp_continuousOn ((hsma.pow 3).div_const mu))

/-- **Prograde strict monotonicity of vis-viva energy** on $[0, 1]$ ($\Delta v \ne 0$,
$\langle v_0, \Delta v\rangle \ge 0$). -/
theorem strictMonoOn_visVivaEnergy_add_smul_of_inner_nonneg (mu : ℝ) (r : E) {v₀ dv : E}
    (hdv : dv ≠ 0) (hinner : 0 ≤ ⟪v₀, dv⟫_ℝ) :
    StrictMonoOn (fun α : ℝ ↦ visVivaEnergy mu r (v₀ + α • dv)) (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ _ hlt
  have hdv_sq : 0 < ‖dv‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdv)
  have hdiff : visVivaEnergy mu r (v₀ + α₂ • dv) - visVivaEnergy mu r (v₀ + α₁ • dv) =
      (α₂ - α₁) * (⟪v₀, dv⟫_ℝ + (α₁ + α₂) / 2 * ‖dv‖ ^ 2) := by
    rw [visVivaEnergy_add_smul, visVivaEnergy_add_smul]; ring
  linarith [mul_pos (sub_pos.mpr hlt) (by
    linarith [mul_pos (half_pos (by linarith [hα₁.1] : 0 < α₁ + α₂)) hdv_sq] :
      0 < ⟪v₀, dv⟫_ℝ + (α₁ + α₂) / 2 * ‖dv‖ ^ 2)]

/-- **Prograde strict monotonicity of orbital period** on $[0, 1]$ ($\mu > 0$, $\Delta v \ne 0$,
bound negative endpoint energies, $\langle v_0, \Delta v\rangle \ge 0$). -/
theorem strictMonoOn_keplerStatePeriod_add_smul_of_inner_nonneg {mu : ℝ} (hmu : 0 < mu)
    {r v₀ dv : E} (hdv : dv ≠ 0) (hE₀ : visVivaEnergy mu r v₀ < 0)
    (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0) (hinner : 0 ≤ ⟪v₀, dv⟫_ℝ) :
    StrictMonoOn (fun α : ℝ ↦ keplerStatePeriod mu r (v₀ + α • dv)) (Set.Icc 0 1) :=
  fun _ hα₁ _ hα₂ hlt ↦ keplerStatePeriod_lt_of_visVivaEnergy_lt hmu
    (strictMonoOn_visVivaEnergy_add_smul_of_inner_nonneg mu r hdv hinner hα₁ hα₂ hlt)
    (visVivaEnergy_add_smul_neg hE₀ hE₁ hα₂)

/-- **Prograde open-interval period bijection** onto $(T_\mu(r, v_0),\, T_\mu(r, v_0 + \Delta v))$
for $\mu > 0$, $\Delta v \ne 0$, bound endpoint energies, and $\langle v_0, \Delta v\rangle \ge 0$.
-/
theorem bijOn_keplerStatePeriod_add_smul_Ioo_of_inner_nonneg {mu : ℝ} (hmu : 0 < mu)
    {r v₀ dv : E} (hdv : dv ≠ 0) (hE₀ : visVivaEnergy mu r v₀ < 0)
    (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0) (hinner : 0 ≤ ⟪v₀, dv⟫_ℝ) :
    Set.BijOn (fun α : ℝ ↦ keplerStatePeriod mu r (v₀ + α • dv)) (Set.Ioo 0 1)
      (Set.Ioo (keplerStatePeriod mu r v₀) (keplerStatePeriod mu r (v₀ + dv))) := by
  simpa only [zero_smul, add_zero, one_smul] using bijOn_Ioo_of_continuousOn_of_strictMonoOn
    zero_lt_one (continuousOn_keplerStatePeriod_add_smul mu hE₀ hE₁)
    (strictMonoOn_keplerStatePeriod_add_smul_of_inner_nonneg hmu hdv hE₀ hE₁ hinner)

/-- **Unique prograde impulse fraction** $\alpha \in (0, 1)$ achieving target period
$T \in (T_\mu(r, v_0),\, T_\mu(r, v_0 + \Delta v))$. -/
theorem existsUnique_mem_Ioo_keplerStatePeriod_eq_of_inner_nonneg {mu : ℝ} (hmu : 0 < mu)
    {r v₀ dv : E} (hdv : dv ≠ 0) (hE₀ : visVivaEnergy mu r v₀ < 0)
    (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0) (hinner : 0 ≤ ⟪v₀, dv⟫_ℝ) {T : ℝ}
    (hT : T ∈ Set.Ioo (keplerStatePeriod mu r v₀) (keplerStatePeriod mu r (v₀ + dv))) :
    ∃! α, α ∈ Set.Ioo (0 : ℝ) 1 ∧ keplerStatePeriod mu r (v₀ + α • dv) = T :=
  existsUnique_of_bijOn
    (bijOn_keplerStatePeriod_add_smul_Ioo_of_inner_nonneg hmu hdv hE₀ hE₁ hinner) hT

/-- **Collinear impulse quadratic equation** for target orbital period $T > 0$ ($\mu > 0$). -/
theorem keplerStatePeriod_add_smul_eq_iff {mu T : ℝ} (hmu : 0 < mu) (hT : 0 < T)
    (r v₀ dv : E) (α : ℝ) : keplerStatePeriod mu r (v₀ + α • dv) = T ↔
      ‖v₀‖ ^ 2 + 2 * α * ⟪v₀, dv⟫_ℝ + α ^ 2 * ‖dv‖ ^ 2 +
        2 * (mu ^ 2 * Real.pi ^ 2 / (2 * T ^ 2)) ^ (1 / 3 : ℝ) - 2 * mu / ‖r‖ = 0 := by
  rw [keplerStatePeriod_eq_iff hmu hT r (v₀ + α • dv), norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring_nf

/-- **Unique open-interval root of the target-period quadratic** in the prograde regime
$\langle v_0, \Delta v\rangle \ge 0$ for $T \in (T_\mu(r, v_0),\, T_\mu(r, v_0 + \Delta v))$. -/
theorem existsUnique_mem_Ioo_quadratic_of_inner_nonneg {mu : ℝ} (hmu : 0 < mu)
    {r v₀ dv : E} (hdv : dv ≠ 0) (hE₀ : visVivaEnergy mu r v₀ < 0)
    (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0) (hinner : 0 ≤ ⟪v₀, dv⟫_ℝ) {T : ℝ}
    (hT : T ∈ Set.Ioo (keplerStatePeriod mu r v₀) (keplerStatePeriod mu r (v₀ + dv))) :
    ∃! α, α ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖v₀‖ ^ 2 + 2 * α * ⟪v₀, dv⟫_ℝ + α ^ 2 * ‖dv‖ ^ 2 +
      2 * (mu ^ 2 * Real.pi ^ 2 / (2 * T ^ 2)) ^ (1 / 3 : ℝ) - 2 * mu / ‖r‖ = 0 := by
  simpa only [keplerStatePeriod_add_smul_eq_iff hmu ((keplerStatePeriod_pos hmu hE₀).trans hT.1)
    r v₀ dv] using existsUnique_mem_Ioo_keplerStatePeriod_eq_of_inner_nonneg hmu hdv hE₀ hE₁
      hinner hT

/-- **Retrograde strict antitonicity of vis-viva energy** on $[0, 1]$ ($\Delta v \ne 0$,
$\langle v_0 + \Delta v, \Delta v\rangle \le 0$). -/
theorem strictAntiOn_visVivaEnergy_add_smul_of_inner_add_nonpos (mu : ℝ) (r : E) {v₀ dv : E}
    (hdv : dv ≠ 0) (hinner : ⟪v₀ + dv, dv⟫_ℝ ≤ 0) :
    StrictAntiOn (fun α : ℝ ↦ visVivaEnergy mu r (v₀ + α • dv)) (Set.Icc 0 1) := by
  intro α₁ _ α₂ hα₂ hlt
  have hdv_sq : 0 < ‖dv‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdv)
  have hexp : ⟪v₀ + dv, dv⟫_ℝ = ⟪v₀, dv⟫_ℝ + ‖dv‖ ^ 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq]
  have hdiff : visVivaEnergy mu r (v₀ + α₂ • dv) - visVivaEnergy mu r (v₀ + α₁ • dv) =
      (α₂ - α₁) * (⟪v₀ + dv, dv⟫_ℝ - (2 - α₁ - α₂) / 2 * ‖dv‖ ^ 2) := by
    rw [visVivaEnergy_add_smul, visVivaEnergy_add_smul, hexp]; ring
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by
    linarith [mul_pos (half_pos (by linarith [hα₂.2] : 0 < 2 - α₁ - α₂)) hdv_sq] :
      ⟪v₀ + dv, dv⟫_ℝ - (2 - α₁ - α₂) / 2 * ‖dv‖ ^ 2 < 0)]

/-- **Retrograde strict antitonicity of orbital period** on $[0, 1]$ ($\mu > 0$, $\Delta v \ne 0$,
bound negative endpoint energies, $\langle v_0 + \Delta v, \Delta v\rangle \le 0$). -/
theorem strictAntiOn_keplerStatePeriod_add_smul_of_inner_add_nonpos {mu : ℝ} (hmu : 0 < mu)
    {r v₀ dv : E} (hdv : dv ≠ 0) (hE₀ : visVivaEnergy mu r v₀ < 0)
    (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0) (hinner : ⟪v₀ + dv, dv⟫_ℝ ≤ 0) :
    StrictAntiOn (fun α : ℝ ↦ keplerStatePeriod mu r (v₀ + α • dv)) (Set.Icc 0 1) :=
  fun _ hα₁ _ hα₂ hlt ↦ keplerStatePeriod_lt_of_visVivaEnergy_lt hmu
    (strictAntiOn_visVivaEnergy_add_smul_of_inner_add_nonpos mu r hdv hinner hα₁ hα₂ hlt)
    (visVivaEnergy_add_smul_neg hE₀ hE₁ hα₁)

/-- **Retrograde open-interval period bijection** onto $(T_\mu(r, v_0 + \Delta v),\, T_\mu(r, v_0))$
($\mu > 0$, $\Delta v \ne 0$, bound negative endpoint energies,
$\langle v_0 + \Delta v, \Delta v\rangle \le 0$). -/
theorem bijOn_keplerStatePeriod_add_smul_Ioo_of_inner_add_nonpos {mu : ℝ} (hmu : 0 < mu)
    {r v₀ dv : E} (hdv : dv ≠ 0) (hE₀ : visVivaEnergy mu r v₀ < 0)
    (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0) (hinner : ⟪v₀ + dv, dv⟫_ℝ ≤ 0) :
    Set.BijOn (fun α : ℝ ↦ keplerStatePeriod mu r (v₀ + α • dv)) (Set.Ioo 0 1)
      (Set.Ioo (keplerStatePeriod mu r (v₀ + dv)) (keplerStatePeriod mu r v₀)) := by
  simpa only [zero_smul, add_zero, one_smul] using bijOn_Ioo_of_continuousOn_of_strictAntiOn
    zero_lt_one (continuousOn_keplerStatePeriod_add_smul mu hE₀ hE₁)
    (strictAntiOn_keplerStatePeriod_add_smul_of_inner_add_nonpos hmu hdv hE₀ hE₁ hinner)

/-- **Unique retrograde impulse fraction** $\alpha \in (0, 1)$ achieving target period
$T \in (T_\mu(r, v_0 + \Delta v),\, T_\mu(r, v_0))$. -/
theorem existsUnique_mem_Ioo_keplerStatePeriod_eq_of_inner_add_nonpos {mu : ℝ} (hmu : 0 < mu)
    {r v₀ dv : E} (hdv : dv ≠ 0) (hE₀ : visVivaEnergy mu r v₀ < 0)
    (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0) (hinner : ⟪v₀ + dv, dv⟫_ℝ ≤ 0) {T : ℝ}
    (hT : T ∈ Set.Ioo (keplerStatePeriod mu r (v₀ + dv)) (keplerStatePeriod mu r v₀)) :
    ∃! α, α ∈ Set.Ioo (0 : ℝ) 1 ∧ keplerStatePeriod mu r (v₀ + α • dv) = T :=
  existsUnique_of_bijOn
    (bijOn_keplerStatePeriod_add_smul_Ioo_of_inner_add_nonpos hmu hdv hE₀ hE₁ hinner) hT

end SegmentMonotonicity

/-! ### Three-dimensional non-opposing angular-momentum positivity -/

section SegmentAngularMomentum3D

/-- **Angular-momentum nonvanishing along non-opposing impulses** on `EuclideanSpace ℝ (Fin 3)` for
every $\alpha \in [0, 1]$. -/
theorem keplerAngularMomentum3D_add_smul_ne_zero {r v₀ dv : EuclideanSpace ℝ (Fin 3)}
    (hh₀ : keplerAngularMomentum3D r v₀ ≠ 0) (hh₁ : keplerAngularMomentum3D r (v₀ + dv) ≠ 0)
    (hopp : -‖keplerAngularMomentum3D r v₀‖ * ‖keplerAngularMomentum3D r (v₀ + dv)‖ <
      ⟪keplerAngularMomentum3D r v₀, keplerAngularMomentum3D r (v₀ + dv)⟫_ℝ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : keplerAngularMomentum3D r (v₀ + α • dv) ≠ 0 := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simpa using hh₀
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simpa using hh₁
  set h₀ := keplerAngularMomentum3D r v₀; set h₁ := keplerAngularMomentum3D r (v₀ + dv)
  have hconv : keplerAngularMomentum3D r (v₀ + α • dv) = (1 - α) • h₀ + α • h₁ := by
    rw [show v₀ + α • dv = (1 - α) • v₀ + α • (v₀ + dv) by module,
      keplerAngularMomentum3D_add_right, keplerAngularMomentum3D_smul_right,
      keplerAngularMomentum3D_smul_right]
  have hpos_sq : 0 < ‖keplerAngularMomentum3D r (v₀ + α • dv)‖ ^ 2 := by
    rw [hconv, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    have hmul := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hopp hα0) (sub_pos.mpr hα1)) two_pos
    linarith [sq_nonneg ((1 - α) * ‖h₀‖ - α * ‖h₁‖)]
  rintro hzero; simp [hzero] at hpos_sq

/-- **Linear independence along non-opposing impulses** on `EuclideanSpace ℝ (Fin 3)` for every
$\alpha \in [0, 1]$. -/
theorem linearIndependent_add_smul_of_keplerAngularMomentum3D {r v₀ dv : EuclideanSpace ℝ (Fin 3)}
    (hh₀ : keplerAngularMomentum3D r v₀ ≠ 0) (hh₁ : keplerAngularMomentum3D r (v₀ + dv) ≠ 0)
    (hopp : -‖keplerAngularMomentum3D r v₀‖ * ‖keplerAngularMomentum3D r (v₀ + dv)‖ <
      ⟪keplerAngularMomentum3D r v₀, keplerAngularMomentum3D r (v₀ + dv)⟫_ℝ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : LinearIndependent ℝ ![r, v₀ + α • dv] :=
  keplerAngularMomentum3D_ne_zero_iff_linearIndependent.mp
    (keplerAngularMomentum3D_add_smul_ne_zero hh₀ hh₁ hopp hα)

/-- **Global periodic Keplerian trajectories along a bound non-opposing 3D impulse segment** for
every $\alpha \in [0, 1]$. -/
theorem isKeplerSolutionOn_boundKeplerOrbit_add_smul {mu : ℝ} (hmu : 0 < mu)
    {r v₀ dv : EuclideanSpace ℝ (Fin 3)} (hE₀ : visVivaEnergy mu r v₀ < 0)
    (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0) (hh₀ : keplerAngularMomentum3D r v₀ ≠ 0)
    (hh₁ : keplerAngularMomentum3D r (v₀ + dv) ≠ 0)
    (hopp : -‖keplerAngularMomentum3D r v₀‖ * ‖keplerAngularMomentum3D r (v₀ + dv)‖ <
      ⟪keplerAngularMomentum3D r v₀, keplerAngularMomentum3D r (v₀ + dv)⟫_ℝ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsKeplerSolutionOn mu (boundKeplerOrbit mu r (v₀ + α • dv)) Set.univ :=
  isKeplerSolutionOn_boundKeplerOrbit hmu
    (linearIndependent_add_smul_of_keplerAngularMomentum3D hh₀ hh₁ hopp hα)
    (visVivaEnergy_add_smul_neg hE₀ hE₁ hα)

end SegmentAngularMomentum3D

/-! ### Separating sharpness examples: interior period minimum and parabolic escape -/

section Sharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When $\langle v_0, \Delta v\rangle < 0 < \langle v_0 + \Delta v, \Delta v\rangle$,
$\alpha^* = -\langle v_0, \Delta v\rangle / \|\Delta v\|^2$ lies strictly in $(0, 1)$. -/
theorem neg_inner_div_norm_sq_mem_Ioo {v₀ dv : E}
    (h₀ : ⟪v₀, dv⟫_ℝ < 0) (h₁ : 0 < ⟪v₀ + dv, dv⟫_ℝ) :
    -⟪v₀, dv⟫_ℝ / ‖dv‖ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hdv_sq : 0 < ‖dv‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by rintro rfl; simp at h₀))
  have hexp : ⟪v₀ + dv, dv⟫_ℝ = ⟪v₀, dv⟫_ℝ + ‖dv‖ ^ 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq]
  exact ⟨div_pos (neg_pos.mpr h₀) hdv_sq, (div_lt_one hdv_sq).mpr (by linarith)⟩

/-- Strict global minimum of vis-viva energy along a velocity line at
$\alpha^* = -\langle v_0, \Delta v\rangle / \|\Delta v\|^2$ ($\Delta v \ne 0$). -/
theorem visVivaEnergy_add_smul_min_lt (mu : ℝ) (r v₀ : E) {dv : E} (hdv : dv ≠ 0) {α : ℝ}
    (hα : α ≠ -⟪v₀, dv⟫_ℝ / ‖dv‖ ^ 2) :
    visVivaEnergy mu r (v₀ + (-⟪v₀, dv⟫_ℝ / ‖dv‖ ^ 2) • dv) <
      visVivaEnergy mu r (v₀ + α • dv) := by
  set αStar : ℝ := -⟪v₀, dv⟫_ℝ / ‖dv‖ ^ 2
  have hdv_sq : 0 < ‖dv‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdv)
  have hinner_eq : ⟪v₀, dv⟫_ℝ = -αStar * ‖dv‖ ^ 2 := by dsimp [αStar]; field_simp [hdv_sq.ne']
  have hdiff : visVivaEnergy mu r (v₀ + α • dv) - visVivaEnergy mu r (v₀ + αStar • dv) =
      (α - αStar) ^ 2 / 2 * ‖dv‖ ^ 2 := by
    rw [visVivaEnergy_add_smul, visVivaEnergy_add_smul, hinner_eq]; ring
  linarith [mul_pos (half_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hα))) hdv_sq]

/-- **Strict interior global minimum of orbital period** at
$\alpha^* = -\langle v_0, \Delta v\rangle / \|\Delta v\|^2 \in (0, 1)$. -/
theorem keplerStatePeriod_add_smul_min_lt {mu : ℝ} (hmu : 0 < mu) {r v₀ dv : E}
    (hE₀ : visVivaEnergy mu r v₀ < 0) (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0)
    (h₀ : ⟪v₀, dv⟫_ℝ < 0) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hne : α ≠ -⟪v₀, dv⟫_ℝ / ‖dv‖ ^ 2) :
    keplerStatePeriod mu r (v₀ + (-⟪v₀, dv⟫_ℝ / ‖dv‖ ^ 2) • dv) <
      keplerStatePeriod mu r (v₀ + α • dv) :=
  keplerStatePeriod_lt_of_visVivaEnergy_lt hmu
    (visVivaEnergy_add_smul_min_lt mu r v₀ (by rintro rfl; simp at h₀) hne)
    (visVivaEnergy_add_smul_neg hE₀ hE₁ hα)

/-- **Strict endpoint drop of orbital period** below
$\min(T_\mu(r, v_0),\, T_\mu(r, v_0 + \Delta v))$. -/
theorem keplerStatePeriod_add_smul_lt_min_endpoints {mu : ℝ} (hmu : 0 < mu) {r v₀ dv : E}
    (hE₀ : visVivaEnergy mu r v₀ < 0) (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0)
    (h₀ : ⟪v₀, dv⟫_ℝ < 0) (h₁ : 0 < ⟪v₀ + dv, dv⟫_ℝ) :
    keplerStatePeriod mu r (v₀ + (-⟪v₀, dv⟫_ℝ / ‖dv‖ ^ 2) • dv) <
      min (keplerStatePeriod mu r v₀) (keplerStatePeriod mu r (v₀ + dv)) := by
  have hmem := neg_inner_div_norm_sq_mem_Ioo h₀ h₁
  exact lt_min
    (by simpa only [zero_smul, add_zero] using
      keplerStatePeriod_add_smul_min_lt hmu hE₀ hE₁ h₀ ⟨le_rfl, zero_le_one⟩ hmem.1.ne)
    (by simpa only [one_smul] using
      keplerStatePeriod_add_smul_min_lt hmu hE₀ hE₁ h₀ ⟨zero_le_one, le_rfl⟩ hmem.2.ne')

/-- **Failure of `MonotoneOn`** for $\alpha \mapsto T_\mu(r, v_0 + \alpha \Delta v)$ on $[0, 1]$
when $\langle v_0, \Delta v\rangle < 0 < \langle v_0 + \Delta v, \Delta v\rangle$. -/
theorem not_monotoneOn_keplerStatePeriod_add_smul {mu : ℝ} (hmu : 0 < mu) {r v₀ dv : E}
    (hE₀ : visVivaEnergy mu r v₀ < 0) (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0)
    (h₀ : ⟪v₀, dv⟫_ℝ < 0) (h₁ : 0 < ⟪v₀ + dv, dv⟫_ℝ) :
    ¬ MonotoneOn (fun α : ℝ ↦ keplerStatePeriod mu r (v₀ + α • dv)) (Set.Icc 0 1) := by
  intro hmono
  have hmem := neg_inner_div_norm_sq_mem_Ioo h₀ h₁
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hmem.1.le, hmem.2.le⟩ hmem.1.le
  simp only [zero_smul, add_zero] at hle
  exact not_lt_of_ge hle
    (lt_min_iff.mp (keplerStatePeriod_add_smul_lt_min_endpoints hmu hE₀ hE₁ h₀ h₁)).1

/-- **Failure of `AntitoneOn`** for $\alpha \mapsto T_\mu(r, v_0 + \alpha \Delta v)$ on $[0, 1]$
when $\langle v_0, \Delta v\rangle < 0 < \langle v_0 + \Delta v, \Delta v\rangle$. -/
theorem not_antitoneOn_keplerStatePeriod_add_smul {mu : ℝ} (hmu : 0 < mu) {r v₀ dv : E}
    (hE₀ : visVivaEnergy mu r v₀ < 0) (hE₁ : visVivaEnergy mu r (v₀ + dv) < 0)
    (h₀ : ⟪v₀, dv⟫_ℝ < 0) (h₁ : 0 < ⟪v₀ + dv, dv⟫_ℝ) :
    ¬ AntitoneOn (fun α : ℝ ↦ keplerStatePeriod mu r (v₀ + α • dv)) (Set.Icc 0 1) := by
  intro hanti
  have hmem := neg_inner_div_norm_sq_mem_Ioo h₀ h₁
  have hle := hanti ⟨hmem.1.le, hmem.2.le⟩ ⟨zero_le_one, le_rfl⟩ hmem.2.le
  simp only [one_smul] at hle
  exact not_lt_of_ge hle
    (lt_min_iff.mp (keplerStatePeriod_add_smul_lt_min_endpoints hmu hE₀ hE₁ h₀ h₁)).2

/-- **Parabolic escape sharpness**: at $\mathcal{E}_\mu(r, v) = 0$ ($\mu \ne 0$, $r \ne 0$),
$\|e_\mu(r, v)\| = 1$. -/
theorem norm_laplaceRungeLenz_eq_one_of_visVivaEnergy_eq_zero {mu : ℝ} (hmu : mu ≠ 0)
    {r : E} (hr : r ≠ 0) {v : E} (hE : visVivaEnergy mu r v = 0) :
    ‖laplaceRungeLenz mu r v‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_laplaceRungeLenz_sq hmu hr v, hE]; ring)

end Sharpness

end Dynamics
