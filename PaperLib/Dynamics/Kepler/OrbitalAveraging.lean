module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Kepler Orbital Time-Averaging and Inverse-Power Cosine Integrals

Orbital time-averaging functional `Dynamics.keplerOrbitalAvg` with respect to mean anomaly
$\mathrm{d}M = (1 - e \cos u)\,\mathrm{d}u$ and the inverse-power eccentric-anomaly averages
`Dynamics.keplerInvCosAvg` for $k \in \mathbb{N}$:
$$I_k(e) = \frac{1}{2\pi} \int_0^{2\pi} (1 - e \cos u)^{-k}\,\mathrm{d}u.$$

Establishes linearity and algebraic averaging identities, the base integral
$I_1(e) = (1 - e^2)^{-1/2}$ via a globally smooth periodic arctangent antiderivative, the
three-term recurrence relating $I_{n+1}(e)$, $I_n(e)$, and $I_{n-1}(e)$, positivity, lower
bounds $I_k(e) \ge 1$, continuity on $(-1, 1)$, zero-eccentricity limit $I_k(e) \to 1$, and
explicit closed forms for $I_2(e)$ through $I_9(e)$.

## Main declarations

- `Dynamics.keplerOrbitalAvg`, `Dynamics.keplerOrbitalAvg_def`,
  `Dynamics.keplerOrbitalAvg_zero_ecc`, `Dynamics.keplerOrbitalAvg_zero`,
  `Dynamics.keplerOrbitalAvg_const`, `Dynamics.keplerOrbitalAvg_neg`,
  `Dynamics.keplerOrbitalAvg_smul`, `Dynamics.keplerOrbitalAvg_const_mul`,
  `Dynamics.keplerOrbitalAvg_add`, `Dynamics.keplerOrbitalAvg_sub`,
  `Dynamics.keplerOrbitalAvg_cos`:
  Kepler mean-anomaly orbital averaging functional and its basic linearity properties.
- `Dynamics.keplerInvCosAvg`, `Dynamics.keplerInvCosAvg_def`, `Dynamics.keplerInvCosAvg_zero`,
  `Dynamics.keplerInvCosAvg_zero_ecc`, `Dynamics.keplerInvCosAvg_neg`,
  `Dynamics.keplerOrbitalAvg_inv_pow`, `Dynamics.keplerOrbitalAvg_cos_mul_inv`,
  `Dynamics.mul_keplerOrbitalAvg_cos_mul_inv_pow`, `Dynamics.keplerOrbitalAvg_cos_mul_inv_pow`:
  inverse-power cosine averages and reductions from orbital averages.
- `Dynamics.keplerInvCosAvg_one`, `Dynamics.keplerInvCosAvg_one_rpow`,
  `Dynamics.keplerInvCosAvg_recurrence`, `Dynamics.keplerInvCosAvg_one_le`,
  `Dynamics.keplerInvCosAvg_pos`, `Dynamics.continuousAt_keplerInvCosAvg`,
  `Dynamics.tendsto_keplerInvCosAvg_zero`:
  base evaluation, three-term recurrence, bounds, continuity, and circular limit.
- `Dynamics.keplerInvCosAvg_two` through `Dynamics.keplerInvCosAvg_nine` and their `_rpow`
  variants: explicit closed-form rational-in-square-root and fractional-power formulas.

## References

* Sayak Datta, *Horizon fluxes of binary black holes in eccentric orbits*, arXiv:2305.03771
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped Topology

/-! ### Private helpers -/

private lemma one_sub_mul_cos_pos {a u : ℝ} (ha : |a| < 1) : 0 < 1 - a * Real.cos u := by
  have h1 : |a * Real.cos u| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one u)) ha
  linarith [(abs_lt.mp h1).2]

private lemma one_sub_mul_cos_ne_zero {a u : ℝ} (ha : |a| < 1) :
    1 - a * Real.cos u ≠ 0 :=
  (one_sub_mul_cos_pos ha).ne'

private lemma one_sub_sq_pos {e : ℝ} (he : |e| < 1) : 0 < 1 - e ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp he
  nlinarith

private lemma sqrt_one_sub_sq_pos {e : ℝ} (he : |e| < 1) : 0 < Real.sqrt (1 - e ^ 2) :=
  Real.sqrt_pos.mpr (one_sub_sq_pos he)

private lemma sqrt_one_sub_sq_ne_zero {e : ℝ} (he : |e| < 1) : Real.sqrt (1 - e ^ 2) ≠ 0 :=
  (sqrt_one_sub_sq_pos he).ne'

private lemma sq_sqrt_one_sub_sq {e : ℝ} (he : |e| < 1) :
    Real.sqrt (1 - e ^ 2) ^ 2 = 1 - e ^ 2 :=
  Real.sq_sqrt (one_sub_sq_pos he).le

private lemma ae_one_sub_mul_cos_ne_zero (e : ℝ) :
    ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc 0 (2 * Real.pi) → 1 - e * Real.cos u ≠ 0 := by
  rw [Set.uIoc_of_le Real.two_pi_pos.le, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (t := {u ∈ Set.Ioc 0 (2 * Real.pi) |
    1 - e * Real.cos u = 0}) ?_ ?_
  · intro u hu
    push Not at hu
    exact hu
  by_cases he : e = 0
  · subst he
    have h_empty : {u ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | 1 - 0 * Real.cos u = 0} = ∅ := by
      ext u; simp
    rw [h_empty, MeasureTheory.measure_empty]
  · have hsub1 : ({u ∈ Set.Icc (0 : ℝ) Real.pi | Real.cos u = e⁻¹}).Subsingleton := by
      intro u hu v hv
      exact Real.strictAntiOn_cos.injOn hu.1 hv.1 (hu.2.trans hv.2.symm)
    have hsub2 :
        ({u ∈ Set.Icc Real.pi (2 * Real.pi) | Real.cos u = e⁻¹}).Subsingleton := by
      intro u hu v hv
      have hu' : 2 * Real.pi - u ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩
      have hv' : 2 * Real.pi - v ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [hv.1.2], by linarith [hv.1.1]⟩
      have hcos : Real.cos (2 * Real.pi - u) = Real.cos (2 * Real.pi - v) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hu.2, hv.2]
      have heq := Real.strictAntiOn_cos.injOn hu' hv' hcos
      linarith
    have hfin : ({u ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | 1 - e * Real.cos u = 0}).Finite := by
      refine (hsub1.finite.union hsub2.finite).subset ?_
      intro u hu
      have hcos : Real.cos u = e⁻¹ := by
        have : e * Real.cos u = 1 := by linarith [hu.2]
        field_simp [he]; linarith
      rcases le_total u Real.pi with hup | hpu
      · exact Or.inl ⟨⟨hu.1.1.le, hup⟩, hcos⟩
      · exact Or.inr ⟨⟨hpu, hu.1.2⟩, hcos⟩
    exact hfin.countable.measure_zero MeasureTheory.volume

private lemma continuous_inv_pow_one_sub_mul_cos (k : ℕ) {e : ℝ} (he : |e| < 1) :
    Continuous (fun u : ℝ ↦ ((1 - e * Real.cos u) ^ k)⁻¹) :=
  (((continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow k).inv₀
    fun _ ↦ pow_ne_zero k (one_sub_mul_cos_ne_zero he))

private lemma inv_pow_mul_inv_sqrt_eq_rpow {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ((x ^ m * Real.sqrt x)⁻¹ : ℝ) = x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) := by
  rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  have h1 : x ^ m * x ^ (1 / 2 : ℝ) = x ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast x m, ← Real.rpow_add hx]
    congr 1; push_cast; ring
  rw [h1]

/-! ### Orbital averaging functional -/

section KeplerOrbitalAvg

/-- Kepler mean-anomaly orbital average
$\langle X \rangle_e = \frac{1}{2\pi} \int_0^{2\pi} (1 - e \cos u)\,X(u)\,\mathrm{d}u$
of an eccentric-anomaly observable $X$. -/
noncomputable def keplerOrbitalAvg (e : ℝ) (X : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), (1 - e * Real.cos u) * X u

/-- Definitional formula for `Dynamics.keplerOrbitalAvg`. -/
lemma keplerOrbitalAvg_def (e : ℝ) (X : ℝ → ℝ) :
    keplerOrbitalAvg e X =
      (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), (1 - e * Real.cos u) * X u := by
  rfl

/-- At zero eccentricity, `Dynamics.keplerOrbitalAvg 0 X` reduces to the uniform average over
`[0, 2 * Real.pi]`. -/
@[simp, grind =]
lemma keplerOrbitalAvg_zero_ecc (X : ℝ → ℝ) :
    keplerOrbitalAvg 0 X = (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), X u := by
  simp [keplerOrbitalAvg_def]

/-- Orbital average of the zero observable vanishes. -/
@[simp, grind =]
lemma keplerOrbitalAvg_zero (e : ℝ) : keplerOrbitalAvg e (fun _ ↦ 0) = 0 := by
  simp [keplerOrbitalAvg_def]

/-- Orbital average of any constant observable `c` equals `c`. -/
@[simp]
lemma keplerOrbitalAvg_const (e c : ℝ) : keplerOrbitalAvg e (fun _ ↦ c) = c := by
  rw [keplerOrbitalAvg_def]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ c * (x - e * Real.sin x)) ((1 - e * Real.cos u) * c) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ x - e * Real.sin x) (1 - e * Real.cos u) u := by
      simpa using (hasDerivAt_id u).fun_sub ((Real.hasDerivAt_sin u).const_mul e)
    simpa [mul_comm] using h1.const_mul c
  have hint : IntervalIntegrable (fun u ↦ (1 - e * Real.cos u) * c)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.sin_two_pi, Real.sin_zero]
  field_simp [Real.two_pi_pos.ne']
  ring

/-- Orbital average commutes with negation. -/
@[simp]
lemma keplerOrbitalAvg_neg (e : ℝ) (X : ℝ → ℝ) :
    keplerOrbitalAvg e (fun u ↦ -X u) = -keplerOrbitalAvg e X := by
  simp [keplerOrbitalAvg_def, intervalIntegral.integral_neg]

/-- Scalar-multiplication homogeneity of `Dynamics.keplerOrbitalAvg`. -/
lemma keplerOrbitalAvg_const_mul (e c : ℝ) (X : ℝ → ℝ) :
    keplerOrbitalAvg e (fun u ↦ c * X u) = c * keplerOrbitalAvg e X := by
  simp only [keplerOrbitalAvg_def]
  have h : (fun u ↦ (1 - e * Real.cos u) * (c * X u)) =
      fun u ↦ c * ((1 - e * Real.cos u) * X u) := by
    ext u; ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

/-- Scalar action homogeneity of `Dynamics.keplerOrbitalAvg`. -/
@[simp, grind =]
lemma keplerOrbitalAvg_smul (e c : ℝ) (X : ℝ → ℝ) :
    keplerOrbitalAvg e (c • X) = c • keplerOrbitalAvg e X :=
  keplerOrbitalAvg_const_mul e c X

/-- Additivity of `Dynamics.keplerOrbitalAvg` for integrable weighted observables. -/
lemma keplerOrbitalAvg_add {e : ℝ} {X Y : ℝ → ℝ}
    (hX : IntervalIntegrable (fun u ↦ (1 - e * Real.cos u) * X u)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hY : IntervalIntegrable (fun u ↦ (1 - e * Real.cos u) * Y u)
      MeasureTheory.volume 0 (2 * Real.pi)) :
    keplerOrbitalAvg e (fun u ↦ X u + Y u) = keplerOrbitalAvg e X + keplerOrbitalAvg e Y := by
  simp only [keplerOrbitalAvg_def, mul_add, intervalIntegral.integral_add hX hY]

/-- Subtractivity of `Dynamics.keplerOrbitalAvg` for integrable weighted observables. -/
lemma keplerOrbitalAvg_sub {e : ℝ} {X Y : ℝ → ℝ}
    (hX : IntervalIntegrable (fun u ↦ (1 - e * Real.cos u) * X u)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hY : IntervalIntegrable (fun u ↦ (1 - e * Real.cos u) * Y u)
      MeasureTheory.volume 0 (2 * Real.pi)) :
    keplerOrbitalAvg e (fun u ↦ X u - Y u) = keplerOrbitalAvg e X - keplerOrbitalAvg e Y := by
  simp only [keplerOrbitalAvg_def, mul_sub, intervalIntegral.integral_sub hX hY]

/-- Orbital average of `Real.cos` over one period equals `-e / 2`. -/
theorem keplerOrbitalAvg_cos (e : ℝ) : keplerOrbitalAvg e Real.cos = -e / 2 := by
  rw [keplerOrbitalAvg_def]
  have h1 : IntervalIntegrable Real.cos MeasureTheory.volume 0 (2 * Real.pi) :=
    Real.continuous_cos.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u ↦ e * Real.cos u ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  have heq : (fun u ↦ (1 - e * Real.cos u) * Real.cos u) =
      fun u ↦ Real.cos u - e * Real.cos u ^ 2 := by
    ext u; ring
  rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_cos, integral_cos_sq, Real.sin_two_pi, Real.sin_zero]
  field_simp [Real.pi_ne_zero]
  ring

end KeplerOrbitalAvg

/-! ### Inverse-power cosine averages and orbital reductions -/

section KeplerInvCosAvg

/-- Inverse-power eccentric-anomaly cosine average
$I_k(e) = \frac{1}{2\pi} \int_0^{2\pi} (1 - e \cos u)^{-k}\,\mathrm{d}u$. -/
noncomputable def keplerInvCosAvg (k : ℕ) (e : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ k)⁻¹

/-- Definitional formula for `Dynamics.keplerInvCosAvg`. -/
lemma keplerInvCosAvg_def (k : ℕ) (e : ℝ) :
    keplerInvCosAvg k e =
      (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ k)⁻¹ := by
  rfl

/-- Zeroth inverse-power cosine average equals `1`. -/
@[simp, grind =]
lemma keplerInvCosAvg_zero (e : ℝ) : keplerInvCosAvg 0 e = 1 := by
  simp only [keplerInvCosAvg_def, pow_zero, inv_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

/-- At zero eccentricity, `Dynamics.keplerInvCosAvg k 0` equals `1`. -/
@[simp, grind =]
lemma keplerInvCosAvg_zero_ecc (k : ℕ) : keplerInvCosAvg k 0 = 1 := by
  simp only [keplerInvCosAvg_def, zero_mul, sub_zero, one_pow, inv_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

/-- Symmetry `Dynamics.keplerInvCosAvg k (-e) = Dynamics.keplerInvCosAvg k e`. -/
theorem keplerInvCosAvg_neg (k : ℕ) (e : ℝ) : keplerInvCosAvg k (-e) = keplerInvCosAvg k e := by
  rw [keplerInvCosAvg_def, keplerInvCosAvg_def]
  congr 1
  let f : ℝ → ℝ := fun u ↦ ((1 - e * Real.cos u) ^ k)⁻¹
  have hper : Function.Periodic f (2 * Real.pi) := fun u ↦ by simp [f, Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq Real.pi 0
  simp only [zero_add] at hshift
  have hsub : (∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - -e * Real.cos u) ^ k)⁻¹) =
      ∫ u in Real.pi..(Real.pi + 2 * Real.pi), f u := by
    have hcomp := intervalIntegral.integral_comp_add_right f Real.pi
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_add, add_comm (2 * Real.pi) Real.pi] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [f, Real.cos_add_pi]
  exact hsub.trans hshift

/-- For `1 ≤ k`, the orbital average of `((1 - e * Real.cos u) ^ k)⁻¹` reduces to
`Dynamics.keplerInvCosAvg (k - 1) e`. -/
theorem keplerOrbitalAvg_inv_pow {k : ℕ} (hk : 1 ≤ k) (e : ℝ) :
    keplerOrbitalAvg e (fun u ↦ ((1 - e * Real.cos u) ^ k)⁻¹) = keplerInvCosAvg (k - 1) e := by
  rw [keplerOrbitalAvg_def, keplerInvCosAvg_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_one_sub_mul_cos_ne_zero e] with u hu hmem
  have hne : 1 - e * Real.cos u ≠ 0 := hu hmem
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk_eq, pow_succ']
  field_simp [hne]

/-- The orbital average of `Real.cos u * (1 - e * Real.cos u)⁻¹` vanishes. -/
theorem keplerOrbitalAvg_cos_mul_inv (e : ℝ) :
    keplerOrbitalAvg e (fun u ↦ Real.cos u * (1 - e * Real.cos u)⁻¹) = 0 := by
  rw [keplerOrbitalAvg_def]
  have heq : ∫ u in (0 : ℝ)..(2 * Real.pi),
      (1 - e * Real.cos u) * (Real.cos u * (1 - e * Real.cos u)⁻¹) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_one_sub_mul_cos_ne_zero e] with u hu hmem
    have hne : 1 - e * Real.cos u ≠ 0 := hu hmem
    field_simp [hne]
  rw [heq, integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, mul_zero]

/-- For `2 ≤ k` and `|e| < 1`, `e` times the orbital average of
`Real.cos u * ((1 - e * Real.cos u) ^ k)⁻¹` equals
`keplerInvCosAvg (k - 1) e - keplerInvCosAvg (k - 2) e`. -/
theorem mul_keplerOrbitalAvg_cos_mul_inv_pow {k : ℕ} (hk : 2 ≤ k) {e : ℝ} (he : |e| < 1) :
    e * keplerOrbitalAvg e (fun u ↦ Real.cos u * ((1 - e * Real.cos u) ^ k)⁻¹) =
      keplerInvCosAvg (k - 1) e - keplerInvCosAvg (k - 2) e := by
  rw [keplerOrbitalAvg_def, keplerInvCosAvg_def, keplerInvCosAvg_def]
  have h1 : ∀ u, e * ((1 - e * Real.cos u) * (Real.cos u * ((1 - e * Real.cos u) ^ k)⁻¹)) =
      ((1 - e * Real.cos u) ^ (k - 1))⁻¹ - ((1 - e * Real.cos u) ^ (k - 2))⁻¹ := by
    intro u
    have hne : 1 - e * Real.cos u ≠ 0 := one_sub_mul_cos_ne_zero he
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
    have hk2 : k - 1 = (k - 2) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k - 1)).symm
    have hpow1 : (1 - e * Real.cos u) ^ k =
        (1 - e * Real.cos u) * (1 - e * Real.cos u) ^ (k - 1) := by
      conv_lhs => rw [hk1, pow_succ']
    have hpow2 : (1 - e * Real.cos u) ^ (k - 1) =
        (1 - e * Real.cos u) * (1 - e * Real.cos u) ^ (k - 2) := by
      conv_lhs => rw [hk2, pow_succ']
    have hne2 : (1 - e * Real.cos u) ^ (k - 2) ≠ 0 := pow_ne_zero _ hne
    rw [hpow1, hpow2]
    field_simp [hne, hne2]
    ring
  have hint1 : IntervalIntegrable (fun u ↦ ((1 - e * Real.cos u) ^ (k - 1))⁻¹)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_inv_pow_one_sub_mul_cos (k - 1) he).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u ↦ ((1 - e * Real.cos u) ^ (k - 2))⁻¹)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_inv_pow_one_sub_mul_cos (k - 2) he).intervalIntegrable _ _
  have hlhs : e * ((2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi),
      (1 - e * Real.cos u) * (Real.cos u * ((1 - e * Real.cos u) ^ k)⁻¹)) =
      (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi),
        e * ((1 - e * Real.cos u) * (Real.cos u * ((1 - e * Real.cos u) ^ k)⁻¹)) := by
    rw [mul_left_comm, intervalIntegral.integral_const_mul]
  have hcongr : ∫ u in (0 : ℝ)..(2 * Real.pi),
      e * ((1 - e * Real.cos u) * (Real.cos u * ((1 - e * Real.cos u) ^ k)⁻¹)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        (((1 - e * Real.cos u) ^ (k - 1))⁻¹ - ((1 - e * Real.cos u) ^ (k - 2))⁻¹) :=
    intervalIntegral.integral_congr fun u _ ↦ h1 u
  rw [hlhs, hcongr, intervalIntegral.integral_sub hint1 hint2, mul_sub]

/-- For `2 ≤ k`, `|e| < 1`, and `e ≠ 0`, the orbital average of
`Real.cos u * ((1 - e * Real.cos u) ^ k)⁻¹` equals
`(keplerInvCosAvg (k - 1) e - keplerInvCosAvg (k - 2) e) / e`. -/
theorem keplerOrbitalAvg_cos_mul_inv_pow {k : ℕ} (hk : 2 ≤ k) {e : ℝ} (he : |e| < 1)
    (he0 : e ≠ 0) :
    keplerOrbitalAvg e (fun u ↦ Real.cos u * ((1 - e * Real.cos u) ^ k)⁻¹) =
      (keplerInvCosAvg (k - 1) e - keplerInvCosAvg (k - 2) e) / e :=
  eq_div_of_mul_eq he0 (by rw [mul_comm, mul_keplerOrbitalAvg_cos_mul_inv_pow hk he])

end KeplerInvCosAvg

/-! ### Base evaluation, recurrence, bounds, and continuity -/

section RecurrenceAndBounds

/-- Base inverse-power cosine average for `|e| < 1`:
`keplerInvCosAvg 1 e = (Real.sqrt (1 - e ^ 2))⁻¹`. -/
theorem keplerInvCosAvg_one {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 1 e = (Real.sqrt (1 - e ^ 2))⁻¹ := by
  let s : ℝ := Real.sqrt (1 - e ^ 2)
  have hs_pos : 0 < s := sqrt_one_sub_sq_pos he
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 - e ^ 2 := sq_sqrt_one_sub_sq he
  let α : ℝ := e / (1 + s)
  have h1s_pos : 0 < 1 + s := by linarith
  have h1s_ne : 1 + s ≠ 0 := h1s_pos.ne'
  have hα : |α| < 1 := by
    rw [abs_div, abs_of_pos h1s_pos]
    exact (div_lt_one h1s_pos).mpr (by linarith)
  let F : ℝ → ℝ := fun u ↦ u + 2 * Real.arctan (α * Real.sin u / (1 - α * Real.cos u))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (s / (1 - e * Real.cos u)) u := by
    intro u _
    have hD_pos : 0 < 1 - α * Real.cos u := one_sub_mul_cos_pos hα
    have hD_ne : 1 - α * Real.cos u ≠ 0 := hD_pos.ne'
    have hE_ne : 1 - e * Real.cos u ≠ 0 := one_sub_mul_cos_ne_zero he
    have hN : HasDerivAt (fun x ↦ α * Real.sin x) (α * Real.cos u) u :=
      (Real.hasDerivAt_sin u).const_mul α
    have hD : HasDerivAt (fun x ↦ 1 - α * Real.cos x) (α * Real.sin u) u := by
      have := (Real.hasDerivAt_cos u).const_mul α
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub this
    have hq := hN.fun_div hD hD_ne
    have harctan := ((Real.hasDerivAt_arctan (α * Real.sin u / (1 - α * Real.cos u))).comp
      u hq).const_mul 2
    have hF := (hasDerivAt_id u).fun_add harctan
    have hsum_pos : 0 < (1 - α * Real.cos u) ^ 2 + (α * Real.sin u) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hD_pos) (sq_nonneg _)
    have hsum_ne : (1 - α * Real.cos u) ^ 2 + (α * Real.sin u) ^ 2 ≠ 0 := hsum_pos.ne'
    have hval : 1 + 2 * ((1 + (α * Real.sin u / (1 - α * Real.cos u)) ^ 2)⁻¹ *
        ((α * Real.cos u * (1 - α * Real.cos u) - α * Real.sin u * (α * Real.sin u)) /
          (1 - α * Real.cos u) ^ 2)) = s / (1 - e * Real.cos u) := by
      have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
      have h1plus : 1 + (α * Real.sin u / (1 - α * Real.cos u)) ^ 2 =
          ((1 - α * Real.cos u) ^ 2 + (α * Real.sin u) ^ 2) / (1 - α * Real.cos u) ^ 2 := by
        field_simp [hD_ne]
      rw [h1plus]
      have hsub_id : α * Real.cos u * (1 - α * Real.cos u) - α * Real.sin u * (α * Real.sin u) =
          α * Real.cos u - α ^ 2 := by
        linear_combination -α ^ 2 * hsc
      have hden_id : (1 - α * Real.cos u) ^ 2 + (α * Real.sin u) ^ 2 =
          1 + α ^ 2 - 2 * α * Real.cos u := by
        linear_combination α ^ 2 * hsc
      rw [hsub_id, hden_id]
      have hden_ne : 1 + α ^ 2 - 2 * α * Real.cos u ≠ 0 := hden_id ▸ hsum_ne
      field_simp [hD_ne, hden_ne, hE_ne]
      dsimp only [α]
      field_simp [h1s_ne]
      linear_combination (-1 - s + e * Real.cos u) * hs_sq
    dsimp only [Function.comp_def, id_eq] at hF
    simp only [one_div] at hF
    rw [hval] at hF
    exact hF
  have hint : IntervalIntegrable (fun u ↦ s / (1 - e * Real.cos u))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.div (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      fun _ ↦ one_sub_mul_cos_ne_zero he).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 0 := by simp [F]
  have hF2pi : F (2 * Real.pi) = 2 * Real.pi := by simp [F]
  rw [hF2pi, hF0, sub_zero] at hftc
  have hpull : ∫ u in (0 : ℝ)..(2 * Real.pi), s / (1 - e * Real.cos u) =
      s * ∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ 1)⁻¹ := by
    simp only [pow_one, div_eq_mul_inv, intervalIntegral.integral_const_mul]
  rw [hpull] at hftc
  have hint_eq : ∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ 1)⁻¹ =
      2 * Real.pi / s := eq_div_of_mul_eq hs_ne (by linarith [hftc])
  rw [keplerInvCosAvg_def, hint_eq]
  dsimp only [s]
  field_simp [Real.two_pi_pos.ne', hs_ne]

/-- Base inverse-power cosine average in fractional-power form for `|e| < 1`:
`keplerInvCosAvg 1 e = (1 - e ^ 2) ^ (-(1 / 2 : ℝ))`. -/
theorem keplerInvCosAvg_one_rpow {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 1 e = (1 - e ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [keplerInvCosAvg_one he, Real.rpow_neg (one_sub_sq_pos he).le, Real.sqrt_eq_rpow]

/-- Three-term recurrence for inverse-power cosine averages when `1 ≤ n` and `|e| < 1`:
`n * (1 - e ^ 2) * keplerInvCosAvg (n + 1) e` equals
`(2 * n - 1) * keplerInvCosAvg n e - (n - 1) * keplerInvCosAvg (n - 1) e`. -/
theorem keplerInvCosAvg_recurrence {n : ℕ} (hn : 1 ≤ n) {e : ℝ} (he : |e| < 1) :
    (n : ℝ) * (1 - e ^ 2) * keplerInvCosAvg (n + 1) e =
      (2 * (n : ℝ) - 1) * keplerInvCosAvg n e - ((n : ℝ) - 1) * keplerInvCosAvg (n - 1) e := by
  let g : ℝ → ℝ := fun u ↦ e * (Real.sin u / (1 - e * Real.cos u) ^ n)
  let rhs : ℝ → ℝ := fun u ↦
    (n : ℝ) * (1 - e ^ 2) * ((1 - e * Real.cos u) ^ (n + 1))⁻¹ -
      (2 * (n : ℝ) - 1) * ((1 - e * Real.cos u) ^ n)⁻¹ +
      ((n : ℝ) - 1) * ((1 - e * Real.cos u) ^ (n - 1))⁻¹
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt g (rhs u) u := by
    intro u _
    have hD_ne : 1 - e * Real.cos u ≠ 0 := one_sub_mul_cos_ne_zero he
    have hDn_ne : (1 - e * Real.cos u) ^ n ≠ 0 := pow_ne_zero n hD_ne
    have hD : HasDerivAt (fun x ↦ 1 - e * Real.cos x) (e * Real.sin u) u := by
      have := (Real.hasDerivAt_cos u).const_mul e
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub this
    have hg := ((Real.hasDerivAt_sin u).fun_div (hD.fun_pow n) hDn_ne).const_mul e
    have hval : e * ((Real.cos u * (1 - e * Real.cos u) ^ n -
        Real.sin u * ((n : ℝ) * (1 - e * Real.cos u) ^ (n - 1) * (e * Real.sin u))) /
        ((1 - e * Real.cos u) ^ n) ^ 2) = rhs u := by
      dsimp only [rhs]
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      have hpow_n : (1 - e * Real.cos u) ^ n =
          (1 - e * Real.cos u) ^ (n - 1) * (1 - e * Real.cos u) := by
        conv_lhs => rw [hn_eq, pow_succ]
      have hpow_n1 : (1 - e * Real.cos u) ^ (n + 1) =
          (1 - e * Real.cos u) ^ (n - 1) * (1 - e * Real.cos u) ^ 2 := by
        rw [pow_succ, hpow_n]; ring
      have hDm_ne : (1 - e * Real.cos u) ^ (n - 1) ≠ 0 := pow_ne_zero _ hD_ne
      rw [hpow_n, hpow_n1]
      field_simp [hD_ne, hDm_ne]
      have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
      linear_combination -(n : ℝ) * e ^ 2 * hsc
    rw [hval] at hg
    exact hg
  have hint1 : IntervalIntegrable (fun u ↦ ((1 - e * Real.cos u) ^ (n + 1))⁻¹)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_inv_pow_one_sub_mul_cos (n + 1) he).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u ↦ ((1 - e * Real.cos u) ^ n)⁻¹)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_inv_pow_one_sub_mul_cos n he).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun u ↦ ((1 - e * Real.cos u) ^ (n - 1))⁻¹)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_inv_pow_one_sub_mul_cos (n - 1) he).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable rhs MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hint1.const_mul _).sub (hint2.const_mul _)).add (hint3.const_mul _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs
  have hg0 : g 0 = 0 := by simp [g]
  have hg2pi : g (2 * Real.pi) = 0 := by simp [g]
  rw [hg2pi, hg0, sub_zero] at hftc
  have h1 := intervalIntegral.integral_add
    ((hint1.const_mul ((n : ℝ) * (1 - e ^ 2))).sub (hint2.const_mul (2 * (n : ℝ) - 1)))
    (hint3.const_mul ((n : ℝ) - 1))
  have h2 := intervalIntegral.integral_sub
    (hint1.const_mul ((n : ℝ) * (1 - e ^ 2))) (hint2.const_mul (2 * (n : ℝ) - 1))
  have hsplit : ∫ u in (0 : ℝ)..(2 * Real.pi), rhs u =
      (n : ℝ) * (1 - e ^ 2) *
          (∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ (n + 1))⁻¹) -
        (2 * (n : ℝ) - 1) *
          (∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ n)⁻¹) +
        ((n : ℝ) - 1) *
          (∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ (n - 1))⁻¹) := by
    calc ∫ u in (0 : ℝ)..(2 * Real.pi), rhs u
        = (∫ u in (0 : ℝ)..(2 * Real.pi),
              ((n : ℝ) * (1 - e ^ 2) * ((1 - e * Real.cos u) ^ (n + 1))⁻¹ -
                (2 * (n : ℝ) - 1) * ((1 - e * Real.cos u) ^ n)⁻¹)) +
            ∫ u in (0 : ℝ)..(2 * Real.pi), ((n : ℝ) - 1) * ((1 - e * Real.cos u) ^ (n - 1))⁻¹ :=
          h1
      _ = ((∫ u in (0 : ℝ)..(2 * Real.pi),
              (n : ℝ) * (1 - e ^ 2) * ((1 - e * Real.cos u) ^ (n + 1))⁻¹) -
            (∫ u in (0 : ℝ)..(2 * Real.pi),
              (2 * (n : ℝ) - 1) * ((1 - e * Real.cos u) ^ n)⁻¹)) +
            ∫ u in (0 : ℝ)..(2 * Real.pi),
              ((n : ℝ) - 1) * ((1 - e * Real.cos u) ^ (n - 1))⁻¹ := by
          rw [h2]
      _ = _ := by
          simp only [intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  have hmul := congrArg (fun x ↦ (2 * Real.pi)⁻¹ * x) hftc
  simp only [mul_zero] at hmul
  rw [keplerInvCosAvg_def, keplerInvCosAvg_def, keplerInvCosAvg_def]
  have heq : (2 * Real.pi)⁻¹ *
      ((n : ℝ) * (1 - e ^ 2) *
          (∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ (n + 1))⁻¹) -
        (2 * (n : ℝ) - 1) *
          (∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ n)⁻¹) +
        ((n : ℝ) - 1) *
          (∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ (n - 1))⁻¹)) =
      (n : ℝ) * (1 - e ^ 2) *
        ((2 * Real.pi)⁻¹ *
          ∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ (n + 1))⁻¹) -
      ((2 * (n : ℝ) - 1) *
        ((2 * Real.pi)⁻¹ *
          ∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ n)⁻¹) -
        ((n : ℝ) - 1) *
          ((2 * Real.pi)⁻¹ *
            ∫ u in (0 : ℝ)..(2 * Real.pi), ((1 - e * Real.cos u) ^ (n - 1))⁻¹)) := by
    ring
  exact sub_eq_zero.mp (heq.symm.trans hmul)

/-- Lower bound `1 ≤ Dynamics.keplerInvCosAvg k e` for all `k` and `|e| < 1`. -/
theorem keplerInvCosAvg_one_le (k : ℕ) {e : ℝ} (he : |e| < 1) :
    1 ≤ keplerInvCosAvg k e := by
  let f : ℝ → ℝ := fun u ↦ ((1 - e * Real.cos u) ^ k)⁻¹
  have hf_cont : Continuous f := continuous_inv_pow_one_sub_mul_cos k he
  have h_neg : Continuous (fun u : ℝ ↦ ((1 + e * Real.cos u) ^ k)⁻¹) :=
    (continuous_inv_pow_one_sub_mul_cos k (e := -e) (by simpa [abs_neg] using he)).congr fun u ↦
      by ring_nf
  have hsplit : ∫ u in (0 : ℝ)..(2 * Real.pi), f u =
      (∫ u in (0 : ℝ)..Real.pi, f u) + ∫ u in Real.pi..(2 * Real.pi), f u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 Real.pi)
      (hf_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hshift : ∫ u in Real.pi..(2 * Real.pi), f u =
      ∫ u in (0 : ℝ)..Real.pi, ((1 + e * Real.cos u) ^ k)⁻¹ := by
    have hcomp :=
      intervalIntegral.integral_comp_add_right f Real.pi (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add, ← two_mul] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [f, Real.cos_add_pi]
  have hcomb : ∫ u in (0 : ℝ)..(2 * Real.pi), f u =
      ∫ u in (0 : ℝ)..Real.pi, (((1 - e * Real.cos u) ^ k)⁻¹ + ((1 + e * Real.cos u) ^ k)⁻¹) := by
    rw [hsplit, hshift, intervalIntegral.integral_add (hf_cont.intervalIntegrable 0 Real.pi)
      (h_neg.intervalIntegrable 0 Real.pi)]
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) Real.pi,
      (2 : ℝ) ≤ ((1 - e * Real.cos u) ^ k)⁻¹ + ((1 + e * Real.cos u) ^ k)⁻¹ := by
    intro u _
    have ha : 0 < 1 - e * Real.cos u := one_sub_mul_cos_pos he
    have hb : 0 < 1 + e * Real.cos u := by
      have := one_sub_mul_cos_pos (a := -e) (u := u) (by simpa [abs_neg] using he)
      linarith
    have hx : 0 < ((1 - e * Real.cos u) ^ k)⁻¹ := inv_pos.mpr (pow_pos ha k)
    have hy : 0 < ((1 + e * Real.cos u) ^ k)⁻¹ := inv_pos.mpr (pow_pos hb k)
    have hab : (1 - e * Real.cos u) * (1 + e * Real.cos u) ≤ 1 := by
      have hsq : 0 ≤ (e * Real.cos u) ^ 2 := sq_nonneg _
      nlinarith
    have hpow : ((1 - e * Real.cos u) ^ k) * ((1 + e * Real.cos u) ^ k) ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_pos ha hb).le hab
    have hxy : 1 ≤ ((1 - e * Real.cos u) ^ k)⁻¹ * ((1 + e * Real.cos u) ^ k)⁻¹ := by
      rw [← mul_inv, one_le_inv₀ (mul_pos (pow_pos ha k) (pow_pos hb k))]
      exact hpow
    by_contra! hlt
    nlinarith [sq_nonneg (((1 - e * Real.cos u) ^ k)⁻¹ - ((1 + e * Real.cos u) ^ k)⁻¹)]
  have hmono : ∫ _ in (0 : ℝ)..Real.pi, (2 : ℝ) ≤
      ∫ u in (0 : ℝ)..Real.pi, (((1 - e * Real.cos u) ^ k)⁻¹ + ((1 + e * Real.cos u) ^ k)⁻¹) :=
    intervalIntegral.integral_mono_on Real.pi_pos.le intervalIntegrable_const
      ((hf_cont.add h_neg).intervalIntegrable 0 Real.pi) hpt
  have hconst : ∫ _ in (0 : ℝ)..Real.pi, (2 : ℝ) = 2 * Real.pi := by simp [mul_comm]
  rw [keplerInvCosAvg_def, hcomb]
  have hge : 2 * Real.pi ≤ ∫ u in (0 : ℝ)..Real.pi,
      (((1 - e * Real.cos u) ^ k)⁻¹ + ((1 + e * Real.cos u) ^ k)⁻¹) := hconst ▸ hmono
  calc (1 : ℝ)
      = (2 * Real.pi)⁻¹ * (2 * Real.pi) := by field_simp [Real.two_pi_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr Real.two_pi_pos.le)

/-- Positivity `0 < Dynamics.keplerInvCosAvg k e` for all `k` and `|e| < 1`. -/
theorem keplerInvCosAvg_pos (k : ℕ) {e : ℝ} (he : |e| < 1) :
    0 < keplerInvCosAvg k e :=
  lt_of_lt_of_le zero_lt_one (keplerInvCosAvg_one_le k he)

/-- Continuity of `Dynamics.keplerInvCosAvg k` at every `e` with `|e| < 1`. -/
theorem continuousAt_keplerInvCosAvg {k : ℕ} {e : ℝ} (he : |e| < 1) :
    ContinuousAt (keplerInvCosAvg k) e := by
  induction k using Nat.strong_induction_on generalizing e with
  | _ k ih =>
    rcases k with _ | _ | n
    · have hconst : keplerInvCosAvg 0 = fun _ ↦ 1 := by
        ext x; exact keplerInvCosAvg_zero x
      rw [hconst]
      exact continuousAt_const
    · have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
      have hev : (fun x ↦ keplerInvCosAvg 1 x) =ᶠ[𝓝 e]
          fun x ↦ (Real.sqrt (1 - x ^ 2))⁻¹ := by
        filter_upwards [hopen.mem_nhds he] with x hx
        exact keplerInvCosAvg_one hx
      refine ContinuousAt.congr ?_ hev.symm
      have hcont : ContinuousAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) e :=
        (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousAt
      exact hcont.inv₀ (sqrt_one_sub_sq_ne_zero he)
    · let m : ℕ := n + 1
      have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
      have hev : (fun x ↦ keplerInvCosAvg (n + 2) x) =ᶠ[𝓝 e]
          fun x ↦ ((2 * (m : ℝ) - 1) * keplerInvCosAvg m x -
            ((m : ℝ) - 1) * keplerInvCosAvg (m - 1) x) / ((m : ℝ) * (1 - x ^ 2)) := by
        filter_upwards [hopen.mem_nhds he] with x hx
        have hrec := keplerInvCosAvg_recurrence (n := m) (by omega) hx
        have hden : (m : ℝ) * (1 - x ^ 2) ≠ 0 :=
          mul_ne_zero (by positivity) (one_sub_sq_pos hx).ne'
        exact eq_div_of_mul_eq hden (by linarith)
      refine ContinuousAt.congr ?_ hev.symm
      have ih1 : ContinuousAt (keplerInvCosAvg m) e := ih m (by omega) he
      have ih2 : ContinuousAt (keplerInvCosAvg (m - 1)) e := ih (m - 1) (by omega) he
      have hnum := (ih1.const_mul (2 * (m : ℝ) - 1)).sub (ih2.const_mul ((m : ℝ) - 1))
      have hden_cont : ContinuousAt (fun x : ℝ ↦ (m : ℝ) * (1 - x ^ 2)) e :=
        (continuousAt_const.sub (continuousAt_id.pow 2)).const_mul (m : ℝ)
      have hden_ne : (m : ℝ) * (1 - e ^ 2) ≠ 0 :=
        mul_ne_zero (by positivity) (one_sub_sq_pos he).ne'
      exact hnum.div hden_cont hden_ne

/-- Circular-orbit limit `Dynamics.keplerInvCosAvg k e → 1` as `e → 0`. -/
theorem tendsto_keplerInvCosAvg_zero (k : ℕ) :
    Filter.Tendsto (keplerInvCosAvg k) (𝓝 0) (𝓝 1) := by
  have h := (continuousAt_keplerInvCosAvg (k := k) (by norm_num : |(0 : ℝ)| < 1)).tendsto
  rwa [keplerInvCosAvg_zero_ecc] at h

end RecurrenceAndBounds

/-! ### Explicit closed forms for k = 2 through k = 9 -/

section ClosedForms

private lemma keplerInvCosAvg_step {n : ℕ} {e rhs : ℝ} (hn : (n : ℝ) ≠ 0) (he : |e| < 1)
    (h : (n : ℝ) * (1 - e ^ 2) * keplerInvCosAvg (n + 1) e = rhs) :
    keplerInvCosAvg (n + 1) e = rhs / ((n : ℝ) * (1 - e ^ 2)) :=
  eq_div_of_mul_eq (mul_ne_zero hn (one_sub_sq_pos he).ne') (by rw [mul_comm]; exact h)

/-- Closed-form average for `k = 2` and `|e| < 1`:
`keplerInvCosAvg 2 e = ((1 - e ^ 2) * Real.sqrt (1 - e ^ 2))⁻¹`. -/
theorem keplerInvCosAvg_two {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 2 e = ((1 - e ^ 2) * Real.sqrt (1 - e ^ 2))⁻¹ := by
  have hrec := keplerInvCosAvg_recurrence (n := 1) le_rfl he
  rw [keplerInvCosAvg_one he, keplerInvCosAvg_zero] at hrec
  rw [keplerInvCosAvg_step (n := 1) (by norm_num) he hrec]
  norm_num
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]

/-- Closed-form fractional-power average for `k = 2` and `|e| < 1`. -/
theorem keplerInvCosAvg_two_rpow {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 2 e = (1 - e ^ 2) ^ (-(3 / 2 : ℝ)) := by
  rw [keplerInvCosAvg_two he]
  simpa using inv_pow_mul_inv_sqrt_eq_rpow (one_sub_sq_pos he) 1

/-- Closed-form average for `k = 3` and `|e| < 1`:
`keplerInvCosAvg 3 e = (2 + e ^ 2) / (2 * (1 - e ^ 2) ^ 2 * Real.sqrt (1 - e ^ 2))`. -/
theorem keplerInvCosAvg_three {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 3 e =
      (2 + e ^ 2) / (2 * (1 - e ^ 2) ^ 2 * Real.sqrt (1 - e ^ 2)) := by
  have hrec := keplerInvCosAvg_recurrence (n := 2) (by decide) he
  rw [keplerInvCosAvg_two he, keplerInvCosAvg_one he] at hrec
  rw [keplerInvCosAvg_step (by norm_num) he hrec]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form fractional-power average for `k = 3` and `|e| < 1`. -/
theorem keplerInvCosAvg_three_rpow {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 3 e = (1 + e ^ 2 / 2) * (1 - e ^ 2) ^ (-(5 / 2 : ℝ)) := by
  have hr := inv_pow_mul_inv_sqrt_eq_rpow (one_sub_sq_pos he) 2
  norm_num at hr
  rw [keplerInvCosAvg_three he, ← hr]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]

/-- Closed-form average for `k = 4` and `|e| < 1`:
`keplerInvCosAvg 4 e = (2 + 3 * e ^ 2) / (2 * (1 - e ^ 2) ^ 3 * Real.sqrt (1 - e ^ 2))`. -/
theorem keplerInvCosAvg_four {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 4 e =
      (2 + 3 * e ^ 2) / (2 * (1 - e ^ 2) ^ 3 * Real.sqrt (1 - e ^ 2)) := by
  have hrec := keplerInvCosAvg_recurrence (n := 3) (by decide) he
  rw [keplerInvCosAvg_three he, keplerInvCosAvg_two he] at hrec
  rw [keplerInvCosAvg_step (by norm_num) he hrec]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form fractional-power average for `k = 4` and `|e| < 1`. -/
theorem keplerInvCosAvg_four_rpow {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 4 e = (1 + 3 / 2 * e ^ 2) * (1 - e ^ 2) ^ (-(7 / 2 : ℝ)) := by
  have hr := inv_pow_mul_inv_sqrt_eq_rpow (one_sub_sq_pos he) 3
  norm_num at hr
  rw [keplerInvCosAvg_four he, ← hr]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]

/-- Closed-form average for `k = 5` and `|e| < 1`:
`keplerInvCosAvg 5 e` equals
`(8 + 24 * e ^ 2 + 3 * e ^ 4) / (8 * (1 - e ^ 2) ^ 4 * Real.sqrt (1 - e ^ 2))`. -/
theorem keplerInvCosAvg_five {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 5 e =
      (8 + 24 * e ^ 2 + 3 * e ^ 4) / (8 * (1 - e ^ 2) ^ 4 * Real.sqrt (1 - e ^ 2)) := by
  have hrec := keplerInvCosAvg_recurrence (n := 4) (by decide) he
  rw [keplerInvCosAvg_four he, keplerInvCosAvg_three he] at hrec
  rw [keplerInvCosAvg_step (by norm_num) he hrec]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form fractional-power average for `k = 5` and `|e| < 1`. -/
theorem keplerInvCosAvg_five_rpow {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 5 e =
      (1 + 3 * e ^ 2 + 3 / 8 * e ^ 4) * (1 - e ^ 2) ^ (-(9 / 2 : ℝ)) := by
  have hr := inv_pow_mul_inv_sqrt_eq_rpow (one_sub_sq_pos he) 4
  norm_num at hr
  rw [keplerInvCosAvg_five he, ← hr]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form average for `k = 6` and `|e| < 1`:
`keplerInvCosAvg 6 e` equals
`(8 + 40 * e ^ 2 + 15 * e ^ 4) / (8 * (1 - e ^ 2) ^ 5 * Real.sqrt (1 - e ^ 2))`. -/
theorem keplerInvCosAvg_six {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 6 e =
      (8 + 40 * e ^ 2 + 15 * e ^ 4) / (8 * (1 - e ^ 2) ^ 5 * Real.sqrt (1 - e ^ 2)) := by
  have hrec := keplerInvCosAvg_recurrence (n := 5) (by decide) he
  rw [keplerInvCosAvg_five he, keplerInvCosAvg_four he] at hrec
  rw [keplerInvCosAvg_step (by norm_num) he hrec]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form fractional-power average for `k = 6` and `|e| < 1`. -/
theorem keplerInvCosAvg_six_rpow {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 6 e =
      (1 + 5 * e ^ 2 + 15 / 8 * e ^ 4) * (1 - e ^ 2) ^ (-(11 / 2 : ℝ)) := by
  have hr := inv_pow_mul_inv_sqrt_eq_rpow (one_sub_sq_pos he) 5
  norm_num at hr
  rw [keplerInvCosAvg_six he, ← hr]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form average for `k = 7` and `|e| < 1`:
`keplerInvCosAvg 7 e` equals
`(16 + 120 * e ^ 2 + 90 * e ^ 4 + 5 * e ^ 6) / (16 * (1 - e ^ 2) ^ 6 * Real.sqrt (1 - e ^ 2))`. -/
theorem keplerInvCosAvg_seven {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 7 e =
      (16 + 120 * e ^ 2 + 90 * e ^ 4 + 5 * e ^ 6) /
        (16 * (1 - e ^ 2) ^ 6 * Real.sqrt (1 - e ^ 2)) := by
  have hrec := keplerInvCosAvg_recurrence (n := 6) (by decide) he
  rw [keplerInvCosAvg_six he, keplerInvCosAvg_five he] at hrec
  rw [keplerInvCosAvg_step (by norm_num) he hrec]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form fractional-power average for `k = 7` and `|e| < 1`. -/
theorem keplerInvCosAvg_seven_rpow {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 7 e =
      (1 + 15 / 2 * e ^ 2 + 45 / 8 * e ^ 4 + 5 / 16 * e ^ 6) *
        (1 - e ^ 2) ^ (-(13 / 2 : ℝ)) := by
  have hr := inv_pow_mul_inv_sqrt_eq_rpow (one_sub_sq_pos he) 6
  norm_num at hr
  rw [keplerInvCosAvg_seven he, ← hr]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form average for `k = 8` and `|e| < 1`:
`keplerInvCosAvg 8 e` equals
`(16 + 168 * e ^ 2 + 210 * e ^ 4 + 35 * e ^ 6) / (16 * (1 - e ^ 2) ^ 7 * Real.sqrt (1 - e ^ 2))`.
-/
theorem keplerInvCosAvg_eight {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 8 e =
      (16 + 168 * e ^ 2 + 210 * e ^ 4 + 35 * e ^ 6) /
        (16 * (1 - e ^ 2) ^ 7 * Real.sqrt (1 - e ^ 2)) := by
  have hrec := keplerInvCosAvg_recurrence (n := 7) (by decide) he
  rw [keplerInvCosAvg_seven he, keplerInvCosAvg_six he] at hrec
  rw [keplerInvCosAvg_step (by norm_num) he hrec]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form fractional-power average for `k = 8` and `|e| < 1`. -/
theorem keplerInvCosAvg_eight_rpow {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 8 e =
      (1 + 21 / 2 * e ^ 2 + 105 / 8 * e ^ 4 + 35 / 16 * e ^ 6) *
        (1 - e ^ 2) ^ (-(15 / 2 : ℝ)) := by
  have hr := inv_pow_mul_inv_sqrt_eq_rpow (one_sub_sq_pos he) 7
  norm_num at hr
  rw [keplerInvCosAvg_eight he, ← hr]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form average for `k = 9` and `|e| < 1`:
`keplerInvCosAvg 9 e` equals `(128 + 1792 * e ^ 2 + 3360 * e ^ 4 + 1120 * e ^ 6 + 35 * e ^ 8)`
divided by `128 * (1 - e ^ 2) ^ 8 * Real.sqrt (1 - e ^ 2)`. -/
theorem keplerInvCosAvg_nine {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 9 e =
      (128 + 1792 * e ^ 2 + 3360 * e ^ 4 + 1120 * e ^ 6 + 35 * e ^ 8) /
        (128 * (1 - e ^ 2) ^ 8 * Real.sqrt (1 - e ^ 2)) := by
  have hrec := keplerInvCosAvg_recurrence (n := 8) (by decide) he
  rw [keplerInvCosAvg_eight he, keplerInvCosAvg_seven he] at hrec
  rw [keplerInvCosAvg_step (by norm_num) he hrec]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

/-- Closed-form fractional-power average for `k = 9` and `|e| < 1`. -/
theorem keplerInvCosAvg_nine_rpow {e : ℝ} (he : |e| < 1) :
    keplerInvCosAvg 9 e =
      (1 + 14 * e ^ 2 + 105 / 4 * e ^ 4 + 35 / 4 * e ^ 6 + 35 / 128 * e ^ 8) *
        (1 - e ^ 2) ^ (-(17 / 2 : ℝ)) := by
  have hr := inv_pow_mul_inv_sqrt_eq_rpow (one_sub_sq_pos he) 8
  norm_num at hr
  rw [keplerInvCosAvg_nine he, ← hr]
  field_simp [(one_sub_sq_pos he).ne', sqrt_one_sub_sq_ne_zero he]; ring

end ClosedForms

end Dynamics
