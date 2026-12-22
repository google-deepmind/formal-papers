module

public import PaperLib.Probability.Martingale.Transform.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Convergence
public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Majorization

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Burkholder's Sharp $L^p$ Martingale Transform Inequality

This module proves Burkholder's sharp $L^p$ inequality ($1 < p < \infty$) for discrete predictable
martingale transforms with $[-1, 1]$-bounded multipliers on real Hilbert spaces via Burkholder's
explicit Bellman majorant, regularized directional concavity, and conditional orthogonality.

## Main declarations

* `MeasureTheory.burkholderStar`, `MeasureTheory.burkholderStar_eq_left`,
  `MeasureTheory.burkholderStar_eq_right`, `MeasureTheory.burkholderStar_two`,
  `MeasureTheory.two_le_burkholderStar`, `MeasureTheory.one_le_burkholderStar_sub_one`,
  `MeasureTheory.burkholderStar_sub_one_pos`, `MeasureTheory.burkholderStar_div_sub_one`.
* `MeasureTheory.burkholderV`, `MeasureTheory.burkholder_rpow_sub_le`,
  `MeasureTheory.burkholderV_le_burkholderU`, `MeasureTheory.burkholderSubgrad`,
  `MeasureTheory.burkholder_unscaled_le_add_inner_subgrad`,
  `MeasureTheory.norm_burkholderSubgrad_le`, `MeasureTheory.StronglyMeasurable.burkholderSubgrad`.
* `MeasureTheory.Martingale.memLp_martingaleTransform`,
  `MeasureTheory.Martingale.integral_norm_martingaleTransform_rpow_le`,
  `MeasureTheory.Martingale.eLpNorm_martingaleTransform_le`,
  `MeasureTheory.Martingale.eLpNorm_martingaleTransform_const_le`,
  `MeasureTheory.Martingale.integral_norm_martingaleTransform_const_rpow_le`,
  `MeasureTheory.Martingale.iSup_eLpNorm_martingaleTransform_le`,
  `MeasureTheory.Martingale.eLpNorm_limitProcess_martingaleTransform_le`.
* `MeasureTheory.exists_nontrivial_burkholder_martingaleTransform`,
  `MeasureTheory.exists_martingaleTransform_eLpNorm_four_gt`,
  `MeasureTheory.exists_anticipating_violates_burkholder_l2`.

## References

* Yong Jiao, Sijie Luo, Dmitriy Zanin, Dejian Zhou, *The Strong Naor--Schechtman Convolution
  Inequality on the Product of Cyclic Groups*, arXiv:2609.15768 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### Maximal conjugate exponent $p^*$ -/

section BurkholderExponent

/-- Burkholder's maximal conjugate exponent $p^* = \max(p, p / (p - 1))$ for a real exponent $p$. -/
noncomputable def burkholderStar (p : ℝ) : ℝ := max p (p / (p - 1))

/-- Definitional formula for `burkholderStar`. -/
theorem burkholderStar_def (p : ℝ) : burkholderStar p = max p (p / (p - 1)) := (rfl)

/-- For $p \ge 2$, the maximal conjugate exponent equals $p$. -/
theorem burkholderStar_eq_left {p : ℝ} (hp : 2 ≤ p) : burkholderStar p = p :=
  Real.max_conjExponent_of_two_le hp

/-- For $1 < p \le 2$, the maximal conjugate exponent equals $p / (p - 1)$. -/
theorem burkholderStar_eq_right {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    burkholderStar p = p / (p - 1) :=
  Real.max_conjExponent_of_le_two hp1 hp2

/-- At $p = 2$, Burkholder's maximal conjugate exponent equals $2$. -/
@[simp, grind =]
theorem burkholderStar_two : burkholderStar 2 = 2 := by rw [burkholderStar_def]; norm_num

/-- For every $p > 1$, Burkholder's maximal conjugate exponent satisfies $2 \le p^*$. -/
theorem two_le_burkholderStar {p : ℝ} (hp : 1 < p) : 2 ≤ burkholderStar p :=
  Real.two_le_max_div_sub_one hp

/-- For every $p > 1$, Burkholder's sharp transform constant satisfies $1 \le p^* - 1$. -/
theorem one_le_burkholderStar_sub_one {p : ℝ} (hp : 1 < p) : 1 ≤ burkholderStar p - 1 := by
  linarith [two_le_burkholderStar hp]

/-- For every $p > 1$, Burkholder's sharp transform constant $p^* - 1$ is strictly positive. -/
theorem burkholderStar_sub_one_pos {p : ℝ} (hp : 1 < p) : 0 < burkholderStar p - 1 := by
  linarith [two_le_burkholderStar hp]

/-- H\"older-conjugate invariance of `burkholderStar`: for $p > 1$, $(p / (p - 1))^* = p^*$. -/
theorem burkholderStar_div_sub_one {p : ℝ} (hp : 1 < p) :
    burkholderStar (p / (p - 1)) = burkholderStar p := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hconj : p / (p - 1) / (p / (p - 1) - 1) = p := by
    rw [show p / (p - 1) - 1 = 1 / (p - 1) by field_simp; ring]; field_simp
  rw [burkholderStar_def, burkholderStar_def, hconj, max_comm]

end BurkholderExponent

/-! ### Burkholder's target functional, majorant, and pointwise majorization -/

section PointwiseMajorization

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Burkholder's target functional $V_p(x, y) = \|y\|^p - (p^* - 1)^p \|x\|^p$. -/
noncomputable def burkholderV (p : ℝ) (x y : E) : ℝ :=
  ‖y‖ ^ p - (burkholderStar p - 1) ^ p * ‖x‖ ^ p

/-- Definitional formula for `burkholderV`. -/
theorem burkholderV_def (p : ℝ) (x y : E) :
    burkholderV p x y = ‖y‖ ^ p - (burkholderStar p - 1) ^ p * ‖x‖ ^ p := (rfl)

/-- At $(0, 0)$, `burkholderV` vanishes for every nonzero exponent $p$. -/
@[simp, grind =]
theorem burkholderV_zero_zero {p : ℝ} (hp : p ≠ 0) : burkholderV p (0 : E) 0 = 0 := by
  simp [burkholderV_def, Real.zero_rpow hp]

/-- **Scalar pointwise majorization for Burkholder's function**: for $p > 1$ and $r, s \ge 0$,
$s^p - (p^* - 1)^p r^p \le p(1 - 1 / p^*)^{p - 1}(s - (p^* - 1) r)(r + s)^{p - 1}$. -/
theorem burkholder_rpow_sub_le {p r s : ℝ} (hp : 1 < p) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    s ^ p - (burkholderStar p - 1) ^ p * r ^ p ≤
      p * (1 - 1 / burkholderStar p) ^ (p - 1) *
        ((s - (burkholderStar p - 1) * r) * (r + s) ^ (p - 1)) := by
  simpa only [TauCeti.burkholderU_def, burkholderStar_def, Real.conjExponent, mul_assoc] using
    TauCeti.rpow_sub_mul_rpow_le_burkholderU hp hr hs

/-- **Pointwise majorization $V_p(x, y) \le U_p(\|x\|, \|y\|)$** on any seminormed group $E$
($p > 1$). -/
theorem burkholderV_le_burkholderU {p : ℝ} (hp : 1 < p) (x y : E) :
    burkholderV p x y ≤ TauCeti.burkholderU p ‖x‖ ‖y‖ :=
  TauCeti.rpow_sub_mul_rpow_le_burkholderU hp (norm_nonneg x) (norm_nonneg y)

end PointwiseMajorization

/-! ### Regularized directional concavity and closed-form Hilbert subgradient -/

section NormedLimitHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma tendsto_sqrt_norm_sq_add_inv_succ (z : E) :
    Tendsto (fun k : ℕ ↦ Real.sqrt (‖z‖ ^ 2 + (((k : ℝ) + 1)⁻¹) ^ 2)) atTop (𝓝 ‖z‖) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsq := (tendsto_const_nhds (x := ‖z‖ ^ 2)).add (hinv.pow 2)
  simpa [Real.sqrt_sq (norm_nonneg z)] using hsq.sqrt

private lemma norm_inv_norm_smul_le [NormedSpace ℝ E] (c : ℝ) (z : E) :
    ‖(c * ‖z‖⁻¹) • z‖ ≤ |c| := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hnz), mul_assoc,
    inv_mul_cancel₀ hnz.ne', mul_one]

private lemma tendsto_div_reg_smul [NormedSpace ℝ E] {f : ℕ → ℝ} {A : ℝ}
    (hf : Tendsto f atTop (𝓝 A)) (z : E) :
    Tendsto (fun k : ℕ ↦ (f k / Real.sqrt (‖z‖ ^ 2 + (((k : ℝ) + 1)⁻¹) ^ 2)) • z)
      atTop (𝓝 ((A * ‖z‖⁻¹) • z)) := by
  rcases eq_or_ne z 0 with rfl | hz; · simp only [smul_zero]; exact tendsto_const_nhds
  rw [← div_eq_mul_inv]
  exact (hf.div (tendsto_sqrt_norm_sq_add_inv_succ z) (norm_pos_iff.mpr hz).ne').smul
    tendsto_const_nhds
end NormedLimitHelpers

section RegularizedConcavityAndSubgradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form supporting subgradient $G_p(x, y, v) \in E$ for Burkholder's unscaled kernel on a
real Hilbert space $E$ along direction $(D, v \cdot D)$. -/
noncomputable def burkholderSubgrad (p : ℝ) (x y : E) (v : ℝ) : E :=
  let a := burkholderStar p - 1
  (‖x‖ + ‖y‖) ^ (p - 2) • (((-a * p * ‖x‖ + (p - 1 - a) * ‖y‖) * ‖x‖⁻¹) • x +
    (v * ((1 - a * (p - 1)) * ‖x‖ + p * ‖y‖) * ‖y‖⁻¹) • y)

/-- Definitional formula for `burkholderSubgrad`. -/
theorem burkholderSubgrad_def (p : ℝ) (x y : E) (v : ℝ) :
    burkholderSubgrad p x y v = (‖x‖ + ‖y‖) ^ (p - 2) •
      (((-(burkholderStar p - 1) * p * ‖x‖ + (p - 1 - (burkholderStar p - 1)) * ‖y‖) * ‖x‖⁻¹) • x +
        (v * ((1 - (burkholderStar p - 1) * (p - 1)) * ‖x‖ + p * ‖y‖) * ‖y‖⁻¹) • y) := (rfl)

/-- At $(0, 0)$, `burkholderSubgrad` vanishes identically for all $p$ and $v$. -/
@[simp, grind =]
theorem burkholderSubgrad_zero_zero (p v : ℝ) : burkholderSubgrad p (0 : E) 0 v = 0 := by
  simp [burkholderSubgrad_def]

/-- Norm growth bound for `burkholderSubgrad`: for $p > 1$ and $|v| \le 1$,
$\|G_p(x, y, v)\| \le 2 p^*(p + 1)(\|x\| + \|y\|)^{p - 1}$. -/
theorem norm_burkholderSubgrad_le {p v : ℝ} (hp : 1 < p) (hv : |v| ≤ 1) (x y : E) :
    ‖burkholderSubgrad p x y v‖ ≤ 2 * burkholderStar p * (p + 1) * (‖x‖ + ‖y‖) ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases (add_nonneg (norm_nonneg x) (norm_nonneg y)).eq_or_lt with h0 | hpos
  · have hx0 : x = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x, norm_nonneg y])
    have hy0 : y = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x, norm_nonneg y])
    subst hx0 hy0; simp [Real.zero_rpow hp1.ne']
  let a := burkholderStar p - 1
  have ha_pos : 0 < a := burkholderStar_sub_one_pos hp
  have ha_star : a + 1 = burkholderStar p := sub_add_cancel _ _
  have hx_bd : ‖((-a * p * ‖x‖ + (p - 1 - a) * ‖y‖) * ‖x‖⁻¹) • x‖ ≤
      burkholderStar p * (p + 1) * (‖x‖ + ‖y‖) := by
    rw [← ha_star]; refine (norm_inv_norm_smul_le _ x).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [show 0 ≤ (a + p + 1) * ‖x‖ + (a * p + 2 * p) * ‖y‖ by positivity]
    · linarith [show 0 ≤ (2 * a * p + a + p + 1) * ‖x‖ + (a * p + 2 * a + 2) * ‖y‖ by positivity]
  have hy_bd : ‖(v * ((1 - a * (p - 1)) * ‖x‖ + p * ‖y‖) * ‖y‖⁻¹) • y‖ ≤
      burkholderStar p * (p + 1) * (‖x‖ + ‖y‖) := by
    rw [← ha_star]; refine (norm_inv_norm_smul_le _ y).trans ?_
    rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) hv).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [show 0 ≤ (2 * a + p + 2) * ‖x‖ + (a * p + a + 2 * p + 1) * ‖y‖ by positivity]
    · linarith [show 0 ≤ (2 * a * p + p) * ‖x‖ + (a * p + a + 1) * ‖y‖ by positivity]
  let w := ((-a * p * ‖x‖ + (p - 1 - a) * ‖y‖) * ‖x‖⁻¹) • x +
    (v * ((1 - a * (p - 1)) * ‖x‖ + p * ‖y‖) * ‖y‖⁻¹) • y
  have hw_bd : ‖w‖ ≤ 2 * burkholderStar p * (p + 1) * (‖x‖ + ‖y‖) :=
    (norm_add_le _ _).trans (by linarith)
  rw [burkholderSubgrad_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact (mul_le_mul_of_nonneg_left hw_bd (Real.rpow_nonneg hpos.le _)).trans_eq
    (by rw [mul_left_comm, ← Real.rpow_add_one hpos.ne', show p - 2 + 1 = p - 1 by ring])

/-- Strong measurability of `burkholderSubgrad` under strong measurability of its arguments. -/
theorem StronglyMeasurable.burkholderSubgrad {Ω : Type*} {m : MeasurableSpace Ω}
    {x y : Ω → E} {v : Ω → ℝ} (p : ℝ)
    (hx : StronglyMeasurable[m] x) (hy : StronglyMeasurable[m] y) (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun ω ↦ MeasureTheory.burkholderSubgrad p (x ω) (y ω) (v ω)) := by
  let a := burkholderStar p - 1
  have hnx := hx.norm; have hny := hy.norm
  exact (((hnx.add hny).measurable.pow_const (p - 2)).stronglyMeasurable).smul
    ((((((hnx.const_mul (-a * p)).add (hny.const_mul (p - 1 - a))).mul
      hnx.measurable.inv.stronglyMeasurable).smul hx)).add
      (((hv.mul ((hnx.const_mul (1 - a * (p - 1))).add (hny.const_mul p))).mul
        hny.measurable.inv.stronglyMeasurable).smul hy))

private noncomputable def regNorm (z W : E) (ε t : ℝ) : ℝ := Real.sqrt (‖z + t • W‖ ^ 2 + ε ^ 2)

private lemma regNorm_pos (z W : E) {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < regNorm z W ε t :=
  Real.sqrt_pos.mpr (by positivity)

private lemma hasDerivAt_regNorm (z W : E) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (regNorm z W ε) (inner ℝ (z + t • W) W / regNorm z W ε t) t := by
  have hpoly : (fun τ : ℝ ↦ ‖z + τ • W‖ ^ 2) =
      fun τ : ℝ ↦ ‖z‖ ^ 2 + 2 * inner ℝ z W * τ + ‖W‖ ^ 2 * τ ^ 2 := by
    ext τ; rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hd_sq : HasDerivAt (fun τ : ℝ ↦ ‖z + τ • W‖ ^ 2) (2 * inner ℝ (z + t • W) W) t := by
    rw [hpoly]
    refine (((hasDerivAt_const t (‖z‖ ^ 2)).add
      ((hasDerivAt_id t).const_mul (2 * inner ℝ z W))).add
      (((hasDerivAt_id t).pow 2).const_mul (‖W‖ ^ 2))).congr_deriv ?_
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial, id_eq]; ring
  have hpos : 0 < ‖z + t • W‖ ^ 2 + ε ^ 2 := by positivity
  refine ((hd_sq.add_const (ε ^ 2)).sqrt hpos.ne').congr_deriv ?_
  rw [regNorm]; field_simp [(Real.sqrt_pos.mpr hpos).ne']

private lemma regNorm_deriv_sq_le (z W : E) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (inner ℝ (z + t • W) W / regNorm z W ε t) ^ 2 ≤ ‖W‖ ^ 2 := by
  have hr : 0 < regNorm z W ε t := regNorm_pos z W hε t
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hr), regNorm, Real.sq_sqrt (by positivity)]
  have hsq : (inner ℝ (z + t • W) W) ^ 2 ≤ (‖z + t • W‖ * ‖W‖) ^ 2 := by
    rw [← sq_abs (inner ℝ (z + t • W) W)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (z + t • W) W) 2
  nlinarith [sq_nonneg ε, sq_nonneg ‖W‖]

private lemma hasDerivAt_regNorm_deriv (z W : E) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (fun τ ↦ inner ℝ (z + τ • W) W / regNorm z W ε τ)
      ((‖W‖ ^ 2 - (inner ℝ (z + t • W) W / regNorm z W ε t) ^ 2) / regNorm z W ε t) t := by
  have hnum : HasDerivAt (fun τ : ℝ ↦ inner ℝ (z + τ • W) W) (‖W‖ ^ 2) t := by
    have heq : (fun τ : ℝ ↦ inner ℝ (z + τ • W) W) = fun τ ↦ inner ℝ z W + τ * ‖W‖ ^ 2 := by
      ext τ; rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
    rw [heq]
    exact (((hasDerivAt_id t).mul_const (‖W‖ ^ 2)).const_add (inner ℝ z W)).congr_deriv (by ring)
  have hr : 0 < regNorm z W ε t := regNorm_pos z W hε t
  exact (hnum.div (hasDerivAt_regNorm z W hε t) hr.ne').congr_deriv (by field_simp [hr.ne'])

private noncomputable def phiReg (p : ℝ) (x y D : E) (v ε t : ℝ) : ℝ :=
  (regNorm y (v • D) ε t - (burkholderStar p - 1) * regNorm x D ε t) *
    (regNorm x D ε t + regNorm y (v • D) ε t) ^ (p - 1)

private noncomputable def phiRegDeriv (p : ℝ) (x y D : E) (v ε t : ℝ) : ℝ :=
  let a := burkholderStar p - 1
  let r := regNorm x D ε t; let s := regNorm y (v • D) ε t
  let u := inner ℝ (x + t • D) D / r; let w := inner ℝ (y + t • (v • D)) (v • D) / s
  (r + s) ^ (p - 2) * ((-a * p * r + (p - 1 - a) * s) * u + ((1 - a * (p - 1)) * r + p * s) * w)

private noncomputable def phiRegDeriv2 (p : ℝ) (x y D : E) (v ε t : ℝ) : ℝ :=
  let a := burkholderStar p - 1
  let r := regNorm x D ε t; let s := regNorm y (v • D) ε t
  let u := inner ℝ (x + t • D) D / r; let w := inner ℝ (y + t • (v • D)) (v • D) / s
  (p - 2) * (r + s) ^ (p - 3) * (u + w) *
      ((-a * p * r + (p - 1 - a) * s) * u + ((1 - a * (p - 1)) * r + p * s) * w) +
    (r + s) ^ (p - 2) * ((-a * p * u + (p - 1 - a) * w) * u +
      (-a * p * r + (p - 1 - a) * s) * ((‖D‖ ^ 2 - u ^ 2) / r) +
      (((1 - a * (p - 1)) * u + p * w) * w +
        ((1 - a * (p - 1)) * r + p * s) * ((‖v • D‖ ^ 2 - w ^ 2) / s)))

private lemma hasDerivAt_phiReg {p : ℝ} (x y D : E) (v : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (phiReg p x y D v ε) (phiRegDeriv p x y D v ε t) t := by
  have hr := hasDerivAt_regNorm x D hε t; have hs := hasDerivAt_regNorm y (v • D) hε t
  have hrs_pos := add_pos (regNorm_pos x D hε t) (regNorm_pos y (v • D) hε t)
  have hpow : (regNorm x D ε t + regNorm y (v • D) ε t) ^ (p - 1) =
      (regNorm x D ε t + regNorm y (v • D) ε t) ^ (p - 2) *
        (regNorm x D ε t + regNorm y (v • D) ε t) := by
    rw [← Real.rpow_add_one hrs_pos.ne']; ring_nf
  refine ((hs.sub (hr.const_mul (burkholderStar p - 1))).mul
    ((hr.add hs).rpow_const (p := p - 1) (Or.inl hrs_pos.ne'))).congr_deriv ?_
  simp only [phiRegDeriv, Pi.add_apply, Pi.sub_apply, show p - 1 - 1 = p - 2 by ring, hpow]; ring

private lemma hasDerivAt_phiRegDeriv {p : ℝ} (x y D : E) (v : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (phiRegDeriv p x y D v ε) (phiRegDeriv2 p x y D v ε t) t := by
  let a := burkholderStar p - 1
  have hr := hasDerivAt_regNorm x D hε t; have hs := hasDerivAt_regNorm y (v • D) hε t
  have hu := hasDerivAt_regNorm_deriv x D hε t; have hw := hasDerivAt_regNorm_deriv y (v • D) hε t
  have hrs_pos := add_pos (regNorm_pos x D hε t) (regNorm_pos y (v • D) hε t)
  have hpow := (hr.add hs).rpow_const (p := p - 2) (Or.inl hrs_pos.ne')
  have hlin1 := ((hr.const_mul (-a * p)).add (hs.const_mul (p - 1 - a))).mul hu
  have hlin2 := ((hr.const_mul (1 - a * (p - 1))).add (hs.const_mul p)).mul hw
  refine (hpow.mul (hlin1.add hlin2)).congr_deriv ?_
  simp only [phiRegDeriv2, a, Pi.add_apply, Pi.mul_apply, show p - 2 - 1 = p - 3 by ring]; ring

private lemma phiRegDeriv2_nonpos {p v : ℝ} (hp : 1 < p) (hv : |v| ≤ 1)
    (x y D : E) {ε : ℝ} (hε : 0 < ε) (t : ℝ) : phiRegDeriv2 p x y D v ε t ≤ 0 := by
  dsimp only [phiRegDeriv2]
  set a := burkholderStar p - 1
  set r := regNorm x D ε t; set s := regNorm y (v • D) ε t
  set u := inner ℝ (x + t • D) D / r; set w := inner ℝ (y + t • (v • D)) (v • D) / s
  have hr_pos : 0 < r := regNorm_pos x D hε t; have hs_pos : 0 < s := regNorm_pos y (v • D) hε t
  have hrs_pos : 0 < r + s := add_pos hr_pos hs_pos
  have hu_le : 0 ≤ ‖D‖ ^ 2 - u ^ 2 := sub_nonneg.mpr (regNorm_deriv_sq_le x D hε t)
  have hw_v : 0 ≤ ‖v • D‖ ^ 2 - w ^ 2 := sub_nonneg.mpr (regNorm_deriv_sq_le y (v • D) hε t)
  have hvD_le : ‖v • D‖ ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    nlinarith [pow_le_one₀ (abs_nonneg v) hv (n := 2), sq_nonneg ‖D‖]
  have hw_D : 0 ≤ ‖D‖ ^ 2 - w ^ 2 := by linarith
  rw [show (r + s) ^ (p - 2) = (r + s) ^ (p - 3) * (r + s) by
    rw [← Real.rpow_add_one hrs_pos.ne']; ring_nf]
  rcases le_total 2 p with hp2 | hp2
  · rw [show a = p - 1 by dsimp only [a]; rw [burkholderStar_eq_left hp2]]
    simp only [sub_self, zero_mul, add_zero]
    have hr_cancel : -(p - 1) * p * r * ((‖D‖ ^ 2 - u ^ 2) / r) =
        -p * (p - 1) * (‖D‖ ^ 2 - u ^ 2) := by field_simp [hr_pos.ne']
    have hs_bound : ((1 - (p - 1) * (p - 1)) * r + p * s) * ((‖v • D‖ ^ 2 - w ^ 2) / s) ≤
        p * (‖D‖ ^ 2 - w ^ 2) := by
      have hcoef : (1 - (p - 1) * (p - 1)) * r + p * s ≤ p * s := by
        linarith [mul_nonpos_of_nonpos_of_nonneg (show -p * (p - 2) ≤ 0 by nlinarith) hr_pos.le,
          show (1 - (p - 1) * (p - 1)) * r = -p * (p - 2) * r by ring]
      exact (mul_le_mul_of_nonneg_right hcoef (div_nonneg hw_v hs_pos.le)).trans
        (by rw [show p * s * ((‖v • D‖ ^ 2 - w ^ 2) / s) = p * (‖v • D‖ ^ 2 - w ^ 2) by
          field_simp [hs_pos.ne']]; nlinarith)
    rw [hr_cancel]
    have hmul := mul_le_mul_of_nonneg_left hs_bound
      (mul_nonneg (Real.rpow_nonneg hrs_pos.le (p - 3)) hrs_pos.le)
    let Q := -p * (p - 2) * (r + s) ^ (p - 3) *
      ((p - 1) * r * (u + w) ^ 2 + (r + s) * (‖D‖ ^ 2 - w ^ 2))
    have hid : (p - 2) * (r + s) ^ (p - 3) * (u + w) *
          (-(p - 1) * p * r * u + ((1 - (p - 1) * (p - 1)) * r + p * s) * w) +
        (r + s) ^ (p - 3) * (r + s) * (-(p - 1) * p * u * u + -p * (p - 1) * (‖D‖ ^ 2 - u ^ 2) +
          (((1 - (p - 1) * (p - 1)) * u + p * w) * w + p * (‖D‖ ^ 2 - w ^ 2))) = Q := by ring
    have hQ : Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.rpow_nonneg hrs_pos.le _))
      (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hr_pos.le) (sq_nonneg _))
        (mul_nonneg hrs_pos.le hw_D))
    linarith
  · have hpm1_pos : 0 < p - 1 := by linarith
    rw [show a = 1 / (p - 1) by
      dsimp only [a]; rw [burkholderStar_eq_right hp hp2]; field_simp [hpm1_pos.ne']; ring,
      show 1 - 1 / (p - 1) * (p - 1) = 0 by field_simp [hpm1_pos.ne']; ring, zero_mul, zero_add]
    have hs_simp : p * s * ((‖v • D‖ ^ 2 - w ^ 2) / s) ≤ p * (‖D‖ ^ 2 - w ^ 2) := by
      rw [show p * s * ((‖v • D‖ ^ 2 - w ^ 2) / s) = p * (‖v • D‖ ^ 2 - w ^ 2) by
        field_simp [hs_pos.ne']]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hs_simp
      (mul_nonneg hr_pos.le (mul_nonneg (Real.rpow_nonneg hrs_pos.le (p - 3)) hrs_pos.le))
    have hrc : r * ((r + s) ^ (p - 3) * (r + s)) *
        ((-(1 / (p - 1)) * p * r + (p - 1 - 1 / (p - 1)) * s) * ((‖D‖ ^ 2 - u ^ 2) / r)) =
        (r + s) ^ (p - 3) * (r + s) *
          ((-(1 / (p - 1)) * p * r + (p - 1 - 1 / (p - 1)) * s) * (‖D‖ ^ 2 - u ^ 2)) := by
      field_simp [hr_pos.ne']
    let Q := -(p * (2 - p) / (p - 1)) * (r + s) ^ (p - 3) *
      ((p - 1) * r * s * (u + w) ^ 2 + (r + s) ^ 2 * (‖D‖ ^ 2 - u ^ 2))
    have hid : r * ((p - 2) * (r + s) ^ (p - 3) * (u + w) *
          ((-(1 / (p - 1)) * p * r + (p - 1 - 1 / (p - 1)) * s) * u + p * s * w)) +
        r * ((r + s) ^ (p - 3) * (r + s)) *
          ((-(1 / (p - 1)) * p * u + (p - 1 - 1 / (p - 1)) * w) * u + p * w * w +
            p * (‖D‖ ^ 2 - w ^ 2)) +
        (r + s) ^ (p - 3) * (r + s) *
          ((-(1 / (p - 1)) * p * r + (p - 1 - 1 / (p - 1)) * s) * (‖D‖ ^ 2 - u ^ 2)) = Q := by
      dsimp only [Q]; field_simp [hpm1_pos.ne']; ring
    have hQ : Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg (by nlinarith) hpm1_pos.le)) (Real.rpow_nonneg hrs_pos.le _))
      (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpm1_pos.le hr_pos.le) hs_pos.le)
        (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hu_le))
    nlinarith

private lemma phiReg_one_le_zero_add_deriv {p v : ℝ} (hp : 1 < p) (hv : |v| ≤ 1)
    (x y D : E) {ε : ℝ} (hε : 0 < ε) :
    phiReg p x y D v ε 1 ≤ phiReg p x y D v ε 0 + phiRegDeriv p x y D v ε 0 := by
  have hanti := antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_phiRegDeriv x y D v hε t).differentiableAt)
    (fun t ↦ by rw [(hasDerivAt_phiRegDeriv x y D v hε t).deriv]; exact
      phiRegDeriv2_nonpos hp hv x y D hε t)
  obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope (phiReg p x y D v ε)
    (phiRegDeriv p x y D v ε) zero_lt_one
    (fun t _ ↦ (hasDerivAt_phiReg x y D v hε t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_phiReg x y D v hε t)
  rw [sub_zero, div_one] at hmvt; linarith [hanti hc.1.le]

private noncomputable def subgradReg (p : ℝ) (x y : E) (v ε : ℝ) : E :=
  let a := burkholderStar p - 1
  let r₀ := Real.sqrt (‖x‖ ^ 2 + ε ^ 2); let s₀ := Real.sqrt (‖y‖ ^ 2 + ε ^ 2)
  (r₀ + s₀) ^ (p - 2) • (((-a * p * r₀ + (p - 1 - a) * s₀) / r₀) • x +
    (v * ((1 - a * (p - 1)) * r₀ + p * s₀) / s₀) • y)

private lemma tendsto_subgradReg (p : ℝ) (x y : E) (v : ℝ) :
    Tendsto (fun k : ℕ ↦ subgradReg p x y v (((k : ℝ) + 1)⁻¹))
      atTop (𝓝 (burkholderSubgrad p x y v)) := by
  rcases (add_nonneg (norm_nonneg x) (norm_nonneg y)).eq_or_lt with h0 | hpos
  · have hx0 : x = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x, norm_nonneg y])
    have hy0 : y = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x, norm_nonneg y])
    subst hx0 hy0; simp only [subgradReg, smul_zero, add_zero, burkholderSubgrad_zero_zero]
    exact tendsto_const_nhds
  · set a := burkholderStar p - 1
    have hr := tendsto_sqrt_norm_sq_add_inv_succ x; have hs := tendsto_sqrt_norm_sq_add_inv_succ y
    rw [burkholderSubgrad_def]
    exact ((hr.add hs).rpow_const (p := p - 2) (Or.inl hpos.ne')).smul
      ((tendsto_div_reg_smul ((hr.const_mul (-a * p)).add (hs.const_mul (p - 1 - a))) x).add
        (tendsto_div_reg_smul ((tendsto_const_nhds (x := v)).mul
          ((hr.const_mul (1 - a * (p - 1))).add (hs.const_mul p))) y))

/-- **First-order supporting inequality for Burkholder's unscaled kernel** on a real Hilbert space:
for every $p > 1$, $x, y, D \in E$, and $|v| \le 1$,
$(\|y + v \cdot D\| - (p^* - 1)\|x + D\|)(\|x + D\| + \|y + v \cdot D\|)^{p - 1} \le
(\|y\| - (p^* - 1)\|x\|)(\|x\| + \|y\|)^{p - 1} + \langle G_p(x, y, v), D \rangle_E$. -/
theorem burkholder_unscaled_le_add_inner_subgrad {p v : ℝ} (hp : 1 < p) (hv : |v| ≤ 1)
    (x y D : E) :
    (‖y + v • D‖ - (burkholderStar p - 1) * ‖x + D‖) * (‖x + D‖ + ‖y + v • D‖) ^ (p - 1) ≤
      (‖y‖ - (burkholderStar p - 1) * ‖x‖) * (‖x‖ + ‖y‖) ^ (p - 1) +
        inner ℝ (burkholderSubgrad p x y v) D := by
  have hp1 : 0 ≤ p - 1 := by linarith
  set εseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hstep : ∀ k, phiReg p x y D v (εseq k) 1 ≤
      phiReg p x y D v (εseq k) 0 + inner ℝ (subgradReg p x y v (εseq k)) D := fun k ↦ by
    have heq : phiRegDeriv p x y D v (εseq k) 0 = inner ℝ (subgradReg p x y v (εseq k)) D := by
      simp only [phiRegDeriv, subgradReg, regNorm, zero_smul, add_zero, inner_smul_left,
        inner_add_left, inner_smul_right, conj_trivial]; ring
    rw [← heq]; exact phiReg_one_le_zero_add_deriv hp hv x y D (inv_pos.mpr (by positivity))
  have hr1 : Tendsto (fun k ↦ regNorm x D (εseq k) 1) atTop (𝓝 ‖x + D‖) := by
    simpa [regNorm, εseq] using tendsto_sqrt_norm_sq_add_inv_succ (x + D)
  have hs1 : Tendsto (fun k ↦ regNorm y (v • D) (εseq k) 1) atTop (𝓝 ‖y + v • D‖) := by
    simpa [regNorm, εseq] using tendsto_sqrt_norm_sq_add_inv_succ (y + v • D)
  have hr0 : Tendsto (fun k ↦ regNorm x D (εseq k) 0) atTop (𝓝 ‖x‖) := by
    simpa [regNorm, εseq] using tendsto_sqrt_norm_sq_add_inv_succ x
  have hs0 : Tendsto (fun k ↦ regNorm y (v • D) (εseq k) 0) atTop (𝓝 ‖y‖) := by
    simpa [regNorm, εseq] using tendsto_sqrt_norm_sq_add_inv_succ y
  exact le_of_tendsto_of_tendsto
    ((hs1.sub (hr1.const_mul _)).mul ((hr1.add hs1).rpow_const (Or.inr hp1)))
    (((hs0.sub (hr0.const_mul _)).mul ((hr0.add hs0).rpow_const (Or.inr hp1))).add
      ((tendsto_subgradReg p x y v).inner tendsto_const_nhds)) (Eventually.of_forall hstep)
end RegularizedConcavityAndSubgradient

/-! ### Sharp $L^p$ martingale transform inequalities -/

section MartingaleTransformInequality

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma integrable_norm_rpow_of_memLp [NormedAddCommGroup E] {f : Ω → E} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ := by
  have hint := (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr hf
  rwa [ENNReal.toReal_ofReal hp.le] at hint

private lemma integrable_sum_norm_rpow [NormedAddCommGroup E] {f g : Ω → E} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ (‖f ω‖ + ‖g ω‖) ^ p) μ := by
  refine (integrable_norm_rpow_of_memLp (by linarith) (hf.norm.add hg.norm)).congr
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]

private lemma integrable_unscaled_burkholder [NormedAddCommGroup E] {f g : Ω → E} {p : ℝ}
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦
      (‖g ω‖ - (burkholderStar p - 1) * ‖f ω‖) * (‖f ω‖ + ‖g ω‖) ^ (p - 1)) μ := by
  have hp1 : 0 ≤ p - 1 := by linarith
  have ha1 : 1 ≤ burkholderStar p - 1 := one_le_burkholderStar_sub_one hp
  set a := burkholderStar p - 1
  have hmeas : AEStronglyMeasurable (fun ω ↦ (‖g ω‖ - a * ‖f ω‖) * (‖f ω‖ + ‖g ω‖) ^ (p - 1)) μ :=
    (hg.norm.aestronglyMeasurable.sub (hf.norm.aestronglyMeasurable.const_mul a)).mul
      ((Real.continuous_rpow_const hp1).comp_aestronglyMeasurable
        (hf.norm.aestronglyMeasurable.add hg.norm.aestronglyMeasurable))
  refine ((integrable_sum_norm_rpow hp hf hg).const_mul a).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  set r := ‖f ω‖; set s := ‖g ω‖
  have hr : 0 ≤ r := norm_nonneg _; have hs : 0 ≤ s := norm_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (add_nonneg hr hs) _)]
  rcases (add_nonneg hr hs).eq_or_lt with h0 | hpos
  · rw [show r = 0 by linarith, show s = 0 by linarith]; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · calc
      |s - a * r| * (r + s) ^ (p - 1) ≤ a * (r + s) * (r + s) ^ (p - 1) :=
        mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
          (Real.rpow_nonneg hpos.le _)
      _ = a * (r + s) ^ p := by
        rw [mul_assoc, mul_comm (r + s), ← Real.rpow_add_one hpos.ne', show p - 1 + 1 = p by ring]

/-- $L^p$-integrability of a discrete martingale transform with essentially bounded predictable
multipliers ($1 \le p$). -/
theorem Martingale.memLp_martingaleTransform [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : ℕ → Ω → E} (hX : Martingale X ℱ μ)
    {H : ℕ → Ω → ℝ} (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1) {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (hXn : MemLp (X n) (ENNReal.ofReal p) μ) :
    MemLp (MeasureTheory.martingaleTransform H X n) (ENNReal.ofReal p) μ := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hXk : ∀ k ≤ n, MemLp (X k) (ENNReal.ofReal p) μ := fun k hk ↦
    (hXn.condExp hp_enn).ae_eq (hX.condExp_ae_eq hk)
  have hmain : ∀ k ≤ n, MemLp (MeasureTheory.martingaleTransform H X k) (ENNReal.ofReal p) μ := by
    intro k hk; induction k with
    | zero => exact (show MeasureTheory.martingaleTransform H X 0 = 0 by ext ω; simp) ▸ MemLp.zero
    | succ j ih =>
      have hj_le : j ≤ n := Nat.le_of_succ_le hk
      have hinc : MemLp (X (j + 1) - X j) (ENNReal.ofReal p) μ := (hXk (j + 1) hk).sub (hXk j hj_le)
      have hsmul : MemLp (fun ω ↦ H (j + 1) ω • (X (j + 1) ω - X j ω)) (ENNReal.ofReal p) μ := by
        refine MemLp.mono' hinc.norm
          ((((hH j).mono (ℱ.le j)).aestronglyMeasurable).smul hinc.aestronglyMeasurable) ?_
        filter_upwards [hbdd j] with ω hω
        rw [norm_smul, Real.norm_eq_abs, Pi.sub_apply]
        exact mul_le_of_le_one_left (norm_nonneg _) hω
      exact (show MeasureTheory.martingaleTransform H X (j + 1) =
        MeasureTheory.martingaleTransform H X j + fun ω ↦ H (j + 1) ω • (X (j + 1) ω - X j ω) by
          ext ω; exact martingaleTransform_succ H X j ω) ▸ (ih hj_le).add hsmul
  exact hmain n le_rfl

section HilbertMartingale

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SigmaFiniteFiltration μ ℱ]

private lemma integrable_and_integral_inner_subgrad_increment_eq_zero
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp : 1 < p) {k : ℕ} (hXk : MemLp (X k) (ENNReal.ofReal p) μ)
    (hXk1 : MemLp (X (k + 1)) (ENNReal.ofReal p) μ)
    (hYk : MemLp (MeasureTheory.martingaleTransform H X k) (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ inner ℝ
        (burkholderSubgrad p (X k ω) (MeasureTheory.martingaleTransform H X k ω) (H (k + 1) ω))
        (X (k + 1) ω - X k ω)) μ ∧
      ∫ ω, inner ℝ
        (burkholderSubgrad p (X k ω) (MeasureTheory.martingaleTransform H X k ω) (H (k + 1) ω))
        (X (k + 1) ω - X k ω) ∂μ = 0 := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  let Yk := MeasureTheory.martingaleTransform H X k
  let Z : Ω → E := fun ω ↦ burkholderSubgrad p (X k ω) (Yk ω) (H (k + 1) ω)
  let D : Ω → E := X (k + 1) - X k
  have hZ_meas : StronglyMeasurable[ℱ k] Z := StronglyMeasurable.burkholderSubgrad p
    (hX.stronglyMeasurable k) (hX.stronglyAdapted.martingaleTransform hH k) (hH k)
  have hD_Lp : MemLp D (ENNReal.ofReal p) μ := hXk1.sub hXk
  let q : ℝ := p / (p - 1); have hq_pos : 0 < q := div_pos hp0 hpm1
  have hconj : q.HolderConjugate p := Real.holderConjugate_iff.mpr ⟨(one_lt_div hpm1).mpr
    (by linarith), by dsimp only [q]; field_simp [hp0.ne', hpm1.ne']; ring⟩
  let C : ℝ := 2 * burkholderStar p * (p + 1)
  have hC_nn : 0 ≤ C := by dsimp only [C]; have := two_le_burkholderStar hp; positivity
  have hdom := ((integrable_sum_norm_rpow hp hXk hYk).const_mul (C ^ q / q)).add
    ((integrable_norm_rpow_of_memLp hp0 hD_Lp).const_mul (1 / p))
  have hinner_int : Integrable (fun ω ↦ inner ℝ (Z ω) (D ω)) μ := by
    refine hdom.mono'
      (((hZ_meas.mono (ℱ.le k)).aestronglyMeasurable).inner hD_Lp.aestronglyMeasurable) ?_
    filter_upwards [hbdd k] with ω hω
    rw [Real.norm_eq_abs, Pi.add_apply]
    have hcs := abs_real_inner_le_norm (Z ω) (D ω)
    have hyoung := Real.young_inequality_of_nonneg (norm_nonneg (Z ω)) (norm_nonneg (D ω)) hconj
    have hZq : ‖Z ω‖ ^ q ≤ C ^ q * (‖X k ω‖ + ‖Yk ω‖) ^ p := by
      calc
        ‖Z ω‖ ^ q ≤ (C * (‖X k ω‖ + ‖Yk ω‖) ^ (p - 1)) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_burkholderSubgrad_le hp hω (X k ω) (Yk ω))
            hq_pos.le
        _ = C ^ q * (‖X k ω‖ + ‖Yk ω‖) ^ p := by
          rw [Real.mul_rpow hC_nn (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity),
            show (p - 1) * q = p by dsimp only [q]; field_simp [hpm1.ne']]
    have hdiv : ‖Z ω‖ ^ q / q ≤ C ^ q / q * (‖X k ω‖ + ‖Yk ω‖) ^ p := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hZq hq_pos.le
    linarith [show ‖D ω‖ ^ p / p = 1 / p * ‖D ω‖ ^ p by ring]
  refine ⟨hinner_int, ?_⟩
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hZ_meas hinner_int
    ((hX.integrable (k + 1)).sub (hX.integrable k))
  have hce_zero : μ[fun ω ↦ inner ℝ (Z ω) (D ω) | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [hpull, condExp_sub (hX.integrable (k + 1)) (hX.integrable k) (ℱ k),
      hX.condExp_ae_eq (Nat.le_succ k), (condExp_of_stronglyMeasurable (ℱ.le k)
        (hX.stronglyMeasurable k) (hX.integrable k)).eventuallyEq] with ω hp0' hsub h1 h2
    rw [Pi.zero_apply]
    exact hp0'.trans (by rw [hsub, Pi.sub_apply, h1, h2, sub_self, map_zero])
  change ∫ ω, inner ℝ (Z ω) (D ω) ∂μ = 0
  rw [← integral_condExp (ℱ.le k), integral_congr_ae hce_zero]
  simp only [Pi.zero_apply, integral_zero]

/-- **Burkholder's sharp $L^p$ martingale transform inequality (moment form)**: for any
Hilbert-space martingale $X$ on a $\sigma$-finite filtration, predictable $|H_{k+1}| \le 1$ a.e.,
$1 < p < \infty$, and $X_n \in L^p(\mu; E)$,
$\int_\Omega \|(H \bullet X)_n\|^p\,d\mu \le (p^* - 1)^p \int_\Omega \|X_n\|^p\,d\mu$. -/
theorem Martingale.integral_norm_martingaleTransform_rpow_le
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp : 1 < p) {n : ℕ} (hXn : MemLp (X n) (ENNReal.ofReal p) μ) :
    ∫ ω, ‖MeasureTheory.martingaleTransform H X n ω‖ ^ p ∂μ ≤
      (burkholderStar p - 1) ^ p * ∫ ω, ‖X n ω‖ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hXk : ∀ k ≤ n, MemLp (X k) (ENNReal.ofReal p) μ := fun k hk ↦
    (hXn.condExp hp_enn).ae_eq (hX.condExp_ae_eq hk)
  have hYk : ∀ k ≤ n, MemLp (MeasureTheory.martingaleTransform H X k) (ENNReal.ofReal p) μ :=
    fun k hk ↦ hX.memLp_martingaleTransform hH hbdd hp.le (hXk k hk)
  set a := burkholderStar p - 1; have ha_pos : 0 < a := burkholderStar_sub_one_pos hp
  let Φ : ℕ → Ω → ℝ := fun k ω ↦ (‖MeasureTheory.martingaleTransform H X k ω‖ - a * ‖X k ω‖) *
    (‖X k ω‖ + ‖MeasureTheory.martingaleTransform H X k ω‖) ^ (p - 1)
  have hΦ_int : ∀ k ≤ n, Integrable (Φ k) μ := fun k hk ↦
    integrable_unscaled_burkholder hp (hXk k hk) (hYk k hk)
  have hΦ_nonpos : ∀ k ≤ n, ∫ ω, Φ k ω ∂μ ≤ 0 := by
    intro k hk; induction k with
    | zero =>
      refine integral_nonpos_of_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [Φ, martingaleTransform_zero, norm_zero, zero_sub, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (X 0 ω)])
        (Real.rpow_nonneg (norm_nonneg _) _)
    | succ j ih =>
      have hj_le : j ≤ n := Nat.le_of_succ_le hk
      have hae_step : Φ (j + 1) ≤ᵐ[μ] fun ω ↦ Φ j ω + inner ℝ
          (burkholderSubgrad p (X j ω) (MeasureTheory.martingaleTransform H X j ω) (H (j + 1) ω))
          (X (j + 1) ω - X j ω) := by
        filter_upwards [hbdd j] with ω hω
        simpa only [Φ, a, add_sub_cancel, ← martingaleTransform_succ] using
          burkholder_unscaled_le_add_inner_subgrad hp hω (X j ω)
            (MeasureTheory.martingaleTransform H X j ω) (X (j + 1) ω - X j ω)
      obtain ⟨hGD_int, hGD_zero⟩ := integrable_and_integral_inner_subgrad_increment_eq_zero
        hX hH hbdd hp (hXk j hj_le) (hXk (j + 1) hk) (hYk j hj_le)
      have hint_le := integral_mono_ae (hΦ_int (j + 1) hk)
        (Integrable.add (hΦ_int j hj_le) hGD_int) hae_step
      simp only [Pi.add_apply] at hint_le
      rw [integral_add (hΦ_int j hj_le) hGD_int, hGD_zero, add_zero] at hint_le
      exact hint_le.trans (ih hj_le)
  have hYn_int := integrable_norm_rpow_of_memLp hp0 (hYk n le_rfl)
  have hXn_int := integrable_norm_rpow_of_memLp hp0 hXn
  let c_p : ℝ := p * (1 - 1 / burkholderStar p) ^ (p - 1)
  have hc_nn : 0 ≤ c_p := by
    have hpstar : 2 ≤ burkholderStar p := two_le_burkholderStar hp
    exact mul_nonneg hp0.le
      (Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))) _)
  have hint_maj := integral_mono_ae (hYn_int.sub (hXn_int.const_mul (a ^ p)))
    ((hΦ_int n le_rfl).const_mul c_p)
    (ae_of_all _ fun _ ↦ burkholder_rpow_sub_le hp (norm_nonneg _) (norm_nonneg _))
  simp only [Pi.sub_apply] at hint_maj
  rw [integral_sub hYn_int (hXn_int.const_mul (a ^ p)), integral_const_mul,
    integral_const_mul] at hint_maj
  linarith [mul_nonpos_of_nonneg_of_nonpos hc_nn (hΦ_nonpos n le_rfl)]

/-- **Burkholder's sharp $L^p$ martingale transform inequality**: for any Hilbert-space martingale
$X$ on a $\sigma$-finite filtration, predictable $|H_{k+1}| \le 1$ $\mu$-a.e., $1 < p < \infty$,
and $n \in \mathbb{N}$, $\|(H \bullet X)_n\|_{L^p(\mu; E)} \le (p^* - 1)\,\|X_n\|_{L^p(\mu; E)}$. -/
theorem Martingale.eLpNorm_martingaleTransform_le
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp : 1 < p) (n : ℕ) :
    eLpNorm (MeasureTheory.martingaleTransform H X n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (burkholderStar p - 1) * eLpNorm (X n) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have ha_pos : 0 < burkholderStar p - 1 := burkholderStar_sub_one_pos hp
  rcases eq_top_or_lt_top (eLpNorm (X n) (ENNReal.ofReal p) μ) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne']; exact le_top
  · have hXn : MemLp (X n) (ENNReal.ofReal p) μ :=
      (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp0)).mpr hlt
    have hYn := hX.memLp_martingaleTransform hH hbdd hp.le hXn
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have h_eq : ∀ {W : Ω → E}, MemLp W (ENNReal.ofReal p) μ →
        ∫⁻ ω, ‖W ω‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ ω, ‖W ω‖ ^ p ∂μ) := fun {W} hW ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_of_memLp hp0 hW)
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      exact lintegral_congr fun ω ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hYn.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hXn.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, h_eq hYn, h_eq hXn]
    have hmom := ENNReal.ofReal_le_ofReal
      (hX.integral_norm_martingaleTransform_rpow_le hH hbdd hp hXn)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _),
      ← ENNReal.ofReal_rpow_of_nonneg ha_pos.le hp0.le] at hmom
    calc
      ENNReal.ofReal (∫ ω, ‖MeasureTheory.martingaleTransform H X n ω‖ ^ p ∂μ) ^ (1 / p)
          ≤ (ENNReal.ofReal (burkholderStar p - 1) ^ p *
              ENNReal.ofReal (∫ ω, ‖X n ω‖ ^ p ∂μ)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hmom (by positivity)
      _ = ENNReal.ofReal (burkholderStar p - 1) *
            ENNReal.ofReal (∫ ω, ‖X n ω‖ ^ p ∂μ) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- Deterministic multiplier specialization of `Martingale.eLpNorm_martingaleTransform_le`. -/
theorem Martingale.eLpNorm_martingaleTransform_const_le
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {ε : ℕ → ℝ} (hε : ∀ k, |ε (k + 1)| ≤ 1)
    {p : ℝ} (hp : 1 < p) (n : ℕ) :
    eLpNorm (MeasureTheory.martingaleTransform (fun k _ ↦ ε k) X n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (burkholderStar p - 1) * eLpNorm (X n) (ENNReal.ofReal p) μ :=
  hX.eLpNorm_martingaleTransform_le (fun _ ↦ stronglyMeasurable_const)
    (fun k ↦ ae_of_all _ fun _ ↦ hε k) hp n

/-- Deterministic multiplier specialization of
`Martingale.integral_norm_martingaleTransform_rpow_le`. -/
theorem Martingale.integral_norm_martingaleTransform_const_rpow_le
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {ε : ℕ → ℝ} (hε : ∀ k, |ε (k + 1)| ≤ 1)
    {p : ℝ} (hp : 1 < p) {n : ℕ} (hXn : MemLp (X n) (ENNReal.ofReal p) μ) :
    ∫ ω, ‖MeasureTheory.martingaleTransform (fun k _ ↦ ε k) X n ω‖ ^ p ∂μ ≤
      (burkholderStar p - 1) ^ p * ∫ ω, ‖X n ω‖ ^ p ∂μ :=
  hX.integral_norm_martingaleTransform_rpow_le (fun _ ↦ stronglyMeasurable_const)
    (fun k ↦ ae_of_all _ fun _ ↦ hε k) hp hXn

/-- **Infinite-horizon supremum Burkholder transform inequality** on a $\sigma$-finite filtration:
$\sup_{n \in \mathbb{N}} \|(H \bullet X)_n\|_{L^p(\mu; E)} \le
(p^* - 1) \sup_{n \in \mathbb{N}} \|X_n\|_{L^p(\mu; E)}$. -/
theorem Martingale.iSup_eLpNorm_martingaleTransform_le
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp : 1 < p) :
    (⨆ n, eLpNorm (MeasureTheory.martingaleTransform H X n) (ENNReal.ofReal p) μ) ≤
      ENNReal.ofReal (burkholderStar p - 1) * (⨆ n, eLpNorm (X n) (ENNReal.ofReal p) μ) := by
  rw [ENNReal.mul_iSup]; exact iSup_mono fun n ↦ hX.eLpNorm_martingaleTransform_le hH hbdd hp n

end HilbertMartingale

/-- **Infinite-horizon limit-process Burkholder transform inequality**: on a finite measure space,
if $M : \mathbb{N} \to \Omega \to \mathbb{R}$ is an $L^p$-bounded real-valued martingale
($1 < p < \infty$) and $H$ is predictable with $|H_{k+1}| \le 1$ $\mu$-a.e., then
$\|(H \bullet M)_\infty\|_{L^p(\mu)} \le (p^* - 1)\,\|M_\infty\|_{L^p(\mu)}$. -/
theorem Martingale.eLpNorm_limitProcess_martingaleTransform_le [IsFiniteMeasure μ]
    {M H : ℕ → Ω → ℝ} {p : ℝ} {C : ℝ≥0} (hM : Martingale M ℱ μ)
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    (hp : 1 < p) (hM_bdd : ∀ n, eLpNorm (M n) (ENNReal.ofReal p) μ ≤ C) :
    eLpNorm (ℱ.limitProcess (MeasureTheory.martingaleTransform H M) μ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (burkholderStar p - 1) *
        eLpNorm (ℱ.limitProcess M μ) (ENNReal.ofReal p) μ := by
  set p_enn : ℝ≥0∞ := ENNReal.ofReal p
  have hp_gt1 : 1 < p_enn := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hp
  have hp_top : p_enn ≠ ∞ := ENNReal.ofReal_ne_top
  set a : ℝ := burkholderStar p - 1; set N : ℕ → Ω → ℝ := MeasureTheory.martingaleTransform H M
  have hN : Martingale N ℱ μ := hM.martingaleTransform_of_bdd (R := fun _ ↦ 1) hH hbdd
  let C_N : ℝ≥0 := Real.toNNReal a * C
  have hN_bdd : ∀ n, eLpNorm (N n) p_enn μ ≤ C_N := fun n ↦
    (hM.eLpNorm_martingaleTransform_le hH hbdd hp n).trans ((mul_le_mul_right (hM_bdd n) _).trans_eq
      (by dsimp only [C_N]; rw [ENNReal.coe_mul, ENNReal.ofReal]))
  have hN_tend := hN.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd hp_gt1 hp_top hN_bdd
  have hstep : ∀ n, eLpNorm (ℱ.limitProcess N μ) p_enn μ ≤
      ENNReal.ofReal a * eLpNorm (ℱ.limitProcess M μ) p_enn μ +
        eLpNorm (N n - ℱ.limitProcess N μ) p_enn μ := fun n ↦ by
    have hMn_le : eLpNorm (M n) p_enn μ ≤ eLpNorm (ℱ.limitProcess M μ) p_enn μ := by
      rw [eLpNorm_congr_ae (hM.ae_eq_condExp_limitProcess_of_eLpNorm_bdd hp_gt1 hp_top hM_bdd n)]
      exact eLpNorm_condExp_le_eLpNorm _ hp_gt1.le
    have htri : eLpNorm (ℱ.limitProcess N μ) p_enn μ ≤
        eLpNorm (N n) p_enn μ + eLpNorm (ℱ.limitProcess N μ - N n) p_enn μ := by
      conv_lhs => rw [show ℱ.limitProcess N μ = N n + (ℱ.limitProcess N μ - N n) by ext ω; simp]
      exact eLpNorm_add_le hp_gt1.le
    rw [eLpNorm_sub_comm (ℱ.limitProcess N μ) (N n)] at htri
    exact htri.trans (add_le_add
      ((hM.eLpNorm_martingaleTransform_le hH hbdd hp n).trans (mul_le_mul_right hMn_le _)) le_rfl)
  have hrhs_tend := (tendsto_const_nhds
    (x := ENNReal.ofReal a * eLpNorm (ℱ.limitProcess M μ) p_enn μ)).add hN_tend
  rw [add_zero] at hrhs_tend
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall hstep)

end MartingaleTransformInequality

/-! ### Non-vacuity, strict $L^4$ amplification, and predictability sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on the fair-coin probability space over `Bool`: there exist a probability
measure $\mu$, a filtration $\mathcal{F}_\bullet$, a martingale $M$, and a strongly predictable
$[-1, 1]$-valued multiplier $H$ with $\|(H \bullet M)_1\|_{L^p(\mu)} > 0$ for all $1 < p < \infty$.
-/
theorem exists_nontrivial_burkholder_martingaleTransform :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M H : ℕ → Bool → ℝ), IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧
      IsStronglyPredictable ℱ H ∧ (∀ k ω, |H (k + 1) ω| ≤ 1) ∧
      ∀ p : ℝ, 1 < p → 0 < eLpNorm (martingaleTransform H M 1) (ENNReal.ofReal p) μ ∧
        eLpNorm (martingaleTransform H M 1) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (burkholderStar p - 1) * eLpNorm (M 1) (ENNReal.ofReal p) μ := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let H : ℕ → Bool → ℝ := fun n _ ↦ if n = 0 then 0 else -1
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, H, inferInstance, martingale_fairCoinWalk,
    IsStronglyPredictable.of_measurable_add_one stronglyMeasurable_const
      (fun _ ↦ stronglyMeasurable_const), fun _ _ ↦ by simp [H], fun p hp ↦ ⟨?_, ?_⟩⟩
  · have hp0 : 0 < p := by linarith
    have hnorm : ∀ b : Bool, ‖martingaleTransform H fairCoinWalk 1 b‖ = 1 := by
      rintro (_ | _) <;> simp [H, martingaleTransform_succ, martingaleTransform_zero,
        fairCoinWalk_succ, fairCoinWalk_zero]
    rw [eLpNorm_congr_norm_ae AEStronglyMeasurable.of_discrete
        (aestronglyMeasurable_const (b := (1 : ℝ)))
        (ae_of_all _ fun b ↦ by rw [hnorm b, Real.norm_eq_abs, abs_one]),
      eLpNorm_const' (1 : ℝ) (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      measure_univ, ENNReal.one_rpow]
    simp
  · exact martingale_fairCoinWalk.eLpNorm_martingaleTransform_le
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ ae_of_all _ fun _ ↦ by simp [H]) hp 1

private noncomputable def fin4Measure : Measure (Fin 4) :=
  (4⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

private instance instIsProbabilityMeasureFin4 : IsProbabilityMeasure fin4Measure where
  measure_univ := by
    simp only [fin4Measure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 + 1 + 1 + 1 : ℝ≥0∞) = 4 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ∞)

private lemma integral_fin4Measure (f : Fin 4 → ℝ) :
    ∫ ω, f ω ∂fin4Measure = (1 / 4 : ℝ) * (f 0 + f 1 + f 2 + f 3) := by
  have hd : ∀ i : Fin 4, Integrable f (Measure.dirac i) := fun _ ↦ Integrable.of_finite
  simp only [fin4Measure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  rw [integral_add_measure (((hd 0).add_measure (hd 1)).add_measure (hd 2)) (hd 3),
    integral_add_measure ((hd 0).add_measure (hd 1)) (hd 2), integral_add_measure (hd 0) (hd 1)]
  simp only [integral_dirac]; ring

private lemma eLpNorm_fin4_lt {f g : Fin 4 → ℝ} {p : ℝ} {A B : ℝ≥0∞} (hp : 0 < p)
    (hf : ‖f 0‖ₑ ^ p + ‖f 1‖ₑ ^ p + ‖f 2‖ₑ ^ p + ‖f 3‖ₑ ^ p = A)
    (hg : ‖g 0‖ₑ ^ p + ‖g 1‖ₑ ^ p + ‖g 2‖ₑ ^ p + ‖g 3‖ₑ ^ p = B) (hab : A < B) :
    eLpNorm f (ENNReal.ofReal p) fin4Measure < eLpNorm g (ENNReal.ofReal p) fin4Measure := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      AEStronglyMeasurable.of_discrete,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      AEStronglyMeasurable.of_discrete, ENNReal.toReal_ofReal hp.le]
  simp only [fin4Measure, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac' _ (Measurable.of_discrete (f := fun ω : Fin 4 ↦ ‖f ω‖ₑ ^ p)),
    lintegral_dirac' _ (Measurable.of_discrete (f := fun ω : Fin 4 ↦ ‖g ω‖ₑ ^ p)),
    smul_eq_mul, hf, hg]
  exact ENNReal.rpow_lt_rpow (ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hab)
    (one_div_pos.mpr hp)

private def fin4Filtration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) where
  seq := fun n ↦ if n = 0 then ⊥ else if n = 1 then
    MeasurableSpace.comap (fun ω : Fin 4 ↦ decide (ω = 0)) ⊤ else ⊤
  mono' := monotone_nat_of_le_succ fun | 0 => bot_le | 1 => fun _ _ ↦ trivial | _ + 2 => le_rfl
  le' _ _ _ := trivial

private lemma stronglyAdapted_fin4 (X : ℕ → Fin 4 → ℝ) (h0 : ∃ c, X 0 = fun _ ↦ c)
    (h1 : ∃ a b, X 1 = fun ω ↦ if decide (ω = 0) then a else b) :
    StronglyAdapted fin4Filtration X := fun
  | 0 => by obtain ⟨c, hc⟩ := h0; rw [hc]; exact stronglyMeasurable_const
  | 1 => by
      obtain ⟨a, b, hab⟩ := h1; rw [hab]
      change StronglyMeasurable[MeasurableSpace.comap (fun ω : Fin 4 ↦ decide (ω = 0)) ⊤]
        ((fun t : Bool ↦ if t then a else b) ∘ fun ω : Fin 4 ↦ decide (ω = 0))
      exact StronglyMeasurable.of_discrete.comp_measurable (comap_measurable _)
  | k + 2 => by
      change StronglyMeasurable[⊤] (X (k + 2))
      let : MeasurableSpace (Fin 4) := ⊤; exact Measurable.stronglyMeasurable fun _ _ ↦ trivial

private def fin4Martingale : ℕ → Fin 4 → ℝ := fun n ω ↦
  if n = 0 then 0 else if n = 1 then (if decide (ω = 0) then 3 else -1)
  else if ω = 0 then 3 else if ω = 1 then 1 else -2

private lemma martingale_fin4Martingale :
    Martingale fin4Martingale fin4Filtration fin4Measure := by
  refine martingale_of_setIntegral_eq_succ (stronglyAdapted_fin4 _ ⟨0, rfl⟩ ⟨3, -1, rfl⟩)
    (fun _ ↦ Integrable.of_finite) fun n s hs ↦ ?_
  rw [← integral_indicator (fin4Filtration.le n s hs),
    ← integral_indicator (fin4Filtration.le n s hs), integral_fin4Measure, integral_fin4Measure]
  match n with
  | 0 =>
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simp
    · simp [fin4Martingale]; norm_num
  | 1 =>
    rcases hs with ⟨B, -, rfl⟩
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B <;>
      simp [ht, hf, fin4Martingale] <;> norm_num
  | _ + 2 => rfl

/-- **Strict $L^4$ amplification witness on a four-element uniform probability space**: constant $1$
fails strictly in Burkholder's inequality at $p = 4$ even for deterministic $\{-1, +1\}$ signs. -/
theorem exists_martingaleTransform_eLpNorm_four_gt :
    ∃ (μ : Measure (Fin 4)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)))
      (M H : ℕ → Fin 4 → ℝ), IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ (∀ ω, M 0 ω = 0) ∧
      IsStronglyPredictable ℱ H ∧ (∀ k ω, |H (k + 1) ω| = 1) ∧
      eLpNorm (M 2) (ENNReal.ofReal 4) μ <
        eLpNorm (martingaleTransform H M 2) (ENNReal.ofReal 4) μ := by
  let H : ℕ → Fin 4 → ℝ := fun k _ ↦ if k = 0 then 0 else if k = 1 then 1 else -1
  refine ⟨fin4Measure, fin4Filtration, fin4Martingale, H, inferInstance, martingale_fin4Martingale,
    fun _ ↦ rfl, IsStronglyPredictable.of_measurable_add_one stronglyMeasurable_const
      (fun _ ↦ stronglyMeasurable_const), fun k _ ↦ by cases k <;> simp [H],
    eLpNorm_fin4_lt (A := 114) (B := 162) (by norm_num) ?_ ?_ (by norm_num)⟩ <;>
    (simp only [martingaleTransform_succ, martingaleTransform_zero, H, fin4Martingale,
      Real.eNorm_eq_ofReal_abs]; norm_num)

/-- **Predictability sharpness witness at $p = 2$**: on a four-element uniform probability space,
there exist a martingale $M$ with $M_0 \equiv 0$ and a strongly adapted (anticipating)
$\{-1, +1\}$-valued multiplier $H$ violating Burkholder's $L^2$ transform bound. -/
theorem exists_anticipating_violates_burkholder_l2 :
    ∃ (μ : Measure (Fin 4)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)))
      (M H : ℕ → Fin 4 → ℝ), IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ (∀ ω, M 0 ω = 0) ∧
      StronglyAdapted ℱ H ∧ ¬ IsStronglyPredictable ℱ H ∧ (∀ k ω, |H (k + 1) ω| = 1) ∧
      ENNReal.ofReal (burkholderStar 2 - 1) * eLpNorm (M 2) (ENNReal.ofReal 2) μ <
        eLpNorm (martingaleTransform H M 2) (ENNReal.ofReal 2) μ := by
  let H : ℕ → Fin 4 → ℝ := fun n ω ↦
    if n = 0 then 0 else if n = 1 then (if decide (ω = 0) then 1 else -1)
    else if ω = 0 then 1 else if ω = 1 then 1 else -1
  have hnot_pred : ¬ IsStronglyPredictable fin4Filtration H := by
    intro hpred
    have hset : MeasurableSet[(⊥ : MeasurableSpace (Fin 4))] ((H 1) ⁻¹' ({1} : Set ℝ)) :=
      (hpred.measurable_add_one 0).measurable (measurableSet_singleton 1)
    rcases MeasurableSpace.measurableSet_bot_iff.mp hset with hempty | huniv
    · have hmem : (0 : Fin 4) ∈ (H 1) ⁻¹' ({1} : Set ℝ) := by simp [H]
      rw [hempty] at hmem; exact hmem
    · have hmem : (1 : Fin 4) ∈ (H 1) ⁻¹' ({1} : Set ℝ) := huniv ▸ Set.mem_univ 1
      simp only [Set.mem_preimage, Set.mem_singleton_iff, H] at hmem; norm_num at hmem
  refine ⟨fin4Measure, fin4Filtration, fin4Martingale, H, inferInstance, martingale_fin4Martingale,
    fun _ ↦ rfl, stronglyAdapted_fin4 _ ⟨0, rfl⟩ ⟨1, -1, rfl⟩, hnot_pred, fun k ω ↦ by
      match k with
      | 0 => by_cases h0 : ω = 0 <;> simp [H, h0]
      | _ + 1 => fin_cases ω <;> simp [H], ?_⟩
  rw [burkholderStar_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  refine eLpNorm_fin4_lt (A := 18) (B := 26) (by norm_num) ?_ ?_ (by norm_num) <;>
    (simp only [martingaleTransform_succ, martingaleTransform_zero, H, fin4Martingale,
      Real.eNorm_eq_ofReal_abs]; norm_num)

end Witnesses

end MeasureTheory
