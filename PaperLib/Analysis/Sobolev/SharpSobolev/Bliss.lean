module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Analysis.PDE.Yamabe.SphereConstant
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.Yamabe.Bubble.Energy
import TauCeti.Analysis.PDE.Yamabe.Bubble.SobolevQuotient
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The One-Dimensional Sharp Radial Sobolev (Bliss–Talenti) Inequality

For every dimension `n > 2`, write `pₙ = 2 n / (n - 2)` (`TauCeti.Yamabe.criticalExponent n`),
`aₙ = 4 (n - 1) / (n - 2)` (`TauCeti.Yamabe.conformalCoefficient n`),
`|S^{n-1}| = TauCeti.roundSphereVolume (n - 1)`, and
`Y(Sⁿ) = n (n - 1) |Sⁿ| ^ (2 / n)` (`TauCeti.Yamabe.sphereYamabeConstant n`).

This module proves the one-dimensional sharp radial Sobolev inequality (Bliss–Talenti inequality):
for every Lipschitz function `w : ℝ → ℝ` that is nonnegative on `[0, ∞)` and vanishes on `[R, ∞)`
for some `R : ℝ`,

`Y(Sⁿ) (|S^{n-1}| ∫_0^∞ w(r)^{pₙ} r^{n-1} dr)^{2/pₙ} ≤ aₙ |S^{n-1}| ∫_0^∞ w'(r)² r^{n-1} dr`.

## Proof strategy

Put `c = (n - 2) / 2 > 0` and substitute `r = e^t`, `v(t) = e^{ct} w(e^t)`:
1. The change of variables `r = e^t` gives
   `∫_0^∞ w(r)^{pₙ} r^{n-1} dr = ∫_{-∞}^∞ v(t)^{pₙ} dt` and
   `∫_0^∞ w'(r)² r^{n-1} dr = ∫_{-∞}^∞ (v'(t)² + c² v(t)²) dt`,
   where the cross term `-2 c ∫ v v'` vanishes by FTC for absolutely continuous functions since
   `v(t) → 0` as `t → ±∞`.
2. Normalizing a nontrivial `v` so that `max v = v(t₀) = 1` (`0 ≤ v ≤ 1`), AM–GM yields
   `(v')² + c² v² ≥ 2 c |v'| v √(1 - v^{pₙ - 2}) + c² v^{pₙ}` a.e.
   Writing `F(s) = ∫_0^s 2 c u √(1 - u^{pₙ - 2}) du`, FTC on `(-∞, t₀]` and `[t₀, ∞)` gives
   `∫ 2 c |v'| v √(1 - v^{pₙ - 2}) ≥ 2 F(1)`.
3. Calibrating against the hyperbolic-cosine bubble profile `V(t) = (cosh t)^{-c}` via
   `TauCeti.Yamabe.integral_bubble_rpow_criticalExponent_eq_roundSphereVolume` and
   `TauCeti.Yamabe.conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume`
   gives `I₂ = ∫ V^{pₙ} = |Sⁿ| / |S^{n-1}|`, `I₁ = ∫ ((V')² + c² V²) = (c² + c) I₂`, and
   `2 F(1) = I₁ - c² I₂ = c I₂`.
4. Weighted AM–GM with weights `1 - 2/pₙ = 2/n` and `2/pₙ = (n-2)/n` gives
   `c I₂ + c² J ≥ (c² + c) I₂^{2/n} J^{2/pₙ}`, which multiplies by `aₙ |S^{n-1}|` to yield
   `Y(Sⁿ) (|S^{n-1}| J)^{2/pₙ}`.

## Main declarations

* `TauCeti.Yamabe.sphereYamabeConstant_mul_radial_rpow_le`: the 1D Bliss–Talenti radial Sobolev
  inequality for nonnegative compactly supported Lipschitz functions on `[0, ∞)`.

## References

* Juncheng Wei, Zetian Yan, Zikai Ye, *Sharp improved Sobolev inequalities on $\mathbb{S}^n$*,
  arXiv:2610.23069 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Real Module
open scoped ENNReal NNReal Topology

namespace TauCeti.Yamabe

/-! ### Auxiliary algebra and calibration against `V(t) = (cosh t)^{-c}` -/

/-- Auxiliary continuous integrand `φ(u) = 2 c u √(1 - u^{pₙ - 2})` clamped to `[0, 1]`. -/
private def blissWeight (n : ℕ) (u : ℝ) : ℝ :=
  2 * (((n : ℝ) - 2) / 2) * max 0 u *
    √(1 - (min 1 (max 0 u)) ^ (criticalExponent n - 2))

/-- Primitive `F(s) = ∫_0^s blissWeight n u du`. -/
private def blissPrimitive (n : ℕ) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, blissWeight n u

private theorem criticalExponent_sub_two {n : ℕ} (hn : 2 < n) :
    criticalExponent n - 2 = 4 / ((n : ℝ) - 2) := by
  have h2 : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.ne')
  rw [criticalExponent_def]
  field_simp
  ring

private theorem continuous_blissWeight {n : ℕ} (hn : 2 < n) : Continuous (blissWeight n) := by
  have hp2 : 0 < criticalExponent n - 2 := by linarith [two_lt_criticalExponent hn]
  unfold blissWeight
  have h1 : Continuous (fun u : ℝ ↦ (min 1 (max 0 u)) ^ (criticalExponent n - 2)) :=
    (continuous_const.min (continuous_const.max continuous_id)).rpow_const
      fun _ ↦ Or.inr hp2.le
  exact (continuous_const.mul (continuous_const.max continuous_id)).mul
    (continuous_const.sub h1).sqrt

private theorem blissWeight_eq_on_Icc {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    blissWeight n u = 2 * (((n : ℝ) - 2) / 2) * u * √(1 - u ^ (criticalExponent n - 2)) := by
  simp [blissWeight, max_eq_right hu0, min_eq_right hu1]

private theorem blissWeight_nonneg {n : ℕ} (hn : 2 < n) (u : ℝ) : 0 ≤ blissWeight n u := by
  have hc : 0 < ((n : ℝ) - 2) / 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn
    linarith
  unfold blissWeight
  exact mul_nonneg (mul_nonneg (by positivity) (le_max_left 0 u)) (Real.sqrt_nonneg _)

private theorem hasDerivAt_blissPrimitive {n : ℕ} (hn : 2 < n) (s : ℝ) :
    HasDerivAt (blissPrimitive n) (blissWeight n s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_blissWeight hn).intervalIntegrable 0 s)
    ((continuous_blissWeight hn).stronglyMeasurableAtFilter volume (𝓝 s))
    (continuous_blissWeight hn).continuousAt

private theorem blissPrimitive_zero (n : ℕ) : blissPrimitive n 0 = 0 := by
  simp [blissPrimitive]

/-- Surface area of the unit sphere `S^{n-1} ⊆ ℝⁿ` equals `n * volume.real (ball 0 1)`. -/
private theorem finrank_mul_volume_real_unitBall_euclidean (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      roundSphereVolume (n - 1) := by
  have h1 := euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin n))
  have h2 := euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
    (E := EuclideanSpace ℝ (Fin n)) (n := n - 1) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [finrank_euclideanSpace_fin] at h1
  have h3 := congrArg ENNReal.toReal (h1.symm.trans h2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (roundSphereVolume_pos _).le] at h3
  exact h3

/-- Exponential decay bound `(Real.cosh t) ^ (-α) ≤ 2 ^ α * Real.exp (-α * |t|)` for `α > 0`. -/
private theorem cosh_rpow_neg_le {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Real.cosh t ^ (-α) ≤ 2 ^ α * Real.exp (-(α * |t|)) := by
  have hcosh : Real.exp |t| / 2 ≤ Real.cosh t := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|t|)]
  have h1 : Real.cosh t ^ (-α) ≤ (Real.exp |t| / 2) ^ (-α) := by
    rw [Real.rpow_neg (Real.cosh_pos t).le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hcosh hα.le)
  refine h1.trans_eq ?_
  rw [Real.div_rpow (Real.exp_pos _).le zero_le_two, Real.rpow_neg zero_le_two,
    div_inv_eq_mul, mul_comm, ← Real.exp_mul, mul_comm |t| (-α), neg_mul]

/-- Integrability of `(Real.cosh t) ^ (-α)` on `ℝ` for `α > 0`. -/
private theorem integrable_cosh_rpow_neg {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ Real.cosh t ^ (-α)) volume := by
  refine ((integrable_exp_neg_mul_abs hα).const_mul (2 ^ α)).mono'
    (Real.continuous_cosh.rpow_const fun t ↦ Or.inl (Real.cosh_pos t).ne').aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (Real.cosh_pos t) _).le]
  exact cosh_rpow_neg_le hα t

/-- Calibration of `2 * blissPrimitive n 1` against the bubble integrals on `ℝⁿ`. -/
private theorem two_mul_blissPrimitive_one {n : ℕ} (hn : 2 < n) :
    2 * blissPrimitive n 1 =
      (((n : ℝ) - 2) / 2) * (roundSphereVolume n / roundSphereVolume (n - 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set c : ℝ := ((n : ℝ) - 2) / 2
  set p : ℝ := criticalExponent n
  have hn_r : (2 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < c := by simp only [c]; linarith
  have hp2 : p - 2 = 2 / c := by
    rw [criticalExponent_sub_two hn]
    simp only [c]
    field_simp
    ring
  have hcp : c * p = n := by
    simp only [c, p, criticalExponent_def]
    have : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  let V : ℝ → ℝ := fun t ↦ Real.cosh t ^ (-c)
  let V' : ℝ → ℝ := fun t ↦ -c * Real.cosh t ^ (-c - 1) * Real.sinh t
  have hV_pos (t : ℝ) : 0 < V t := Real.rpow_pos_of_pos (Real.cosh_pos t) _
  have hV_le_one (t : ℝ) : V t ≤ 1 := by
    rw [show V t = (Real.cosh t ^ c)⁻¹ by simp only [V, Real.rpow_neg (Real.cosh_pos t).le]]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (Real.one_le_cosh t) hc.le)
  have hV_zero : V 0 = 1 := by simp [V]
  have hV_deriv (t : ℝ) : HasDerivAt V (V' t) t := by
    have h1 := (Real.hasDerivAt_cosh t).rpow_const (p := -c) (Or.inl (Real.cosh_pos t).ne')
    convert h1 using 1
    simp only [V']
    ring
  have hV_tendsto_top : Tendsto V atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ (hV_pos t).le) (cosh_rpow_neg_le hc) ?_
    have h1 : Tendsto (fun t : ℝ ↦ -(c * |t|)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp ((tendsto_abs_atTop_atTop).const_mul_atTop hc)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 ^ c)
  have hV_tendsto_bot : Tendsto V atBot (𝓝 0) := by
    refine squeeze_zero (fun t ↦ (hV_pos t).le) (cosh_rpow_neg_le hc) ?_
    have h1 : Tendsto (fun t : ℝ ↦ -(c * |t|)) atBot atBot :=
      Filter.tendsto_neg_atTop_atBot.comp ((tendsto_abs_atBot_atTop).const_mul_atTop hc)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 ^ c)
  -- Key algebraic identity for `V`: `(V' t)^2 = c^2 * V t ^ 2 * (1 - V t ^ (p - 2))`.
  have hV_rpow_sub2 (t : ℝ) : V t ^ (p - 2) = (Real.cosh t ^ 2)⁻¹ := by
    simp only [V]
    rw [← Real.rpow_mul (Real.cosh_pos t).le, hp2, neg_mul, mul_div_cancel₀ 2 hc.ne',
      Real.rpow_neg (Real.cosh_pos t).le, Real.rpow_two]
  have hV'_sq (t : ℝ) : V' t ^ 2 = c ^ 2 * V t ^ 2 * (1 - V t ^ (p - 2)) := by
    have hcp_pos := Real.cosh_pos t
    have hsh : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    have hpow : Real.cosh t ^ (-c - 1) = V t * (Real.cosh t)⁻¹ := by
      simp only [V, sub_eq_add_neg]; rw [Real.rpow_add hcp_pos, Real.rpow_neg_one]
    rw [hV_rpow_sub2, show V' t = -c * (V t * (Real.cosh t)⁻¹) * Real.sinh t by rw [← hpow]]
    have hne : Real.cosh t ≠ 0 := hcp_pos.ne'
    field_simp
    rw [hsh]
  have hV'_abs (t : ℝ) : |V' t| = c * V t * √(1 - V t ^ (p - 2)) := by
    rw [← Real.sqrt_sq_eq_abs, hV'_sq, Real.sqrt_mul (by positivity),
      show c ^ 2 * V t ^ 2 = (c * V t) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  -- Step A: `∫ t, 2 * V' t ^ 2 = 2 * blissPrimitive n 1`.
  have hV_sq_int : Integrable (fun t : ℝ ↦ V t ^ 2) volume := by
    refine (integrable_cosh_rpow_neg (α := 2 * c) (by positivity)).congr (.of_forall fun t ↦ ?_)
    simp only [V]; rw [← Real.rpow_two, ← Real.rpow_mul (Real.cosh_pos t).le]; ring_nf
  have hV_p_int : Integrable (fun t : ℝ ↦ V t ^ p) volume := by
    refine (integrable_cosh_rpow_neg (α := n) (by positivity)).congr (.of_forall fun t ↦ ?_)
    simp only [V]; rw [← Real.rpow_mul (Real.cosh_pos t).le, neg_mul, hcp]
  have hV'_sq_eq_sub (t : ℝ) : V' t ^ 2 = c ^ 2 * V t ^ 2 - c ^ 2 * V t ^ p := by
    rw [hV'_sq, mul_sub, mul_one, mul_assoc]
    congr 2
    rw [← Real.rpow_two, ← Real.rpow_add (hV_pos t), add_sub_cancel]
  have hV'_sq_int : Integrable (fun t : ℝ ↦ V' t ^ 2) volume :=
    ((hV_sq_int.const_mul (c ^ 2)).sub (hV_p_int.const_mul (c ^ 2))).congr
      (.of_forall fun t ↦ (hV'_sq_eq_sub t).symm)
  have hF_deriv (t : ℝ) : HasDerivAt (fun s ↦ blissPrimitive n (V s))
      (blissWeight n (V t) * V' t) t :=
    (hasDerivAt_blissPrimitive hn (V t)).comp t (hV_deriv t)
  have hphi_V (t : ℝ) : blissWeight n (V t) * |V' t| = 2 * V' t ^ 2 := by
    rw [blissWeight_eq_on_Icc (hV_pos t).le (hV_le_one t)]
    change 2 * c * V t * √(1 - V t ^ (p - 2)) * |V' t| = 2 * V' t ^ 2
    have h1 : 2 * c * V t * √(1 - V t ^ (p - 2)) = 2 * |V' t| := by rw [hV'_abs t]; ring
    rw [h1, mul_assoc, ← sq, sq_abs]
  have hF_cont : Continuous (blissPrimitive n) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_blissPrimitive hn s).continuousAt
  have hF_tendsto_top : Tendsto (fun t ↦ blissPrimitive n (V t)) atTop (𝓝 0) := by
    rw [← blissPrimitive_zero n]
    exact (hF_cont.tendsto 0).comp hV_tendsto_top
  have hF_tendsto_bot : Tendsto (fun t ↦ blissPrimitive n (V t)) atBot (𝓝 0) := by
    rw [← blissPrimitive_zero n]
    exact (hF_cont.tendsto 0).comp hV_tendsto_bot
  have hIic : ∫ t in Iic (0 : ℝ), 2 * V' t ^ 2 = blissPrimitive n 1 := by
    have hcongr : EqOn (fun t ↦ 2 * V' t ^ 2) (fun t ↦ blissWeight n (V t) * V' t) (Iic 0) := by
      intro t ht
      dsimp only
      have hV'nn : 0 ≤ V' t := by
        have hsh : Real.sinh t ≤ 0 := Real.sinh_nonpos_iff.mpr ht
        have : 0 ≤ -Real.sinh t := neg_nonneg.mpr hsh
        simp only [V']
        have h1 : 0 ≤ c * Real.cosh t ^ (-c - 1) := by positivity
        nlinarith
      rw [← hphi_V t, abs_of_nonneg hV'nn]
    rw [setIntegral_congr_fun measurableSet_Iic hcongr]
    have h1 := integral_Iic_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
      (f := fun s ↦ blissPrimitive n (V s)) (f' := fun s ↦ blissWeight n (V s) * V' s)
      (hF_cont.comp (Real.continuous_cosh.rpow_const
        fun t ↦ Or.inl (Real.cosh_pos t).ne')).continuousWithinAt
      (fun t _ ↦ hF_deriv t)
      ((hV'_sq_int.const_mul 2).integrableOn.congr_fun hcongr measurableSet_Iic)
      hF_tendsto_bot
    simpa [hV_zero] using h1
  have hIoi : ∫ t in Ioi (0 : ℝ), 2 * V' t ^ 2 = blissPrimitive n 1 := by
    have hcongr : EqOn (fun t ↦ 2 * V' t ^ 2) (fun t ↦ -(blissWeight n (V t) * V' t)) (Ioi 0) := by
      intro t ht
      dsimp only
      have hV'np : V' t ≤ 0 := by
        have hsh : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr (le_of_lt ht)
        simp only [V']
        have h1 : 0 ≤ c * Real.cosh t ^ (-c - 1) := by positivity
        nlinarith
      rw [← hphi_V t, abs_of_nonpos hV'np, mul_neg]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
      (f := fun s ↦ -blissPrimitive n (V s)) (f' := fun s ↦ -(blissWeight n (V s) * V' s))
      (hF_cont.comp (Real.continuous_cosh.rpow_const
        fun t ↦ Or.inl (Real.cosh_pos t).ne')).neg.continuousWithinAt
      (fun t _ ↦ (hF_deriv t).neg)
      ((hV'_sq_int.const_mul 2).integrableOn.congr_fun hcongr measurableSet_Ioi)
      (by simpa using hF_tendsto_top.neg)
    simpa [hV_zero] using h1
  have h2F1 : 2 * blissPrimitive n 1 = ∫ t : ℝ, 2 * V' t ^ 2 := by
    have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic (hV'_sq_int.const_mul 2)
    rw [compl_Iic, hIic, hIoi] at hsplit
    linarith
  -- Step B: Compute `I₂ = ∫ V^p` and `I₁ = ∫ ((V')^2 + c^2 V^2)` from the bubble on `ℝⁿ`.
  set I₂ : ℝ := ∫ t : ℝ, V t ^ p
  set I₁ : ℝ := ∫ t : ℝ, (V' t ^ 2 + c ^ 2 * V t ^ 2)
  have hI₁_eq : I₁ = 2 * blissPrimitive n 1 + c ^ 2 * I₂ := by
    have hpt (t : ℝ) : V' t ^ 2 + c ^ 2 * V t ^ 2 = 2 * V' t ^ 2 + c ^ 2 * V t ^ p := by
      linarith [hV'_sq_eq_sub t]
    simp_rw [I₁, hpt]
    rw [integral_add (hV'_sq_int.const_mul 2) (hV_p_int.const_mul (c ^ 2)), ← h2F1,
      integral_const_mul]
  have hcosh_inv (t : ℝ) : (Real.cosh t)⁻¹ = 2 * Real.exp t / (1 + Real.exp t ^ 2) := by
    rw [Real.cosh_eq, Real.exp_neg]
    have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    field_simp
    ring
  have hI₂_val : roundSphereVolume (n - 1) * I₂ = roundSphereVolume n := by
    have hsub : I₂ = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (2 / (1 + r ^ 2)) ^ n := by
      rw [← integral_comp_exp (fun r : ℝ ↦ r ^ (n - 1) * (2 / (1 + r ^ 2)) ^ n)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [V, smul_eq_mul]
      rw [← Real.rpow_mul (Real.cosh_pos t).le, neg_mul, hcp,
        Real.rpow_neg (Real.cosh_pos t).le, Real.rpow_natCast, ← inv_pow, hcosh_inv t]
      have hpow : Real.exp t * Real.exp t ^ (n - 1) = Real.exp t ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [← mul_assoc, hpow, ← mul_pow]
      congr 1
      ring
    have hbub := integral_bubble_rpow_criticalExponent_eq_roundSphereVolume
      (E := EuclideanSpace ℝ (Fin n)) (by rw [finrank_euclideanSpace_fin]; omega)
      (by rw [finrank_euclideanSpace_fin]; omega) one_pos (0 : EuclideanSpace ℝ (Fin n))
    rw [finrank_euclideanSpace_fin] at hbub
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ bubble 1 0 x ^ p) =
        fun x ↦ (2 / (1 + ‖x‖ ^ 2)) ^ n := by
      ext x
      have h := bubble_rpow_criticalExponent (E := EuclideanSpace ℝ (Fin n))
        (by rw [finrank_euclideanSpace_fin]; omega) one_pos (0 : EuclideanSpace ℝ (Fin n)) x
      simpa [finrank_euclideanSpace_fin, p] using h
    rw [hfun, integral_fun_norm_addHaar volume (fun r : ℝ ↦ (2 / (1 + r ^ 2)) ^ n),
      finrank_euclideanSpace_fin] at hbub
    simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      finrank_mul_volume_real_unitBall_euclidean n (by omega)] at hbub
    rw [hsub, hbub]
  have hI₁_val : conformalCoefficient n * (roundSphereVolume (n - 1) * I₁) =
      (n : ℝ) * (n - 1) * roundSphereVolume n := by
    -- Cross term `∫ V * V' = 0` because `V * V'` is odd.
    have hodd : ∫ t : ℝ, V t * V' t = 0 := by
      have h1 : ∫ t : ℝ, V (-t) * V' (-t) = ∫ t : ℝ, V t * V' t :=
        integral_neg_eq_self (fun t ↦ V t * V' t) volume
      have h2 : (fun t : ℝ ↦ V (-t) * V' (-t)) = fun t ↦ -(V t * V' t) := by
        ext t
        simp only [V, V', Real.cosh_neg, Real.sinh_neg]
        ring
      rw [h2, integral_neg] at h1
      linarith
    have hVV'_int : Integrable (fun t : ℝ ↦ V t * V' t) volume := by
      have hbound : ∀ t : ℝ, ‖V t * V' t‖ ≤ c * V t ^ 2 := by
        intro t
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hV_pos t), hV'_abs t]
        have hsqrt : √(1 - V t ^ (p - 2)) ≤ 1 := by
          refine Real.sqrt_le_one.mpr ?_
          linarith [Real.rpow_nonneg (hV_pos t).le (p - 2)]
        calc V t * (c * V t * √(1 - V t ^ (p - 2)))
            ≤ V t * (c * V t * 1) := by gcongr
          _ = c * V t ^ 2 := by ring
      refine (hV_sq_int.const_mul c).mono' ?_ (.of_forall hbound)
      exact ((Real.continuous_cosh.rpow_const fun t ↦ Or.inl (Real.cosh_pos t).ne').mul
        ((continuous_const.mul (Real.continuous_cosh.rpow_const
          fun t ↦ Or.inl (Real.cosh_pos t).ne')).mul Real.continuous_sinh)).aestronglyMeasurable
    have hI₁_sum_int : Integrable (fun t : ℝ ↦ V' t ^ 2 + c ^ 2 * V t ^ 2) volume :=
      hV'_sq_int.add (hV_sq_int.const_mul (c ^ 2))
    have hI₁_sq : I₁ = ∫ t : ℝ, (V' t - c * V t) ^ 2 := by
      have hpt (t : ℝ) : (V' t - c * V t) ^ 2 =
          (V' t ^ 2 + c ^ 2 * V t ^ 2) - 2 * c * (V t * V' t) := by ring
      simp_rw [hpt]
      rw [integral_sub hI₁_sum_int (hVV'_int.const_mul (2 * c)), integral_const_mul, hodd,
        mul_zero, sub_zero]
    have hsub : I₁ = ∫ r in Ioi (0 : ℝ),
        r ^ (n - 1) * (c ^ 2 * r ^ 2 * (2 / (1 + r ^ 2)) ^ n) := by
      rw [hI₁_sq, ← integral_comp_exp
        (fun r : ℝ ↦ r ^ (n - 1) * (c ^ 2 * r ^ 2 * (2 / (1 + r ^ 2)) ^ n))]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [smul_eq_mul]
      have hcp_pos := Real.cosh_pos t
      have hpow1 : Real.cosh t ^ (-c - 1) = V t * (Real.cosh t)⁻¹ := by
        simp only [V, sub_eq_add_neg]
        rw [Real.rpow_add hcp_pos, Real.rpow_neg_one]
      have hsh_add : Real.sinh t + Real.cosh t = Real.exp t := by
        rw [Real.sinh_eq, Real.cosh_eq]; ring
      have hlhs : V' t - c * V t = -c * V t * (Real.exp t * (Real.cosh t)⁻¹) := by
        simp only [V']
        rw [hpow1]
        have hne : Real.cosh t ≠ 0 := hcp_pos.ne'
        field_simp
        rw [← hsh_add]
        ring
      rw [hlhs]
      have hVsq_cosh : V t ^ 2 * (Real.cosh t)⁻¹ ^ 2 = (Real.cosh t)⁻¹ ^ n := by
        simp only [V]
        rw [← Real.rpow_two, ← Real.rpow_mul hcp_pos.le, ← Real.rpow_neg_one,
          ← Real.rpow_natCast (Real.cosh t ^ (-1 : ℝ)) 2, ← Real.rpow_mul hcp_pos.le,
          ← Real.rpow_add hcp_pos, ← Real.rpow_natCast (Real.cosh t ^ (-1 : ℝ)) n,
          ← Real.rpow_mul hcp_pos.le]
        congr 1
        simp only [c]
        ring
      have hpow_e : Real.exp t * Real.exp t ^ (n - 1) = Real.exp t ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      calc (-c * V t * (Real.exp t * (Real.cosh t)⁻¹)) ^ 2
          = c ^ 2 * Real.exp t ^ 2 * (V t ^ 2 * (Real.cosh t)⁻¹ ^ 2) := by ring
        _ = c ^ 2 * Real.exp t ^ 2 * (Real.cosh t)⁻¹ ^ n := by rw [hVsq_cosh]
        _ = c ^ 2 * Real.exp t ^ 2 * (2 * Real.exp t / (1 + Real.exp t ^ 2)) ^ n := by
            rw [hcosh_inv t]
        _ = Real.exp t * (Real.exp t ^ (n - 1) *
              (c ^ 2 * Real.exp t ^ 2 * (2 / (1 + Real.exp t ^ 2)) ^ n)) := by
            have hdiv : (2 * Real.exp t / (1 + Real.exp t ^ 2)) ^ n =
                Real.exp t ^ n * (2 / (1 + Real.exp t ^ 2)) ^ n := by
              rw [← mul_pow]; congr 1; ring
            rw [hdiv, ← hpow_e]
            ring
    have hbub := conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume
      (E := EuclideanSpace ℝ (Fin n)) (by rw [finrank_euclideanSpace_fin]; omega)
      one_pos (0 : EuclideanSpace ℝ (Fin n))
    rw [finrank_euclideanSpace_fin] at hbub
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖fderiv ℝ (bubble 1 0) x‖ ^ 2) =
        fun x ↦ c ^ 2 * ‖x‖ ^ 2 * (2 / (1 + ‖x‖ ^ 2)) ^ n := by
      ext x
      have h := norm_fderiv_bubble_sq (E := EuclideanSpace ℝ (Fin n)) one_pos
        (0 : EuclideanSpace ℝ (Fin n)) x
      simp only [finrank_euclideanSpace_fin, mul_one, one_pow, sub_zero] at h
      rw [h]
    rw [hfun, integral_fun_norm_addHaar volume (fun r : ℝ ↦ c ^ 2 * r ^ 2 * (2 / (1 + r ^ 2)) ^ n),
      finrank_euclideanSpace_fin] at hbub
    simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      finrank_mul_volume_real_unitBall_euclidean n (by omega)] at hbub
    rw [hsub]
    simpa only [mul_assoc] using hbub
  -- Deduce `I₁ = (c^2 + c) * I₂`, hence `2 * F(1) = c * I₂`.
  have ha_mul : conformalCoefficient n * (c ^ 2 + c) = (n : ℝ) * (n - 1) := by
    rw [conformalCoefficient_def]
    simp only [c]
    have : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  have hS_pos : 0 < roundSphereVolume (n - 1) := roundSphereVolume_pos (n - 1)
  have ha_pos : 0 < conformalCoefficient n := conformalCoefficient_pos hn
  have hI₁_I₂ : I₁ = (c ^ 2 + c) * I₂ := by
    have h1 : conformalCoefficient n * roundSphereVolume (n - 1) * I₁ =
        conformalCoefficient n * roundSphereVolume (n - 1) * ((c ^ 2 + c) * I₂) := by
      calc conformalCoefficient n * roundSphereVolume (n - 1) * I₁
          = conformalCoefficient n * (roundSphereVolume (n - 1) * I₁) := by ring
        _ = (n : ℝ) * (n - 1) * roundSphereVolume n := hI₁_val
        _ = conformalCoefficient n * (c ^ 2 + c) * (roundSphereVolume (n - 1) * I₂) := by
            rw [ha_mul, hI₂_val]
        _ = conformalCoefficient n * roundSphereVolume (n - 1) * ((c ^ 2 + c) * I₂) := by ring
    exact mul_left_cancel₀ (mul_ne_zero ha_pos.ne' hS_pos.ne') h1
  have hI₂_div : I₂ = roundSphereVolume n / roundSphereVolume (n - 1) :=
    eq_div_of_mul_eq hS_pos.ne' (by linarith [hI₂_val])
  change 2 * blissPrimitive n 1 = c * (roundSphereVolume n / roundSphereVolume (n - 1))
  rw [← hI₂_div]
  linarith

/-! ### The 1D Bliss–Talenti radial Sobolev inequality -/

/-- **The one-dimensional sharp radial Sobolev (Bliss–Talenti) inequality.**
In dimension `n > 2`, every `K`-Lipschitz function `w : ℝ → ℝ` that is nonnegative on `[0, ∞)`
and vanishes on `[R, ∞)` satisfies
`Y(Sⁿ) (|S^{n-1}| ∫_0^∞ w(r)^{pₙ} r^{n-1} dr)^{2/pₙ} ≤ aₙ |S^{n-1}| ∫_0^∞ w'(r)² r^{n-1} dr`. -/
theorem sphereYamabeConstant_mul_radial_rpow_le {n : ℕ} (hn : 2 < n) {K : ℝ≥0} {w : ℝ → ℝ}
    (hw : LipschitzWith K w) (hw0 : ∀ r : ℝ, 0 ≤ r → 0 ≤ w r)
    {R : ℝ} (hwR : ∀ r : ℝ, R ≤ r → w r = 0) :
    sphereYamabeConstant n *
        (roundSphereVolume (n - 1) *
          ∫ r in Ioi (0 : ℝ), w r ^ criticalExponent n * r ^ (n - 1)) ^
          (2 / criticalExponent n) ≤
      conformalCoefficient n * roundSphereVolume (n - 1) *
        ∫ r in Ioi (0 : ℝ), deriv w r ^ 2 * r ^ (n - 1) := by
  set c : ℝ := ((n : ℝ) - 2) / 2
  set p : ℝ := criticalExponent n
  have hn_r : (2 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < c := by simp only [c]; linarith
  have hp : 0 < p := criticalExponent_pos hn
  have hp2 : 2 < p := two_lt_criticalExponent hn
  have hcp : c * p = n := by
    simp only [c, p, criticalExponent_def]
    have : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have hS_pos : 0 < roundSphereVolume (n - 1) := roundSphereVolume_pos (n - 1)
  have ha_pos : 0 < conformalCoefficient n := conformalCoefficient_pos hn
  have hY_pos : 0 < sphereYamabeConstant n := sphereYamabeConstant_pos (by omega)
  -- Replace `R` with `R' = max R 1 > 0`.
  set R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hwR' : ∀ r : ℝ, R' ≤ r → w r = 0 := fun r hr ↦ hwR r ((le_max_left R 1).trans hr)
  -- Handle the degenerate case where `w = 0` on `(0, ∞)`.
  by_cases hzero : ∀ r : ℝ, 0 < r → w r = 0
  · have hJ0 : ∫ r in Ioi (0 : ℝ), w r ^ p * r ^ (n - 1) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      rw [hzero r hr, Real.zero_rpow hp.ne', zero_mul]
    rw [hJ0, mul_zero, Real.zero_rpow (div_pos two_pos hp).ne', mul_zero]
    exact mul_nonneg (mul_nonneg ha_pos.le hS_pos.le)
      (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        mul_nonneg (sq_nonneg _) (pow_nonneg hr.out.le _))
  push Not at hzero
  obtain ⟨r₁, hr₁_pos, hr₁_ne⟩ := hzero
  have hr₁_wpos : 0 < w r₁ := lt_of_le_of_ne (hw0 r₁ hr₁_pos.le) (Ne.symm hr₁_ne)
  -- Define the logarithmic-coordinate transform `v₀(t) = exp (c * t) * w (exp t)`.
  let v₀ : ℝ → ℝ := fun t ↦ Real.exp (c * t) * w (Real.exp t)
  have hv₀_nonneg (t : ℝ) : 0 ≤ v₀ t :=
    mul_nonneg (Real.exp_pos _).le (hw0 (Real.exp t) (Real.exp_pos t).le)
  have hv₀_cont : Continuous v₀ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hw.continuous.comp Real.continuous_exp)
  have hv₀_zero_of_ge {t : ℝ} (ht : Real.log R' ≤ t) : v₀ t = 0 := by
    simp only [v₀, hwR' (Real.exp t) ((Real.exp_log hR').symm ▸ Real.exp_le_exp.mpr ht), mul_zero]
  -- Bound `w` on `[0, R']` to control `v₀(t)` as `t → -∞`.
  obtain ⟨Mw, hMw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R')).exists_bound_of_continuousOn
    hw.continuous.continuousOn
  have hMw_nonneg : 0 ≤ Mw := by
    have := hMw 0 (left_mem_Icc.mpr hR'.le)
    exact (norm_nonneg _).trans this
  have hw_le_Mw (r : ℝ) (hr : 0 ≤ r) : w r ≤ Mw := by
    by_cases hle : r ≤ R'
    · exact (le_abs_self (w r)).trans (by simpa [Real.norm_eq_abs] using hMw r ⟨hr, hle⟩)
    · rw [hwR' r (not_le.mp hle).le]; exact hMw_nonneg
  have hv₀_le_exp (t : ℝ) : v₀ t ≤ Mw * Real.exp (c * t) := by
    simp only [v₀]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hw_le_Mw (Real.exp t) (Real.exp_pos t).le) (Real.exp_pos _).le
  have hv₀_tendsto_bot : Tendsto v₀ atBot (𝓝 0) := by
    refine squeeze_zero hv₀_nonneg hv₀_le_exp ?_
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)).const_mul Mw
  have hv₀_tendsto_top : Tendsto v₀ atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Real.log R')] with t ht
    exact (hv₀_zero_of_ge ht).symm
  -- `v₀` attains a positive global maximum `M = v₀ t₀ > 0`.
  have hM_exists : ∃ t₀ : ℝ, 0 < v₀ t₀ ∧ ∀ t : ℝ, v₀ t ≤ v₀ t₀ := by
    set t₁ : ℝ := Real.log r₁
    have ht₁_pos : 0 < v₀ t₁ := by
      simp only [v₀, t₁, Real.exp_log hr₁_pos]
      exact mul_pos (Real.exp_pos _) hr₁_wpos
    obtain ⟨A, hA⟩ := (hv₀_tendsto_bot.eventually (gt_mem_nhds ht₁_pos)).exists_forall_of_atBot
    set a := min A t₁
    set b := max (Real.log R') t₁
    have hab : a ≤ b := (min_le_right A t₁).trans (le_max_right _ t₁)
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
      (nonempty_Icc.mpr hab) hv₀_cont.continuousOn
    refine ⟨t₀, ht₁_pos.trans_le (ht₀_max ⟨min_le_right _ _, le_max_right _ _⟩), fun t ↦ ?_⟩
    rcases le_or_gt t a with hta | hta
    · exact (hA t (hta.trans (min_le_left _ _))).le.trans
        (ht₀_max ⟨min_le_right _ _, le_max_right _ _⟩)
    · rcases le_or_gt t b with htb | htb
      · exact ht₀_max ⟨hta.le, htb⟩
      · rw [hv₀_zero_of_ge ((le_max_left _ _).trans htb.le)]
        exact hv₀_nonneg t₀
  obtain ⟨t₀, hM_pos, hM_max⟩ := hM_exists
  set M : ℝ := v₀ t₀
  -- Local Lipschitz property of `v₀` on compact intervals yields `AbsolutelyContinuousOnInterval`.
  have hv₀_ac (a b : ℝ) : AbsolutelyContinuousOnInterval v₀ a b := by
    let B : ℝ := max (|a|) (|b|)
    have hB : ∀ t ∈ uIcc a b, t ≤ B := fun t ht ↦ by
      rcases le_total a b with hab | hba
      · rw [uIcc_of_le hab] at ht; exact ht.2.trans ((le_abs_self b).trans (le_max_right _ _))
      · rw [uIcc_of_ge hba] at ht; exact ht.2.trans ((le_abs_self a).trans (le_max_left _ _))
    have hexp_lip : LipschitzOnWith (Real.toNNReal (Real.exp B)) Real.exp (uIcc a b) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun t _ ↦ (Real.hasDerivAt_exp t).differentiableAt) (fun t ht ↦ ?_) (convex_uIcc a b)
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, coe_nnNorm,
        Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos t).le]
      exact Real.exp_le_exp.mpr (hB t ht)
    have hexpc_lip : LipschitzOnWith (Real.toNNReal (c * Real.exp (c * B)))
        (fun t ↦ Real.exp (c * t)) (uIcc a b) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun t _ ↦ ((hasDerivAt_id t).const_mul c).exp.differentiableAt)
        (fun t ht ↦ ?_) (convex_uIcc a b)
      have hd : deriv (fun t : ℝ ↦ Real.exp (c * t)) t = c * Real.exp (c * t) :=
        ((hasDerivAt_id t).const_mul c).exp.deriv.trans (by simp [mul_comm])
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), coe_nnNorm, hd,
        Real.norm_of_nonneg (by positivity)]
      gcongr; exact hB t ht
    have hcomp_lip : LipschitzOnWith (K * Real.toNNReal (Real.exp B))
        (fun t ↦ w (Real.exp t)) (uIcc a b) :=
      (hw.lipschitzOnWith (s := Real.exp '' uIcc a b)).comp hexp_lip (mapsTo_image _ _)
    refine (LipschitzOnWith.of_dist_le_mul
      (K := Real.toNNReal (c * Real.exp (c * B)) * Real.toNNReal Mw +
        Real.toNNReal (Real.exp (c * B)) * (K * Real.toNNReal (Real.exp B))) fun x hx y hy ↦ ?_)
      |>.absolutelyContinuousOnInterval
    have h1 : Real.exp (c * x) ≤ Real.exp (c * B) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hB x hx) hc.le)
    have h2 : w (Real.exp y) ≤ Mw := hw_le_Mw _ (Real.exp_pos _).le
    have hdist : dist (v₀ x) (v₀ y) ≤
        w (Real.exp y) * dist (Real.exp (c * x)) (Real.exp (c * y)) +
        Real.exp (c * x) * dist (w (Real.exp x)) (w (Real.exp y)) := by
      simp only [v₀, Real.dist_eq]
      calc |Real.exp (c * x) * w (Real.exp x) - Real.exp (c * y) * w (Real.exp y)|
          = |Real.exp (c * x) * (w (Real.exp x) - w (Real.exp y)) +
            (Real.exp (c * x) - Real.exp (c * y)) * w (Real.exp y)| := by ring_nf
        _ ≤ |Real.exp (c * x) * (w (Real.exp x) - w (Real.exp y))| +
            |(Real.exp (c * x) - Real.exp (c * y)) * w (Real.exp y)| := abs_add_le _ _
        _ = w (Real.exp y) * |Real.exp (c * x) - Real.exp (c * y)| +
            Real.exp (c * x) * |w (Real.exp x) - w (Real.exp y)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
              abs_of_nonneg (hw0 _ (Real.exp_pos _).le)]; ring
    calc dist (v₀ x) (v₀ y)
        ≤ Mw * ((Real.toNNReal (c * Real.exp (c * B)) : ℝ) * dist x y) +
          Real.exp (c * B) * (((K * Real.toNNReal (Real.exp B) : ℝ≥0) : ℝ) * dist x y) :=
            hdist.trans (add_le_add
              (mul_le_mul h2 (hexpc_lip.dist_le_mul x hx y hy) dist_nonneg hMw_nonneg)
              (mul_le_mul h1 (hcomp_lip.dist_le_mul x hx y hy) dist_nonneg (Real.exp_pos _).le))
      _ = _ := by
          push_cast
          rw [Real.coe_toNNReal _ hMw_nonneg, Real.coe_toNNReal _ (Real.exp_pos _).le,
            Real.coe_toNNReal _ (Real.exp_pos _).le]; ring
  -- Almost everywhere differentiability of `v₀` and formula for `deriv v₀ t`.
  have hv₀_ae_diff : ∀ᵐ t : ℝ, DifferentiableAt ℝ v₀ t := by
    have hcover : ∀ k : ℕ, ∀ᵐ t : ℝ, t ∈ uIcc (-(k : ℝ)) (k : ℝ) → DifferentiableAt ℝ v₀ t :=
      fun k ↦ (hv₀_ac (-(k : ℝ)) (k : ℝ)).ae_differentiableAt
    filter_upwards [ae_all_iff.mpr hcover] with t ht
    obtain ⟨k, hk⟩ := exists_nat_gt |t|
    exact ht k (by rw [uIcc_of_le (by linarith : -(k : ℝ) ≤ k)]; exact abs_le.mp hk.le)
  have hv₀_deriv_eq : ∀ᵐ t : ℝ,
      deriv v₀ t - c * v₀ t = Real.exp ((c + 1) * t) * deriv w (Real.exp t) := by
    filter_upwards [hv₀_ae_diff] with t hdt
    have hwe : DifferentiableAt ℝ (fun s ↦ w (Real.exp s)) t := by
      have hmul := ((differentiableAt_id.const_mul c).neg).exp.mul hdt
      refine hmul.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      dsimp only [Pi.mul_apply, Pi.neg_apply, id_eq, v₀]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hwd : DifferentiableAt ℝ w (Real.exp t) := by
      have hwe' : DifferentiableAt ℝ (fun s ↦ w (Real.exp s)) (Real.log (Real.exp t)) := by
        rwa [Real.log_exp]
      have hcomp :=
        hwe'.comp (Real.exp t) (Real.hasDerivAt_log (Real.exp_pos t).ne').differentiableAt
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds (Real.exp_pos t)] with r hr
      simp [Real.exp_log hr]
    have hd : HasDerivAt v₀ (c * Real.exp (c * t) * w (Real.exp t) +
        Real.exp (c * t) * (deriv w (Real.exp t) * Real.exp t)) t := by
      have h1 : HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
      have h2 : HasDerivAt (fun s ↦ w (Real.exp s)) (deriv w (Real.exp t) * Real.exp t) t :=
        hwd.hasDerivAt.comp t (Real.hasDerivAt_exp t)
      exact h1.mul h2
    rw [hd.deriv]
    simp only [v₀]
    rw [add_mul, one_mul, Real.exp_add]
    ring
  -- Exponential decay bounds and integrability of `v₀^p`, `v₀^2`, `(deriv v₀)^2`, `v₀ * deriv v₀`.
  have hv₀_p_int : Integrable (fun t : ℝ ↦ v₀ t ^ p) volume := by
    have h1 : IntegrableOn (fun s : ℝ ↦ Mw ^ p * Real.exp (n * s)) (Iic (Real.log R')) volume :=
      (integrableOn_exp_mul_Iic (a := (n : ℝ)) (by positivity) (Real.log R')).const_mul (Mw ^ p)
    have hdom : Integrable (fun t : ℝ ↦ (Iic (Real.log R')).indicator
        (fun s ↦ Mw ^ p * Real.exp (n * s)) t) volume :=
      h1.integrable_indicator measurableSet_Iic
    refine hdom.mono' (hv₀_cont.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv₀_nonneg t) p)]
    by_cases ht : t ≤ Real.log R'
    · rw [indicator_of_mem ht]
      calc v₀ t ^ p ≤ (Mw * Real.exp (c * t)) ^ p :=
            Real.rpow_le_rpow (hv₀_nonneg t) (hv₀_le_exp t) hp.le
        _ = Mw ^ p * Real.exp (n * t) := by
            rw [Real.mul_rpow hMw_nonneg (Real.exp_pos _).le, ← Real.exp_mul,
              show c * t * p = n * t by rw [mul_right_comm, hcp]]
    · rw [indicator_of_notMem ht, hv₀_zero_of_ge (not_le.mp ht).le, Real.zero_rpow hp.ne']
  have hv₀_sq_int : Integrable (fun t : ℝ ↦ v₀ t ^ 2) volume := by
    have h1 : IntegrableOn (fun s : ℝ ↦ Mw ^ 2 * Real.exp ((2 * c) * s))
        (Iic (Real.log R')) volume :=
      (integrableOn_exp_mul_Iic (a := 2 * c) (by positivity) (Real.log R')).const_mul (Mw ^ 2)
    have hdom : Integrable (fun t : ℝ ↦ (Iic (Real.log R')).indicator
        (fun s ↦ Mw ^ 2 * Real.exp ((2 * c) * s)) t) volume :=
      h1.integrable_indicator measurableSet_Iic
    refine hdom.mono' (hv₀_cont.pow 2).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases ht : t ≤ Real.log R'
    · rw [indicator_of_mem ht]
      calc v₀ t ^ 2 ≤ (Mw * Real.exp (c * t)) ^ 2 :=
            pow_le_pow_left₀ (hv₀_nonneg t) (hv₀_le_exp t) 2
        _ = Mw ^ 2 * Real.exp ((2 * c) * t) := by
            rw [mul_pow, ← exp_natCast_mul]; congr 2; push_cast; ring
    · rw [indicator_of_notMem ht, hv₀_zero_of_ge (not_le.mp ht).le, zero_pow two_ne_zero]
  have hdv₀_bound : ∀ᵐ t : ℝ,
      |deriv v₀ t| ≤ (Iic (Real.log R')).indicator
        (fun s ↦ c * Mw * Real.exp (c * s) + (K : ℝ) * Real.exp ((c + 1) * s)) t := by
    filter_upwards [hv₀_deriv_eq, volume.ae_ne (Real.log R')] with t hdt hne
    by_cases ht : t ≤ Real.log R'
    · rw [indicator_of_mem ht]
      have h1 : deriv v₀ t = c * v₀ t + Real.exp ((c + 1) * t) * deriv w (Real.exp t) := by
        linarith
      rw [h1]
      have hdw : |deriv w (Real.exp t)| ≤ K := by
        simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hw (x₀ := Real.exp t)
      have habs1 : |c * v₀ t| = c * v₀ t := abs_of_nonneg (mul_nonneg hc.le (hv₀_nonneg t))
      have habs2 : |Real.exp ((c + 1) * t) * deriv w (Real.exp t)| =
          Real.exp ((c + 1) * t) * |deriv w (Real.exp t)| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |c * v₀ t + Real.exp ((c + 1) * t) * deriv w (Real.exp t)|
          ≤ |c * v₀ t| + |Real.exp ((c + 1) * t) * deriv w (Real.exp t)| := abs_add_le _ _
        _ = c * v₀ t + Real.exp ((c + 1) * t) * |deriv w (Real.exp t)| := by rw [habs1, habs2]
        _ ≤ c * (Mw * Real.exp (c * t)) + Real.exp ((c + 1) * t) * K := by
            gcongr; exact hv₀_le_exp t
        _ = c * Mw * Real.exp (c * t) + (K : ℝ) * Real.exp ((c + 1) * t) := by ring
    · rw [indicator_of_notMem ht]
      have hgt : Real.log R' < t := not_le.mp ht
      have hloc : v₀ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact hv₀_zero_of_ge (le_of_lt hs)
      rw [hloc.deriv_eq, deriv_const', abs_zero]
  have hdv₀_meas : Measurable (deriv v₀) := measurable_deriv v₀
  have hdv₀_sq_int : Integrable (fun t : ℝ ↦ deriv v₀ t ^ 2) volume := by
    have hdom1 : IntegrableOn (fun s : ℝ ↦ 2 * (c * Mw) ^ 2 * Real.exp ((2 * c) * s))
        (Iic (Real.log R')) volume :=
      (integrableOn_exp_mul_Iic (a := 2 * c) (by positivity) (Real.log R')).const_mul
        (2 * (c * Mw) ^ 2)
    have hdom2 : IntegrableOn (fun s : ℝ ↦ 2 * (K : ℝ) ^ 2 * Real.exp ((2 * (c + 1)) * s))
        (Iic (Real.log R')) volume :=
      (integrableOn_exp_mul_Iic (a := 2 * (c + 1)) (by positivity) (Real.log R')).const_mul
        (2 * (K : ℝ) ^ 2)
    have hdom_on : IntegrableOn
        (fun s : ℝ ↦ 2 * (c * Mw) ^ 2 * Real.exp ((2 * c) * s) +
          2 * (K : ℝ) ^ 2 * Real.exp ((2 * (c + 1)) * s)) (Iic (Real.log R')) volume :=
      hdom1.add hdom2
    have hdom := hdom_on.integrable_indicator measurableSet_Iic
    refine hdom.mono' (hdv₀_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hdv₀_bound] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hle : t ≤ Real.log R'
    · rw [indicator_of_mem hle] at ht ⊢
      have hsq : deriv v₀ t ^ 2 ≤
          (c * Mw * Real.exp (c * t) + (K : ℝ) * Real.exp ((c + 1) * t)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ht 2
      have h2ab : (c * Mw * Real.exp (c * t) + (K : ℝ) * Real.exp ((c + 1) * t)) ^ 2 ≤
          2 * (c * Mw * Real.exp (c * t)) ^ 2 + 2 * ((K : ℝ) * Real.exp ((c + 1) * t)) ^ 2 := by
        nlinarith [sq_nonneg (c * Mw * Real.exp (c * t) - (K : ℝ) * Real.exp ((c + 1) * t))]
      refine hsq.trans (h2ab.trans_eq ?_)
      simp only [mul_pow, ← exp_natCast_mul]; push_cast; ring_nf
    · rw [indicator_of_notMem hle] at ht ⊢
      simp [abs_nonpos_iff.mp ht]
  have hv₀_dv₀_int : Integrable (fun t : ℝ ↦ v₀ t * deriv v₀ t) volume := by
    have hdom := (hv₀_sq_int.add hdv₀_sq_int).const_mul (1 / 2 : ℝ)
    refine hdom.mono' (hv₀_cont.measurable.mul hdv₀_meas).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv₀_nonneg t)]
    nlinarith [sq_nonneg (v₀ t - |deriv v₀ t|), sq_abs (deriv v₀ t)]
  -- Step 1: Change of variables `r = exp t` for both radial integrals.
  have hJ_change : ∫ r in Ioi (0 : ℝ), w r ^ p * r ^ (n - 1) = ∫ t : ℝ, v₀ t ^ p := by
    rw [← integral_comp_exp (fun r : ℝ ↦ w r ^ p * r ^ (n - 1))]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [v₀, smul_eq_mul]
    rw [Real.mul_rpow (Real.exp_pos _).le (hw0 _ (Real.exp_pos _).le), ← Real.exp_mul,
      show c * t * p = n * t by rw [mul_right_comm, hcp], exp_natCast_mul]
    have hpow : Real.exp t * Real.exp t ^ (n - 1) = Real.exp t ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    calc Real.exp t * (w (Real.exp t) ^ p * Real.exp t ^ (n - 1))
        = (Real.exp t * Real.exp t ^ (n - 1)) * w (Real.exp t) ^ p := by ring
      _ = Real.exp t ^ n * w (Real.exp t) ^ p := by rw [hpow]
  have hneg_nat : Tendsto (fun k : ℕ ↦ -(k : ℝ)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hcross_zero : ∫ t : ℝ, 2 * (v₀ t * deriv v₀ t) = 0 := by
    have hlim_int : Tendsto (fun k : ℕ ↦ ∫ t in (-(k : ℝ))..(k : ℝ), 2 * (v₀ t * deriv v₀ t))
        atTop (𝓝 (∫ t : ℝ, 2 * (v₀ t * deriv v₀ t))) :=
      intervalIntegral_tendsto_integral (hv₀_dv₀_int.const_mul 2) hneg_nat
        tendsto_natCast_atTop_atTop
    have hftc (k : ℕ) : ∫ t in (-(k : ℝ))..(k : ℝ), 2 * (v₀ t * deriv v₀ t) =
        v₀ (k : ℝ) ^ 2 - v₀ (-(k : ℝ)) ^ 2 := by
      have h := (hv₀_ac (-(k : ℝ)) (k : ℝ)).integral_deriv_mul_eq_sub
        (hv₀_ac (-(k : ℝ)) (k : ℝ))
      convert h using 1
      · refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
      · ring
    have hlim_sub : Tendsto (fun k : ℕ ↦ v₀ (k : ℝ) ^ 2 - v₀ (-(k : ℝ)) ^ 2) atTop (𝓝 0) := by
      have h1 := (hv₀_tendsto_top.comp tendsto_natCast_atTop_atTop).pow 2
      have h2 := (hv₀_tendsto_bot.comp hneg_nat).pow 2
      simpa using h1.sub h2
    simp_rw [hftc] at hlim_int
    exact tendsto_nhds_unique hlim_int hlim_sub
  have hv₀_energy_int : Integrable (fun t : ℝ ↦ deriv v₀ t ^ 2 + c ^ 2 * v₀ t ^ 2) volume :=
    hdv₀_sq_int.add (hv₀_sq_int.const_mul (c ^ 2))
  have hE_change : ∫ r in Ioi (0 : ℝ), deriv w r ^ 2 * r ^ (n - 1) =
      ∫ t : ℝ, (deriv v₀ t ^ 2 + c ^ 2 * v₀ t ^ 2) := by
    rw [← integral_comp_exp (fun r : ℝ ↦ deriv w r ^ 2 * r ^ (n - 1))]
    have hae : (fun t : ℝ ↦ Real.exp t • (deriv w (Real.exp t) ^ 2 * Real.exp t ^ (n - 1)))
        =ᵐ[volume] fun t : ℝ ↦
          (deriv v₀ t ^ 2 + c ^ 2 * v₀ t ^ 2) - c * (2 * (v₀ t * deriv v₀ t)) := by
      filter_upwards [hv₀_deriv_eq] with t hdt
      simp only [smul_eq_mul]
      have hsq : (deriv v₀ t - c * v₀ t) ^ 2 =
          (Real.exp ((c + 1) * t) * deriv w (Real.exp t)) ^ 2 := congrArg (· ^ 2) hdt
      have hexp2 : Real.exp ((c + 1) * t) ^ 2 = Real.exp t ^ n := by
        rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1; simp only [c]; push_cast; ring
      have hpow : Real.exp t * Real.exp t ^ (n - 1) = Real.exp t ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      calc Real.exp t * (deriv w (Real.exp t) ^ 2 * Real.exp t ^ (n - 1))
          = (Real.exp t * Real.exp t ^ (n - 1)) * deriv w (Real.exp t) ^ 2 := by ring
        _ = Real.exp ((c + 1) * t) ^ 2 * deriv w (Real.exp t) ^ 2 := by rw [hpow, hexp2]
        _ = (Real.exp ((c + 1) * t) * deriv w (Real.exp t)) ^ 2 := by ring
        _ = (deriv v₀ t - c * v₀ t) ^ 2 := hsq.symm
        _ = (deriv v₀ t ^ 2 + c ^ 2 * v₀ t ^ 2) - c * (2 * (v₀ t * deriv v₀ t)) := by ring
    rw [integral_congr_ae hae,
      integral_sub hv₀_energy_int ((hv₀_dv₀_int.const_mul 2).const_mul c),
      integral_const_mul, hcross_zero, mul_zero, sub_zero]
  -- Step 2: Normalize `v = M⁻¹ • v₀` so `0 ≤ v ≤ 1` and `v t₀ = 1`.
  let v : ℝ → ℝ := fun t ↦ M⁻¹ * v₀ t
  have hv_nonneg (t : ℝ) : 0 ≤ v t := mul_nonneg (inv_nonneg.mpr hM_pos.le) (hv₀_nonneg t)
  have hv_le_one (t : ℝ) : v t ≤ 1 := by
    simp only [v]
    rw [inv_mul_le_iff₀ hM_pos, mul_one]
    exact hM_max t
  have hv_t₀ : v t₀ = 1 := inv_mul_cancel₀ hM_pos.ne'
  have hv_deriv (t : ℝ) : deriv v t = M⁻¹ * deriv v₀ t := deriv_const_mul_field M⁻¹
  have hv_ac (a b : ℝ) : AbsolutelyContinuousOnInterval v a b := (hv₀_ac a b).const_mul M⁻¹
  have hv_tendsto_bot : Tendsto v atBot (𝓝 0) := by
    simpa using hv₀_tendsto_bot.const_mul M⁻¹
  have hv_tendsto_top : Tendsto v atTop (𝓝 0) := by
    simpa using hv₀_tendsto_top.const_mul M⁻¹
  have hv_p_int : Integrable (fun t : ℝ ↦ v t ^ p) volume := by
    refine (hv₀_p_int.const_mul (M⁻¹ ^ p)).congr (.of_forall fun t ↦ ?_)
    simp only [v, Real.mul_rpow (inv_nonneg.mpr hM_pos.le) (hv₀_nonneg t)]
  have hv_sq_int : Integrable (fun t : ℝ ↦ v t ^ 2) volume := by
    refine (hv₀_sq_int.const_mul (M⁻¹ ^ 2)).congr (.of_forall fun t ↦ ?_)
    simp only [v, mul_pow]
  have hdv_sq_int : Integrable (fun t : ℝ ↦ deriv v t ^ 2) volume := by
    refine (hdv₀_sq_int.const_mul (M⁻¹ ^ 2)).congr (.of_forall fun t ↦ ?_)
    simp only [hv_deriv, mul_pow]
  have hv_energy_int : Integrable (fun t : ℝ ↦ deriv v t ^ 2 + c ^ 2 * v t ^ 2) volume :=
    hdv_sq_int.add (hv_sq_int.const_mul (c ^ 2))
  -- Step 3 & 4: Pointwise AM–GM + FTC for `blissPrimitive n ∘ v` on `(-∞, t₀]` and `[t₀, ∞)`.
  have hpointwise (t : ℝ) :
      blissWeight n (v t) * |deriv v t| + c ^ 2 * v t ^ p ≤
        deriv v t ^ 2 + c ^ 2 * v t ^ 2 := by
    rw [blissWeight_eq_on_Icc (hv_nonneg t) (hv_le_one t)]
    change 2 * c * v t * √(1 - v t ^ (p - 2)) * |deriv v t| + c ^ 2 * v t ^ p ≤
      deriv v t ^ 2 + c ^ 2 * v t ^ 2
    have hvp_le : v t ^ (p - 2) ≤ 1 := Real.rpow_le_one (hv_nonneg t) (hv_le_one t) (by linarith)
    have h1 : 0 ≤ 1 - v t ^ (p - 2) := sub_nonneg.mpr hvp_le
    have h2 : 2 * c * v t * √(1 - v t ^ (p - 2)) * |deriv v t| ≤
        deriv v t ^ 2 + c ^ 2 * v t ^ 2 * (1 - v t ^ (p - 2)) := by
      have hsq : 0 ≤ (|deriv v t| - c * v t * √(1 - v t ^ (p - 2))) ^ 2 := sq_nonneg _
      have hrt : (c * v t * √(1 - v t ^ (p - 2))) ^ 2 = c ^ 2 * v t ^ 2 * (1 - v t ^ (p - 2)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt h1]
      nlinarith [sq_abs (deriv v t)]
    have h3 : c ^ 2 * v t ^ 2 * (1 - v t ^ (p - 2)) + c ^ 2 * v t ^ p = c ^ 2 * v t ^ 2 := by
      have hpow : v t ^ 2 * v t ^ (p - 2) = v t ^ p := by
        rcases eq_or_lt_of_le (hv_nonneg t) with h0 | hpos
        · rw [← h0, zero_pow two_ne_zero, zero_mul, Real.zero_rpow hp.ne']
        · rw [← Real.rpow_two, ← Real.rpow_add hpos, add_sub_cancel]
      linear_combination -c ^ 2 * hpow
    linarith
  have hphi_int : Integrable (fun t : ℝ ↦ blissWeight n (v t) * |deriv v t|) volume := by
    have hmeas : Measurable (fun t : ℝ ↦ blissWeight n (v t) * |deriv v t|) :=
      ((continuous_blissWeight hn).measurable.comp (hv₀_cont.const_mul M⁻¹).measurable).mul
        (continuous_abs.measurable.comp (measurable_deriv v))
    refine hv_energy_int.mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (blissWeight_nonneg hn _) (abs_nonneg _))]
    have hnonneg : 0 ≤ c ^ 2 * v t ^ p :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hv_nonneg t) p)
    linarith [hpointwise t]
  have h2F1_le : 2 * blissPrimitive n 1 ≤ ∫ t : ℝ, blissWeight n (v t) * |deriv v t| := by
    have hFv_ac (a b : ℝ) :
        AbsolutelyContinuousOnInterval (fun t ↦ blissPrimitive n (v t)) a b := by
      have hF_lip : LipschitzOnWith (Real.toNNReal (2 * c)) (blissPrimitive n) (Icc 0 1) := by
        refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
          (fun s _ ↦ (hasDerivAt_blissPrimitive hn s).differentiableAt) (fun s hs ↦ ?_)
          (convex_Icc 0 1)
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), coe_nnNorm,
          (hasDerivAt_blissPrimitive hn s).deriv, Real.norm_of_nonneg (blissWeight_nonneg hn s),
          blissWeight_eq_on_Icc hs.1 hs.2]
        change 2 * c * s * √(1 - s ^ (p - 2)) ≤ 2 * c
        have hsq : √(1 - s ^ (p - 2)) ≤ 1 := Real.sqrt_le_one.mpr
          (by linarith [Real.rpow_nonneg hs.1 (p - 2)])
        calc 2 * c * s * √(1 - s ^ (p - 2)) ≤ 2 * c * 1 * 1 := by gcongr; exact hs.2
          _ = 2 * c := by ring
      exact hF_lip.comp_absolutelyContinuousOnInterval
        (fun t _ ↦ ⟨hv_nonneg t, hv_le_one t⟩) (hv_ac a b)
    have hFv_deriv (a b : ℝ) :
        ∫ t in a..b, blissWeight n (v t) * deriv v t =
          blissPrimitive n (v b) - blissPrimitive n (v a) := by
      rw [← (hFv_ac a b).integral_deriv_eq_sub]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(hv_ac a b).ae_differentiableAt] with t hdt ht_mem
      exact (((hasDerivAt_blissPrimitive hn (v t)).comp t
        (hdt (uIoc_subset_uIcc ht_mem)).hasDerivAt).deriv).symm
    have hpair (a b : ℝ) (ha : a ≤ t₀) (hb : t₀ ≤ b) :
        2 * blissPrimitive n 1 - blissPrimitive n (v a) - blissPrimitive n (v b) ≤
          ∫ t in a..b, blissWeight n (v t) * |deriv v t| := by
      have hleft : blissPrimitive n 1 - blissPrimitive n (v a) ≤
          ∫ t in a..t₀, blissWeight n (v t) * |deriv v t| := by
        rw [← hv_t₀, ← hFv_deriv a t₀]
        refine intervalIntegral.integral_mono_on ha ?_ (hphi_int.intervalIntegrable) fun t _ ↦ ?_
        · refine (hFv_ac a t₀).intervalIntegrable_deriv.congr_ae ?_
          filter_upwards [ae_restrict_of_ae (hv_ac a t₀).ae_differentiableAt,
            ae_restrict_mem measurableSet_uIoc] with t hdt ht_mem
          exact ((hasDerivAt_blissPrimitive hn (v t)).comp t
            (hdt (uIoc_subset_uIcc ht_mem)).hasDerivAt).deriv
        · exact mul_le_mul_of_nonneg_left (le_abs_self _) (blissWeight_nonneg hn _)
      have hright : blissPrimitive n 1 - blissPrimitive n (v b) ≤
          ∫ t in t₀..b, blissWeight n (v t) * |deriv v t| := by
        have h1 : blissPrimitive n 1 - blissPrimitive n (v b) =
            ∫ t in t₀..b, -(blissWeight n (v t) * deriv v t) := by
          rw [intervalIntegral.integral_neg, hFv_deriv t₀ b, hv_t₀]; ring
        rw [h1]
        refine intervalIntegral.integral_mono_on hb ?_ (hphi_int.intervalIntegrable) fun t _ ↦ ?_
        · refine (hFv_ac t₀ b).intervalIntegrable_deriv.neg.congr_ae ?_
          filter_upwards [ae_restrict_of_ae (hv_ac t₀ b).ae_differentiableAt,
            ae_restrict_mem measurableSet_uIoc] with t hdt ht_mem
          have hdt' := ((hasDerivAt_blissPrimitive hn (v t)).comp t
            (hdt (uIoc_subset_uIcc ht_mem)).hasDerivAt).deriv
          change -deriv (blissPrimitive n ∘ v) t = -(blissWeight n (v t) * deriv v t)
          rw [hdt']
        · rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) (blissWeight_nonneg hn _)
      have hadd := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := t₀) (c := b)
        hphi_int.intervalIntegrable hphi_int.intervalIntegrable
      linarith
    have hF_cont : Continuous (blissPrimitive n) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_blissPrimitive hn s).continuousAt
    have ht_sub : Tendsto (fun k : ℕ ↦ t₀ - (k : ℝ)) atTop atBot := by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg_nat
    have ht_add : Tendsto (fun k : ℕ ↦ t₀ + (k : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    have hlim_rhs := intervalIntegral_tendsto_integral hphi_int ht_sub ht_add
    have hlim_lhs : Tendsto (fun k : ℕ ↦
        2 * blissPrimitive n 1 - blissPrimitive n (v (t₀ - (k : ℝ))) -
          blissPrimitive n (v (t₀ + (k : ℝ))))
        atTop (𝓝 (2 * blissPrimitive n 1)) := by
      have h1 : Tendsto (fun k : ℕ ↦ blissPrimitive n (v (t₀ - (k : ℝ)))) atTop (𝓝 0) := by
        rw [← blissPrimitive_zero n]; exact (hF_cont.tendsto 0).comp (hv_tendsto_bot.comp ht_sub)
      have h2 : Tendsto (fun k : ℕ ↦ blissPrimitive n (v (t₀ + (k : ℝ)))) atTop (𝓝 0) := by
        rw [← blissPrimitive_zero n]; exact (hF_cont.tendsto 0).comp (hv_tendsto_top.comp ht_add)
      simpa using (tendsto_const_nhds.sub h1).sub h2
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall fun k ↦
      hpair (t₀ - k) (t₀ + k) (by linarith) (by linarith))
  -- Step 5 & 6: Weighted AM–GM and rescale back by `M ^ 2`.
  set J : ℝ := ∫ t : ℝ, v t ^ p
  set E_v : ℝ := ∫ t : ℝ, (deriv v t ^ 2 + c ^ 2 * v t ^ 2)
  set I₂ : ℝ := roundSphereVolume n / roundSphereVolume (n - 1)
  have hJ_nonneg : 0 ≤ J := integral_nonneg fun t ↦ Real.rpow_nonneg (hv_nonneg t) p
  have hI₂_pos : 0 < I₂ := div_pos (roundSphereVolume_pos n) hS_pos
  have hE_ge : c * I₂ + c ^ 2 * J ≤ E_v := by
    calc c * I₂ + c ^ 2 * J
        = 2 * blissPrimitive n 1 + c ^ 2 * J := by rw [two_mul_blissPrimitive_one hn]
      _ ≤ (∫ t : ℝ, blissWeight n (v t) * |deriv v t|) + c ^ 2 * J := by linarith
      _ = ∫ t : ℝ, (blissWeight n (v t) * |deriv v t| + c ^ 2 * v t ^ p) := by
          rw [integral_add hphi_int (hv_p_int.const_mul (c ^ 2)), integral_const_mul]
      _ ≤ E_v := integral_mono (hphi_int.add (hv_p_int.const_mul (c ^ 2))) hv_energy_int hpointwise
  -- Weighted AM–GM with weights `w₁ = 2 / n` and `w₂ = (n - 2) / n`.
  set w₁ : ℝ := 2 / (n : ℝ)
  set w₂ : ℝ := ((n : ℝ) - 2) / (n : ℝ)
  have hw₁_nn : 0 ≤ w₁ := by positivity
  have hw₂_nn : 0 ≤ w₂ := by simp only [w₂]; exact div_nonneg (by linarith) (by linarith)
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hw_sum : w₁ + w₂ = 1 := by simp only [w₁, w₂]; field_simp [hn0]; ring
  have hamgm : I₂ ^ w₁ * J ^ w₂ ≤ w₁ * I₂ + w₂ * J :=
    Real.geom_mean_le_arith_mean2_weighted hw₁_nn hw₂_nn hI₂_pos.le hJ_nonneg hw_sum
  have hcoeff : c * I₂ + c ^ 2 * J = (c ^ 2 + c) * (w₁ * I₂ + w₂ * J) := by
    simp only [c, w₁, w₂]; field_simp [hn0]; ring
  have ha_mul : conformalCoefficient n * (c ^ 2 + c) = (n : ℝ) * (n - 1) := by
    rw [conformalCoefficient_def]; simp only [c]
    have : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring
  have hnorm_ineq : sphereYamabeConstant n * (roundSphereVolume (n - 1) * J) ^ (2 / p) ≤
      conformalCoefficient n * roundSphereVolume (n - 1) * E_v := by
    have h2p : 2 / p = w₂ := two_div_criticalExponent n
    rw [h2p, sphereYamabeConstant_def, Real.mul_rpow hS_pos.le hJ_nonneg]
    have hS_split : roundSphereVolume (n - 1) ^ w₁ * roundSphereVolume (n - 1) ^ w₂ =
        roundSphereVolume (n - 1) := by
      rw [← Real.rpow_add hS_pos, hw_sum, Real.rpow_one]
    have hI₂_rpow : roundSphereVolume n ^ w₁ = roundSphereVolume (n - 1) ^ w₁ * I₂ ^ w₁ := by
      rw [← Real.mul_rpow hS_pos.le hI₂_pos.le, show roundSphereVolume (n - 1) * I₂ =
        roundSphereVolume n by simp only [I₂]; exact mul_div_cancel₀ _ hS_pos.ne']
    calc (n : ℝ) * (n - 1) * roundSphereVolume n ^ (2 / (n : ℝ)) *
          (roundSphereVolume (n - 1) ^ w₂ * J ^ w₂)
        = (n : ℝ) * (n - 1) * (roundSphereVolume (n - 1) ^ w₁ * roundSphereVolume (n - 1) ^ w₂) *
          (I₂ ^ w₁ * J ^ w₂) := by rw [← show w₁ = 2 / (n : ℝ) from rfl, hI₂_rpow]; ring
      _ = conformalCoefficient n * roundSphereVolume (n - 1) *
          ((c ^ 2 + c) * (I₂ ^ w₁ * J ^ w₂)) := by rw [hS_split, ← ha_mul]; ring
      _ ≤ conformalCoefficient n * roundSphereVolume (n - 1) *
          ((c ^ 2 + c) * (w₁ * I₂ + w₂ * J)) := by gcongr
      _ = conformalCoefficient n * roundSphereVolume (n - 1) * (c * I₂ + c ^ 2 * J) := by
          rw [← hcoeff]
      _ ≤ conformalCoefficient n * roundSphereVolume (n - 1) * E_v := by gcongr
  -- Rescale back by `M ^ 2 > 0`.
  have hJ_scale : ∫ r in Ioi (0 : ℝ), w r ^ p * r ^ (n - 1) = M ^ p * J := by
    rw [hJ_change, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [v, Real.mul_rpow (inv_nonneg.mpr hM_pos.le) (hv₀_nonneg t), ← mul_assoc,
      ← Real.mul_rpow hM_pos.le (inv_nonneg.mpr hM_pos.le), mul_inv_cancel₀ hM_pos.ne',
      Real.one_rpow, one_mul]
  have hE_scale : ∫ r in Ioi (0 : ℝ), deriv w r ^ 2 * r ^ (n - 1) = M ^ 2 * E_v := by
    rw [hE_change, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [v, hv_deriv]
    field_simp [hM_pos.ne']
  rw [hJ_scale, hE_scale]
  have hM_rpow : (roundSphereVolume (n - 1) * (M ^ p * J)) ^ (2 / p) =
      M ^ 2 * (roundSphereVolume (n - 1) * J) ^ (2 / p) := by
    rw [show roundSphereVolume (n - 1) * (M ^ p * J) = M ^ p * (roundSphereVolume (n - 1) * J) by
        ring,
      Real.mul_rpow (Real.rpow_nonneg hM_pos.le p) (mul_nonneg hS_pos.le hJ_nonneg),
      ← Real.rpow_mul hM_pos.le, mul_div_cancel₀ 2 hp.ne', Real.rpow_two]
  rw [hM_rpow]
  calc sphereYamabeConstant n * (M ^ 2 * (roundSphereVolume (n - 1) * J) ^ (2 / p))
      = M ^ 2 * (sphereYamabeConstant n * (roundSphereVolume (n - 1) * J) ^ (2 / p)) := by ring
    _ ≤ M ^ 2 * (conformalCoefficient n * roundSphereVolume (n - 1) * E_v) := by gcongr
    _ = conformalCoefficient n * roundSphereVolume (n - 1) * (M ^ 2 * E_v) := by ring

end TauCeti.Yamabe
