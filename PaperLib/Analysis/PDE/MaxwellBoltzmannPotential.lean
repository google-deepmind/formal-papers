module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Maxwell–Boltzmann Electrostatic Potential, Bae–Choi–Kwon Potentials, and 1D Bogomol'nyi Bounds

This module develops the one-dimensional nonlinear Poisson–Boltzmann and cold-plasma electrostatic
potential calculus centered on the Maxwell–Boltzmann potential density $U(r) = (r - 1) e^r + 1$,
the Bae–Choi–Kwon energy potentials $V_+, V_-, V$ and their global branch inverses $V_\pm^{-1}$,
quantitative small-energy asymptotics for $V_\pm^{-1}(h)$ and $c_+(h) / c_-(h) =
\exp(V_+^{-1}(h)) / \exp(V_-^{-1}(h))$, and the one-dimensional Bogomol'nyi energy-to-$L^\infty$
inequality controlling $\phi$ and $e^\phi$ by
$\mathcal{E}(\phi) = \frac{1}{2}\int_{\mathbb{R}} (\phi')^2 + \int_{\mathbb{R}} U(\phi)$.

## Main declarations

* `TauCeti.PDE.maxwellBoltzmannU`, `TauCeti.PDE.hasDerivAt_maxwellBoltzmannU`,
  `TauCeti.PDE.hasDerivAt_deriv_maxwellBoltzmannU`, `TauCeti.PDE.contDiff_maxwellBoltzmannU`,
  `TauCeti.PDE.strictAntiOn_maxwellBoltzmannU`, `TauCeti.PDE.strictMonoOn_maxwellBoltzmannU`:
  Maxwell–Boltzmann potential density, smoothness, branch monotonicity, limits, and Taylor bounds.
* `TauCeti.PDE.bckPotentialPos`, `TauCeti.PDE.bckPotentialNeg`, `TauCeti.PDE.bckPotential`,
  `TauCeti.PDE.hasDerivAt_bckPotential`, `TauCeti.PDE.bckPotentialPosInv`,
  `TauCeti.PDE.bckPotentialNegInv`: Bae–Choi–Kwon potentials $V_+, V_-, V$ and global inverses.
* `TauCeti.PDE.bckExpPos`, `TauCeti.PDE.bckExpNeg`,
  `TauCeti.PDE.exists_bckExpPos_div_bckExpNeg_sub_one_le_mul_sqrt`,
  `TauCeti.PDE.isBigO_bckExpPos_div_bckExpNeg_sub`: exponential bounds $c_\pm(h)$ and small-energy
  $O(\sqrt{h})$ and $O(h)$ asymptotics.
* `TauCeti.PDE.electrostaticEnergy`, `TauCeti.PDE.two_mul_bckPotential_le_electrostaticEnergy`,
  `TauCeti.PDE.bckPotential_le_electrostaticEnergy`,
  `TauCeti.PDE.exp_phi_bounds_of_electrostaticEnergy`, `TauCeti.PDE.cauchyLorentzPotential`:
  one-dimensional Bogomol'nyi energy-to-$L^\infty$ bounds and smooth Cauchy–Lorentz example.

## References

* Young-Pil Choi, Dong-ha Kim, Dowan Koo, Eitan Tadmor, *Critical thresholds in pressureless
  Euler--Poisson equations with background states*, arXiv:2402.12839 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory Asymptotics
open scoped Real

/-! ### Maxwell–Boltzmann electrostatic potential density -/

section MaxwellBoltzmannPotential

/-- Maxwell–Boltzmann electrostatic potential density $U(r) = (r - 1) e^r + 1$. -/
def maxwellBoltzmannU (r : ℝ) : ℝ := (r - 1) * Real.exp r + 1

@[grind =] theorem maxwellBoltzmannU_apply (r : ℝ) :
    maxwellBoltzmannU r = (r - 1) * Real.exp r + 1 := by rfl

@[simp, grind =] theorem maxwellBoltzmannU_zero : maxwellBoltzmannU 0 = 0 := by
  simp [maxwellBoltzmannU_apply]

@[simp, grind =] theorem maxwellBoltzmannU_one : maxwellBoltzmannU 1 = 1 := by
  simp [maxwellBoltzmannU_apply]

/-- Strict positivity $U(1) > 0$. -/
theorem maxwellBoltzmannU_one_pos : 0 < maxwellBoltzmannU 1 := by simp

/-- First derivative $U'(r) = r e^r$ of `TauCeti.PDE.maxwellBoltzmannU`. -/
theorem hasDerivAt_maxwellBoltzmannU (r : ℝ) :
    HasDerivAt maxwellBoltzmannU (r * Real.exp r) r :=
  ((((hasDerivAt_id r).sub_const 1).mul (Real.hasDerivAt_exp r)).add_const 1).congr_deriv
    (by simp only [id_eq]; ring)

@[simp] theorem deriv_maxwellBoltzmannU (r : ℝ) : deriv maxwellBoltzmannU r = r * Real.exp r :=
  (hasDerivAt_maxwellBoltzmannU r).deriv

/-- Second derivative $U''(r) = (r + 1) e^r$ of `TauCeti.PDE.maxwellBoltzmannU`. -/
theorem hasDerivAt_deriv_maxwellBoltzmannU (r : ℝ) :
    HasDerivAt (deriv maxwellBoltzmannU) ((r + 1) * Real.exp r) r := by
  rw [show deriv maxwellBoltzmannU = fun x ↦ x * Real.exp x from funext deriv_maxwellBoltzmannU]
  exact ((hasDerivAt_id' r).mul (Real.hasDerivAt_exp r)).congr_deriv (by ring)

/-- `TauCeti.PDE.maxwellBoltzmannU` is $C^n$ smooth on $\mathbb{R}$ for every $n$. -/
theorem contDiff_maxwellBoltzmannU {n : WithTop ℕ∞} : ContDiff ℝ n maxwellBoltzmannU :=
  ((contDiff_id.sub contDiff_const).mul Real.contDiff_exp).add contDiff_const

/-- Continuity of `TauCeti.PDE.maxwellBoltzmannU`. -/
theorem continuous_maxwellBoltzmannU : Continuous maxwellBoltzmannU :=
  (contDiff_maxwellBoltzmannU (n := 0)).continuous

/-- Differentiability of `TauCeti.PDE.maxwellBoltzmannU`. -/
theorem differentiable_maxwellBoltzmannU : Differentiable ℝ maxwellBoltzmannU :=
  fun r ↦ (hasDerivAt_maxwellBoltzmannU r).differentiableAt

/-- `TauCeti.PDE.maxwellBoltzmannU` is strictly decreasing on $(-\infty, 0]$. -/
theorem strictAntiOn_maxwellBoltzmannU : StrictAntiOn maxwellBoltzmannU (Iic 0) :=
  strictAntiOn_of_deriv_neg (convex_Iic 0) continuous_maxwellBoltzmannU.continuousOn fun r hr ↦ by
    rw [interior_Iic] at hr; rw [deriv_maxwellBoltzmannU]
    exact mul_neg_of_neg_of_pos hr (Real.exp_pos r)

/-- `TauCeti.PDE.maxwellBoltzmannU` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_maxwellBoltzmannU : StrictMonoOn maxwellBoltzmannU (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_maxwellBoltzmannU.continuousOn fun r hr ↦ by
    rw [interior_Ici] at hr; rw [deriv_maxwellBoltzmannU]; exact mul_pos hr (Real.exp_pos r)

/-- For every nonzero $r \in \mathbb{R}$, $U(r) > 0$. -/
theorem maxwellBoltzmannU_pos_of_ne_zero {r : ℝ} (hr : r ≠ 0) : 0 < maxwellBoltzmannU r := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · simpa using strictAntiOn_maxwellBoltzmannU (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt
  · exact absurd rfl hr
  · simpa using strictMonoOn_maxwellBoltzmannU (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- Global nonnegativity $U(r) \ge 0$ for all $r \in \mathbb{R}$. -/
theorem maxwellBoltzmannU_nonneg (r : ℝ) : 0 ≤ maxwellBoltzmannU r :=
  if hr : r = 0 then by simp [hr] else (maxwellBoltzmannU_pos_of_ne_zero hr).le

@[simp] theorem maxwellBoltzmannU_eq_zero_iff {r : ℝ} : maxwellBoltzmannU r = 0 ↔ r = 0 :=
  ⟨fun h ↦ by_contra fun hr ↦ (maxwellBoltzmannU_pos_of_ne_zero hr).ne' h,
    fun h ↦ h ▸ maxwellBoltzmannU_zero⟩

/-- As $r \to +\infty$, $U(r) \to +\infty$. -/
theorem tendsto_maxwellBoltzmannU_atTop : Tendsto maxwellBoltzmannU atTop atTop :=
  ((tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_atTop₀
    Real.tendsto_exp_atTop).atTop_add tendsto_const_nhds

/-- As $r \to -\infty$, $U(r) \to 1$. -/
theorem tendsto_maxwellBoltzmannU_atBot : Tendsto maxwellBoltzmannU atBot (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have htop : Tendsto (fun t : ℝ ↦ -(t * Real.exp (-t)) - Real.exp (-t) + 1) atTop (𝓝 1) := by
    simpa using (h1.neg.sub Real.tendsto_exp_neg_atTop_nhds_zero).add (tendsto_const_nhds (x := 1))
  exact (htop.comp tendsto_neg_atBot_atTop).congr fun r ↦ by simp [maxwellBoltzmannU_apply]; ring

private lemma monotone_maxwellBoltzmannU_sub_sq_div_two :
    Monotone (fun r ↦ maxwellBoltzmannU r - r ^ 2 / 2) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun x ↦ maxwellBoltzmannU x - x ^ 2 / 2)
      (r * (Real.exp r - 1)) r := fun r ↦
    ((hasDerivAt_maxwellBoltzmannU r).sub
      (by simpa using ((hasDerivAt_id' r).pow 2).div_const 2)).congr_deriv (by ring)
  refine monotone_of_deriv_nonneg (fun r ↦ (hd r).differentiableAt) fun r ↦ ?_
  rw [(hd r).deriv]; rcases le_or_gt 0 r with hr | hr
  · exact mul_nonneg hr (sub_nonneg.mpr (Real.one_le_exp hr))
  · exact mul_nonneg_of_nonpos_of_nonpos hr.le (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hr.le))

private lemma monotone_sq_div_two_mul_exp_sub_maxwellBoltzmannU :
    Monotone (fun r ↦ r ^ 2 / 2 * Real.exp r - maxwellBoltzmannU r) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun x ↦ x ^ 2 / 2 * Real.exp x - maxwellBoltzmannU x)
      (r ^ 2 / 2 * Real.exp r) r := fun r ↦
    (((by simpa using ((hasDerivAt_id' r).pow 2).div_const 2 :
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r).mul (Real.hasDerivAt_exp r)).sub
      (hasDerivAt_maxwellBoltzmannU r)).congr_deriv (by ring)
  refine monotone_of_deriv_nonneg (fun r ↦ (hd r).differentiableAt) fun r ↦ ?_
  rw [(hd r).deriv]; positivity

/-- Lower quadratic comparison bound $r^2 / 2 \le U(r)$ for $r \ge 0$. -/
theorem sq_div_two_le_maxwellBoltzmannU {r : ℝ} (hr : 0 ≤ r) : r ^ 2 / 2 ≤ maxwellBoltzmannU r := by
  have h := monotone_maxwellBoltzmannU_sub_sq_div_two hr
  dsimp only at h; rw [maxwellBoltzmannU_zero] at h; norm_num at h; linarith

/-- Upper quadratic-exponential comparison bound $U(r) \le (r^2 / 2) e^r$ for $r \ge 0$. -/
theorem maxwellBoltzmannU_le_sq_div_two_mul_exp {r : ℝ} (hr : 0 ≤ r) :
    maxwellBoltzmannU r ≤ r ^ 2 / 2 * Real.exp r := by
  have h := monotone_sq_div_two_mul_exp_sub_maxwellBoltzmannU hr
  dsimp only at h; rw [maxwellBoltzmannU_zero] at h; norm_num at h; linarith

/-- Lower quadratic-exponential comparison bound $(r^2 / 2) e^r \le U(r)$ for $r \le 0$. -/
theorem sq_div_two_mul_exp_le_maxwellBoltzmannU {r : ℝ} (hr : r ≤ 0) :
    r ^ 2 / 2 * Real.exp r ≤ maxwellBoltzmannU r := by
  have h := monotone_sq_div_two_mul_exp_sub_maxwellBoltzmannU hr
  dsimp only at h; rw [maxwellBoltzmannU_zero] at h; norm_num at h; linarith

/-- Upper quadratic comparison bound $U(r) \le r^2 / 2$ for $r \le 0$. -/
theorem maxwellBoltzmannU_le_sq_div_two {r : ℝ} (hr : r ≤ 0) : maxwellBoltzmannU r ≤ r ^ 2 / 2 := by
  have h := monotone_maxwellBoltzmannU_sub_sq_div_two hr
  dsimp only at h; rw [maxwellBoltzmannU_zero] at h; norm_num at h; linarith

end MaxwellBoltzmannPotential

/-! ### Bae–Choi–Kwon energy potentials and global branch inverses -/

section BaeChoiKwonPotentials

/-- Positive-branch Bae–Choi–Kwon energy potential $V_+(z) = \int_0^z \sqrt{2 U(r)}\,dr$. -/
def bckPotentialPos (z : ℝ) : ℝ := ∫ r in (0 : ℝ)..z, √(2 * maxwellBoltzmannU r)

@[grind =] theorem bckPotentialPos_apply (z : ℝ) :
    bckPotentialPos z = ∫ r in (0 : ℝ)..z, √(2 * maxwellBoltzmannU r) := by rfl

/-- Negative-branch Bae–Choi–Kwon energy potential $V_-(z) = \int_z^0 \sqrt{2 U(r)}\,dr$. -/
def bckPotentialNeg (z : ℝ) : ℝ := ∫ r in z..(0 : ℝ), √(2 * maxwellBoltzmannU r)

@[grind =] theorem bckPotentialNeg_apply (z : ℝ) :
    bckPotentialNeg z = ∫ r in z..(0 : ℝ), √(2 * maxwellBoltzmannU r) := by rfl

/-- Combined Bae–Choi–Kwon energy potential $V(z)$, equal to $V_+(z)$ on $[0, \infty)$ and
$V_-(z)$ on $(-\infty, 0)$. -/
def bckPotential (z : ℝ) : ℝ := if 0 ≤ z then bckPotentialPos z else bckPotentialNeg z

@[grind =] theorem bckPotential_apply (z : ℝ) :
    bckPotential z = if 0 ≤ z then bckPotentialPos z else bckPotentialNeg z := by rfl

@[simp, grind =] theorem bckPotentialPos_zero : bckPotentialPos 0 = 0 := by
  simp [bckPotentialPos_apply]

@[simp, grind =] theorem bckPotentialNeg_zero : bckPotentialNeg 0 = 0 := by
  simp [bckPotentialNeg_apply]

@[simp, grind =] theorem bckPotential_zero : bckPotential 0 = 0 := by simp [bckPotential_apply]

/-- Reversed-orientation identity $V_-(z) = -V_+(z)$ for all $z \in \mathbb{R}$. -/
theorem bckPotentialNeg_eq_neg_bckPotentialPos (z : ℝ) :
    bckPotentialNeg z = -bckPotentialPos z := by
  rw [bckPotentialNeg_apply, bckPotentialPos_apply, intervalIntegral.integral_symm]

/-- For $z \ge 0$, $V(z) = V_+(z)$. -/
theorem bckPotential_of_nonneg {z : ℝ} (hz : 0 ≤ z) : bckPotential z = bckPotentialPos z := by
  simp [bckPotential_apply, hz]

/-- For $z \le 0$, $V(z) = V_-(z)$. -/
theorem bckPotential_of_nonpos {z : ℝ} (hz : z ≤ 0) : bckPotential z = bckPotentialNeg z := by
  rcases eq_or_lt_of_le hz with rfl | hlt; · simp
  simp [bckPotential_apply, not_le.mpr hlt]

/-- Nonnegativity $V_+(z) \ge 0$ for $z \ge 0$. -/
theorem bckPotentialPos_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ bckPotentialPos z := by
  rw [bckPotentialPos_apply]; exact intervalIntegral.integral_nonneg hz fun _ _ ↦ Real.sqrt_nonneg _

/-- Nonnegativity $V_-(z) \ge 0$ for $z \le 0$. -/
theorem bckPotentialNeg_nonneg {z : ℝ} (hz : z ≤ 0) : 0 ≤ bckPotentialNeg z := by
  rw [bckPotentialNeg_apply]; exact intervalIntegral.integral_nonneg hz fun _ _ ↦ Real.sqrt_nonneg _

/-- Global nonnegativity $V(z) \ge 0$ for all $z \in \mathbb{R}$. -/
theorem bckPotential_nonneg (z : ℝ) : 0 ≤ bckPotential z :=
  if hz : 0 ≤ z then (bckPotential_of_nonneg hz).symm ▸ bckPotentialPos_nonneg hz
  else (bckPotential_of_nonpos (le_of_not_ge hz)).symm ▸ bckPotentialNeg_nonneg (le_of_not_ge hz)

/-- Global modulus identity $V(z) = |V_+(z)|$ for all $z \in \mathbb{R}$. -/
theorem bckPotential_eq_abs_bckPotentialPos (z : ℝ) : bckPotential z = |bckPotentialPos z| := by
  by_cases hz : 0 ≤ z
  · rw [bckPotential_of_nonneg hz, abs_of_nonneg (bckPotentialPos_nonneg hz)]
  · have hle : z ≤ 0 := le_of_not_ge hz
    rw [bckPotential_of_nonpos hle, bckPotentialNeg_eq_neg_bckPotentialPos,
      abs_of_nonpos (by linarith [bckPotentialNeg_nonneg hle,
        bckPotentialNeg_eq_neg_bckPotentialPos z])]

private lemma continuous_sqrt_two_mul_maxwellBoltzmannU :
    Continuous (fun r ↦ √(2 * maxwellBoltzmannU r)) :=
  (continuous_const.mul continuous_maxwellBoltzmannU).sqrt

/-- Derivative $V_+'(z) = \sqrt{2 U(z)}$ for every $z \in \mathbb{R}$. -/
theorem hasDerivAt_bckPotentialPos (z : ℝ) :
    HasDerivAt bckPotentialPos √(2 * maxwellBoltzmannU z) z := by
  rw [show bckPotentialPos = fun x ↦ ∫ r in (0 : ℝ)..x, √(2 * maxwellBoltzmannU r) from
    funext bckPotentialPos_apply]
  exact (continuous_sqrt_two_mul_maxwellBoltzmannU.integral_hasStrictDerivAt 0 z).hasDerivAt

/-- Derivative $V_-'(z) = -\sqrt{2 U(z)}$ for every $z \in \mathbb{R}$. -/
theorem hasDerivAt_bckPotentialNeg (z : ℝ) :
    HasDerivAt bckPotentialNeg (-√(2 * maxwellBoltzmannU z)) z := by
  rw [show bckPotentialNeg = fun x ↦ -bckPotentialPos x from
    funext bckPotentialNeg_eq_neg_bckPotentialPos]
  exact (hasDerivAt_bckPotentialPos z).neg

/-- Continuity of `TauCeti.PDE.bckPotentialPos`. -/
theorem continuous_bckPotentialPos : Continuous bckPotentialPos :=
  Differentiable.continuous fun z ↦ (hasDerivAt_bckPotentialPos z).differentiableAt

/-- Continuity of `TauCeti.PDE.bckPotentialNeg`. -/
theorem continuous_bckPotentialNeg : Continuous bckPotentialNeg :=
  Differentiable.continuous fun z ↦ (hasDerivAt_bckPotentialNeg z).differentiableAt

/-- Continuity of `TauCeti.PDE.bckPotential`. -/
theorem continuous_bckPotential : Continuous bckPotential :=
  (funext bckPotential_eq_abs_bckPotentialPos) ▸ continuous_bckPotentialPos.abs

/-- Everywhere differentiability of `TauCeti.PDE.bckPotential`, with derivative $\sqrt{2 U(z)}$ for
$z \ge 0$ and $-\sqrt{2 U(z)}$ for $z < 0$. -/
theorem hasDerivAt_bckPotential (z : ℝ) :
    HasDerivAt bckPotential
      (if 0 ≤ z then √(2 * maxwellBoltzmannU z) else -√(2 * maxwellBoltzmannU z)) z := by
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · simp only [not_le.mpr hlt, ↓reduceIte]
    exact (hasDerivAt_bckPotentialNeg z).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦ bckPotential_of_nonpos hx.le)
  · simp only [le_refl, ↓reduceIte, maxwellBoltzmannU_zero, mul_zero, Real.sqrt_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have h0 := (hasDerivAt_bckPotentialPos 0).tendsto_slope
    simp only [maxwellBoltzmannU_zero, mul_zero, Real.sqrt_zero] at h0
    rw [tendsto_zero_iff_norm_tendsto_zero] at h0 ⊢
    exact h0.congr fun x ↦ by simp [slope_def_field, bckPotential_eq_abs_bckPotentialPos]
  · simp only [hgt.le, ↓reduceIte]
    exact (hasDerivAt_bckPotentialPos z).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun _ hx ↦ bckPotential_of_nonneg hx.le)

/-- `TauCeti.PDE.bckPotentialPos` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_bckPotentialPos : StrictMonoOn bckPotentialPos (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_bckPotentialPos.continuousOn fun z hz ↦ by
    rw [interior_Ici] at hz; rw [(hasDerivAt_bckPotentialPos z).deriv]
    exact Real.sqrt_pos.mpr (mul_pos two_pos (maxwellBoltzmannU_pos_of_ne_zero hz.ne'))

/-- `TauCeti.PDE.bckPotentialNeg` is strictly decreasing on $(-\infty, 0]$. -/
theorem strictAntiOn_bckPotentialNeg : StrictAntiOn bckPotentialNeg (Iic 0) :=
  strictAntiOn_of_deriv_neg (convex_Iic 0) continuous_bckPotentialNeg.continuousOn fun z hz ↦ by
    rw [interior_Iic] at hz; rw [(hasDerivAt_bckPotentialNeg z).deriv]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr
      (mul_pos two_pos (maxwellBoltzmannU_pos_of_ne_zero hz.ne)))

/-- Lower quadratic bound $z^2 / 2 \le V_+(z)$ for $z \ge 0$. -/
theorem sq_div_two_le_bckPotentialPos {z : ℝ} (hz : 0 ≤ z) : z ^ 2 / 2 ≤ bckPotentialPos z := by
  rw [bckPotentialPos_apply, show z ^ 2 / 2 = ∫ r in (0 : ℝ)..z, r by rw [integral_id]; ring]
  refine intervalIntegral.integral_mono_on hz (continuous_id.intervalIntegrable 0 z)
    (continuous_sqrt_two_mul_maxwellBoltzmannU.intervalIntegrable 0 z) fun r hr ↦ ?_
  exact (Real.sqrt_sq hr.1).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [sq_div_two_le_maxwellBoltzmannU hr.1]))

private lemma sqrt_exp_eq_exp_div_two (r : ℝ) : √(Real.exp r) = Real.exp (r / 2) := by
  rw [← Real.sqrt_sq (Real.exp_pos (r / 2)).le, ← Real.exp_natCast_mul]; ring_nf

/-- Upper quadratic-exponential bound $V_+(z) \le (z^2 / 2) e^{z / 2}$ for $z \ge 0$. -/
theorem bckPotentialPos_le_sq_div_two_mul_exp {z : ℝ} (hz : 0 ≤ z) :
    bckPotentialPos z ≤ z ^ 2 / 2 * Real.exp (z / 2) := by
  rw [bckPotentialPos_apply, show z ^ 2 / 2 * Real.exp (z / 2) =
    ∫ r in (0 : ℝ)..z, r * Real.exp (z / 2) by
      rw [intervalIntegral.integral_mul_const, integral_id]; ring]
  refine intervalIntegral.integral_mono_on hz
    (continuous_sqrt_two_mul_maxwellBoltzmannU.intervalIntegrable 0 z)
    ((continuous_id.mul continuous_const).intervalIntegrable 0 z) fun r hr ↦ ?_
  calc √(2 * maxwellBoltzmannU r)
      ≤ √(r ^ 2 * Real.exp r) :=
        Real.sqrt_le_sqrt (by linarith [maxwellBoltzmannU_le_sq_div_two_mul_exp hr.1])
    _ = r * Real.exp (r / 2) := by
        rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.1, sqrt_exp_eq_exp_div_two]
    _ ≤ r * Real.exp (z / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hr.2])) hr.1

/-- Lower quadratic-exponential bound $(z^2 / 2) e^{z / 2} \le V_-(z)$ for $z \le 0$. -/
theorem sq_div_two_mul_exp_le_bckPotentialNeg {z : ℝ} (hz : z ≤ 0) :
    z ^ 2 / 2 * Real.exp (z / 2) ≤ bckPotentialNeg z := by
  rw [bckPotentialNeg_apply, show z ^ 2 / 2 * Real.exp (z / 2) =
    ∫ r in z..(0 : ℝ), (-r) * Real.exp (z / 2) by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, integral_id]; ring]
  refine intervalIntegral.integral_mono_on hz
    ((continuous_id.neg.mul continuous_const).intervalIntegrable z 0)
    (continuous_sqrt_two_mul_maxwellBoltzmannU.intervalIntegrable z 0) fun r hr ↦ ?_
  have hnr : 0 ≤ -r := neg_nonneg.mpr hr.2
  calc (-r) * Real.exp (z / 2)
      ≤ (-r) * Real.exp (r / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hr.1])) hnr
    _ = √(r ^ 2 * Real.exp r) := by
        rw [← Real.sqrt_sq hnr, ← sqrt_exp_eq_exp_div_two, ← Real.sqrt_mul (sq_nonneg (-r)), neg_sq]
    _ ≤ √(2 * maxwellBoltzmannU r) :=
        Real.sqrt_le_sqrt (by linarith [sq_div_two_mul_exp_le_maxwellBoltzmannU hr.2])

/-- Upper quadratic bound $V_-(z) \le z^2 / 2$ for $z \le 0$. -/
theorem bckPotentialNeg_le_sq_div_two {z : ℝ} (hz : z ≤ 0) : bckPotentialNeg z ≤ z ^ 2 / 2 := by
  rw [bckPotentialNeg_apply, show z ^ 2 / 2 = ∫ r in z..(0 : ℝ), (-r) by
    rw [intervalIntegral.integral_neg, integral_id]; ring]
  refine intervalIntegral.integral_mono_on hz
    (continuous_sqrt_two_mul_maxwellBoltzmannU.intervalIntegrable z 0)
    (continuous_id.neg.intervalIntegrable z 0) fun r hr ↦ ?_
  exact (Real.sqrt_le_sqrt
    (by rw [neg_sq]; linarith [maxwellBoltzmannU_le_sq_div_two hr.2])).trans_eq
    (Real.sqrt_sq (neg_nonneg.mpr hr.2))

/-- As $z \to +\infty$, $V_+(z) \to +\infty$. -/
theorem tendsto_bckPotentialPos_atTop : Tendsto bckPotentialPos atTop atTop :=
  tendsto_atTop_mono' atTop
    (Eventually.mono (Ici_mem_atTop 0) fun _ ↦ sq_div_two_le_bckPotentialPos)
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const two_pos)

/-- As $z \to -\infty$, $V_-(z) \to +\infty$. -/
theorem tendsto_bckPotentialNeg_atBot : Tendsto bckPotentialNeg atBot atTop := by
  let c : ℝ := √(2 * maxwellBoltzmannU (-1))
  have hc : 0 < c :=
    Real.sqrt_pos.mpr (mul_pos two_pos (maxwellBoltzmannU_pos_of_ne_zero (by norm_num)))
  refine tendsto_atTop_mono' atBot (Eventually.mono (Iic_mem_atBot (-1)) fun z (hz : z ≤ -1) ↦ ?_)
    (((tendsto_const_nhds (x := (-1 : ℝ))).add_atTop tendsto_neg_atBot_atTop).atTop_mul_const hc)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (continuous_sqrt_two_mul_maxwellBoltzmannU.intervalIntegrable (μ := volume) z (-1))
    (continuous_sqrt_two_mul_maxwellBoltzmannU.intervalIntegrable (μ := volume) (-1) 0)).symm
  have hright : 0 ≤ ∫ r in (-1 : ℝ)..(0 : ℝ), √(2 * maxwellBoltzmannU r) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.sqrt_nonneg _
  have hleft : (-1 - z) * c ≤ ∫ r in z..(-1 : ℝ), √(2 * maxwellBoltzmannU r) := by
    rw [show (-1 - z) * c = ∫ _ in z..(-1 : ℝ), c by simp [smul_eq_mul]]
    refine intervalIntegral.integral_mono_on hz intervalIntegrable_const
      (continuous_sqrt_two_mul_maxwellBoltzmannU.intervalIntegrable z (-1)) fun r hr ↦
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    rcases eq_or_lt_of_le hr.2 with rfl | hlt; · exact le_rfl
    exact (strictAntiOn_maxwellBoltzmannU
      (mem_Iic.mpr (hr.2.trans (by norm_num))) (mem_Iic.mpr (by norm_num)) hlt).le
  rw [bckPotentialNeg_apply]; linarith

private lemma exists_bckPotentialPos_eq {h : ℝ} (hh : 0 ≤ h) : ∃ z ≥ 0, bckPotentialPos z = h := by
  have h_end : h ≤ bckPotentialPos √(2 * h) := by
    have hsq : √(2 * h) ^ 2 / 2 = h := by rw [Real.sq_sqrt (by positivity)]; ring
    linarith [sq_div_two_le_bckPotentialPos (Real.sqrt_nonneg (2 * h))]
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc (Real.sqrt_nonneg (2 * h))
    continuous_bckPotentialPos.continuousOn ⟨by simpa using hh, h_end⟩
  exact ⟨z, hz_mem.1, hz_eq⟩

private lemma exists_bckPotentialNeg_eq {h : ℝ} (hh : 0 ≤ h) : ∃ z ≤ 0, bckPotentialNeg z = h := by
  obtain ⟨z₀, hz₀⟩ := ((tendsto_bckPotentialNeg_atBot.eventually_ge_atTop h).and
    (Iic_mem_atBot 0)).exists
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' hz₀.2
    continuous_bckPotentialNeg.continuousOn ⟨by simpa using hh, hz₀.1⟩
  exact ⟨z, hz_mem.2, hz_eq⟩

/-- Global inverse $V_+^{-1}(h)$ of $V_+$ on $[0, \infty)$, extended by $0$ for $h < 0$. -/
def bckPotentialPosInv (h : ℝ) : ℝ :=
  if hh : 0 ≤ h then Classical.choose (exists_bckPotentialPos_eq hh) else 0

/-- Global inverse $V_-^{-1}(h)$ of $V_-$ on $[0, \infty)$, extended by $0$ for $h < 0$. -/
def bckPotentialNegInv (h : ℝ) : ℝ :=
  if hh : 0 ≤ h then Classical.choose (exists_bckPotentialNeg_eq hh) else 0

/-- Nonnegativity $0 \le V_+^{-1}(h)$ for all $h \in \mathbb{R}$. -/
theorem bckPotentialPosInv_nonneg (h : ℝ) : 0 ≤ bckPotentialPosInv h := by
  rw [bckPotentialPosInv]; split_ifs with hh
  · exact (Classical.choose_spec (exists_bckPotentialPos_eq hh)).1
  · exact le_rfl

/-- Right-inverse identity $V_+(V_+^{-1}(h)) = h$ for $h \ge 0$. -/
theorem bckPotentialPos_bckPotentialPosInv {h : ℝ} (hh : 0 ≤ h) :
    bckPotentialPos (bckPotentialPosInv h) = h := by
  simp only [bckPotentialPosInv, hh, ↓reduceDIte]
  exact (Classical.choose_spec (exists_bckPotentialPos_eq hh)).2

/-- Left-inverse identity $V_+^{-1}(V_+(z)) = z$ for $z \ge 0$. -/
theorem bckPotentialPosInv_bckPotentialPos {z : ℝ} (hz : 0 ≤ z) :
    bckPotentialPosInv (bckPotentialPos z) = z :=
  strictMonoOn_bckPotentialPos.injOn (bckPotentialPosInv_nonneg _) hz
    (bckPotentialPos_bckPotentialPosInv (bckPotentialPos_nonneg hz))

@[simp, grind =] theorem bckPotentialPosInv_zero : bckPotentialPosInv 0 = 0 := by
  simpa using bckPotentialPosInv_bckPotentialPos (z := 0) le_rfl

/-- For $h \le 0$, $V_+^{-1}(h) = 0$. -/
theorem bckPotentialPosInv_of_nonpos {h : ℝ} (hh : h ≤ 0) : bckPotentialPosInv h = 0 := by
  rcases eq_or_lt_of_le hh with rfl | hlt; · exact bckPotentialPosInv_zero
  simp [bckPotentialPosInv, not_le.mpr hlt]

/-- `TauCeti.PDE.bckPotentialPosInv` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_bckPotentialPosInv : StrictMonoOn bckPotentialPosInv (Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt; by_contra! hle
  have hm := strictMonoOn_bckPotentialPos.monotoneOn
    (bckPotentialPosInv_nonneg h₂) (bckPotentialPosInv_nonneg h₁) hle
  rw [bckPotentialPos_bckPotentialPosInv hh₂, bckPotentialPos_bckPotentialPosInv hh₁] at hm
  exact not_lt_of_ge hm hlt

/-- Nonpositivity $V_-^{-1}(h) \le 0$ for all $h \in \mathbb{R}$. -/
theorem bckPotentialNegInv_nonpos (h : ℝ) : bckPotentialNegInv h ≤ 0 := by
  rw [bckPotentialNegInv]; split_ifs with hh
  · exact (Classical.choose_spec (exists_bckPotentialNeg_eq hh)).1
  · exact le_rfl

/-- Right-inverse identity $V_-(V_-^{-1}(h)) = h$ for $h \ge 0$. -/
theorem bckPotentialNeg_bckPotentialNegInv {h : ℝ} (hh : 0 ≤ h) :
    bckPotentialNeg (bckPotentialNegInv h) = h := by
  simp only [bckPotentialNegInv, hh, ↓reduceDIte]
  exact (Classical.choose_spec (exists_bckPotentialNeg_eq hh)).2

/-- Left-inverse identity $V_-^{-1}(V_-(z)) = z$ for $z \le 0$. -/
theorem bckPotentialNegInv_bckPotentialNeg {z : ℝ} (hz : z ≤ 0) :
    bckPotentialNegInv (bckPotentialNeg z) = z :=
  strictAntiOn_bckPotentialNeg.injOn (bckPotentialNegInv_nonpos _) hz
    (bckPotentialNeg_bckPotentialNegInv (bckPotentialNeg_nonneg hz))

@[simp, grind =] theorem bckPotentialNegInv_zero : bckPotentialNegInv 0 = 0 := by
  simpa using bckPotentialNegInv_bckPotentialNeg (z := 0) le_rfl

/-- For $h \le 0$, $V_-^{-1}(h) = 0$. -/
theorem bckPotentialNegInv_of_nonpos {h : ℝ} (hh : h ≤ 0) : bckPotentialNegInv h = 0 := by
  rcases eq_or_lt_of_le hh with rfl | hlt; · exact bckPotentialNegInv_zero
  simp [bckPotentialNegInv, not_le.mpr hlt]

/-- `TauCeti.PDE.bckPotentialNegInv` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_bckPotentialNegInv : StrictAntiOn bckPotentialNegInv (Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt; by_contra! hle
  have ha := strictAntiOn_bckPotentialNeg.antitoneOn
    (bckPotentialNegInv_nonpos h₁) (bckPotentialNegInv_nonpos h₂) hle
  rw [bckPotentialNeg_bckPotentialNegInv hh₂, bckPotentialNeg_bckPotentialNegInv hh₁] at ha
  exact not_lt_of_ge ha hlt

/-- Any $z \in \mathbb{R}$ satisfying $V(z) \le h$ lies in $[V_-^{-1}(h), V_+^{-1}(h)]$. -/
theorem bckPotentialInv_bounds_of_bckPotential_le {z h : ℝ} (hv : bckPotential z ≤ h) :
    bckPotentialNegInv h ≤ z ∧ z ≤ bckPotentialPosInv h := by
  have hh : 0 ≤ h := (bckPotential_nonneg z).trans hv
  refine ⟨?_, ?_⟩
  · rcases le_or_gt z 0 with hz | hz
    · rw [bckPotential_of_nonpos hz] at hv
      simpa [bckPotentialNegInv_bckPotentialNeg hz] using strictAntiOn_bckPotentialNegInv.antitoneOn
        (mem_Ici.mpr (bckPotentialNeg_nonneg hz)) (mem_Ici.mpr hh) hv
    · exact (bckPotentialNegInv_nonpos h).trans hz.le
  · rcases le_or_gt 0 z with hz | hz
    · rw [bckPotential_of_nonneg hz] at hv
      simpa [bckPotentialPosInv_bckPotentialPos hz] using strictMonoOn_bckPotentialPosInv.monotoneOn
        (mem_Ici.mpr (bckPotentialPos_nonneg hz)) (mem_Ici.mpr hh) hv
    · exact hz.le.trans (bckPotentialPosInv_nonneg h)

end BaeChoiKwonPotentials

/-! ### Quantitative small-energy bounds and exponential ratio asymptotics -/

section SmallEnergyAsymptotics

private lemma one_sub_mul_exp_le_one (t : ℝ) : (1 - t) * Real.exp t ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

private lemma exp_le_one_add_two_mul_of_mem_Icc {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by nlinarith [one_sub_mul_exp_le_one t]

private lemma exp_le_one_add_add_two_mul_sq_of_le_half {t : ℝ} (ht₁ : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
  nlinarith [one_sub_mul_exp_le_one t, mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)]

/-- Global upper bound $V_+^{-1}(h) \le \sqrt{2 h}$ for all $h \ge 0$. -/
theorem bckPotentialPosInv_le_sqrt_two_mul {h : ℝ} (hh : 0 ≤ h) :
    bckPotentialPosInv h ≤ √(2 * h) := by
  have hz := bckPotentialPosInv_nonneg h
  have h1 := sq_div_two_le_bckPotentialPos hz
  rw [bckPotentialPos_bckPotentialPosInv hh] at h1
  exact (Real.sqrt_sq hz).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- Global lower bound $\sqrt{2 h} - h / 2 \le V_+^{-1}(h)$ for all $h \ge 0$. -/
theorem sqrt_two_mul_sub_half_le_bckPotentialPosInv {h : ℝ} (hh : 0 ≤ h) :
    √(2 * h) - h / 2 ≤ bckPotentialPosInv h := by
  let z : ℝ := bckPotentialPosInv h
  have hz : 0 ≤ z := bckPotentialPosInv_nonneg h
  have hv : h ≤ z ^ 2 / 2 * Real.exp (z / 2) := by
    simpa [z, bckPotentialPos_bckPotentialPosInv hh] using bckPotentialPos_le_sq_div_two_mul_exp hz
  have hmul : 2 * h * Real.exp (-z / 2) ≤ z ^ 2 := by
    have hc : Real.exp (z / 2) * Real.exp (-z / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [mul_le_mul_of_nonneg_right hv (Real.exp_pos (-z / 2)).le]
  have hsqrt_le : √(2 * h) * Real.exp (-z / 4) ≤ z := by
    have hexp_sq : (√(2 * h) * Real.exp (-z / 4)) ^ 2 = 2 * h * Real.exp (-z / 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]; ring_nf
    rw [← Real.sqrt_sq (show 0 ≤ √(2 * h) * Real.exp (-z / 4) by positivity), hexp_sq]
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq hz)
  have hlin := mul_le_mul_of_nonneg_left
    (show 1 - z / 4 ≤ Real.exp (-z / 4) by linarith [Real.add_one_le_exp (-z / 4)])
    (Real.sqrt_nonneg (2 * h))
  have hquad := mul_le_mul_of_nonneg_left
    (show z / 4 ≤ √(2 * h) / 4 by linarith [bckPotentialPosInv_le_sqrt_two_mul hh])
    (Real.sqrt_nonneg (2 * h))
  linarith [Real.mul_self_sqrt (show 0 ≤ 2 * h by positivity)]

/-- Quantitative $O(h)$ error bound $|V_+^{-1}(h) - \sqrt{2 h}| \le h / 2$ for all $h \ge 0$. -/
theorem abs_bckPotentialPosInv_sub_sqrt_two_mul_le {h : ℝ} (hh : 0 ≤ h) :
    |bckPotentialPosInv h - √(2 * h)| ≤ h / 2 :=
  abs_le.mpr ⟨by linarith [sqrt_two_mul_sub_half_le_bckPotentialPosInv hh],
    by linarith [bckPotentialPosInv_le_sqrt_two_mul hh]⟩

/-- Global upper bound $V_-^{-1}(h) \le -\sqrt{2 h}$ for all $h \ge 0$. -/
theorem bckPotentialNegInv_le_neg_sqrt_two_mul {h : ℝ} (hh : 0 ≤ h) :
    bckPotentialNegInv h ≤ -√(2 * h) := by
  have hz := bckPotentialNegInv_nonpos h
  have h1 := bckPotentialNeg_le_sq_div_two hz
  rw [bckPotentialNeg_bckPotentialNegInv hh] at h1
  linarith [(Real.sqrt_le_sqrt (show 2 * h ≤ (-bckPotentialNegInv h) ^ 2 by
    rw [neg_sq]; linarith)).trans_eq (Real.sqrt_sq (neg_nonneg.mpr hz))]

/-- Quantitative small-energy lower bound $-\sqrt{2 h} - 2 h \le V_-^{-1}(h)$ for
$0 \le h \le 1 / 4$. -/
theorem neg_sqrt_two_mul_sub_two_mul_le_bckPotentialNegInv {h : ℝ}
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1 / 4) : -√(2 * h) - 2 * h ≤ bckPotentialNegInv h := by
  let z : ℝ := bckPotentialNegInv h
  have hz_nonpos : z ≤ 0 := bckPotentialNegInv_nonpos h
  have hv_m1 : 1 / 4 ≤ bckPotentialNeg (-1) := by
    nlinarith [sq_div_two_mul_exp_le_bckPotentialNeg (by norm_num : (-1 : ℝ) ≤ 0),
      Real.add_one_le_exp (-1 / 2)]
  have hz_ge : -1 ≤ z := by
    simpa [z, bckPotentialNegInv_bckPotentialNeg (by norm_num : (-1 : ℝ) ≤ 0)] using
      strictAntiOn_bckPotentialNegInv.antitoneOn
        (mem_Ici.mpr hh₀) (mem_Ici.mpr (hh₀.trans (hh₁.trans hv_m1))) (hh₁.trans hv_m1)
  have hv : z ^ 2 / 2 * Real.exp (z / 2) ≤ h := by
    simpa [z, bckPotentialNeg_bckPotentialNegInv hh₀] using
      sq_div_two_mul_exp_le_bckPotentialNeg hz_nonpos
  have hmul : (-z) ^ 2 ≤ 2 * h * Real.exp (-z / 2) := by
    rw [neg_sq]; have hc : Real.exp (z / 2) * Real.exp (-z / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [mul_le_mul_of_nonneg_right hv (Real.exp_pos (-z / 2)).le]
  have hnz_le_exp : -z ≤ √(2 * h) * Real.exp (-z / 4) := by
    have hexp_sq : (√(2 * h) * Real.exp (-z / 4)) ^ 2 = 2 * h * Real.exp (-z / 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]; ring_nf
    calc -z = √((-z) ^ 2) := (Real.sqrt_sq (neg_nonneg.mpr hz_nonpos)).symm
      _ ≤ √(2 * h * Real.exp (-z / 2)) := Real.sqrt_le_sqrt hmul
      _ = √((√(2 * h) * Real.exp (-z / 4)) ^ 2) := by rw [hexp_sq]
      _ = √(2 * h) * Real.exp (-z / 4) := Real.sqrt_sq (by positivity)
  have hexp_lin : Real.exp (-z / 4) ≤ 1 + (-z) / 2 := by
    linarith [exp_le_one_add_two_mul_of_mem_Icc (t := -z / 4) (by linarith) (by linarith)]
  have hnz_coarse : -z ≤ 2 * √(2 * h) := by
    linarith [mul_le_mul_of_nonneg_left (show Real.exp (-z / 4) ≤ 2 by linarith)
      (Real.sqrt_nonneg (2 * h))]
  have hnz_fine := hnz_le_exp.trans
    (mul_le_mul_of_nonneg_left (show Real.exp (-z / 4) ≤ 1 + √(2 * h) by linarith)
      (Real.sqrt_nonneg (2 * h)))
  rw [mul_add, mul_one, Real.mul_self_sqrt (by positivity)] at hnz_fine; linarith

/-- Quantitative $O(h)$ error bound $|V_-^{-1}(h) - (-\sqrt{2 h})| \le 2 h$ for
$0 \le h \le 1 / 4$. -/
theorem abs_bckPotentialNegInv_add_sqrt_two_mul_le {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1 / 4) :
    |bckPotentialNegInv h - (-√(2 * h))| ≤ 2 * h :=
  abs_le.mpr ⟨by linarith [neg_sqrt_two_mul_sub_two_mul_le_bckPotentialNegInv hh₀ hh₁],
    by linarith [bckPotentialNegInv_le_neg_sqrt_two_mul hh₀]⟩

/-- Upper Maxwell–Boltzmann exponential density bound $c_+(h) = \exp(V_+^{-1}(h))$. -/
def bckExpPos (h : ℝ) : ℝ := Real.exp (bckPotentialPosInv h)

@[grind =] theorem bckExpPos_apply (h : ℝ) : bckExpPos h = Real.exp (bckPotentialPosInv h) := by rfl

/-- Lower Maxwell–Boltzmann exponential density bound $c_-(h) = \exp(V_-^{-1}(h))$. -/
def bckExpNeg (h : ℝ) : ℝ := Real.exp (bckPotentialNegInv h)

@[grind =] theorem bckExpNeg_apply (h : ℝ) : bckExpNeg h = Real.exp (bckPotentialNegInv h) := by rfl

@[simp, grind =] theorem bckExpPos_zero : bckExpPos 0 = 1 := by simp [bckExpPos_apply]

@[simp, grind =] theorem bckExpNeg_zero : bckExpNeg 0 = 1 := by simp [bckExpNeg_apply]

/-- Strict positivity $0 < c_-(h)$ for all $h \in \mathbb{R}$. -/
theorem bckExpNeg_pos (h : ℝ) : 0 < bckExpNeg h := by rw [bckExpNeg_apply]; exact Real.exp_pos _

/-- Strict positivity $0 < c_+(h)$ for all $h \in \mathbb{R}$. -/
theorem bckExpPos_pos (h : ℝ) : 0 < bckExpPos h := by rw [bckExpPos_apply]; exact Real.exp_pos _

/-- Upper bound $c_-(h) \le 1$ for all $h \in \mathbb{R}$. -/
theorem bckExpNeg_le_one (h : ℝ) : bckExpNeg h ≤ 1 := by
  rw [bckExpNeg_apply]; exact Real.exp_le_one_iff.mpr (bckPotentialNegInv_nonpos h)

/-- Lower bound $1 \le c_+(h)$ for all $h \in \mathbb{R}$. -/
theorem one_le_bckExpPos (h : ℝ) : 1 ≤ bckExpPos h := by
  rw [bckExpPos_apply]; exact Real.one_le_exp (bckPotentialPosInv_nonneg h)

/-- Ordering $c_-(h) \le c_+(h)$ for all $h \in \mathbb{R}$. -/
theorem bckExpNeg_le_bckExpPos (h : ℝ) : bckExpNeg h ≤ bckExpPos h :=
  (bckExpNeg_le_one h).trans (one_le_bckExpPos h)

/-- Ratio identity $c_+(h) / c_-(h) = \exp(V_+^{-1}(h) - V_-^{-1}(h))$. -/
theorem bckExpPos_div_bckExpNeg_eq_exp_sub (h : ℝ) :
    bckExpPos h / bckExpNeg h = Real.exp (bckPotentialPosInv h - bckPotentialNegInv h) := by
  rw [bckExpPos_apply, bckExpNeg_apply, Real.exp_sub]

/-- Lower bound $1 \le c_+(h) / c_-(h)$ for all $h \in \mathbb{R}$. -/
theorem one_le_bckExpPos_div_bckExpNeg (h : ℝ) : 1 ≤ bckExpPos h / bckExpNeg h := by
  rw [bckExpPos_div_bckExpNeg_eq_exp_sub]
  exact Real.one_le_exp (by linarith [bckPotentialPosInv_nonneg h, bckPotentialNegInv_nonpos h])

/-- Global lower bound $1 + 2\sqrt{2 h} - h / 2 \le c_+(h) / c_-(h)$ for all $h \ge 0$. -/
theorem one_add_two_sqrt_two_mul_sub_half_le_bckExpRatio {h : ℝ} (hh : 0 ≤ h) :
    1 + 2 * √(2 * h) - h / 2 ≤ bckExpPos h / bckExpNeg h := by
  rw [bckExpPos_div_bckExpNeg_eq_exp_sub]
  linarith [sqrt_two_mul_sub_half_le_bckPotentialPosInv hh,
    bckPotentialNegInv_le_neg_sqrt_two_mul hh,
    Real.add_one_le_exp (bckPotentialPosInv h - bckPotentialNegInv h)]

/-- Quantitative small-energy upper bound
$c_+(h) / c_-(h) \le 1 + 2\sqrt{2 h} + 26 h$ for $0 \le h \le 1 / 50$. -/
theorem bckExpPos_div_bckExpNeg_le_one_add_two_sqrt_two_mul_add {h : ℝ}
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1 / 50) :
    bckExpPos h / bckExpNeg h ≤ 1 + 2 * √(2 * h) + 26 * h := by
  rw [bckExpPos_div_bckExpNeg_eq_exp_sub]
  let Δ : ℝ := bckPotentialPosInv h - bckPotentialNegInv h
  have hΔ₀ : 0 ≤ Δ := by
    dsimp [Δ]; linarith [bckPotentialPosInv_nonneg h, bckPotentialNegInv_nonpos h]
  have hΔ_up : Δ ≤ 2 * √(2 * h) + 2 * h := by
    dsimp [Δ]; linarith [bckPotentialPosInv_le_sqrt_two_mul hh₀,
      neg_sqrt_two_mul_sub_two_mul_le_bckPotentialNegInv hh₀ (by linarith)]
  have hsqrt_le : √(2 * h) ≤ 1 / 5 :=
    (Real.sqrt_le_sqrt (show 2 * h ≤ (1 / 5 : ℝ) ^ 2 by linarith)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hexp := exp_le_one_add_add_two_mul_sq_of_le_half (t := Δ) (by linarith)
  have h2h : 2 * h ≤ 1 / 5 * √(2 * h) := by
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg (2 * h))
    rwa [Real.mul_self_sqrt (by positivity)] at hmul
  have hsq1 := pow_le_pow_left₀ hΔ₀ (show Δ ≤ 12 / 5 * √(2 * h) by linarith) 2
  have hsq2 : (12 / 5 * √(2 * h)) ^ 2 = 288 / 25 * h := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  linarith

/-- Quantitative $O(h)$ error bound
$|c_+(h) / c_-(h) - (1 + 2\sqrt{2 h})| \le 26 h$ for $0 \le h \le 1 / 50$. -/
theorem abs_bckExpPos_div_bckExpNeg_sub_le {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1 / 50) :
    |bckExpPos h / bckExpNeg h - (1 + 2 * √(2 * h))| ≤ 26 * h :=
  abs_le.mpr ⟨by linarith [one_add_two_sqrt_two_mul_sub_half_le_bckExpRatio hh₀],
    by linarith [bckExpPos_div_bckExpNeg_le_one_add_two_sqrt_two_mul_add hh₀ hh₁]⟩

/-- Explicit small-energy square-root bound $c_+(h) / c_-(h) - 1 \le 9\sqrt{h}$ for
$0 \le h \le 1 / 50$. -/
theorem bckExpPos_div_bckExpNeg_sub_one_le_nine_mul_sqrt {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1 / 50) :
    bckExpPos h / bckExpNeg h - 1 ≤ 9 * √h := by
  have hmain := bckExpPos_div_bckExpNeg_le_one_add_two_sqrt_two_mul_add hh₀ hh₁
  have hsqrt2 : √2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have hsqrt_h : √h ≤ 1 / 5 :=
    (Real.sqrt_le_sqrt (show h ≤ (1 / 5 : ℝ) ^ 2 by linarith)).trans_eq (Real.sqrt_sq (by norm_num))
  rw [Real.sqrt_mul two_pos.le] at hmain
  nlinarith [Real.mul_self_sqrt hh₀, Real.sqrt_nonneg h]

/-- Small-energy $O(\sqrt{h})$ excess bound on $c_+(h) / c_-(h) - 1$. -/
theorem exists_bckExpPos_div_bckExpNeg_sub_one_le_mul_sqrt :
    ∃ C > 0, ∃ hStar > 0, ∀ h ∈ Icc 0 hStar, bckExpPos h / bckExpNeg h - 1 ≤ C * √h :=
  ⟨9, by norm_num, 1 / 50, by norm_num, fun _ hh ↦
    bckExpPos_div_bckExpNeg_sub_one_le_nine_mul_sqrt hh.1 hh.2⟩

/-- As $h \to 0^+$, the exponential density ratio $c_+(h) / c_-(h)$ converges to $1$. -/
theorem tendsto_bckExpPos_div_bckExpNeg_nhdsGT_zero :
    Tendsto (fun h ↦ bckExpPos h / bckExpNeg h) (𝓝[>] 0) (𝓝 1) := by
  have hup : Tendsto (fun h : ℝ ↦ 1 + 9 * √h) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun h : ℝ ↦ 1 + 9 * √h) :=
      continuous_const.add (continuous_const.mul Real.continuous_sqrt)
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall one_le_bckExpPos_div_bckExpNeg) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 50)] with h hh
  linarith [bckExpPos_div_bckExpNeg_sub_one_le_nine_mul_sqrt hh.1.le hh.2.le]

/-- Landau asymptotic $V_+^{-1}(h) = \sqrt{2 h} + O(h)$ as $h \to 0^+$. -/
theorem isBigO_bckPotentialPosInv_sub_sqrt :
    (fun h ↦ bckPotentialPosInv h - √(2 * h)) =O[𝓝[>] 0] id := by
  refine IsBigO.of_bound (1 / 2) (Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hh]
  linarith [abs_bckPotentialPosInv_sub_sqrt_two_mul_le hh.le]

/-- Landau asymptotic $V_-^{-1}(h) = -\sqrt{2 h} + O(h)$ as $h \to 0^+$. -/
theorem isBigO_bckPotentialNegInv_add_sqrt :
    (fun h ↦ bckPotentialNegInv h - (-√(2 * h))) =O[𝓝[>] 0] id := by
  refine IsBigO.of_bound 2 (Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))
    fun h hh ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hh.1]
  exact abs_bckPotentialNegInv_add_sqrt_two_mul_le hh.1.le hh.2.le

/-- Landau asymptotic $c_+(h) / c_-(h) = 1 + 2\sqrt{2 h} + O(h)$ as $h \to 0^+$. -/
theorem isBigO_bckExpPos_div_bckExpNeg_sub :
    (fun h ↦ bckExpPos h / bckExpNeg h - (1 + 2 * √(2 * h))) =O[𝓝[>] 0] id := by
  refine IsBigO.of_bound 26 (Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 50))
    fun h hh ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hh.1]
  exact abs_bckExpPos_div_bckExpNeg_sub_le hh.1.le hh.2.le

end SmallEnergyAsymptotics

/-! ### One-dimensional Bogomol'nyi electrostatic energy-to-$L^\infty$ bound -/

section BogomolnyiBounds

/-- One-dimensional Maxwell–Boltzmann electrostatic energy functional
$\mathcal{E}(\phi) = \frac{1}{2} \int_{\mathbb{R}} (\phi'(x))^2\,dx +
\int_{\mathbb{R}} U(\phi(x))\,dx$. -/
def electrostaticEnergy (ϕ : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ x, (deriv ϕ x) ^ 2) + ∫ x, maxwellBoltzmannU (ϕ x)

@[grind =] theorem electrostaticEnergy_apply (ϕ : ℝ → ℝ) :
    electrostaticEnergy ϕ =
      (1 / 2) * (∫ x, (deriv ϕ x) ^ 2) + ∫ x, maxwellBoltzmannU (ϕ x) := by rfl

@[simp, grind =] theorem electrostaticEnergy_zero : electrostaticEnergy (fun _ ↦ 0) = 0 := by
  simp [electrostaticEnergy_apply]

/-- Global nonnegativity $\mathcal{E}(\phi) \ge 0$ for every $\phi : \mathbb{R} \to \mathbb{R}$. -/
theorem electrostaticEnergy_nonneg (ϕ : ℝ → ℝ) : 0 ≤ electrostaticEnergy ϕ := by
  rw [electrostaticEnergy_apply]
  have h1 : 0 ≤ ∫ x, (deriv ϕ x) ^ 2 := integral_nonneg fun x ↦ sq_nonneg (deriv ϕ x)
  have h2 : 0 ≤ ∫ x, maxwellBoltzmannU (ϕ x) :=
    integral_nonneg fun x ↦ maxwellBoltzmannU_nonneg (ϕ x)
  linarith

private lemma abs_sub_bckPotential_le_setIntegral_Ioc {ϕ : ℝ → ℝ} (hϕ : Differentiable ℝ ϕ)
    (hderiv : Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume)
    (hU : Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume) {a b : ℝ} (hab : a ≤ b) :
    |bckPotential (ϕ b) - bckPotential (ϕ a)| ≤
      ∫ y in Ioc a b, ((1 / 2) * (deriv ϕ y) ^ 2 + maxwellBoltzmannU (ϕ y)) := by
  let e : ℝ → ℝ := fun y ↦ (1 / 2) * (deriv ϕ y) ^ 2 + maxwellBoltzmannU (ϕ y)
  let v' : ℝ → ℝ := fun z ↦
    if 0 ≤ z then √(2 * maxwellBoltzmannU z) else -√(2 * maxwellBoltzmannU z)
  have hbound : ∀ y, |v' (ϕ y) * deriv ϕ y| ≤ e y := fun y ↦ by
    have ha_sq : (v' (ϕ y)) ^ 2 = 2 * maxwellBoltzmannU (ϕ y) := by
      dsimp [v']; split_ifs <;>
        simp only [neg_sq, Real.sq_sqrt (mul_nonneg two_pos.le (maxwellBoltzmannU_nonneg (ϕ y)))]
    exact abs_le.mpr ⟨by dsimp [e]; nlinarith [sq_nonneg (deriv ϕ y + v' (ϕ y))],
      by dsimp [e]; nlinarith [sq_nonneg (deriv ϕ y - v' (ϕ y))]⟩
  have hdir : ∀ s : ℝ, |s| ≤ 1 →
      s * bckPotential (ϕ b) - s * bckPotential (ϕ a) ≤ ∫ y in Ioc a b, e y := fun s hs ↦ by
    have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico hab
      (continuous_const.mul (continuous_bckPotential.comp hϕ.continuous)).continuousOn
      (fun y _ ↦ (((hasDerivAt_bckPotential (ϕ y)).comp y (hϕ y).hasDerivAt).const_mul
        s).hasDerivWithinAt)
      ((hderiv.const_mul (1 / 2)).add hU).integrableOn fun y _ ↦
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          ((mul_le_mul hs (hbound y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
    rwa [intervalIntegral.integral_of_le hab] at hftc
  exact abs_le.mpr ⟨by linarith [hdir (-1) (by norm_num)], by linarith [hdir 1 (by norm_num)]⟩

private lemma bckPotential_le_setIntegral_Iic {ϕ : ℝ → ℝ}
    (hϕ : Differentiable ℝ ϕ) (hbot : Tendsto ϕ atBot (𝓝 0))
    (hderiv : Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume)
    (hU : Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume) (x : ℝ) :
    bckPotential (ϕ x) ≤
      ∫ y in Iic x, ((1 / 2) * (deriv ϕ y) ^ 2 + maxwellBoltzmannU (ϕ y)) := by
  have htend : Tendsto (fun a ↦ bckPotential (ϕ x) - bckPotential (ϕ a)) atBot
      (𝓝 (bckPotential (ϕ x))) := by
    simpa using tendsto_const_nhds.sub (continuous_bckPotential.continuousAt.tendsto.comp hbot)
  refine le_of_tendsto htend (Eventually.mono (Iic_mem_atBot x) fun a ha ↦ ?_)
  exact ((le_abs_self _).trans (abs_sub_bckPotential_le_setIntegral_Ioc hϕ hderiv hU ha)).trans
    (setIntegral_mono_set ((hderiv.const_mul (1 / 2)).add hU).integrableOn
      (Eventually.of_forall fun y ↦ by
        dsimp; linarith [sq_nonneg (deriv ϕ y), maxwellBoltzmannU_nonneg (ϕ y)])
      (Eventually.of_forall fun _ hy ↦ hy.2))

private lemma bckPotential_le_setIntegral_Ioi {ϕ : ℝ → ℝ}
    (hϕ : Differentiable ℝ ϕ) (htop : Tendsto ϕ atTop (𝓝 0))
    (hderiv : Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume)
    (hU : Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume) (x : ℝ) :
    bckPotential (ϕ x) ≤
      ∫ y in Ioi x, ((1 / 2) * (deriv ϕ y) ^ 2 + maxwellBoltzmannU (ϕ y)) := by
  have htend : Tendsto (fun b ↦ bckPotential (ϕ x) - bckPotential (ϕ b)) atTop
      (𝓝 (bckPotential (ϕ x))) := by
    simpa using tendsto_const_nhds.sub (continuous_bckPotential.continuousAt.tendsto.comp htop)
  refine le_of_tendsto htend (Eventually.mono (Ici_mem_atTop x) fun b hb ↦ ?_)
  have hle : bckPotential (ϕ x) - bckPotential (ϕ b) ≤
      |bckPotential (ϕ b) - bckPotential (ϕ x)| := by
    rw [abs_sub_comm]; exact le_abs_self _
  exact (hle.trans (abs_sub_bckPotential_le_setIntegral_Ioc hϕ hderiv hU hb)).trans
    (setIntegral_mono_set ((hderiv.const_mul (1 / 2)).add hU).integrableOn
      (Eventually.of_forall fun y ↦ by
        dsimp; linarith [sq_nonneg (deriv ϕ y), maxwellBoltzmannU_nonneg (ϕ y)])
      (Eventually.of_forall fun _ hy ↦ hy.1))

private lemma integral_energyDensity_eq_electrostaticEnergy {ϕ : ℝ → ℝ}
    (hderiv : Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume)
    (hU : Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume) :
    (∫ y, ((1 / 2) * (deriv ϕ y) ^ 2 + maxwellBoltzmannU (ϕ y))) = electrostaticEnergy ϕ := by
  rw [integral_add (hderiv.const_mul (1 / 2)) hU, integral_const_mul, electrostaticEnergy_apply]

/-- Left-decay one-dimensional Bogomol'nyi bound $V(\phi(x)) \le \mathcal{E}(\phi)$. -/
theorem bckPotential_le_electrostaticEnergy_of_tendsto_atBot {ϕ : ℝ → ℝ}
    (hϕ : Differentiable ℝ ϕ) (hbot : Tendsto ϕ atBot (𝓝 0))
    (hderiv : Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume)
    (hU : Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume) (x : ℝ) :
    bckPotential (ϕ x) ≤ electrostaticEnergy ϕ :=
  (bckPotential_le_setIntegral_Iic hϕ hbot hderiv hU x).trans
    ((setIntegral_le_integral ((hderiv.const_mul (1 / 2)).add hU) (Eventually.of_forall fun y ↦ by
      dsimp; linarith [sq_nonneg (deriv ϕ y), maxwellBoltzmannU_nonneg (ϕ y)])).trans_eq
      (integral_energyDensity_eq_electrostaticEnergy hderiv hU))

/-- Right-decay one-dimensional Bogomol'nyi bound $V(\phi(x)) \le \mathcal{E}(\phi)$. -/
theorem bckPotential_le_electrostaticEnergy_of_tendsto_atTop {ϕ : ℝ → ℝ}
    (hϕ : Differentiable ℝ ϕ) (htop : Tendsto ϕ atTop (𝓝 0))
    (hderiv : Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume)
    (hU : Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume) (x : ℝ) :
    bckPotential (ϕ x) ≤ electrostaticEnergy ϕ :=
  (bckPotential_le_setIntegral_Ioi hϕ htop hderiv hU x).trans
    ((setIntegral_le_integral ((hderiv.const_mul (1 / 2)).add hU) (Eventually.of_forall fun y ↦ by
      dsimp; linarith [sq_nonneg (deriv ϕ y), maxwellBoltzmannU_nonneg (ϕ y)])).trans_eq
      (integral_energyDensity_eq_electrostaticEnergy hderiv hU))

/-- Sharpened two-sided one-dimensional Bogomol'nyi inequality
$2 V(\phi(x)) \le \mathcal{E}(\phi)$. -/
theorem two_mul_bckPotential_le_electrostaticEnergy {ϕ : ℝ → ℝ}
    (hϕ : Differentiable ℝ ϕ) (hbot : Tendsto ϕ atBot (𝓝 0)) (htop : Tendsto ϕ atTop (𝓝 0))
    (hderiv : Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume)
    (hU : Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume) (x : ℝ) :
    2 * bckPotential (ϕ x) ≤ electrostaticEnergy ϕ := by
  let e : ℝ → ℝ := fun y ↦ (1 / 2) * (deriv ϕ y) ^ 2 + maxwellBoltzmannU (ϕ y)
  have hsum : (∫ y in Iic x, e y) + (∫ y in Ioi x, e y) = ∫ y, e y := by
    rw [← compl_Iic]; exact integral_add_compl measurableSet_Iic ((hderiv.const_mul (1 / 2)).add hU)
  linarith [bckPotential_le_setIntegral_Iic hϕ hbot hderiv hU x,
    bckPotential_le_setIntegral_Ioi hϕ htop hderiv hU x,
    integral_energyDensity_eq_electrostaticEnergy hderiv hU]

/-- Fundamental one-dimensional Bogomol'nyi inequality: for any $C^1$ potential
$\phi : \mathbb{R} \to \mathbb{R}$ vanishing at $-\infty$ and $+\infty$ with integrable
$(\phi')^2$ and $U(\phi)$, $V(\phi(x)) \le \mathcal{E}(\phi)$ for every $x \in \mathbb{R}$. -/
theorem bckPotential_le_electrostaticEnergy {ϕ : ℝ → ℝ}
    (hϕ : ContDiff ℝ 1 ϕ) (hbot : Tendsto ϕ atBot (𝓝 0)) (htop : Tendsto ϕ atTop (𝓝 0))
    (hderiv : Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume)
    (hU : Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume) (x : ℝ) :
    bckPotential (ϕ x) ≤ electrostaticEnergy ϕ := by
  linarith [two_mul_bckPotential_le_electrostaticEnergy (hϕ.differentiable one_ne_zero)
    hbot htop hderiv hU x, bckPotential_nonneg (ϕ x)]

/-- Pointwise potential bounds $V_-^{-1}(H_0) \le \phi(x) \le V_+^{-1}(H_0)$ from an electrostatic
energy bound $\mathcal{E}(\phi) \le H_0$. -/
theorem phi_bounds_of_electrostaticEnergy {ϕ : ℝ → ℝ} {H₀ : ℝ}
    (hϕ : ContDiff ℝ 1 ϕ) (hbot : Tendsto ϕ atBot (𝓝 0)) (htop : Tendsto ϕ atTop (𝓝 0))
    (hderiv : Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume)
    (hU : Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume)
    (hE : electrostaticEnergy ϕ ≤ H₀) (x : ℝ) :
    bckPotentialNegInv H₀ ≤ ϕ x ∧ ϕ x ≤ bckPotentialPosInv H₀ :=
  bckPotentialInv_bounds_of_bckPotential_le
    ((bckPotential_le_electrostaticEnergy hϕ hbot htop hderiv hU x).trans hE)

/-- Uniform Maxwell–Boltzmann exponential density bounds
$\exp(V_-^{-1}(H_0)) \le e^{\phi(x)} \le \exp(V_+^{-1}(H_0))$ for $\mathcal{E}(\phi) \le H_0$. -/
theorem exp_phi_bounds_of_electrostaticEnergy {ϕ : ℝ → ℝ} {H₀ : ℝ}
    (hϕ : ContDiff ℝ 1 ϕ) (hbot : Tendsto ϕ atBot (𝓝 0)) (htop : Tendsto ϕ atTop (𝓝 0))
    (hderiv : Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume)
    (hU : Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume)
    (hE : electrostaticEnergy ϕ ≤ H₀) (x : ℝ) :
    Real.exp (bckPotentialNegInv H₀) ≤ Real.exp (ϕ x) ∧
      Real.exp (ϕ x) ≤ Real.exp (bckPotentialPosInv H₀) :=
  (phi_bounds_of_electrostaticEnergy hϕ hbot htop hderiv hU hE x).imp
    Real.exp_le_exp.mpr Real.exp_le_exp.mpr

end BogomolnyiBounds

/-! ### Smooth Cauchy–Lorentz example -/

section Witnesses

/-- Smooth decaying Cauchy–Lorentz test potential $\phi_0(x) = (1 + x^2)^{-1}$. -/
def cauchyLorentzPotential (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

@[grind =] theorem cauchyLorentzPotential_apply (x : ℝ) :
    cauchyLorentzPotential x = (1 + x ^ 2)⁻¹ := by rfl

@[simp, grind =] theorem cauchyLorentzPotential_zero : cauchyLorentzPotential 0 = 1 := by
  simp [cauchyLorentzPotential_apply]

/-- Pointwise bounds $0 < \phi_0(x) \le 1$ for all $x \in \mathbb{R}$. -/
theorem cauchyLorentzPotential_pos_and_le_one (x : ℝ) :
    0 < cauchyLorentzPotential x ∧ cauchyLorentzPotential x ≤ 1 := by
  rw [cauchyLorentzPotential_apply]
  exact ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])⟩

/-- Global $C^n$ smoothness of `TauCeti.PDE.cauchyLorentzPotential` for every $n$. -/
theorem contDiff_cauchyLorentzPotential {n : WithTop ℕ∞} : ContDiff ℝ n cauchyLorentzPotential :=
  (contDiff_const.add (contDiff_id.pow 2)).inv fun _ ↦ by positivity

/-- Explicit derivative $\phi_0'(x) = -2 x / (1 + x^2)^2$. -/
theorem hasDerivAt_cauchyLorentzPotential (x : ℝ) :
    HasDerivAt cauchyLorentzPotential (-2 * x / (1 + x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    have hp := ((hasDerivAt_id' x).pow 2).const_add (1 : ℝ)
    exact hp.congr_deriv (by ring)
  exact (h1.inv (by positivity)).congr_deriv (by ring)

/-- Far-field decay $\lim_{x \to +\infty} \phi_0(x) = 0$. -/
theorem tendsto_cauchyLorentzPotential_atTop : Tendsto cauchyLorentzPotential atTop (𝓝 0) :=
  (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).inv_tendsto_atTop

/-- Far-field decay $\lim_{x \to -\infty} \phi_0(x) = 0$. -/
theorem tendsto_cauchyLorentzPotential_atBot : Tendsto cauchyLorentzPotential atBot (𝓝 0) :=
  (tendsto_cauchyLorentzPotential_atTop.comp tendsto_neg_atBot_atTop).congr fun x ↦ by
    simp [cauchyLorentzPotential_apply]

/-- Integrability of $(\phi_0')^2$ on $\mathbb{R}$. -/
theorem integrable_sq_deriv_cauchyLorentzPotential :
    Integrable (fun x ↦ (deriv cauchyLorentzPotential x) ^ 2) volume := by
  have hcont : Continuous (fun x ↦ (deriv cauchyLorentzPotential x) ^ 2) :=
    ((contDiff_cauchyLorentzPotential (n := 1)).continuous_deriv le_rfl).pow 2
  refine (integrable_inv_one_add_sq.const_mul 4).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), (hasDerivAt_cauchyLorentzPotential x).deriv]
  have hne : 1 + x ^ 2 ≠ 0 := by positivity
  calc (-2 * x / (1 + x ^ 2) ^ 2) ^ 2
      ≤ 4 * (1 + x ^ 2) ^ 3 / (1 + x ^ 2) ^ 4 := by
        rw [show (-2 * x / (1 + x ^ 2) ^ 2) ^ 2 = 4 * x ^ 2 / (1 + x ^ 2) ^ 4 by
          field_simp [hne]; ring]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)])
          (by positivity)
    _ = 4 * (1 + x ^ 2)⁻¹ := by field_simp [hne]

/-- Integrability of $U(\phi_0)$ on $\mathbb{R}$. -/
theorem integrable_maxwellBoltzmannU_cauchyLorentzPotential :
    Integrable (fun x ↦ maxwellBoltzmannU (cauchyLorentzPotential x)) volume := by
  refine (integrable_inv_one_add_sq.const_mul (Real.exp 1 / 2)).mono'
    (continuous_maxwellBoltzmannU.comp
      (contDiff_cauchyLorentzPotential (n := 0)).continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨hpos, hle1⟩ := cauchyLorentzPotential_pos_and_le_one x
  rw [Real.norm_of_nonneg (maxwellBoltzmannU_nonneg _)]
  have hsq : (cauchyLorentzPotential x) ^ 2 ≤ (1 + x ^ 2)⁻¹ := by
    simpa [sq, cauchyLorentzPotential_apply] using mul_le_mul_of_nonneg_right hle1 hpos.le
  calc maxwellBoltzmannU (cauchyLorentzPotential x)
      ≤ (cauchyLorentzPotential x) ^ 2 / 2 * Real.exp (cauchyLorentzPotential x) :=
        maxwellBoltzmannU_le_sq_div_two_mul_exp hpos.le
    _ ≤ (1 + x ^ 2)⁻¹ / 2 * Real.exp 1 :=
        mul_le_mul (by linarith) (Real.exp_le_exp.mpr hle1) (Real.exp_pos _).le (by positivity)
    _ = Real.exp 1 / 2 * (1 + x ^ 2)⁻¹ := by ring

/-- Strict positivity $\mathcal{E}(\phi_0) > 0$ of the Cauchy–Lorentz electrostatic energy. -/
theorem electrostaticEnergy_cauchyLorentzPotential_pos :
    0 < electrostaticEnergy cauchyLorentzPotential := by
  have hbog := bckPotential_le_electrostaticEnergy contDiff_cauchyLorentzPotential
    tendsto_cauchyLorentzPotential_atBot tendsto_cauchyLorentzPotential_atTop
    integrable_sq_deriv_cauchyLorentzPotential
    integrable_maxwellBoltzmannU_cauchyLorentzPotential 0
  rw [cauchyLorentzPotential_zero, bckPotential_of_nonneg zero_le_one] at hbog
  linarith [sq_div_two_le_bckPotentialPos (z := 1) zero_le_one]

/-- Non-vacuity witness: there exists a $C^\infty$ decaying test potential satisfying all
hypotheses of `TauCeti.PDE.bckPotential_le_electrostaticEnergy` with strictly positive
electrostatic energy. -/
theorem exists_smooth_bogomolnyi_witness_pos :
    ∃ ϕ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ϕ ∧ Tendsto ϕ atBot (𝓝 0) ∧ Tendsto ϕ atTop (𝓝 0) ∧
      Integrable (fun x ↦ (deriv ϕ x) ^ 2) volume ∧
      Integrable (fun x ↦ maxwellBoltzmannU (ϕ x)) volume ∧ 0 < electrostaticEnergy ϕ :=
  ⟨cauchyLorentzPotential, contDiff_cauchyLorentzPotential,
    tendsto_cauchyLorentzPotential_atBot, tendsto_cauchyLorentzPotential_atTop,
    integrable_sq_deriv_cauchyLorentzPotential,
    integrable_maxwellBoltzmannU_cauchyLorentzPotential,
    electrostaticEnergy_cauchyLorentzPotential_pos⟩

end Witnesses

end TauCeti.PDE
