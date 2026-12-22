module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Burkholder's Bellman Function and Zig-Zag Concavity

This module constructs Burkholder's explicit Bellman function for sharp $L^p$ martingale-transform
inequalities across the full reflexive range $1 < p < \infty$ and establishes its analytic,
majorization, zig-zag concavity, polynomial growth, and Borel measurability properties.

For $p > 1$, setting $p^* = \max(p, p / (p - 1)) \ge 2$ and
$\alpha_p = p (1 - (p^*)^{-1})^{p - 1} > 0$, Burkholder's Bellman function on
$\mathbb{R} \times \mathbb{R}$ is
\[
  u_p(x, y) = \alpha_p \bigl(|y| - (p^* - 1)|x|\bigr)\bigl(|x| + |y|\bigr)^{p - 1},
\]
with explicit supergradient components `MeasureTheory.burkholderGradX` and
`MeasureTheory.burkholderGradY`. We prove:

1. **Initial nonpositivity**: $u_p(x, y) \le 0$ on the cone $|y| \le (p^* - 1)|x|$.
2. **Polynomial growth and Borel measurability**: $|u_p(x, y)| \le \alpha_p (p^* - 1)(|x| + |y|)^p$
   and $|A_p(x, y)|, |B_p(x, y)| \le \alpha_p p (p^* - 1)(|x| + |y|)^{p - 1}$, together with Borel
   measurability of $u_p$, $A_p$, and $B_p$ on $\mathbb{R} \times \mathbb{R}$.
3. **Majorization**: $|y|^p - (p^* - 1)^p |x|^p \le u_p(x, y)$ for all $x, y \in \mathbb{R}$.
4. **Zig-zag concavity**: $u_p(x + d, y + e) \le u_p(x, y) + A_p(x, y) d + B_p(x, y) e$ whenever
   $|e| \le |d|$.

## Main declarations

* `MeasureTheory.burkholderPStar`, `MeasureTheory.burkholderAlpha`,
  `MeasureTheory.burkholderLpBellman`, `MeasureTheory.burkholderGradX`,
  `MeasureTheory.burkholderGradY`.
* `MeasureTheory.two_le_burkholderPStar`, `MeasureTheory.one_le_burkholderPStar_sub_one`,
  `MeasureTheory.burkholderAlpha_pos`, `MeasureTheory.burkholderLpBellman_nonpos_of_abs_le`.
* `MeasureTheory.abs_burkholderLpBellman_le`, `MeasureTheory.abs_burkholderGradX_le`,
  `MeasureTheory.abs_burkholderGradY_le`, `MeasureTheory.measurable_burkholderLpBellman`,
  `MeasureTheory.measurable_burkholderGradX`, `MeasureTheory.measurable_burkholderGradY`.
* `MeasureTheory.abs_rpow_sub_le_burkholderLpBellman`, `MeasureTheory.burkholderLpBellman_add_le`.

## References

* Konstantinos Konstantos, Pavlos Motakis, *Orthogonal factors of operators on the Rosenthal
  X_{p,w} spaces and the Bourgain-Rosenthal-Schechtman R_ω^p space*, arXiv:2401.09583 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace MeasureTheory

section BellmanDefs

/-- Burkholder's maximal conjugate exponent $p^* = \max(p, p / (p - 1))$. -/
def burkholderPStar (p : ℝ) : ℝ := max p (p / (p - 1))

/-- Definitional formula for `burkholderPStar`. -/
theorem burkholderPStar_def (p : ℝ) : burkholderPStar p = max p (p / (p - 1)) := (rfl)

/-- Normalization factor $\alpha_p = p (1 - (p^*)^{-1})^{p - 1}$ in Burkholder's Bellman
function. -/
def burkholderAlpha (p : ℝ) : ℝ := p * (1 - (burkholderPStar p)⁻¹) ^ (p - 1)

/-- Definitional formula for `burkholderAlpha`. -/
theorem burkholderAlpha_def (p : ℝ) :
    burkholderAlpha p = p * (1 - (burkholderPStar p)⁻¹) ^ (p - 1) := (rfl)

/-- Burkholder's Bellman function
$u_p(x, y) = \alpha_p (|y| - (p^* - 1)|x|) (|x| + |y|)^{p - 1}$ on $\mathbb{R} \times \mathbb{R}$.
-/
def burkholderLpBellman (p x y : ℝ) : ℝ :=
  burkholderAlpha p * (|y| - (burkholderPStar p - 1) * |x|) * (|x| + |y|) ^ (p - 1)

/-- Definitional formula for `burkholderLpBellman`. -/
theorem burkholderLpBellman_def (p x y : ℝ) :
    burkholderLpBellman p x y =
      burkholderAlpha p * (|y| - (burkholderPStar p - 1) * |x|) * (|x| + |y|) ^ (p - 1) := (rfl)

/-- First supergradient component $A_p(x, y)$ of `burkholderLpBellman` with respect to $x$. -/
def burkholderGradX (p x y : ℝ) : ℝ :=
  if |x| + |y| = 0 then 0 else burkholderAlpha p * Real.sign x *
    ((p - 1 - (burkholderPStar p - 1)) * |y| - p * (burkholderPStar p - 1) * |x|) *
    (|x| + |y|) ^ (p - 2)

/-- Definitional formula for `burkholderGradX`. -/
theorem burkholderGradX_def (p x y : ℝ) :
    burkholderGradX p x y = if |x| + |y| = 0 then 0 else burkholderAlpha p * Real.sign x *
      ((p - 1 - (burkholderPStar p - 1)) * |y| - p * (burkholderPStar p - 1) * |x|) *
      (|x| + |y|) ^ (p - 2) := (rfl)

/-- Second supergradient component $B_p(x, y)$ of `burkholderLpBellman` with respect to $y$. -/
def burkholderGradY (p x y : ℝ) : ℝ :=
  if |x| + |y| = 0 then 0 else burkholderAlpha p * Real.sign y *
    (p * |y| + (1 - (p - 1) * (burkholderPStar p - 1)) * |x|) * (|x| + |y|) ^ (p - 2)

/-- Definitional formula for `burkholderGradY`. -/
theorem burkholderGradY_def (p x y : ℝ) :
    burkholderGradY p x y = if |x| + |y| = 0 then 0 else burkholderAlpha p * Real.sign y *
      (p * |y| + (1 - (p - 1) * (burkholderPStar p - 1)) * |x|) * (|x| + |y|) ^ (p - 2) := (rfl)

/-- At $p = 2$, $p^* = 2$. -/
@[simp, grind =]
theorem burkholderPStar_two : burkholderPStar 2 = 2 := by rw [burkholderPStar_def]; norm_num

/-- For $p \ge 2$, $p^* = p$. -/
theorem burkholderPStar_eq_self_of_two_le {p : ℝ} (hp : 2 ≤ p) : burkholderPStar p = p := by
  rw [burkholderPStar_def, max_eq_left]; rw [div_le_iff₀ (by linarith)]; nlinarith

/-- For $1 < p \le 2$, $p^* = p / (p - 1)$. -/
theorem burkholderPStar_eq_div_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    burkholderPStar p = p / (p - 1) := by
  rw [burkholderPStar_def, max_eq_right]; rw [le_div_iff₀ (by linarith)]; nlinarith

/-- For every $p > 1$, $p^* \ge 2$. -/
theorem two_le_burkholderPStar {p : ℝ} (hp : 1 < p) : 2 ≤ burkholderPStar p := by
  rcases le_total 2 p with hp2 | hp2
  · rw [burkholderPStar_eq_self_of_two_le hp2]; exact hp2
  · rw [burkholderPStar_eq_div_of_le_two hp hp2, le_div_iff₀ (by linarith)]; linarith

/-- For every $p > 1$, $p^* - 1 \ge 1$. -/
theorem one_le_burkholderPStar_sub_one {p : ℝ} (hp : 1 < p) : 1 ≤ burkholderPStar p - 1 := by
  linarith [two_le_burkholderPStar hp]

/-- At $p = 2$, $\alpha_2 = 1$. -/
@[simp, grind =]
theorem burkholderAlpha_two : burkholderAlpha 2 = 1 := by
  rw [burkholderAlpha_def, burkholderPStar_two]; norm_num

/-- For every $p > 1$, $\alpha_p > 0$. -/
theorem burkholderAlpha_pos {p : ℝ} (hp : 1 < p) : 0 < burkholderAlpha p := by
  rw [burkholderAlpha_def]; have hps := two_le_burkholderPStar hp
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos
    (sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr (by linarith))) _)

/-- At $(0, 0)$, `burkholderLpBellman` vanishes. -/
@[simp, grind =]
theorem burkholderLpBellman_zero_zero (p : ℝ) : burkholderLpBellman p 0 0 = 0 := by
  rw [burkholderLpBellman_def]; simp

/-- `burkholderLpBellman` is even under $(x, y) \mapsto (-x, -y)$. -/
@[simp, grind =]
theorem burkholderLpBellman_neg (p x y : ℝ) :
    burkholderLpBellman p (-x) (-y) = burkholderLpBellman p x y := by simp [burkholderLpBellman_def]

/-- At $p = 2$, `burkholderLpBellman 2 x y = y ^ 2 - x ^ 2`. -/
@[simp, grind =]
theorem burkholderLpBellman_two (x y : ℝ) : burkholderLpBellman 2 x y = y ^ 2 - x ^ 2 := by
  rw [burkholderLpBellman_def, burkholderAlpha_two, burkholderPStar_two]
  norm_num; nlinarith [sq_abs x, sq_abs y]

/-- At $(0, 0)$, `burkholderGradX` vanishes. -/
@[simp, grind =]
theorem burkholderGradX_zero_zero (p : ℝ) : burkholderGradX p 0 0 = 0 := by
  simp [burkholderGradX_def]

/-- `burkholderGradX` is odd under $(x, y) \mapsto (-x, -y)$. -/
@[simp, grind =]
theorem burkholderGradX_neg (p x y : ℝ) :
    burkholderGradX p (-x) (-y) = -burkholderGradX p x y := by
  simp only [burkholderGradX_def, abs_neg, Real.sign_neg]; split_ifs <;> ring

/-- At $(0, 0)$, `burkholderGradY` vanishes. -/
@[simp, grind =]
theorem burkholderGradY_zero_zero (p : ℝ) : burkholderGradY p 0 0 = 0 := by
  simp [burkholderGradY_def]

/-- `burkholderGradY` is odd under $(x, y) \mapsto (-x, -y)$. -/
@[simp, grind =]
theorem burkholderGradY_neg (p x y : ℝ) :
    burkholderGradY p (-x) (-y) = -burkholderGradY p x y := by
  simp only [burkholderGradY_def, abs_neg, Real.sign_neg]; split_ifs <;> ring

private lemma p_sub_one_sub_k_nonpos {p : ℝ} (hp : 1 < p) :
    p - 1 - (burkholderPStar p - 1) ≤ 0 := by
  rcases le_total 2 p with hp2 | hp2
  · rw [burkholderPStar_eq_self_of_two_le hp2]; linarith
  · have h2 := two_le_burkholderPStar hp
    rw [burkholderPStar_eq_div_of_le_two hp hp2] at h2 ⊢; linarith

private lemma one_sub_mul_k_nonpos {p : ℝ} (hp : 1 < p) :
    1 - (p - 1) * (burkholderPStar p - 1) ≤ 0 := by
  rcases le_total 2 p with hp2 | hp2
  · rw [burkholderPStar_eq_self_of_two_le hp2]; nlinarith
  · rw [burkholderPStar_eq_div_of_le_two hp hp2]
    have hEq : (p - 1) * (p / (p - 1) - 1) = 1 := by field_simp [(by linarith : p - 1 ≠ 0)]; ring
    linarith

/-- Initial nonpositivity: if $|y| \le (p^* - 1)|x|$ then `burkholderLpBellman p x y ≤ 0`. -/
theorem burkholderLpBellman_nonpos_of_abs_le {p x y : ℝ} (hp : 1 < p)
    (hxy : |y| ≤ (burkholderPStar p - 1) * |x|) : burkholderLpBellman p x y ≤ 0 := by
  rw [burkholderLpBellman_def]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (burkholderAlpha_pos hp).le (sub_nonpos.mpr hxy))
    (Real.rpow_nonneg (by positivity) _)

end BellmanDefs

section GrowthAndMeasurability

private lemma abs_burkholderGrad_le_aux {p x y z c₁ c₂ : ℝ} (hp : 1 < p)
    (hc₁ : |c₁| ≤ p * (burkholderPStar p - 1)) (hc₂ : |c₂| ≤ p * (burkholderPStar p - 1)) :
    |if |x| + |y| = 0 then 0 else burkholderAlpha p * Real.sign z *
      (c₁ * |y| + c₂ * |x|) * (|x| + |y|) ^ (p - 2)| ≤
      burkholderAlpha p * p * (burkholderPStar p - 1) * (|x| + |y|) ^ (p - 1) := by
  set k := burkholderPStar p - 1; set r := |x| + |y|
  have hk := one_le_burkholderPStar_sub_one hp; have hα := burkholderAlpha_pos hp
  have hr0 : 0 ≤ r := by positivity
  split_ifs with hr
  · rw [abs_zero]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hr0 _)
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hsign : |Real.sign z| ≤ 1 := by rcases Real.sign_apply_eq z with h | h | h <;> simp [h]
    have hlin : abs (c₁ * |y| + c₂ * |x|) ≤ p * k * r := by
      let ay := |y|; let ax := |x|
      calc |c₁ * ay + c₂ * ax| ≤ |c₁ * ay| + |c₂ * ax| := abs_add_le _ _
        _ = |c₁| * ay + |c₂| * ax := by
          rw [abs_mul, abs_mul, abs_of_nonneg (abs_nonneg y), abs_of_nonneg (abs_nonneg x)]
        _ ≤ (p * k) * ay + (p * k) * ax := by gcongr
        _ = p * k * r := by simp only [ay, ax, r]; ring
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg (Real.rpow_nonneg hr0 _)]
    calc burkholderAlpha p * |Real.sign z| * abs (c₁ * |y| + c₂ * |x|) * r ^ (p - 2)
        ≤ burkholderAlpha p * 1 * (p * k * r) * r ^ (p - 2) := by gcongr
      _ = burkholderAlpha p * p * k * (r ^ (1 : ℝ) * r ^ (p - 2)) := by rw [Real.rpow_one]; ring
      _ = burkholderAlpha p * p * k * r ^ (p - 1) := by
          rw [← Real.rpow_add hrp, show (1 : ℝ) + (p - 2) = p - 1 by ring]

/-- Polynomial growth bound for `burkholderLpBellman`:
$|u_p(x, y)| \le \alpha_p (p^* - 1) (|x| + |y|)^p$. -/
theorem abs_burkholderLpBellman_le {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    |burkholderLpBellman p x y| ≤
      burkholderAlpha p * (burkholderPStar p - 1) * (|x| + |y|) ^ p := by
  set k := burkholderPStar p - 1; set r := |x| + |y|
  have hk := one_le_burkholderPStar_sub_one hp; have hα := burkholderAlpha_pos hp
  have hr0 : 0 ≤ r := by positivity
  rw [burkholderLpBellman_def, abs_mul, abs_mul, abs_of_pos hα,
    abs_of_nonneg (Real.rpow_nonneg hr0 _)]
  have hlin : |(|y| - k * |x|)| ≤ k * r := by
    let ay := |y|; let ax := |x|
    calc |ay - k * ax| ≤ |ay| + |k * ax| := abs_sub ay (k * ax)
      _ = ay + k * ax := by
        rw [abs_of_nonneg (by positivity : 0 ≤ ay), abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ k), abs_of_nonneg (by positivity : 0 ≤ ax)]
      _ ≤ k * ay + k * ax := by nlinarith [show 0 ≤ ay from abs_nonneg y]
      _ = k * r := by simp only [ay, ax, r]; ring
  by_cases hr : r = 0
  · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg y]) (abs_nonneg x))
    have hy0 : y = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg x]) (abs_nonneg y))
    simp [r, hx0, hy0, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    calc burkholderAlpha p * |(|y| - k * |x|)| * r ^ (p - 1)
        ≤ burkholderAlpha p * (k * r) * r ^ (p - 1) := by gcongr
      _ = burkholderAlpha p * k * (r ^ (1 : ℝ) * r ^ (p - 1)) := by rw [Real.rpow_one]; ring
      _ = burkholderAlpha p * k * r ^ p := by
          rw [← Real.rpow_add hrp, show (1 : ℝ) + (p - 1) = p by ring]

/-- Polynomial growth bound for `burkholderGradX`:
$|A_p(x, y)| \le \alpha_p p (p^* - 1) (|x| + |y|)^{p - 1}$. -/
theorem abs_burkholderGradX_le {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    |burkholderGradX p x y| ≤
      burkholderAlpha p * p * (burkholderPStar p - 1) * (|x| + |y|) ^ (p - 1) := by
  have hk := one_le_burkholderPStar_sub_one hp
  have hc₁ : |p - 1 - (burkholderPStar p - 1)| ≤ p * (burkholderPStar p - 1) := by
    rw [abs_of_nonpos (p_sub_one_sub_k_nonpos hp)]; nlinarith
  have hc₂ : |-(p * (burkholderPStar p - 1))| ≤ p * (burkholderPStar p - 1) := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have h := abs_burkholderGrad_le_aux (x := x) (y := y) (z := x) hp hc₁ hc₂
  have heq : burkholderGradX p x y = if |x| + |y| = 0 then 0 else burkholderAlpha p * Real.sign x *
      ((p - 1 - (burkholderPStar p - 1)) * |y| + (-(p * (burkholderPStar p - 1))) * |x|) *
      (|x| + |y|) ^ (p - 2) := by rw [burkholderGradX_def]; split_ifs <;> ring
  rwa [heq]

/-- Polynomial growth bound for `burkholderGradY`:
$|B_p(x, y)| \le \alpha_p p (p^* - 1) (|x| + |y|)^{p - 1}$. -/
theorem abs_burkholderGradY_le {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    |burkholderGradY p x y| ≤
      burkholderAlpha p * p * (burkholderPStar p - 1) * (|x| + |y|) ^ (p - 1) := by
  have hk := one_le_burkholderPStar_sub_one hp
  simpa only [burkholderGradY_def] using abs_burkholderGrad_le_aux (x := x) (y := y) (z := y) hp
    (by rw [abs_of_nonneg (by linarith)]; exact le_mul_of_one_le_right (by linarith) hk)
    (by rw [abs_of_nonpos (one_sub_mul_k_nonpos hp)]; nlinarith)

private lemma measurable_real_sign : Measurable Real.sign := by
  change Measurable (fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0)
  exact Measurable.ite (isOpen_lt continuous_id continuous_const).measurableSet measurable_const
    (Measurable.ite (isOpen_lt continuous_const continuous_id).measurableSet measurable_const
      measurable_const)

/-- `burkholderLpBellman p` is Borel measurable on $\mathbb{R} \times \mathbb{R}$ for $p > 1$. -/
theorem measurable_burkholderLpBellman {p : ℝ} (hp : 1 < p) :
    Measurable (fun z : ℝ × ℝ ↦ burkholderLpBellman p z.1 z.2) :=
  ((continuous_const.mul ((continuous_abs.comp continuous_snd).sub
    (continuous_const.mul (continuous_abs.comp continuous_fst)))).mul
    (((continuous_abs.comp continuous_fst).add
      (continuous_abs.comp continuous_snd)).rpow_const fun _ ↦ Or.inr (by linarith))).measurable

/-- `burkholderGradX p` is Borel measurable on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_burkholderGradX (p : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ burkholderGradX p z.1 z.2) := by
  simp only [burkholderGradX_def]
  have h1 : Measurable (fun z : ℝ × ℝ ↦ |z.1|) := continuous_abs.measurable.comp measurable_fst
  have h2 : Measurable (fun z : ℝ × ℝ ↦ |z.2|) := continuous_abs.measurable.comp measurable_snd
  exact Measurable.ite (measurableSet_eq_fun (h1.add h2) measurable_const) measurable_const
    (((measurable_const.mul (measurable_real_sign.comp measurable_fst)).mul
      ((measurable_const.mul h2).sub (measurable_const.mul h1))).mul
      ((h1.add h2).pow_const (p - 2)))

/-- `burkholderGradY p` is Borel measurable on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_burkholderGradY (p : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ burkholderGradY p z.1 z.2) := by
  simp only [burkholderGradY_def]
  have h1 : Measurable (fun z : ℝ × ℝ ↦ |z.1|) := continuous_abs.measurable.comp measurable_fst
  have h2 : Measurable (fun z : ℝ × ℝ ↦ |z.2|) := continuous_abs.measurable.comp measurable_snd
  exact Measurable.ite (measurableSet_eq_fun (h1.add h2) measurable_const) measurable_const
    (((measurable_const.mul (measurable_real_sign.comp measurable_snd)).mul
      ((measurable_const.mul h2).add (measurable_const.mul h1))).mul
      ((h1.add h2).pow_const (p - 2)))

end GrowthAndMeasurability

section Majorization

private lemma mul_log_le_one_sub_mul_log {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    u * Real.log u ≤ (1 - u) * Real.log (1 - u) := by
  set η : ℝ → ℝ := fun t ↦ (1 - t) * Real.log (1 - t) - t * Real.log t
  have hη_d1 : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt η (-Real.log (1 - t) - Real.log t - 2) t :=
    fun t ht ↦ by
      have h1t0 : 1 - t ≠ 0 := by linarith [ht.2]
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log (1 - s)) (-Real.log (1 - t) - 1) t :=
        (ha.fun_mul (HasDerivAt.comp t (Real.hasDerivAt_log h1t0) ha)).congr_deriv
          (by change (-1 : ℝ) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * -1) = _
              field_simp [h1t0]; ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t :=
        ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht.1.ne')).congr_deriv
          (by change (1 : ℝ) * Real.log t + t * t⁻¹ = _; field_simp [ht.1.ne'])
      exact (hd1.fun_sub hd2).congr_deriv (by ring)
  have hη_d2 : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s) - Real.log s - 2) ((1 - t)⁻¹ - t⁻¹) t :=
    fun t ht ↦ by
      have h1t0 : 1 - t ≠ 0 := by linarith [ht.2]
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 - t)⁻¹ t :=
        (HasDerivAt.comp t (Real.hasDerivAt_log h1t0) ha).fun_neg.congr_deriv
          (by change -((1 - t)⁻¹ * (-1 : ℝ)) = _; ring)
      exact ((hb.fun_sub (Real.hasDerivAt_log ht.1.ne')).fun_sub (hasDerivAt_const t 2)).congr_deriv
        (by ring)
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) (1 / 2)) η :=
    concaveOn_of_deriv2_nonpos (convex_Icc 0 (1 / 2))
      ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn.sub
        Real.continuous_mul_log.continuousOn)
      (fun t ht ↦ by rw [interior_Icc] at ht
                     exact (hη_d1 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hEq : deriv η =ᶠ[𝓝 t] fun s ↦ -Real.log (1 - s) - Real.log s - 2 := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hη_d1 s hs).deriv
        exact ((hη_d2 t ht).congr_of_eventuallyEq hEq).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hEq : deriv η =ᶠ[𝓝 t] fun s ↦ -Real.log (1 - s) - Real.log s - 2 := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hη_d1 s hs).deriv
        change deriv (deriv η) t ≤ 0
        rw [((hη_d2 t ht).congr_of_eventuallyEq hEq).deriv, sub_nonpos,
          inv_le_inv₀ (by linarith [ht.2]) ht.1]
        linarith [ht.2])
  have h := hconc.2 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by linarith : 0 ≤ 1 - 2 * u) (by linarith : 0 ≤ 2 * u) (by ring)
  rw [show (1 - 2 * u) • (0 : ℝ) + (2 * u) • (1 / 2 : ℝ) = u by simp only [smul_eq_mul]; ring,
    show η 0 = 0 by simp [η], show η (1 / 2) = 0 by dsimp [η]; norm_num] at h
  simp only [smul_eq_mul, mul_zero, add_zero] at h; dsimp only [η] at h; linarith

private lemma one_le_mul_one_sub_inv_rpow {p : ℝ} (hp : 2 ≤ p) : 1 ≤ p * (1 - p⁻¹) ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p⁻¹ := sub_pos.mpr ((inv_lt_one₀ hp0).mpr (by linarith))
  have hmul := mul_le_mul_of_nonneg_left (mul_log_le_one_sub_mul_log (u := p⁻¹) (inv_pos.mpr hp0)
    (inv_le_of_inv_le₀ (by norm_num) (by simpa using hp))) hp0.le
  rw [show p * (p⁻¹ * Real.log p⁻¹) = -Real.log p by
        rw [Real.log_inv, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul],
      show p * ((1 - p⁻¹) * Real.log (1 - p⁻¹)) = (p - 1) * Real.log (1 - p⁻¹) by
        rw [← mul_assoc, show p * (1 - p⁻¹) = p - 1 by field_simp [hp0.ne']]] at hmul
  have hexp := Real.exp_le_exp.mpr (by linarith : 0 ≤ Real.log p + (p - 1) * Real.log (1 - p⁻¹))
  rwa [Real.exp_zero, Real.exp_add, Real.exp_log hp0, mul_comm (p - 1),
    ← Real.rpow_def_of_pos h1p] at hexp

private lemma div_mul_inv_rpow_le_inv_rpow {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    (p / (p - 1)) * (p⁻¹) ^ (p - 1) ≤ ((p - 1)⁻¹) ^ p := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  set u := (p - 1) / p
  have hlog := mul_log_le_one_sub_mul_log (u := u) (div_pos hpm1 hp0)
    (by rw [div_le_div_iff₀ hp0 two_pos]; linarith)
  rw [show 1 - u = p⁻¹ by dsimp [u]; field_simp [hp0.ne']; ring] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hp0.le
  rw [show p * (u * Real.log u) = (p - 1) * Real.log ((p - 1) / p) by
        dsimp [u]; rw [← mul_assoc, mul_div_cancel₀ _ hp0.ne'],
      show p * (p⁻¹ * Real.log p⁻¹) = Real.log p⁻¹ by
        rw [← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul],
      Real.log_div hpm1.ne' hp0.ne', Real.log_inv] at hmul
  have hexp := Real.exp_le_exp.mpr (by
    rw [Real.log_inv, Real.log_inv]; linarith :
      Real.log p - Real.log (p - 1) + (p - 1) * Real.log p⁻¹ ≤ p * Real.log (p - 1)⁻¹)
  rwa [Real.exp_add, Real.exp_sub, Real.exp_log hp0, Real.exp_log hpm1, mul_comm (p - 1),
    ← Real.rpow_def_of_pos (inv_pos.mpr hp0), mul_comm p,
    ← Real.rpow_def_of_pos (inv_pos.mpr hpm1)] at hexp

private lemma burkholderLpBellman_unit_nonneg {p a : ℝ} (hp : 1 < p) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 - a) ^ p - (burkholderPStar p - 1) ^ p * a ^ p ≤
      burkholderAlpha p * (1 - burkholderPStar p * a) := by
  set ps := burkholderPStar p; set k := ps - 1; set α := burkholderAlpha p; set a₀ := ps⁻¹
  have hps := two_le_burkholderPStar hp; have hk := one_le_burkholderPStar_sub_one hp
  have hps_pos : 0 < ps := by linarith
  have ha₀_pos : 0 < a₀ := inv_pos.mpr hps_pos
  have ha₀_lt_one : a₀ < 1 := (inv_lt_one₀ hps_pos).mpr (by linarith)
  have h1a₀ : 1 - a₀ = k * a₀ := by dsimp [k, a₀]; field_simp [hps_pos.ne']
  set g : ℝ → ℝ := fun t ↦ α * (1 - ps * t) - (1 - t) ^ p + k ^ p * t ^ p
  set g' : ℝ → ℝ := fun t ↦ -α * ps + p * (1 - t) ^ (p - 1) + p * k ^ p * t ^ (p - 1)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).sub
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))).add
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))) |>.continuousOn
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul ps)).const_mul α
    have h2 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).rpow_const (p := p)
      (Or.inl (by linarith [ht.2] : 1 - t ≠ 0))
    have h3 := ((hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.1.ne')).const_mul (k ^ p)
    exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by simp only [id_eq, g']; ring)
  have hg_a₀ : g a₀ = 0 := by
    dsimp [g]
    rw [show ps * a₀ = 1 by dsimp [a₀]; exact mul_inv_cancel₀ hps_pos.ne', sub_self, mul_zero,
      zero_sub, h1a₀, Real.mul_rpow (by linarith) ha₀_pos.le, neg_add_cancel]
  have hg'_a₀ : g' a₀ = 0 := by
    dsimp [g']; rw [h1a₀, Real.mul_rpow (by linarith) ha₀_pos.le]
    have hkp : k ^ p = k * k ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    have hα_eq : α * ps = p * (1 + k) * (k ^ (p - 1) * a₀ ^ (p - 1)) := by
      have h1 : α = p * (k ^ (p - 1) * a₀ ^ (p - 1)) := by
        dsimp [α]; rw [burkholderAlpha_def, ← Real.mul_rpow (by linarith) ha₀_pos.le, ← h1a₀]
      rw [h1, show ps = 1 + k by dsimp [k]; ring]; ring
    linear_combination -hα_eq + p * a₀ ^ (p - 1) * hkp
  have hg'_deriv_a₀ :
      HasDerivAt g' (p * (p - 1) * (k ^ p * a₀ ^ (p - 2) - (1 - a₀) ^ (p - 2))) a₀ := by
    have hd1 := (((hasDerivAt_const a₀ (1 : ℝ)).fun_sub (hasDerivAt_id a₀)).rpow_const
      (p := p - 1) (Or.inl (by linarith [ha₀_lt_one] : 1 - a₀ ≠ 0))).const_mul p
    have hd2 := ((hasDerivAt_id a₀).rpow_const (p := p - 1)
      (Or.inl ha₀_pos.ne')).const_mul (p * k ^ p)
    exact (((hasDerivAt_const a₀ (-α * ps)).fun_add hd1).fun_add hd2).congr_deriv
      (by simp only [id_eq, show p - 1 - 1 = p - 2 by ring]; ring)
  have hg''_a₀ : 0 ≤ p * (p - 1) * (k ^ p * a₀ ^ (p - 2) - (1 - a₀) ^ (p - 2)) := by
    refine mul_nonneg (by positivity) ?_
    rw [h1a₀, Real.mul_rpow (by linarith) ha₀_pos.le,
      show k ^ p = k ^ (2 : ℝ) * k ^ (p - 2) by rw [← Real.rpow_add (by linarith)]; congr 1; ring]
    have hk2 : 1 ≤ k ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hk2)
      (Real.rpow_nonneg ha₀_pos.le _))
  have hconv_gp : 2 ≤ p → ConvexOn ℝ (Set.Icc 0 1) g' := fun hp2 ↦
    ((convexOn_const (-α * ps) (convex_Icc (0 : ℝ) 1)).add
      (ConvexOn.smul (by linarith) (f := fun s : ℝ ↦ (1 - s) ^ (p - 1))
        ⟨convex_Icc (0 : ℝ) 1, fun x hx y hy c d' hc hd' hcd ↦ by
          have h := (convexOn_rpow (by linarith : 1 ≤ p - 1)).2 (x := 1 - x) (y := 1 - y)
            (mem_Ici.mpr (by linarith [hx.2])) (mem_Ici.mpr (by linarith [hy.2])) hc hd' hcd
          simp only [smul_eq_mul] at h ⊢
          rw [show 1 - (c * x + d' * y) = c * (1 - x) + d' * (1 - y) by linear_combination -hcd]
          exact h⟩)).add
      (((convexOn_rpow (by linarith : 1 ≤ p - 1)).subset
        (fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦ mem_Ici.mpr hs.1)
        (convex_Icc (0 : ℝ) 1)).smul (by positivity))
  have hconc_gp : p ≤ 2 → ConcaveOn ℝ (Set.Icc 0 1) g' := fun hp2 ↦
    ((concaveOn_const (-α * ps) (convex_Icc (0 : ℝ) 1)).add
      (ConcaveOn.smul (by linarith) (f := fun s : ℝ ↦ (1 - s) ^ (p - 1))
        ⟨convex_Icc (0 : ℝ) 1, fun x hx y hy c d' hc hd' hcd ↦ by
          have h := (Real.concaveOn_rpow (by linarith : 0 ≤ p - 1) (by linarith)).2
            (x := 1 - x) (y := 1 - y)
            (mem_Ici.mpr (by linarith [hx.2])) (mem_Ici.mpr (by linarith [hy.2])) hc hd' hcd
          simp only [smul_eq_mul] at h ⊢
          rw [show 1 - (c * x + d' * y) = c * (1 - x) + d' * (1 - y) by linear_combination -hcd]
          exact h⟩)).add
      (((Real.concaveOn_rpow (by linarith : 0 ≤ p - 1) (by linarith)).subset
        (fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦ mem_Ici.mpr hs.1)
        (convex_Icc (0 : ℝ) 1)).smul (by positivity))
  have hg'_le : ∀ t ∈ Set.Ioo (0 : ℝ) a₀, g' t ≤ 0 := fun t ht ↦ by
    rcases le_total 2 p with hp2 | hp2
    · have hg'0 : g' 0 ≤ 0 := by
        dsimp [g', α, ps]
        rw [burkholderAlpha_def, sub_zero, Real.one_rpow,
          Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero, add_zero, mul_one,
          burkholderPStar_eq_self_of_two_le hp2]
        nlinarith [one_le_mul_one_sub_inv_rpow hp2]
      have hθ1 : 0 ≤ 1 - t / a₀ := sub_nonneg.mpr ((div_le_one ha₀_pos).mpr ht.2.le)
      have hc := (hconv_gp hp2).2 (left_mem_Icc.mpr zero_le_one) ⟨ha₀_pos.le, ha₀_lt_one.le⟩
        hθ1 (div_nonneg ht.1.le ha₀_pos.le) (by ring)
      rw [show (1 - t / a₀) • (0 : ℝ) + (t / a₀) • a₀ = t by
            simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ ha₀_pos.ne'],
          hg'_a₀] at hc
      simp only [smul_eq_mul, mul_zero, add_zero] at hc
      exact hc.trans (mul_nonpos_of_nonneg_of_nonpos hθ1 hg'0)
    · have hsl := (hconc_gp hp2).le_slope_of_hasDerivAt ⟨ht.1.le, ht.2.le.trans ha₀_lt_one.le⟩
        ⟨ha₀_pos.le, ha₀_lt_one.le⟩ ht.2 hg'_deriv_a₀
      rw [slope_def_field, hg'_a₀, zero_sub, le_div_iff₀ (sub_pos.mpr ht.2)] at hsl
      nlinarith [sub_pos.mpr ht.2]
  have hg'_ge : ∀ t ∈ Set.Ioo a₀ 1, 0 ≤ g' t := fun t ht ↦ by
    rcases le_total 2 p with hp2 | hp2
    · have hsl := (hconv_gp hp2).le_slope_of_hasDerivAt ⟨ha₀_pos.le, ha₀_lt_one.le⟩
        ⟨ha₀_pos.le.trans ht.1.le, ht.2.le⟩ ht.1 hg'_deriv_a₀
      rw [slope_def_field, hg'_a₀, sub_zero, le_div_iff₀ (sub_pos.mpr ht.1)] at hsl
      nlinarith [sub_pos.mpr ht.1]
    · have hg'1 : 0 ≤ g' 1 := by
        dsimp [g', α, ps, k]
        rw [burkholderAlpha_def, sub_self, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero,
          add_zero, Real.one_rpow, mul_one, burkholderPStar_eq_div_of_le_two hp hp2]
        have hp1ne : p - 1 ≠ 0 := by linarith
        rw [show 1 - (p / (p - 1))⁻¹ = p⁻¹ by field_simp [hp1ne, (by linarith : p ≠ 0)]; ring,
          show p / (p - 1) - 1 = (p - 1)⁻¹ by field_simp [hp1ne]; ring]
        linarith [mul_le_mul_of_nonneg_left (div_mul_inv_rpow_le_inv_rpow hp hp2)
          (by linarith : (0 : ℝ) ≤ p)]
      have hden : 0 < 1 - a₀ := sub_pos.mpr ha₀_lt_one
      have hθ0 : 0 ≤ (t - a₀) / (1 - a₀) := div_nonneg (by linarith [ht.1]) hden.le
      have hc := (hconc_gp hp2).2 ⟨ha₀_pos.le, ha₀_lt_one.le⟩ (right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith [ht.2] : t - a₀ ≤ 1 - a₀)))
        hθ0 (by ring)
      rw [show (1 - (t - a₀) / (1 - a₀)) • a₀ + ((t - a₀) / (1 - a₀)) • (1 : ℝ) = t by
            simp only [smul_eq_mul]; field_simp [hden.ne']; ring, hg'_a₀] at hc
      simp only [smul_eq_mul, mul_zero, zero_add] at hc
      exact (mul_nonneg hθ0 hg'1).trans hc
  have hg_nonneg : 0 ≤ g a := by
    rcases le_total a a₀ with ha | ha
    · have hanti : AntitoneOn g (Set.Icc 0 a₀) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 a₀)
          (hg_cont.mono (Icc_subset_Icc_right ha₀_lt_one.le))
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hg_deriv s ⟨hs.1, hs.2.trans ha₀_lt_one⟩).differentiableAt
              |>.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hg_deriv s ⟨hs.1, hs.2.trans ha₀_lt_one⟩).deriv]; exact hg'_le s hs)
      exact hg_a₀.symm.trans_le (hanti ⟨ha0, ha⟩ ⟨ha₀_pos.le, le_rfl⟩ ha)
    · have hmono : MonotoneOn g (Set.Icc a₀ 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a₀ 1) (hg_cont.mono (Icc_subset_Icc_left ha₀_pos.le))
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hg_deriv s ⟨ha₀_pos.trans hs.1, hs.2⟩).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hg_deriv s ⟨ha₀_pos.trans hs.1, hs.2⟩).deriv]; exact hg'_ge s hs)
      exact hg_a₀.symm.trans_le (hmono ⟨le_rfl, ha₀_lt_one.le⟩ ⟨ha, ha1⟩ ha)
  dsimp only [g, α, ps, k] at hg_nonneg; linarith

/-- **Majorization property of Burkholder's Bellman function**: for every $p > 1$ and all
$x, y \in \mathbb{R}$, $|y|^p - (p^* - 1)^p |x|^p \le u_p(x, y)$. -/
theorem abs_rpow_sub_le_burkholderLpBellman {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    |y| ^ p - (burkholderPStar p - 1) ^ p * |x| ^ p ≤ burkholderLpBellman p x y := by
  set r := |x| + |y|; have hr0 : 0 ≤ r := by positivity
  by_cases hr : r = 0
  · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg y]) (abs_nonneg x))
    have hy0 : y = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg x]) (abs_nonneg y))
    simp [hx0, hy0, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr); set a := |x| / r
    have hmul := mul_le_mul_of_nonneg_right
      (burkholderLpBellman_unit_nonneg hp (div_nonneg (abs_nonneg x) hrp.le)
        ((div_le_one hrp).mpr (by linarith [abs_nonneg y]))) (Real.rpow_nonneg hr0 p)
    have h1a : 1 - a = |y| / r := by dsimp [a, r]; rw [sub_div' hrp.ne']; ring
    have hlhs : ((1 - a) ^ p - (burkholderPStar p - 1) ^ p * a ^ p) * r ^ p =
        |y| ^ p - (burkholderPStar p - 1) ^ p * |x| ^ p := by
      rw [h1a, sub_mul, Real.div_rpow (abs_nonneg y) hr0,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hrp p).ne', mul_assoc,
        Real.div_rpow (abs_nonneg x) hr0, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hrp p).ne']
    have hrhs : burkholderAlpha p * (1 - burkholderPStar p * a) * r ^ p =
        burkholderLpBellman p x y := by
      rw [burkholderLpBellman_def]
      have hrsplit : r ^ p = r * r ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add hrp, Real.rpow_one]
      have hlin : (1 - burkholderPStar p * a) * r = |y| - (burkholderPStar p - 1) * |x| := by
        dsimp [a, r]; rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hrp.ne']; ring
      rw [hrsplit]
      calc burkholderAlpha p * (1 - burkholderPStar p * a) * (r * r ^ (p - 1))
          = burkholderAlpha p * ((1 - burkholderPStar p * a) * r) * r ^ (p - 1) := by ring
        _ = burkholderAlpha p * (|y| - (burkholderPStar p - 1) * |x|) * r ^ (p - 1) := by rw [hlin]
    rwa [hlhs, hrhs] at hmul

end Majorization

section ZigZagConcavity

private lemma three_interval_split {a b s₁ s₂ : ℝ} (hab : a ≤ b) :
    let c₁ := max a (min b (min s₁ s₂)); let c₂ := max a (min b (max s₁ s₂))
    a ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ b ∧
    (∀ t ∈ Set.Ioo a c₁, t ≠ s₁ ∧ t ≠ s₂) ∧ (∀ t ∈ Set.Ioo c₁ c₂, t ≠ s₁ ∧ t ≠ s₂) ∧
    (∀ t ∈ Set.Ioo c₂ b, t ≠ s₁ ∧ t ≠ s₂) := by
  intro c₁ c₂
  have hac₁ : a ≤ c₁ := le_max_left _ _
  have hc₁c₂ : c₁ ≤ c₂ := max_le_max_left a (min_le_min_left b min_le_max)
  have hc₂b : c₂ ≤ b := max_le hab (min_le_left _ _)
  refine ⟨hac₁, hc₁c₂, hc₂b, ?_, ?_, ?_⟩
  · intro t ht
    have hlt : t < min s₁ s₂ := ht.2.trans_le <| by
      rcases le_total a (min b (min s₁ s₂)) with h | h
      · rw [show c₁ = min b (min s₁ s₂) from max_eq_right h]; exact min_le_right _ _
      · linarith [show c₁ = a from max_eq_left h, ht.1, ht.2]
    exact ⟨ne_of_lt (hlt.trans_le (min_le_left _ _)), ne_of_lt (hlt.trans_le (min_le_right _ _))⟩
  · intro t ht
    have hgt : min s₁ s₂ < t := (by
      rcases le_total b (min s₁ s₂) with h | h
      · linarith [show c₁ = b from by dsimp [c₁]; rw [min_eq_left h, max_eq_right hab],
          ht.1, ht.2, hc₂b]
      · dsimp [c₁]; rw [min_eq_right h]; exact le_max_right _ _ : min s₁ s₂ ≤ c₁).trans_lt ht.1
    have hlt : t < max s₁ s₂ := ht.2.trans_le <| by
      rcases le_total a (min b (max s₁ s₂)) with h | h
      · rw [show c₂ = min b (max s₁ s₂) from max_eq_right h]; exact min_le_right _ _
      · linarith [show c₂ = a from max_eq_left h, hac₁, ht.1, ht.2]
    rcases le_total s₁ s₂ with h | h
    · rw [min_eq_left h] at hgt; rw [max_eq_right h] at hlt; exact ⟨ne_of_gt hgt, ne_of_lt hlt⟩
    · rw [min_eq_right h] at hgt; rw [max_eq_left h] at hlt; exact ⟨ne_of_lt hlt, ne_of_gt hgt⟩
  · intro t ht
    have hgt : max s₁ s₂ < t := (by
      rcases le_total b (max s₁ s₂) with h | h
      · linarith [show c₂ = b from by dsimp [c₂]; rw [min_eq_left h, max_eq_right hab], ht.1, ht.2]
      · dsimp [c₂]; rw [min_eq_right h]; exact le_max_right _ _ : max s₁ s₂ ≤ c₂).trans_lt ht.1
    exact ⟨ne_of_gt ((le_max_left _ _).trans_lt hgt), ne_of_gt ((le_max_right _ _).trans_lt hgt)⟩

private lemma antitone_of_atMostTwo_breakpoints {D : ℝ → ℝ} (s₁ s₂ : ℝ)
    (hanti : ∀ u v, u < v → (∀ t ∈ Set.Ioo u v, t ≠ s₁ ∧ t ≠ s₂) → AntitoneOn D (Set.Ioo u v))
    (hlim : ∀ s, (∃ Lr, Tendsto D (𝓝[>] s) (𝓝 Lr) ∧ Lr ≤ D s) ∧
      (∃ Ll, Tendsto D (𝓝[<] s) (𝓝 Ll) ∧ D s ≤ Ll)) : Antitone D := by
  have hseg : ∀ u v, u ≤ v → (∀ t ∈ Set.Ioo u v, t ≠ s₁ ∧ t ≠ s₂) → D v ≤ D u := fun u v huv ha ↦ by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · set mid := (u + v) / 2; have hum : u < mid := by dsimp [mid]; linarith
      have hmv : mid < v := by dsimp [mid]; linarith
      obtain ⟨Lr, hLr, hLr_le⟩ := (hlim u).1; obtain ⟨Ll, hLl, hLl_ge⟩ := (hlim v).2
      have h1 : D mid ≤ D u := (ge_of_tendsto hLr <| by
        filter_upwards [Ioo_mem_nhdsGT hum] with t ht
        exact hanti u v hlt ha ⟨ht.1, ht.2.trans hmv⟩ ⟨hum, hmv⟩ ht.2.le).trans hLr_le
      have h2 : D v ≤ D mid := hLl_ge.trans (le_of_tendsto hLl <| by
        filter_upwards [Ioo_mem_nhdsLT hmv] with t ht
        exact hanti u v hlt ha ⟨hum, hmv⟩ ⟨hum.trans ht.1, ht.2⟩ ht.1.le)
      exact h2.trans h1
  intro a b hab
  obtain ⟨h1, h2, h3, ha1, ha2, ha3⟩ := three_interval_split (s₁ := s₁) (s₂ := s₂) hab
  exact ((hseg _ _ h3 ha3).trans (hseg _ _ h2 ha2)).trans (hseg _ _ h1 ha1)

private lemma sub_le_mul_of_atMostTwo_breakpoints {h D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (s₁ s₂ : ℝ) (hcont : ContinuousOn h (Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, t ≠ s₁ → t ≠ s₂ → HasDerivAt h (D t) t)
    (hD_le : ∀ t ∈ Set.Ioo a b, t ≠ s₁ → t ≠ s₂ → D t ≤ D a) : h b - h a ≤ D a * (b - a) := by
  have hseg : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      (∀ t ∈ Set.Ioo u v, t ≠ s₁ ∧ t ≠ s₂) → h v - h u ≤ D a * (v - u) :=
    fun u v hau huv hvb ha ↦ by
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h D hlt
          (hcont.mono (Icc_subset_Icc hau hvb))
          (fun t ht ↦ hderiv t ⟨hau.trans_lt ht.1, ht.2.trans_le hvb⟩ (ha t ht).1 (ha t ht).2)
        have hvu : 0 < v - u := sub_pos.mpr hlt
        rw [show h v - h u = D c * (v - u) by rw [hslope, div_mul_cancel₀ _ hvu.ne']]
        exact mul_le_mul_of_nonneg_right
          (hD_le c ⟨hau.trans_lt hc.1, hc.2.trans_le hvb⟩ (ha c hc).1 (ha c hc).2) hvu.le
  obtain ⟨hc1, hc2, hc3, ha1, ha2, ha3⟩ := three_interval_split (s₁ := s₁) (s₂ := s₂) hab
  linarith [hseg a _ le_rfl hc1 (hc2.trans hc3) ha1, hseg _ _ hc1 hc2 hc3 ha2,
    hseg _ b (hc1.trans hc2) hc3 le_rfl ha3]

private lemma abs_rpow_ge_tangent {p x d : ℝ} (hp : 1 < p) :
    |x| ^ p + p * Real.sign x * |x| ^ (p - 1) * d ≤ |x + d| ^ p := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      have h1 : |a * u + b * v| ≤ a * |u| + b * |v| := (abs_add_le _ _).trans_eq <| by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have h3 := (convexOn_rpow (by linarith : 1 ≤ p)).2 (mem_Ici.mpr (abs_nonneg u))
        (mem_Ici.mpr (abs_nonneg v)) ha hb hab
      simp only [smul_eq_mul] at h3 ⊢
      exact (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans h3⟩
  by_cases hx : x = 0
  · subst hx; simp [Real.zero_rpow (by linarith : p ≠ 0), Real.rpow_nonneg (abs_nonneg d) p]
  · have hderiv : HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * Real.sign x * |x| ^ (p - 1)) x := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · refine (((hasDerivAt_neg x).rpow_const (Or.inl (by linarith))).congr_of_eventuallyEq
          (by filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
              exact congrArg (· ^ p) (abs_of_neg ht))).congr_deriv ?_
        rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · refine (((hasDerivAt_id x).rpow_const (Or.inl hgt.ne')).congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
              exact congrArg (· ^ p) (abs_of_pos ht))).congr_deriv ?_
        rw [Real.sign_of_pos hgt, abs_of_pos hgt]; simp
    have hcomp : HasDerivAt (fun t : ℝ ↦ |x + t * d| ^ p)
        (p * Real.sign x * |x| ^ (p - 1) * d) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x + t * d) d 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const d)
      have hderiv0 : HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * Real.sign x * |x| ^ (p - 1))
          (x + 0 * d) := by simpa using hderiv
      simpa [Function.comp_def] using hderiv0.comp (0 : ℝ) hlin
    have htend : Tendsto (fun t : ℝ ↦ (|x + t * d| ^ p - |x| ^ p) / t) (𝓝[>] 0)
        (𝓝 (p * Real.sign x * |x| ^ (p - 1) * d)) := by
      simpa [smul_eq_mul, div_eq_inv_mul, zero_mul, add_zero] using hcomp.tendsto_slope_zero_right
    have hle : p * Real.sign x * |x| ^ (p - 1) * d ≤ |x + d| ^ p - |x| ^ p :=
      le_of_tendsto htend (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hc : |((1 - t) • x + t • (x + d))| ^ p ≤ (1 - t) • |x| ^ p + t • |x + d| ^ p :=
          hconv.2 (mem_univ x) (mem_univ (x + d)) (by linarith [ht.2]) ht.1.le (by ring)
        simp only [smul_eq_mul] at hc
        rw [show (1 - t) * x + t * (x + d) = x + t * d by ring] at hc
        rw [div_le_iff₀ ht.1]; linarith)
    linarith

private lemma burkholderLpBellman_add_le_of_collinear {p x d ε : ℝ} (hp : 1 < p) (hε : |ε| ≤ 1) :
    burkholderLpBellman p (x + d) (ε * x + ε * d) ≤
      burkholderLpBellman p x (ε * x) +
        burkholderGradX p x (ε * x) * d + burkholderGradY p x (ε * x) * (ε * d) := by
  set k := burkholderPStar p - 1; set α := burkholderAlpha p
  have hk := one_le_burkholderPStar_sub_one hp; have hα := burkholderAlpha_pos hp
  set c := α * (|ε| - k) * (1 + |ε|) ^ (p - 1)
  have hc : c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith)) (Real.rpow_nonneg (by positivity) _)
  have hval : ∀ z : ℝ, burkholderLpBellman p z (ε * z) = c * |z| ^ p := fun z ↦ by
    rw [burkholderLpBellman_def, abs_mul, show |z| + |ε| * |z| = (1 + |ε|) * |z| by ring,
      Real.mul_rpow (by positivity) (abs_nonneg z)]
    by_cases hz : z = 0
    · simp [hz, Real.zero_rpow (by linarith : p ≠ 0)]
    · have hrp : |z| * |z| ^ (p - 1) = |z| ^ p := by
        conv_rhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add (abs_pos.mpr hz), Real.rpow_one]
      dsimp only [c]; linear_combination α * (|ε| - k) * (1 + |ε|) ^ (p - 1) * hrp
  have hgrad : burkholderGradX p x (ε * x) + ε * burkholderGradY p x (ε * x) =
      c * (p * Real.sign x * |x| ^ (p - 1)) := by
    by_cases hx : x = 0
    · simp [hx]
    · have hzp : 0 < |x| := abs_pos.mpr hx; have h1e : 0 < 1 + |ε| := by positivity
      have hr : |x| + |ε * x| = (1 + |ε|) * |x| := by rw [abs_mul]; ring
      have hrne : |x| + |ε * x| ≠ 0 := by rw [hr]; positivity
      rw [burkholderGradX_def, burkholderGradY_def, ite_eq_right hrne, ite_eq_right hrne, hr,
        abs_mul, Real.mul_rpow h1e.le hzp.le]
      have hsign_prod : ε * Real.sign (ε * x) = |ε| * Real.sign x := by
        rcases lt_trichotomy ε 0 with hεn | rfl | hεp
        · rw [abs_of_neg hεn]; rcases lt_or_gt_of_ne hx with hxn | hxp
          · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hεn hxn), Real.sign_of_neg hxn]; ring
          · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hεn hxp), Real.sign_of_pos hxp]; ring
        · simp
        · rw [abs_of_pos hεp]; rcases lt_or_gt_of_ne hx with hxn | hxp
          · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hεp hxn), Real.sign_of_neg hxn]
          · rw [Real.sign_of_pos (mul_pos hεp hxp), Real.sign_of_pos hxp]
      have hpow_x : |x| * |x| ^ (p - 2) = |x| ^ (p - 1) := by
        conv_rhs => rw [show p - 1 = 1 + (p - 2) by ring]
        rw [Real.rpow_add hzp, Real.rpow_one]
      have hpow_e : (1 + |ε|) * (1 + |ε|) ^ (p - 2) = (1 + |ε|) ^ (p - 1) := by
        conv_rhs => rw [show p - 1 = 1 + (p - 2) by ring]
        rw [Real.rpow_add h1e, Real.rpow_one]
      dsimp only [c]
      calc α * Real.sign x * ((p - 1 - k) * (|ε| * |x|) - p * k * |x|) *
              ((1 + |ε|) ^ (p - 2) * |x| ^ (p - 2)) +
            ε * (α * Real.sign (ε * x) * (p * (|ε| * |x|) + (1 - (p - 1) * k) * |x|) *
              ((1 + |ε|) ^ (p - 2) * |x| ^ (p - 2)))
          = α * Real.sign x * ((p - 1 - k) * |ε| - p * k) *
              ((1 + |ε|) ^ (p - 2) * (|x| * |x| ^ (p - 2))) +
            α * (ε * Real.sign (ε * x)) * (p * |ε| + (1 - (p - 1) * k)) *
              ((1 + |ε|) ^ (p - 2) * (|x| * |x| ^ (p - 2))) := by ring
        _ = α * Real.sign x * (p * (|ε| - k)) * ((1 + |ε|) * (1 + |ε|) ^ (p - 2)) *
              (|x| * |x| ^ (p - 2)) := by rw [hsign_prod]; ring
        _ = α * (|ε| - k) * (1 + |ε|) ^ (p - 1) * (p * Real.sign x * |x| ^ (p - 1)) := by
            rw [hpow_e, hpow_x]; ring
  rw [show ε * x + ε * d = ε * (x + d) by ring, hval (x + d), hval x]
  have hmul := mul_le_mul_of_nonpos_left (abs_rpow_ge_tangent (p := p) (x := x) (d := d) hp) hc
  have hcomb : burkholderGradX p x (ε * x) * d + burkholderGradY p x (ε * x) * (ε * d) =
      c * (p * Real.sign x * |x| ^ (p - 1)) * d := by linear_combination d * hgrad
  linarith

private lemma quadratic_form_nonpos {p a b sx sy ε : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) (hε : |ε| ≤ 1) :
    2 * (ε * sy - (burkholderPStar p - 1) * sx) * (sx + ε * sy) * (a + b) +
      (p - 2) * (b - (burkholderPStar p - 1) * a) * (sx + ε * sy) ^ 2 ≤ 0 := by
  set k := burkholderPStar p - 1; set σ := sx * sy * ε
  have hσ2 : σ ^ 2 = ε ^ 2 := by
    calc (sx * sy * ε) ^ 2 = sx ^ 2 * sy ^ 2 * ε ^ 2 := by ring
      _ = ε ^ 2 := by rw [hsx, hsy]; ring
  have hε2 : ε ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ε) hε 2
  have h1mσ2 : 0 ≤ 1 - σ ^ 2 := by linarith
  have h1 : (sx + ε * sy) ^ 2 = 1 + 2 * σ + σ ^ 2 := by
    dsimp [σ]; rw [hσ2]; linear_combination hsx + ε ^ 2 * hsy
  have h2 : (ε * sy - k * sx) * (sx + ε * sy) = σ ^ 2 + (1 - k) * σ - k := by
    dsimp [σ]; rw [hσ2]; linear_combination ε ^ 2 * hsy - k * hsx
  have hquad_id :
      2 * (ε * sy - k * sx) * (sx + ε * sy) * (a + b) +
        (p - 2) * (b - k * a) * (sx + ε * sy) ^ 2 =
      ((2 - (p - 2) * k) * σ ^ 2 + 2 * (1 - (p - 1) * k) * σ - p * k) * a +
        (p * σ ^ 2 + 2 * (p - 1 - k) * σ + (p - 2 - 2 * k)) * b := by
    linear_combination 2 * (a + b) * h2 + (p - 2) * (b - k * a) * h1
  rw [hquad_id]
  rcases le_total 2 p with hp2 | hp2
  · rw [show k = p - 1 by dsimp [k]; rw [burkholderPStar_eq_self_of_two_le hp2],
      show ((2 - (p - 2) * (p - 1)) * σ ^ 2 + 2 * (1 - (p - 1) * (p - 1)) * σ -
          p * (p - 1)) * a +
          (p * σ ^ 2 + 2 * (p - 1 - (p - 1)) * σ + (p - 2 - 2 * (p - 1))) * b =
        -p * (a + b) * (1 - σ ^ 2) - p * (p - 2) * a * (σ + 1) ^ 2 by ring]
    have ht1 : 0 ≤ p * (a + b) * (1 - σ ^ 2) := by positivity
    have hpm2 : 0 ≤ p - 2 := by linarith
    have ht2 : 0 ≤ p * (p - 2) * a * (σ + 1) ^ 2 := by positivity
    linarith
  · have hk_eq : k = (p - 1)⁻¹ := by
      dsimp [k]; rw [burkholderPStar_eq_div_of_le_two hp hp2]
      field_simp [(by linarith : p - 1 ≠ 0)]; ring
    have hkpos : 0 < k := by rw [hk_eq]; positivity
    have hkmul : (p - 1) * k = 1 := by rw [hk_eq]; exact mul_inv_cancel₀ (by linarith)
    have hfac :
        ((2 - (p - 2) * k) * σ ^ 2 + 2 * (1 - (p - 1) * k) * σ - p * k) * a +
          (p * σ ^ 2 + 2 * (p - 1 - k) * σ + (p - 2 - 2 * k)) * b =
        -p * k * (a + b) * (1 - σ ^ 2) - p * k * (2 - p) * b * (σ + 1) ^ 2 := by
      have h2_id : (2 : ℝ) = 2 * (p - 1) * k := by rw [mul_assoc, hkmul, mul_one]
      have hp_id : p = p * (p - 1) * k := by rw [mul_assoc, hkmul, mul_one]
      have hpm1_id : p - 1 = (p - 1) * (p - 1) * k := by rw [mul_assoc, hkmul, mul_one]
      have hpm2_id : p - 2 = (p - 2) * (p - 1) * k := by rw [mul_assoc, hkmul, mul_one]
      rw [show 1 - (p - 1) * k = 0 by linarith]
      calc ((2 - (p - 2) * k) * σ ^ 2 + 2 * 0 * σ - p * k) * a +
              (p * σ ^ 2 + 2 * (p - 1 - k) * σ + (p - 2 - 2 * k)) * b
          = ((2 * (p - 1) * k - (p - 2) * k) * σ ^ 2 - p * k) * a +
              (p * (p - 1) * k * σ ^ 2 + 2 * ((p - 1) * (p - 1) * k - k) * σ +
                ((p - 2) * (p - 1) * k - 2 * k)) * b := by
            rw [← h2_id, ← hp_id, ← hpm1_id, ← hpm2_id]; ring
        _ = -p * k * (a + b) * (1 - σ ^ 2) - p * k * (2 - p) * b * (σ + 1) ^ 2 := by ring
    rw [hfac]
    have ht1 : 0 ≤ p * k * (a + b) * (1 - σ ^ 2) := by positivity
    have h2mp : 0 ≤ 2 - p := by linarith
    have ht2 : 0 ≤ p * k * (2 - p) * b * (σ + 1) ^ 2 := by positivity
    linarith

private lemma hasDerivAt_abs_linear {c m t : ℝ} (h : c + m * t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ |c + m * s|) (m * Real.sign (c + m * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c + m * s) m t := by
    simpa using (hasDerivAt_const t c).fun_add ((hasDerivAt_id t).const_mul m)
  have hcont : Continuous (fun s : ℝ ↦ c + m * s) :=
    continuous_const.add (continuous_const.mul continuous_id)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · refine (hlin.fun_neg.congr_of_eventuallyEq
      (by filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
          exact abs_of_neg hs)).congr_deriv ?_; rw [Real.sign_of_neg hlt]; ring
  · refine (hlin.congr_of_eventuallyEq
      (by filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
          exact abs_of_pos hs)).congr_deriv ?_; rw [Real.sign_of_pos hgt]; ring

private lemma sign_linear_mul_tendsto {c m s : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hm : c + m * s = 0 → m ≠ 0) (hf0 : c + m * s = 0 → f s ≤ 0) :
    (∃ Lr, Tendsto (fun t ↦ m * Real.sign (c + m * t) * f t) (𝓝[>] s) (𝓝 Lr) ∧
      Lr ≤ m * Real.sign (c + m * s) * f s) ∧
    (∃ Ll, Tendsto (fun t ↦ m * Real.sign (c + m * t) * f t) (𝓝[<] s) (𝓝 Ll) ∧
      m * Real.sign (c + m * s) * f s ≤ Ll) := by
  have hcont : Continuous (fun t : ℝ ↦ c + m * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  rcases lt_trichotomy (c + m * s) 0 with hlt | heq | hgt
  · have htend : Tendsto (fun t ↦ m * Real.sign (c + m * t) * f t) (𝓝 s)
        (𝓝 (m * Real.sign (c + m * s) * f s)) := by
      rw [Real.sign_of_neg hlt]
      refine (continuous_const.mul hf).continuousAt.tendsto.congr' ?_
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)] with t ht
      rw [Real.sign_of_neg ht]; rfl
    exact ⟨⟨_, htend.mono_left nhdsWithin_le_nhds, le_rfl⟩,
      ⟨_, htend.mono_left nhdsWithin_le_nhds, le_rfl⟩⟩
  · have hfs : f s ≤ 0 := hf0 heq; have hmne : m ≠ 0 := hm heq
    refine ⟨⟨|m| * f s, ?_, by rw [heq, Real.sign_zero, mul_zero, zero_mul]
                               exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg m) hfs⟩,
            ⟨-|m| * f s, ?_, by rw [heq, Real.sign_zero, mul_zero, zero_mul]
                                linarith [mul_nonpos_of_nonneg_of_nonpos (abs_nonneg m) hfs]⟩⟩
    · refine ((continuous_const.mul hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hts : 0 < t - s := sub_pos.mpr (mem_Ioi.mp ht)
      rw [show c + m * t = m * (t - s) by linear_combination heq]
      rcases lt_or_gt_of_ne hmne with hmn | hmp
      · simp only [Pi.mul_apply, Real.sign_of_neg (mul_neg_of_neg_of_pos hmn hts), abs_of_neg hmn]
        ring
      · simp only [Pi.mul_apply, Real.sign_of_pos (mul_pos hmp hts), abs_of_pos hmp]; ring
    · refine ((continuous_const.mul hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hts : t - s < 0 := sub_neg.mpr (mem_Iio.mp ht)
      rw [show c + m * t = m * (t - s) by linear_combination heq]
      rcases lt_or_gt_of_ne hmne with hmn | hmp
      · simp only [Pi.mul_apply, Real.sign_of_pos (mul_pos_of_neg_of_neg hmn hts), abs_of_neg hmn]
        ring
      · simp only [Pi.mul_apply, Real.sign_of_neg (mul_neg_of_pos_of_neg hmp hts), abs_of_pos hmp]
        ring
  · have htend : Tendsto (fun t ↦ m * Real.sign (c + m * t) * f t) (𝓝 s)
        (𝓝 (m * Real.sign (c + m * s) * f s)) := by
      rw [Real.sign_of_pos hgt]
      refine (continuous_const.mul hf).continuousAt.tendsto.congr' ?_
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with t ht
      rw [Real.sign_of_pos ht]; rfl
    exact ⟨⟨_, htend.mono_left nhdsWithin_le_nhds, le_rfl⟩,
      ⟨_, htend.mono_left nhdsWithin_le_nhds, le_rfl⟩⟩

private lemma burkholderLpBellman_add_le_of_pos {p x y d ε : ℝ} (hp : 1 < p) (hd : 0 < d)
    (hε : |ε| ≤ 1) :
    burkholderLpBellman p (x + d) (y + ε * d) ≤
      burkholderLpBellman p x y + burkholderGradX p x y * d + burkholderGradY p x y * (ε * d) := by
  by_cases hcol : y = ε * x
  · rw [hcol]; exact burkholderLpBellman_add_le_of_collinear hp hε
  set k := burkholderPStar p - 1; set α := burkholderAlpha p; have hα := burkholderAlpha_pos hp
  set X : ℝ → ℝ := fun t ↦ x + 1 * t; set Y : ℝ → ℝ := fun t ↦ y + ε * t
  set r : ℝ → ℝ := fun t ↦ |X t| + |Y t|; set h : ℝ → ℝ := fun t ↦ burkholderLpBellman p (X t) (Y t)
  set D : ℝ → ℝ := fun t ↦ burkholderGradX p (X t) (Y t) + ε * burkholderGradY p (X t) (Y t)
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t ↦ lt_of_le_of_ne (by positivity) fun heq ↦ hcol <| by
    have hX0 : X t = 0 :=
      abs_eq_zero.mp <| le_antisymm (by linarith [abs_nonneg (Y t)]) (abs_nonneg _)
    have hY0 : Y t = 0 :=
      abs_eq_zero.mp <| le_antisymm (by linarith [abs_nonneg (X t)]) (abs_nonneg _)
    dsimp [X, Y] at hX0 hY0; linear_combination hY0 - ε * hX0
  set s₁ : ℝ := -x; set s₂ : ℝ := if ε = 0 then -x else -y / ε
  have hne_XY : ∀ t, t ≠ s₁ → t ≠ s₂ → X t ≠ 0 ∧ Y t ≠ 0 := fun t ht1 ht2 ↦
    ⟨fun h0 ↦ ht1 (by dsimp [X, s₁] at h0 ⊢; linarith), fun h0 ↦ by
      by_cases hε0 : ε = 0
      · apply hcol; dsimp [Y] at h0; rw [hε0, zero_mul, add_zero] at h0; rw [hε0, zero_mul, h0]
      · apply ht2; dsimp [Y, s₂] at h0 ⊢; rw [ite_eq_right hε0]; field_simp [hε0]; linarith⟩
  have hderiv_h : ∀ t, X t ≠ 0 → Y t ≠ 0 → HasDerivAt h (D t) t := fun t hXt hYt ↦ by
    have hda := hasDerivAt_abs_linear hXt; have hdb := hasDerivAt_abs_linear hYt
    have hd_rpow := ((hda.fun_add hdb).rpow_const (Or.inl (hr_pos t).ne')).congr_deriv
      (by rw [show p - 1 - 1 = p - 2 by ring])
    refine (((hdb.fun_sub (hda.const_mul k)).const_mul α).fun_mul hd_rpow).congr_deriv ?_
    dsimp [D]; rw [burkholderGradX_def, burkholderGradY_def, ite_eq_right (hr_pos t).ne',
      ite_eq_right (hr_pos t).ne']
    have hrpow_eq : r t ^ (p - 1) = r t * r t ^ (p - 2) := by
      conv_lhs => rw [show p - 1 = 1 + (p - 2) by ring]
      rw [Real.rpow_add (hr_pos t), Real.rpow_one]
    rw [hrpow_eq]; dsimp [r, α, k]; ring
  have hderiv_D : ∀ t, X t ≠ 0 → Y t ≠ 0 →
      HasDerivAt D (α * (p - 1) * r t ^ (p - 3) *
        (2 * (ε * Real.sign (Y t) - k * Real.sign (X t)) *
          (Real.sign (X t) + ε * Real.sign (Y t)) * r t +
          (p - 2) * (|Y t| - k * |X t|) * (Real.sign (X t) + ε * Real.sign (Y t)) ^ 2)) t :=
    fun t hXt hYt ↦ by
      set sx := Real.sign (X t); set sy := Real.sign (Y t)
      have hconst : ∀ {c m : ℝ}, c + m * t ≠ 0 →
          (fun s ↦ Real.sign (c + m * s)) =ᶠ[𝓝 t] fun _ ↦ Real.sign (c + m * t) :=
        fun {c m} hne ↦ by
          have hc : Continuous (fun s : ℝ ↦ c + m * s) :=
            continuous_const.add (continuous_const.mul continuous_id)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
            rw [Real.sign_of_neg hs, Real.sign_of_neg hlt]
          · filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
            rw [Real.sign_of_pos hs, Real.sign_of_pos hgt]
      have hD_eq : D =ᶠ[𝓝 t] fun s ↦
          α * ((ε * sy - k * sx) * r s + (p - 1) * (|Y s| - k * |X s|) * (sx + ε * sy)) *
            r s ^ (p - 2) := by
        filter_upwards [hconst hXt, hconst hYt] with s hsx hsy
        dsimp [D]; rw [burkholderGradX_def, burkholderGradY_def, ite_eq_right (hr_pos s).ne',
          ite_eq_right (hr_pos s).ne', hsx, hsy]; dsimp [r, α, k, sx, sy]; ring
      have hda : HasDerivAt (fun s ↦ |X s|) sx t := by
        convert hasDerivAt_abs_linear hXt using 1; simp [sx, X]
      have hdb := hasDerivAt_abs_linear hYt; have hdr := hda.fun_add hdb
      have hf1 : HasDerivAt
          (fun s ↦ α * ((ε * sy - k * sx) * r s + (p - 1) * (|Y s| - k * |X s|) * (sx + ε * sy)))
          (α * (p * (ε * sy - k * sx) * (sx + ε * sy))) t :=
        (((hdr.const_mul (ε * sy - k * sx)).fun_add
          (((hdb.fun_sub (hda.const_mul k)).const_mul (p - 1)).mul_const
            (sx + ε * sy))).const_mul α).congr_deriv (by dsimp [sy]; ring)
      have hf2 : HasDerivAt (fun s ↦ r s ^ (p - 2))
          ((p - 2) * r t ^ (p - 3) * (sx + ε * sy)) t :=
        (hdr.rpow_const (Or.inl (hr_pos t).ne')).congr_deriv (by
          rw [show p - 2 - 1 = p - 3 by ring]; dsimp [sy]; ring)
      refine ((hf1.fun_mul hf2).congr_of_eventuallyEq hD_eq).congr_deriv ?_
      have hrpow_eq : r t ^ (p - 2) = r t * r t ^ (p - 3) := by
        conv_lhs => rw [show p - 2 = 1 + (p - 3) by ring]
        rw [Real.rpow_add (hr_pos t), Real.rpow_one]
      rw [hrpow_eq]; dsimp [sx, sy]; ring
  have hD_anti : Antitone D := by
    refine antitone_of_atMostTwo_breakpoints s₁ s₂ ?_ ?_
    · intro u v _ havoid
      refine antitoneOn_of_deriv_nonpos (convex_Ioo u v)
        (fun t ht ↦ let h := hne_XY t (havoid t ht).1 (havoid t ht).2
          (hderiv_D t h.1 h.2).continuousAt.continuousWithinAt)
        (fun t ht ↦ by rw [interior_Ioo] at ht; let h := hne_XY t (havoid t ht).1 (havoid t ht).2
                       exact (hderiv_D t h.1 h.2).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ioo] at ht; have hne := hne_XY t (havoid t ht).1 (havoid t ht).2
          rw [(hderiv_D t hne.1 hne.2).deriv]
          have hsx2 : Real.sign (X t) ^ 2 = 1 := by
            rcases Real.sign_apply_eq_of_ne_zero (X t) hne.1 with h | h <;> simp [h]
          have hsy2 : Real.sign (Y t) ^ 2 = 1 := by
            rcases Real.sign_apply_eq_of_ne_zero (Y t) hne.2 with h | h <;> simp [h]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg hα.le (by linarith)) (Real.rpow_nonneg (hr_pos t).le _))
            (quadratic_form_nonpos hp (abs_nonneg (X t)) (abs_nonneg (Y t)) hsx2 hsy2 hε))
    · intro s
      have hXc : Continuous (fun t ↦ |X t|) :=
        continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id))
      have hYc : Continuous (fun t ↦ |Y t|) :=
        continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id))
      set fX : ℝ → ℝ := fun t ↦ α * ((p - 1 - k) * |Y t| - p * k * |X t|) * r t ^ (p - 2)
      set fY : ℝ → ℝ := fun t ↦ α * (p * |Y t| + (1 - (p - 1) * k) * |X t|) * r t ^ (p - 2)
      have hfX_cont : Continuous fX :=
        (continuous_const.mul ((continuous_const.mul hYc).sub (continuous_const.mul hXc))).mul
          ((hXc.add hYc).rpow_const fun t ↦ Or.inl (hr_pos t).ne')
      have hfY_cont : Continuous fY :=
        (continuous_const.mul ((continuous_const.mul hYc).add (continuous_const.mul hXc))).mul
          ((hXc.add hYc).rpow_const fun t ↦ Or.inl (hr_pos t).ne')
      have hD_split : D = fun t ↦ 1 * Real.sign (X t) * fX t + ε * Real.sign (Y t) * fY t := by
        ext t; dsimp [D, fX, fY]
        rw [burkholderGradX_def, burkholderGradY_def, ite_eq_right (hr_pos t).ne',
          ite_eq_right (hr_pos t).ne']
        dsimp [r, α, k]; ring
      obtain ⟨⟨L₁, hL₁, hL₁le⟩, ⟨M₁, hM₁, hM₁ge⟩⟩ := sign_linear_mul_tendsto (c := x) (m := 1)
        (s := s) hfX_cont (fun _ ↦ one_ne_zero) (fun hXs ↦ by
          dsimp [fX, X] at hXs ⊢; rw [hXs, abs_zero, mul_zero, sub_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα.le
            (mul_nonpos_of_nonpos_of_nonneg (p_sub_one_sub_k_nonpos hp) (abs_nonneg _)))
            (Real.rpow_nonneg (hr_pos s).le _))
      obtain ⟨⟨L₂, hL₂, hL₂le⟩, ⟨M₂, hM₂, hM₂ge⟩⟩ := sign_linear_mul_tendsto (c := y) (m := ε)
        (s := s) hfY_cont
        (fun hYs hε0 ↦ hcol (by rw [hε0, zero_mul, add_zero] at hYs; rw [hε0, zero_mul, hYs]))
        (fun hYs ↦ by
          dsimp [fY, Y] at hYs ⊢; rw [hYs, abs_zero, mul_zero, zero_add]
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hα.le
              (mul_nonpos_of_nonpos_of_nonneg (one_sub_mul_k_nonpos hp) (abs_nonneg _)))
            (Real.rpow_nonneg (hr_pos s).le _))
      rw [hD_split]
      exact ⟨⟨L₁ + L₂, hL₁.add hL₂, by linarith⟩, ⟨M₁ + M₂, hM₁.add hM₂, by linarith⟩⟩
  have hh_cont : ContinuousOn h (Icc 0 d) :=
    ((continuous_const.mul ((continuous_abs.comp continuous_snd).sub
      (continuous_const.mul (continuous_abs.comp continuous_fst)))).mul
      (((continuous_abs.comp continuous_fst).add
        (continuous_abs.comp continuous_snd)).rpow_const fun _ ↦ Or.inr (by linarith))).comp
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        (continuous_const.add (continuous_const.mul continuous_id))) |>.continuousOn
  have hmain := sub_le_mul_of_atMostTwo_breakpoints hd.le s₁ s₂ hh_cont
    (fun t _ ht1 ht2 ↦ hderiv_h t (hne_XY t ht1 ht2).1 (hne_XY t ht1 ht2).2)
    (fun t ht _ _ ↦ hD_anti ht.1.le)
  dsimp [h, D, X, Y] at hmain; simp only [one_mul, add_zero, mul_zero, sub_zero] at hmain; linarith

/-- **Zig-zag concavity / supergradient inequality for Burkholder's Bellman function**: for every
$p > 1$ and all $x, y, d, e \in \mathbb{R}$ satisfying $|e| \le |d|$,
$u_p(x + d, y + e) \le u_p(x, y) + A_p(x, y) d + B_p(x, y) e$. -/
theorem burkholderLpBellman_add_le {p x y d e : ℝ} (hp : 1 < p) (hed : |e| ≤ |d|) :
    burkholderLpBellman p (x + d) (y + e) ≤
      burkholderLpBellman p x y + burkholderGradX p x y * d + burkholderGradY p x y * e := by
  rcases lt_trichotomy d 0 with hdn | rfl | hdp
  · have hε : |(-e) / (-d)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr (neg_ne_zero.mpr hdn.ne))]; simpa using hed
    have h := burkholderLpBellman_add_le_of_pos (x := -x) (y := -y) (d := -d) (ε := (-e) / (-d))
      hp (neg_pos.mpr hdn) hε
    rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hdn.ne),
      show burkholderLpBellman p (-x + -d) (-y + -e) = burkholderLpBellman p (x + d) (y + e) by
        rw [show -x + -d = -(x + d) by ring, show -y + -e = -(y + e) by ring,
          burkholderLpBellman_neg],
      burkholderLpBellman_neg, burkholderGradX_neg, burkholderGradY_neg] at h
    linarith
  · have he0 : e = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hed) (abs_nonneg e))
    simp [he0]
  · have hε : |e / d| ≤ 1 := by rw [abs_div, div_le_one (abs_pos.mpr hdp.ne')]; exact hed
    have h := burkholderLpBellman_add_le_of_pos (x := x) (y := y) (d := d) (ε := e / d) hp hdp hε
    rwa [div_mul_cancel₀ _ hdp.ne'] at h

end ZigZagConcavity

end MeasureTheory

end
