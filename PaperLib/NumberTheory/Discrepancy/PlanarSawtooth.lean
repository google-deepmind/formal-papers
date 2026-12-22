module

public import PaperLib.NumberTheory.Discrepancy.PlanarHalfSpace
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Sawtooth Double-Box Smoothing, Universal Sandwich, and Fourier Decay

This module develops the one-dimensional periodic sawtooth smoothing and Fourier decay estimates
underlying planar half-space discrepancy bounds (cf. W. W. L. Chen and G. Travaglini, "An $L^1$
estimate for half-space discrepancy", *Acta Arithmetica* 146 (2011), no. 3, 203–214,
`doi:10.4064/aa146-3-1`):

1. **Periodic sawtooth and clamped-ramp rounding (`planarSawtooth`,
   `clampedRamp_floor_add_half_sub_clampedRamp`)**: for $\psi(x) = \mathrm{fract}(x) - 1 / 2$ and
   integer $L \ge 1$, the rounding discrepancy
   $\mathrm{clamp}_L(\lfloor w + 1 / 2 \rfloor) - \mathrm{clamp}_L(w)$ equals $-\psi(w + 1 / 2)$
   for $w \in [0, L)$ and vanishes identically outside $[0, L)$.
2. **Double-box convolution smoothing (`doubleBoxSawtooth`, `doubleBoxSawtooth_sandwich`)**:
   convolving $\psi$ twice with the normalized symmetric box kernel on $[-\delta, \delta]$
   ($\delta > 0$) yields a continuous $1$-periodic function $\psi_2$ satisfying the universal
   pointwise sandwich
   $$\psi_2(x + 2\delta) - 2\delta \le \psi(x) \le \psi_2(x - 2\delta) + 2\delta$$
   at every $x \in \mathbb{R}$ (including integer jump discontinuities of $\psi$).
3. **Fourier series on `UnitAddCircle` and decay weights (`doubleBoxCircle`,
   `norm_fourierCoeff_doubleBoxCircle_le`, `summable_fourierCoeff_doubleBoxCircle`,
   `fourierDecayWeight`, `tsum_fourierDecayWeight_le`)**: lifting $\psi_2$ to
   $C(\mathbb{R} / \mathbb{Z}, \mathbb{C})$ gives vanishing zero mode, exact nonzero Fourier
   coefficients $-\frac{1}{2\pi i m} \bigl(\frac{\sin(2\pi m \delta)}{2\pi m \delta}\bigr)^2$,
   cubic $O(|m|^{-3})$ summability, and an explicit $O(\log L)$ bound for the associated decay
   weights at $\delta = 1 / (2L)$.

## Main declarations

- `NumberTheory.Discrepancy.planarSawtooth`,
  `NumberTheory.Discrepancy.clampedRamp_floor_add_half_sub_clampedRamp`
- `NumberTheory.Discrepancy.doubleBoxSawtooth`,
  `NumberTheory.Discrepancy.continuous_doubleBoxSawtooth`,
  `NumberTheory.Discrepancy.doubleBoxSawtooth_periodic`,
  `NumberTheory.Discrepancy.doubleBoxSawtooth_sandwich`
- `NumberTheory.Discrepancy.doubleBoxCircle`,
  `NumberTheory.Discrepancy.fourierCoeff_doubleBoxCircle_zero`,
  `NumberTheory.Discrepancy.fourierCoeff_doubleBoxCircle_ne_zero`,
  `NumberTheory.Discrepancy.norm_fourierCoeff_doubleBoxCircle_le`,
  `NumberTheory.Discrepancy.summable_fourierCoeff_doubleBoxCircle`
- `NumberTheory.Discrepancy.fourierDecayWeight`,
  `NumberTheory.Discrepancy.summable_fourierDecayWeight`,
  `NumberTheory.Discrepancy.tsum_fourierDecayWeight_le`

## References

* Jonathan Niles-Weed, Jacob Shkrob, *Nearly sharp comparison results for sliced and max-sliced
  Wasserstein distances*, arXiv:2608.13374 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Real Complex
open scoped BigOperators ENNReal Interval

namespace NumberTheory.Discrepancy

/-! ### 1. Periodic Sawtooth Function and Clamped-Ramp Rounding Identity -/

/-- The $1$-periodic zero-mean sawtooth function $\psi(x) = \mathrm{fract}(x) - 1 / 2$. -/
def planarSawtooth (x : ℝ) : ℝ :=
  Int.fract x - 1 / 2

/-- Definitional equation for `planarSawtooth`. -/
theorem planarSawtooth_def (x : ℝ) : planarSawtooth x = Int.fract x - 1 / 2 := by
  rw [planarSawtooth]

@[simp, grind =]
theorem planarSawtooth_apply (x : ℝ) : planarSawtooth x = x - (Int.floor x : ℝ) - 1 / 2 := by
  rw [planarSawtooth_def, Int.fract]

/-- Periodicity of `planarSawtooth` with period $1$. -/
theorem planarSawtooth_periodic : Function.Periodic planarSawtooth 1 := fun x ↦ by
  rw [planarSawtooth_def, planarSawtooth_def, Int.fract_add_one]

/-- Integer-translation invariance of `planarSawtooth`. -/
theorem planarSawtooth_add_int (x : ℝ) (n : ℤ) :
    planarSawtooth (x + (n : ℝ)) = planarSawtooth x := by
  simpa only [mul_one] using planarSawtooth_periodic.int_mul n x

/-- Pointwise bound $|\psi(x)| \le 1 / 2$. -/
theorem abs_planarSawtooth_le_half (x : ℝ) : |planarSawtooth x| ≤ 1 / 2 := by
  rw [planarSawtooth_def, abs_le]
  exact ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩

/-- Borel measurability of `planarSawtooth`. -/
theorem measurable_planarSawtooth : Measurable planarSawtooth :=
  measurable_fract.sub measurable_const

/-- Exact localization of clamped-ramp nearest-integer rounding: for every integer $L \ge 1$ and
every $w \in \mathbb{R}$, $\mathrm{clamp}_L(\lfloor w + 1 / 2 \rfloor) - \mathrm{clamp}_L(w)$
equals $-\psi(w + 1 / 2)$ on $[0, L)$ and $0$ outside $[0, L)$. -/
theorem clampedRamp_floor_add_half_sub_clampedRamp {L_nat : ℕ} (hL : 1 ≤ L_nat) (w : ℝ) :
    clampedRamp (L_nat : ℝ) ((Int.floor (w + 1 / 2) : ℤ) : ℝ) - clampedRamp (L_nat : ℝ) w =
      if 0 ≤ w ∧ w < (L_nat : ℝ) then -planarSawtooth (w + 1 / 2) else 0 := by
  have hL_pos : (0 : ℝ) < (L_nat : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  set m : ℤ := Int.floor (w + 1 / 2)
  have hm_le : (m : ℝ) ≤ w + 1 / 2 := Int.floor_le (w + 1 / 2)
  have hlt_m : w + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (w + 1 / 2)
  split_ifs with hw
  · have hm_nonneg : (0 : ℤ) ≤ m := by
      have hltZ : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hw.1] : (-1 : ℝ) < (m : ℝ))
      omega
    have hm_le_L : m ≤ (L_nat : ℤ) := by
      have hltZ : m < (L_nat : ℤ) + 1 := by
        exact_mod_cast (by linarith [hw.2] : (m : ℝ) < (L_nat : ℝ) + 1)
      omega
    have hm_R_nonneg : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_nonneg
    have hm_R_le_L : (m : ℝ) ≤ (L_nat : ℝ) := by exact_mod_cast hm_le_L
    rw [clampedRamp_def, min_eq_right hm_R_le_L, max_eq_right hm_R_nonneg,
      clampedRamp_def, min_eq_right hw.2.le, max_eq_right hw.1, planarSawtooth_apply]
    change (m : ℝ) - w = -(w + 1 / 2 - (m : ℝ) - 1 / 2)
    ring
  · rcases lt_or_ge w 0 with hw_neg | hw_ge0
    · have hm_le0 : m ≤ 0 := by
        have hltZ : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
        omega
      have hm_R_le0 : (m : ℝ) ≤ 0 := by exact_mod_cast hm_le0
      rw [clampedRamp_def, min_eq_right (hm_R_le0.trans hL_pos.le), max_eq_left hm_R_le0,
        clampedRamp_def, min_eq_right (hw_neg.le.trans hL_pos.le), max_eq_left hw_neg.le,
        sub_self]
    · have hw_ge_L : (L_nat : ℝ) ≤ w := not_lt.mp fun hlt ↦ hw ⟨hw_ge0, hlt⟩
      have hm_ge_L : (L_nat : ℤ) ≤ m := by
        have hltZ : (L_nat : ℤ) - 1 < m := by
          exact_mod_cast (by push_cast; linarith : ((L_nat : ℤ) : ℝ) - 1 < (m : ℝ))
        omega
      have hm_R_ge_L : (L_nat : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_L
      rw [clampedRamp_def, min_eq_left hm_R_ge_L, max_eq_right hL_pos.le,
        clampedRamp_def, min_eq_left hw_ge_L, max_eq_right hL_pos.le, sub_self]

/-! ### 2. Double-Box Convolution Smoothing and Universal Sandwich -/

private lemma planarSawtooth_add_le (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    planarSawtooth (x + r) ≤ planarSawtooth x + r := by
  simp only [planarSawtooth_apply]
  have hmono : (Int.floor x : ℝ) ≤ (Int.floor (x + r) : ℝ) := by
    exact_mod_cast Int.floor_mono (by linarith : x ≤ x + r)
  linarith

private lemma planarSawtooth_sub_ge (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    planarSawtooth x - r ≤ planarSawtooth (x - r) := by
  have h := planarSawtooth_add_le (x - r) hr
  rw [sub_add_cancel] at h
  linarith

private def singleBoxSawtooth (δ x : ℝ) : ℝ :=
  (1 / (2 * δ)) * ∫ u in (-δ)..δ, planarSawtooth (x + u)

/-- Double-box average $\psi_2(x) = \frac{1}{(2\delta)^2} \int_{-\delta}^\delta
\int_{-\delta}^\delta \psi(x + v + u)\,du\,dv$ of `planarSawtooth`. -/
def doubleBoxSawtooth (δ x : ℝ) : ℝ :=
  (1 / (2 * δ) ^ 2) * ∫ v in (-δ)..δ, ∫ u in (-δ)..δ, planarSawtooth (x + v + u)

/-- Definitional equation for `doubleBoxSawtooth`. -/
theorem doubleBoxSawtooth_def (δ x : ℝ) :
    doubleBoxSawtooth δ x =
      (1 / (2 * δ) ^ 2) * ∫ v in (-δ)..δ, ∫ u in (-δ)..δ, planarSawtooth (x + v + u) := by
  rw [doubleBoxSawtooth]

private lemma intervalIntegrable_planarSawtooth_shift (c a b : ℝ) :
    IntervalIntegrable (fun u ↦ planarSawtooth (c + u)) volume a b := by
  rw [intervalIntegrable_iff]
  have hfin : volume (Set.uIoc a b) < ⊤ := by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top
  exact IntegrableOn.of_bound hfin
    (measurable_planarSawtooth.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    (1 / 2) (Filter.Eventually.of_forall fun u ↦ abs_planarSawtooth_le_half (c + u))

private lemma singleBoxSawtooth_eq_sub (δ x : ℝ) :
    singleBoxSawtooth δ x = (1 / (2 * δ)) * ∫ t in (x - δ)..(x + δ), planarSawtooth t := by
  rw [singleBoxSawtooth]
  congr 1
  simpa [sub_eq_add_neg] using
    intervalIntegral.integral_comp_add_left planarSawtooth x (a := -δ) (b := δ)

private lemma lipschitz_singleBoxSawtooth {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |singleBoxSawtooth δ x - singleBoxSawtooth δ y| ≤ (1 / (2 * δ)) * |x - y| := by
  have hint (a b : ℝ) : IntervalIntegrable planarSawtooth volume a b := by
    simpa only [zero_add] using intervalIntegrable_planarSawtooth_shift 0 a b
  rw [singleBoxSawtooth_eq_sub δ x, singleBoxSawtooth_eq_sub δ y, ← mul_sub]
  have hid : (∫ t in (x - δ)..(x + δ), planarSawtooth t) -
      (∫ t in (y - δ)..(y + δ), planarSawtooth t) =
      (∫ t in (y + δ)..(x + δ), planarSawtooth t) -
        (∫ t in (y - δ)..(x - δ), planarSawtooth t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (x - δ) (y - δ))
      (hint (y - δ) (x + δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (y - δ) (y + δ))
      (hint (y + δ) (x + δ))
    have hsym := intervalIntegral.integral_symm (y - δ) (x - δ)
      (f := planarSawtooth) (μ := volume)
    linarith
  have hbnd (a b : ℝ) : |∫ t in a..b, planarSawtooth t| ≤ (1 / 2) * |b - a| := by
    have hu : IntegrableOn (fun t ↦ ‖planarSawtooth t‖) (Set.uIoc a b) :=
      (intervalIntegrable_iff.mp (hint a b)).norm
    calc |∫ t in a..b, planarSawtooth t|
        = ‖∫ t in a..b, planarSawtooth t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.uIoc a b, ‖planarSawtooth t‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ _t in Set.uIoc a b, (1 / 2 : ℝ) := by
          refine setIntegral_mono_on hu
            (integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top))
            measurableSet_uIoc fun t _ ↦ ?_
          simpa [Real.norm_eq_abs] using abs_planarSawtooth_le_half t
      _ = (1 / 2) * |b - a| := by
          rw [setIntegral_const, Measure.real, Real.volume_uIoc,
            ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, mul_comm]
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * δ))]
  have htri : |(∫ t in (y + δ)..(x + δ), planarSawtooth t) -
      (∫ t in (y - δ)..(x - δ), planarSawtooth t)| ≤ |x - y| := by
    calc |(∫ t in (y + δ)..(x + δ), planarSawtooth t) -
            (∫ t in (y - δ)..(x - δ), planarSawtooth t)|
        ≤ |∫ t in (y + δ)..(x + δ), planarSawtooth t| +
            |∫ t in (y - δ)..(x - δ), planarSawtooth t| := abs_sub _ _
      _ ≤ (1 / 2) * |(x + δ) - (y + δ)| + (1 / 2) * |(x - δ) - (y - δ)| :=
          add_le_add (hbnd _ _) (hbnd _ _)
      _ = |x - y| := by
          rw [show (x + δ) - (y + δ) = x - y by ring,
            show (x - δ) - (y - δ) = x - y by ring]
          ring
  exact mul_le_mul_of_nonneg_left htri (by positivity)

private lemma continuous_singleBoxSawtooth {δ : ℝ} (hδ : 0 < δ) :
    Continuous (singleBoxSawtooth δ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨2 * δ * ε, by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |singleBoxSawtooth δ y - singleBoxSawtooth δ x|
      ≤ (1 / (2 * δ)) * |y - x| := lipschitz_singleBoxSawtooth hδ y x
    _ < (1 / (2 * δ)) * (2 * δ * ε) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := by field_simp [hδ.ne']

private lemma doubleBoxSawtooth_eq_singleBox (δ x : ℝ) :
    doubleBoxSawtooth δ x = (1 / (2 * δ)) * ∫ v in (-δ)..δ, singleBoxSawtooth δ (x + v) := by
  rw [doubleBoxSawtooth_def]
  simp only [singleBoxSawtooth, intervalIntegral.integral_const_mul]
  ring

/-- Continuity of `doubleBoxSawtooth δ` for every $\delta > 0$. -/
theorem continuous_doubleBoxSawtooth {δ : ℝ} (hδ : 0 < δ) :
    Continuous (doubleBoxSawtooth δ) := by
  have heq : doubleBoxSawtooth δ = fun x ↦
      (1 / (2 * δ)) * ∫ v in (-δ)..δ, singleBoxSawtooth δ (x + v) :=
    funext (doubleBoxSawtooth_eq_singleBox δ)
  rw [heq, Metric.continuous_iff]
  intro x ε hε
  refine ⟨2 * δ * ε, by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hcont_s := continuous_singleBoxSawtooth hδ
  have hiy : IntervalIntegrable (fun v ↦ singleBoxSawtooth δ (y + v)) volume (-δ) δ :=
    (hcont_s.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hix : IntervalIntegrable (fun v ↦ singleBoxSawtooth δ (x + v)) volume (-δ) δ :=
    (hcont_s.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [← mul_sub, ← intervalIntegral.integral_sub hiy hix,
    abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * δ))]
  have hint_le : |∫ v in (-δ)..δ, (singleBoxSawtooth δ (y + v) - singleBoxSawtooth δ (x + v))| ≤
      |y - x| := by
    calc |∫ v in (-δ)..δ, (singleBoxSawtooth δ (y + v) - singleBoxSawtooth δ (x + v))|
        ≤ ∫ v in (-δ)..δ, |singleBoxSawtooth δ (y + v) - singleBoxSawtooth δ (x + v)| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _v in (-δ)..δ, (1 / (2 * δ)) * |y - x| := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (((hcont_s.comp (continuous_const.add continuous_id)).sub
              (hcont_s.comp (continuous_const.add continuous_id))).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun v _ ↦ ?_
          simpa [show (y + v) - (x + v) = y - x by ring] using
            lipschitz_singleBoxSawtooth hδ (y + v) (x + v)
      _ = |y - x| := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hδ.ne']; ring
  calc (1 / (2 * δ)) *
        |∫ v in (-δ)..δ, (singleBoxSawtooth δ (y + v) - singleBoxSawtooth δ (x + v))|
      ≤ (1 / (2 * δ)) * |y - x| := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ < (1 / (2 * δ)) * (2 * δ * ε) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := by field_simp [hδ.ne']

/-- Periodicity of `doubleBoxSawtooth δ` with period $1$. -/
theorem doubleBoxSawtooth_periodic (δ : ℝ) : Function.Periodic (doubleBoxSawtooth δ) 1 :=
    fun x ↦ by
  simp only [doubleBoxSawtooth_def]
  congr 1
  refine intervalIntegral.integral_congr fun v _ ↦ intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show x + 1 + v + u = (x + v + u) + 1 by ring, planarSawtooth_periodic]

private lemma integral_const_add_id_symm (c δ : ℝ) :
    ∫ u in (-δ)..δ, (c + u) = (2 * δ) * c := by
  have hant : ∀ u ∈ Set.uIcc (-δ) δ,
      HasDerivAt (fun u : ℝ ↦ c * u + u ^ 2 / 2) (c + u) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ c * u) (c * 1) u := (hasDerivAt_id u).const_mul c
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) (((2 : ℕ) * u ^ (2 - 1)) / 2) u :=
      (hasDerivAt_pow 2 u).div_const 2
    convert h1.add h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hant
    ((continuous_const.add continuous_id).intervalIntegrable _ _)]
  ring

/-- **Universal double-box sandwich.** For every $\delta > 0$ and every $x \in \mathbb{R}$,
$$\psi_2(x + 2\delta) - 2\delta \le \psi(x) \le \psi_2(x - 2\delta) + 2\delta.$$ -/
theorem doubleBoxSawtooth_sandwich {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    doubleBoxSawtooth δ (x + 2 * δ) - 2 * δ ≤ planarSawtooth x ∧
      planarSawtooth x ≤ doubleBoxSawtooth δ (x - 2 * δ) + 2 * δ := by
  have hcont_s := continuous_singleBoxSawtooth hδ
  constructor
  · have hinner (v : ℝ) (hv : v ∈ Set.Icc (-δ) δ) :
        singleBoxSawtooth δ (x + 2 * δ + v) ≤ planarSawtooth x + (2 * δ + v) := by
      rw [singleBoxSawtooth]
      have hle : ∫ u in (-δ)..δ, planarSawtooth (x + 2 * δ + v + u) ≤
          ∫ u in (-δ)..δ, ((planarSawtooth x + (2 * δ + v)) + u) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (intervalIntegrable_planarSawtooth_shift (x + 2 * δ + v) (-δ) δ)
          ((continuous_const.add continuous_id).intervalIntegrable _ _) fun u hu ↦ ?_
        have hstep := planarSawtooth_add_le x (by linarith [hv.1, hu.1] : 0 ≤ 2 * δ + v + u)
        rw [show x + (2 * δ + v + u) = x + 2 * δ + v + u by ring] at hstep
        linarith
      calc (1 / (2 * δ)) * ∫ u in (-δ)..δ, planarSawtooth (x + 2 * δ + v + u)
          ≤ (1 / (2 * δ)) * ((2 * δ) * (planarSawtooth x + (2 * δ + v))) :=
            mul_le_mul_of_nonneg_left
              (hle.trans_eq (integral_const_add_id_symm _ δ)) (by positivity)
        _ = planarSawtooth x + (2 * δ + v) := by field_simp [hδ.ne']
    have houter : doubleBoxSawtooth δ (x + 2 * δ) ≤ planarSawtooth x + 2 * δ := by
      rw [doubleBoxSawtooth_eq_singleBox δ]
      have hle : ∫ v in (-δ)..δ, singleBoxSawtooth δ (x + 2 * δ + v) ≤
          ∫ v in (-δ)..δ, ((planarSawtooth x + 2 * δ) + v) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hcont_s.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
          ((continuous_const.add continuous_id).intervalIntegrable _ _)
          fun v hv ↦ by linarith [hinner v hv]
      calc (1 / (2 * δ)) * ∫ v in (-δ)..δ, singleBoxSawtooth δ (x + 2 * δ + v)
          ≤ (1 / (2 * δ)) * ((2 * δ) * (planarSawtooth x + 2 * δ)) :=
            mul_le_mul_of_nonneg_left
              (hle.trans_eq (integral_const_add_id_symm _ δ)) (by positivity)
        _ = planarSawtooth x + 2 * δ := by field_simp [hδ.ne']
    linarith
  · have hinner (v : ℝ) (hv : v ∈ Set.Icc (-δ) δ) :
        planarSawtooth x - (2 * δ - v) ≤ singleBoxSawtooth δ (x - 2 * δ + v) := by
      rw [singleBoxSawtooth]
      have hle : ∫ u in (-δ)..δ, ((planarSawtooth x - (2 * δ - v)) + u) ≤
          ∫ u in (-δ)..δ, planarSawtooth (x - 2 * δ + v + u) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuous_const.add continuous_id).intervalIntegrable _ _)
          (intervalIntegrable_planarSawtooth_shift (x - 2 * δ + v) (-δ) δ) fun u hu ↦ ?_
        have hstep := planarSawtooth_sub_ge x (by linarith [hv.2, hu.2] : 0 ≤ 2 * δ - v - u)
        rw [show x - (2 * δ - v - u) = x - 2 * δ + v + u by ring] at hstep
        linarith
      calc planarSawtooth x - (2 * δ - v)
          = (1 / (2 * δ)) * ((2 * δ) * (planarSawtooth x - (2 * δ - v))) := by
              field_simp [hδ.ne']
        _ ≤ (1 / (2 * δ)) * ∫ u in (-δ)..δ, planarSawtooth (x - 2 * δ + v + u) :=
            mul_le_mul_of_nonneg_left
              ((integral_const_add_id_symm _ δ).symm.trans_le hle) (by positivity)
    have houter : planarSawtooth x - 2 * δ ≤ doubleBoxSawtooth δ (x - 2 * δ) := by
      rw [doubleBoxSawtooth_eq_singleBox δ]
      have hle : ∫ v in (-δ)..δ, ((planarSawtooth x - 2 * δ) + v) ≤
          ∫ v in (-δ)..δ, singleBoxSawtooth δ (x - 2 * δ + v) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((continuous_const.add continuous_id).intervalIntegrable _ _)
          ((hcont_s.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
          fun v hv ↦ by linarith [hinner v hv]
      calc planarSawtooth x - 2 * δ
          = (1 / (2 * δ)) * ((2 * δ) * (planarSawtooth x - 2 * δ)) := by field_simp [hδ.ne']
        _ ≤ (1 / (2 * δ)) * ∫ v in (-δ)..δ, singleBoxSawtooth δ (x - 2 * δ + v) :=
            mul_le_mul_of_nonneg_left
              ((integral_const_add_id_symm _ δ).symm.trans_le hle) (by positivity)
    linarith

/-! ### 3. Fourier Series on `UnitAddCircle` and Decay Weights -/

/-- Continuous complex-valued lift of `doubleBoxSawtooth δ` ($\delta > 0$) to `UnitAddCircle`
($\mathbb{R} / \mathbb{Z}$). -/
def doubleBoxCircle {δ : ℝ} (hδ : 0 < δ) : C(UnitAddCircle, ℂ) where
  toFun := (Function.Periodic.comp (doubleBoxSawtooth_periodic δ) Complex.ofReal).lift
  continuous_toFun := continuous_coinduced_dom.mpr <|
    Complex.continuous_ofReal.comp (continuous_doubleBoxSawtooth hδ)

@[simp, grind =]
theorem doubleBoxCircle_coe {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    doubleBoxCircle hδ (x : UnitAddCircle) = (doubleBoxSawtooth δ x : ℂ) :=
  Function.Periodic.lift_coe
    (Function.Periodic.comp (doubleBoxSawtooth_periodic δ) Complex.ofReal) x

private lemma integral_planarSawtooth_unit :
    ∫ x in (0 : ℝ)..1, (planarSawtooth x : ℂ) = 0 := by
  have hcongr : ∫ x in (0 : ℝ)..1, planarSawtooth x = ∫ x in (0 : ℝ)..1, (x - 1 / 2) :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦ by
      have hfl : Int.floor x = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using hx.1.le, by simpa using hx.2⟩
      simp [planarSawtooth_apply, hfl]
  have hreal : ∫ x in (0 : ℝ)..1, planarSawtooth x = 0 := by
    have hant : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x / 2) (x - 1 / 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have h2 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      convert h1.sub h2 using 1
      ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hant
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
    norm_num
  rw [intervalIntegral.integral_ofReal (a := (0 : ℝ)) (b := 1) (μ := volume), hreal, ofReal_zero]

private lemma fourier_coe_add (m : ℤ) (x y : ℝ) :
    AddCircle.fourier m (((x + y : ℝ)) : UnitAddCircle) =
      AddCircle.fourier m (x : UnitAddCircle) * AddCircle.fourier m (y : UnitAddCircle) := by
  simp only [AddCircle.fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourier_mul_neg_self (m : ℤ) (z : UnitAddCircle) :
    AddCircle.fourier m z * AddCircle.fourier (-m) z = 1 := by
  rw [← AddCircle.fourier_add, add_neg_cancel, AddCircle.fourier_zero]

private lemma integral_fourier_planarSawtooth {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * (planarSawtooth x : ℂ) =
      -1 / (2 * ↑π * I * (m : ℂ)) := by
  let hT : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hcongr : ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) *
      (planarSawtooth x : ℂ) =
      ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * ((x : ℂ) - 1 / 2) :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦ by
      have hfl : Int.floor x = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using hx.1.le, by simpa using hx.2⟩
      congr 1
      simp [planarSawtooth_apply, hfl]
  rw [hcongr]
  have hfc := AddCircle.fourierCoeffOn_of_hasDerivAt (a := 0) (b := 1) zero_lt_one hm
    (f := fun x : ℝ ↦ (x : ℂ) - 1 / 2) (f' := fun _ ↦ (1 : ℂ))
    (fun x _ ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (1 / 2 : ℂ))
    intervalIntegrable_const
  have hfc_lhs : AddCircle.fourierCoeffOn zero_lt_one (fun x : ℝ ↦ (x : ℂ) - 1 / 2) m =
      ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * ((x : ℂ) - 1 / 2) := by
    have h1 : (1 : ℝ) - 0 = 1 := sub_zero 1
    rw [AddCircle.fourierCoeffOn_eq_integral]
    simp [h1, smul_eq_mul]
  have hfc_one : AddCircle.fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ (1 : ℂ)) m = 0 := by
    rw [AddCircle.fourierCoeffOn_eq_integral]
    have h10 : (1 : ℝ) - 0 = 1 := sub_zero 1
    rw [show (1 / ((1 : ℝ) - 0)) •
        (∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : AddCircle ((1 : ℝ) - 0)) • (1 : ℂ)) =
        ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) by rw [h10]; simp]
    have hant : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ ((1 : ℝ) : ℂ) / (-2 * ↑π * I * (m : ℂ)) *
          AddCircle.fourier (-m) (y : UnitAddCircle))
          (AddCircle.fourier (-m) (u : UnitAddCircle)) u :=
      fun u _ ↦ AddCircle.hasDerivAt_div_mul_fourier_neg hT hm u
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hant
      (((map_continuous (AddCircle.fourier (-m))).comp
        (AddCircle.continuous_mk' 1)).intervalIntegrable _ _)
    have hper : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
      have hp := AddCircle.coe_add_period (1 : ℝ) (0 : ℝ)
      rwa [zero_add] at hp
    rwa [hper, sub_self] at hint
  rw [hfc_lhs, hfc_one] at hfc
  have hf0 : AddCircle.fourier (-m) ((0 : ℝ) : AddCircle ((1 : ℝ) - 0)) = 1 := by
    rw [AddCircle.fourier_coe_apply]; simp
  rw [hf0] at hfc
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [hfc]
  push_cast
  field_simp [hpi, hmC, I_ne_zero]
  norm_num

private lemma integral_fourier_box {δ : ℝ} (hδ : 0 < δ) {m : ℤ} (hm : m ≠ 0) :
    (1 / (2 * δ : ℂ)) * (∫ u in (-δ)..δ, AddCircle.fourier m (u : UnitAddCircle)) =
      (Real.sin (2 * π * (m : ℝ) * δ) / (2 * π * (m : ℝ) * δ) : ℝ) := by
  let hT : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hneg_ne : -m ≠ 0 := neg_ne_zero.mpr hm
  have hant : ∀ u ∈ Set.uIcc (-δ) δ,
      HasDerivAt (fun y : ℝ ↦ ((1 : ℝ) : ℂ) / (-2 * ↑π * I * ↑(-m)) *
        AddCircle.fourier (- -m) (y : UnitAddCircle)) (AddCircle.fourier m
            (u : UnitAddCircle)) u := fun u _ ↦ by
    simpa [neg_neg] using AddCircle.hasDerivAt_div_mul_fourier_neg hT hneg_ne u
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hant
    (((map_continuous (AddCircle.fourier m)).comp
        (AddCircle.continuous_mk' 1)).intervalIntegrable _ _)
  simp only [neg_neg, ofReal_one, Int.cast_neg, mul_neg] at hint
  rw [hint, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
  set θ : ℝ := 2 * π * (m : ℝ) * δ
  have hθ_ne : θ ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.two_pi_pos.ne' (Int.cast_ne_zero.mpr hm)) hδ.ne'
  have hexp1 : (2 * ↑π * I * (m : ℂ) * (δ : ℂ) / (1 : ℝ)) = ↑θ * I := by
    dsimp [θ]; push_cast; ring
  have hexp2 : (2 * ↑π * I * (m : ℂ) * ((-δ : ℝ) : ℂ) / (1 : ℝ)) = -(↑θ * I) := by
    dsimp [θ]; push_cast; ring
  rw [hexp1, hexp2]
  have hsin : Complex.exp (↑θ * I) - Complex.exp (-(↑θ * I)) = 2 * I * (Real.sin θ : ℂ) := by
    rw [Complex.exp_mul_I, show -(↑θ * I) = (↑(-θ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have halg : (1 / (2 * (δ : ℂ))) *
      (1 / (-(-2 * ↑π * I * (m : ℂ))) * Complex.exp (↑θ * I) -
       1 / (-(-2 * ↑π * I * (m : ℂ))) * Complex.exp (-(↑θ * I))) =
      (Complex.exp (↑θ * I) - Complex.exp (-(↑θ * I))) / (2 * I * ↑θ) := by
    have hθ_cast : (θ : ℂ) = 2 * ↑π * (m : ℂ) * (δ : ℂ) := by dsimp [θ]; push_cast; ring
    rw [hθ_cast]
    field_simp [hpi, hmC, hδC, I_ne_zero]
  rw [halg, hsin]
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ_ne
  rw [show (2 * I * (Real.sin θ : ℂ)) / (2 * I * (θ : ℂ)) = (Real.sin θ : ℂ) / (θ : ℂ) by
    field_simp [hθC, I_ne_zero], ← ofReal_div]

private lemma integrableOn_prod_uIoc_of_continuous {f : ℝ × ℝ → ℂ}
    (hf : Continuous f) (a b c d : ℝ) :
    IntegrableOn f (Set.uIoc a b ×ˢ Set.uIoc c d) :=
  (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

private lemma fourier_shift_periodic_integral {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (m : ℤ) (c : ℝ) :
    ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * g (x + c) =
      AddCircle.fourier m (c : UnitAddCircle) *
        ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * g x := by
  have hper : Function.Periodic (fun y : ℝ ↦ AddCircle.fourier (-m) (y : UnitAddCircle) * g y) 1 :=
    fun y ↦ by dsimp only; rw [AddCircle.coe_add_period 1 y, hg_per y]
  have hmul : (fun x : ℝ ↦ AddCircle.fourier (-m) (x : UnitAddCircle) * g (x + c)) =
      fun x : ℝ ↦ AddCircle.fourier m (c : UnitAddCircle) *
        (AddCircle.fourier (-m) (((x + c : ℝ)) : UnitAddCircle) * g (x + c)) := by
    ext x
    rw [fourier_coe_add (-m) x c]
    calc AddCircle.fourier (-m) (x : UnitAddCircle) * g (x + c)
        = (AddCircle.fourier m (c : UnitAddCircle) * AddCircle.fourier (-m) (c : UnitAddCircle)) *
            AddCircle.fourier (-m) (x : UnitAddCircle) * g (x + c) := by
              rw [fourier_mul_neg_self m (c : UnitAddCircle), one_mul]
      _ = AddCircle.fourier m (c : UnitAddCircle) *
            ((AddCircle.fourier (-m) (x : UnitAddCircle) * AddCircle.fourier (-m)
                (c : UnitAddCircle)) *
              g (x + c)) := by ring
  rw [hmul, intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_comp_add_right
    (fun y : ℝ ↦ AddCircle.fourier (-m) (y : UnitAddCircle) * g y) c, zero_add, add_comm 1 c]
  simpa [zero_add] using hper.intervalIntegral_add_eq c 0

private lemma integrableOn_fourier_planarSawtooth (m : ℤ) (δ : ℝ) :
    IntegrableOn (Function.uncurry fun x u : ℝ ↦
      AddCircle.fourier (-m) (x : UnitAddCircle) * (planarSawtooth (x + u) : ℂ))
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (-δ) δ) := by
  have hfin : (volume.prod volume) (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (-δ) δ) < ⊤ := by
    rw [Measure.prod_prod, Real.volume_uIoc, Real.volume_uIoc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin ?_ (1 / 2) (Filter.Eventually.of_forall fun p ↦ ?_)
  · exact (((map_continuous (AddCircle.fourier (-m))).comp
      (AddCircle.continuous_mk' 1)).measurable.comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_planarSawtooth.comp (measurable_fst.add measurable_snd)))
      |>.aestronglyMeasurable
  · change ‖AddCircle.fourier (-m) (p.1 : UnitAddCircle) * (planarSawtooth (p.1 + p.2) : ℂ)‖ ≤ 1 / 2
    have hfn : ‖AddCircle.fourier (-m) (p.1 : UnitAddCircle)‖ = 1 := Circle.norm_coe _
    rw [norm_mul, hfn, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_planarSawtooth_le_half _

private lemma fourier_box_step (δ : ℝ) {g G : ℝ → ℝ} (m : ℤ)
    (hg_per : Function.Periodic (fun x : ℝ ↦ (g x : ℂ)) 1)
    (hG : ∀ x : ℝ, G x = (1 / (2 * δ)) * ∫ u in (-δ)..δ, g (x + u))
    (hint : IntegrableOn (Function.uncurry fun x u : ℝ ↦
      AddCircle.fourier (-m) (x : UnitAddCircle) * (g (x + u) : ℂ))
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (-δ) δ)) :
    ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * (G x : ℂ) =
      ((1 / (2 * δ : ℂ)) * ∫ u in (-δ)..δ, AddCircle.fourier m (u : UnitAddCircle)) *
        ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * (g x : ℂ) := by
  have hG_eq : (fun x : ℝ ↦ AddCircle.fourier (-m) (x : UnitAddCircle) * (G x : ℂ)) =
      fun x : ℝ ↦ (1 / (2 * δ : ℂ)) * ∫ u in (-δ)..δ,
        AddCircle.fourier (-m) (x : UnitAddCircle) * (g (x + u) : ℂ) := by
    ext x
    have hc1 : (G x : ℂ) = (1 / (2 * δ : ℂ)) * ∫ u in (-δ)..δ, (g (x + u) : ℂ) := by
      rw [hG x, ofReal_mul, ← intervalIntegral.integral_ofReal]; push_cast; rfl
    rw [hc1, ← mul_assoc, mul_comm (AddCircle.fourier (-m) (x : UnitAddCircle)), mul_assoc,
      ← intervalIntegral.integral_const_mul]
  rw [hG_eq, intervalIntegral.integral_const_mul, intervalIntegral_intervalIntegral_swap hint]
  simp_rw [fourier_shift_periodic_integral hg_per m]
  rw [intervalIntegral.integral_mul_const, ← mul_assoc]

private lemma doubleBoxSawtooth_fourierCoeff_box_factor (δ : ℝ) (hδ : 0 < δ) (m : ℤ) :
    AddCircle.fourierCoeff (doubleBoxCircle hδ) m =
      ((1 / (2 * δ : ℂ)) * ∫ u in (-δ)..δ, AddCircle.fourier m (u : UnitAddCircle)) ^ 2 *
        ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * (planarSawtooth x : ℂ) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ m 0, div_one, one_smul, zero_add]
  have hcoe : (fun x : ℝ ↦ AddCircle.fourier (-m) (x : UnitAddCircle) •
        doubleBoxCircle hδ (x : UnitAddCircle)) =
      fun x : ℝ ↦ AddCircle.fourier (-m) (x : UnitAddCircle) * (doubleBoxSawtooth δ x : ℂ) :=
    funext fun x ↦ by rw [smul_eq_mul, doubleBoxCircle_coe]
  rw [hcoe]
  have hper_s : Function.Periodic (fun x : ℝ ↦ (singleBoxSawtooth δ x : ℂ)) 1 := fun x ↦ by
    simp only [singleBoxSawtooth]
    congr 2
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show x + 1 + u = (x + u) + 1 by ring, planarSawtooth_periodic]
  have hint_s : IntegrableOn (Function.uncurry fun x v : ℝ ↦
      AddCircle.fourier (-m) (x : UnitAddCircle) * (singleBoxSawtooth δ (x + v) : ℂ))
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (-δ) δ) :=
    integrableOn_prod_uIoc_of_continuous
      ((((map_continuous (AddCircle.fourier (-m))).comp (AddCircle.continuous_mk' 1)).comp
        continuous_fst).mul (Complex.continuous_ofReal.comp
          ((continuous_singleBoxSawtooth hδ).comp (continuous_fst.add continuous_snd)))) _ _ _ _
  rw [fourier_box_step δ m hper_s (doubleBoxSawtooth_eq_singleBox δ) hint_s,
    fourier_box_step δ (g := planarSawtooth) (G := singleBoxSawtooth δ) m
      (planarSawtooth_periodic.comp Complex.ofReal) (fun _ ↦ rfl)
      (integrableOn_fourier_planarSawtooth m δ)]
  ring

/-- The zero-th Fourier coefficient of `doubleBoxCircle hδ` vanishes. -/
theorem fourierCoeff_doubleBoxCircle_zero {δ : ℝ} (hδ : 0 < δ) :
    AddCircle.fourierCoeff (doubleBoxCircle hδ) 0 = 0 := by
  rw [doubleBoxSawtooth_fourierCoeff_box_factor δ hδ 0]
  have h0 : ∫ x in (0 : ℝ)..1,
      AddCircle.fourier (-0) (x : UnitAddCircle) * (planarSawtooth x : ℂ) = 0 := by
    simpa [AddCircle.fourier_zero] using integral_planarSawtooth_unit
  rw [h0, mul_zero]

/-- Exact nonzero Fourier coefficients of `doubleBoxCircle hδ`:
$$\widehat{\psi_2}(m) = -\frac{1}{2\pi i m}
  \left(\frac{\sin(2\pi m \delta)}{2\pi m \delta}\right)^2 \qquad (m \ne 0).$$ -/
theorem fourierCoeff_doubleBoxCircle_ne_zero {δ : ℝ} (hδ : 0 < δ) {m : ℤ} (hm : m ≠ 0) :
    AddCircle.fourierCoeff (doubleBoxCircle hδ) m =
      (-1 / (2 * ↑π * I * (m : ℂ))) *
        ((Real.sin (2 * π * (m : ℝ) * δ) / (2 * π * (m : ℝ) * δ) : ℝ) : ℂ) ^ 2 := by
  rw [doubleBoxSawtooth_fourierCoeff_box_factor δ hδ m, integral_fourier_box hδ hm,
    integral_fourier_planarSawtooth hm]
  ring

/-- Upper bound on the Fourier coefficients of `doubleBoxCircle hδ` for $m \ne 0$:
$$\|\widehat{\psi_2}(m)\| \le \frac{1}{2\pi |m|}
  \min\!\left(1, \frac{1}{4\pi^2 m^2 \delta^2}\right).$$ -/
theorem norm_fourierCoeff_doubleBoxCircle_le {δ : ℝ} (hδ : 0 < δ) {m : ℤ} (hm : m ≠ 0) :
    ‖AddCircle.fourierCoeff (doubleBoxCircle hδ) m‖ ≤
      (1 / (2 * π * |(m : ℝ)|)) * min 1 (1 / (4 * π ^ 2 * (m : ℝ) ^ 2 * δ ^ 2)) := by
  rw [fourierCoeff_doubleBoxCircle_ne_zero hδ hm, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  have hm_abs_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have hfirst : ‖(-1 : ℂ) / (2 * ↑π * I * (m : ℂ))‖ = 1 / (2 * π * |(m : ℝ)|) := by
    rw [norm_div, norm_neg, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one,
      Complex.norm_intCast]
  rw [hfirst]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
  · set θ : ℝ := 2 * π * (m : ℝ) * δ
    have hθ_ne : θ ≠ 0 :=
      mul_ne_zero (mul_ne_zero Real.two_pi_pos.ne' (Int.cast_ne_zero.mpr hm)) hδ.ne'
    have hle1 : |Real.sin θ / θ| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hθ_ne)]
      exact Real.abs_sin_le_abs
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg (Real.sin θ / θ)) hle1 (n := 2)
  · set θ : ℝ := 2 * π * (m : ℝ) * δ
    have hle2 : (Real.sin θ / θ) ^ 2 ≤ 1 / θ ^ 2 := by
      rw [div_pow]
      have hs : (Real.sin θ) ^ 2 ≤ 1 := by
        simpa only [sq_abs] using pow_le_one₀ (abs_nonneg (Real.sin θ))
          (Real.abs_sin_le_one θ) (n := 2)
      exact div_le_div_of_nonneg_right hs (sq_nonneg θ)
    refine hle2.trans_eq ?_
    dsimp [θ]
    ring

/-- Absolute summability of the Fourier series of `doubleBoxCircle hδ` ($\delta > 0$). -/
theorem summable_fourierCoeff_doubleBoxCircle {δ : ℝ} (hδ : 0 < δ) :
    Summable (AddCircle.fourierCoeff (doubleBoxCircle hδ)) := by
  have hp3 : Summable fun m : ℤ ↦ (1 / (8 * π ^ 3 * δ ^ 2)) * |(m : ℝ)| ^ (-3 : ℝ) :=
    (Real.summable_abs_int_rpow (by norm_num)).mul_left _
  refine .of_norm <| hp3.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm
    simp [fourierCoeff_doubleBoxCircle_zero hδ]
  · refine (norm_fourierCoeff_doubleBoxCircle_le hδ hm).trans ?_
    have hmin : min 1 (1 / (4 * π ^ 2 * (m : ℝ) ^ 2 * δ ^ 2)) ≤
        1 / (4 * π ^ 2 * (m : ℝ) ^ 2 * δ ^ 2) := min_le_right _ _
    have hpos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
    calc (1 / (2 * π * |(m : ℝ)|)) * min 1 (1 / (4 * π ^ 2 * (m : ℝ) ^ 2 * δ ^ 2))
        ≤ (1 / (2 * π * |(m : ℝ)|)) * (1 / (4 * π ^ 2 * (m : ℝ) ^ 2 * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = (1 / (8 * π ^ 3 * δ ^ 2)) * |(m : ℝ)| ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
            Real.rpow_natCast, ← sq_abs (m : ℝ)]
          ring

/-- Scaled Fourier decay weight
$w_L(m) = \frac{1}{\pi m} \min\bigl(1, \frac{L^2}{\pi^2 m^2}\bigr)$ associated to
`doubleBoxCircle` at smoothing half-width $\delta = 1 / (2L)$. -/
def fourierDecayWeight (L : ℝ) (m : ℕ) : ℝ :=
  (1 / (π * (m : ℝ))) * min 1 (L ^ 2 / (π ^ 2 * (m : ℝ) ^ 2))

/-- Definitional equation for `fourierDecayWeight`. -/
theorem fourierDecayWeight_def (L : ℝ) (m : ℕ) :
    fourierDecayWeight L m = (1 / (π * (m : ℝ))) * min 1 (L ^ 2 / (π ^ 2 * (m : ℝ) ^ 2)) := by
  rw [fourierDecayWeight]

/-- Nonnegativity of `fourierDecayWeight L m`. -/
theorem fourierDecayWeight_nonneg (L : ℝ) (m : ℕ) : 0 ≤ fourierDecayWeight L m := by
  rw [fourierDecayWeight_def]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))

/-- Summability of `n ↦ fourierDecayWeight L n` over `ℕ+`. -/
theorem summable_fourierDecayWeight (L : ℝ) :
    Summable (fun n : ℕ+ ↦ fourierDecayWeight L n) := by
  rw [summable_pnat_iff_summable_succ]
  have hp3 : Summable fun n : ℕ ↦ (L ^ 2 / π ^ 3) * (1 / ((n + 1 : ℕ) : ℝ) ^ 3) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))).mul_left _
  refine hp3.of_nonneg_of_le (fun _ ↦ fourierDecayWeight_nonneg L _) fun n ↦ ?_
  rw [fourierDecayWeight_def]
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  calc (1 / (π * ((n + 1 : ℕ) : ℝ))) * min 1 (L ^ 2 / (π ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2))
      ≤ (1 / (π * ((n + 1 : ℕ) : ℝ))) * (L ^ 2 / (π ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = (L ^ 2 / π ^ 3) * (1 / ((n + 1 : ℕ) : ℝ) ^ 3) := by ring

/-- Logarithmic upper bound on the series of Fourier decay weights for $L \ge 1$:
$$\sum_{n = 1}^{\infty} w_L(n) \le \frac{1}{\pi}(1 + \log L) + \frac{2}{\pi}.$$ -/
theorem tsum_fourierDecayWeight_le {L : ℝ} (hL : 1 ≤ L) :
    ∑' n : ℕ+, fourierDecayWeight L n ≤ (1 / π) * (1 + Real.log L) + 2 / π := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  set K : ℕ := Nat.floor (L / π)
  have hsum : Summable (fun n : ℕ ↦ fourierDecayWeight L (n + 1)) :=
    summable_pnat_iff_summable_succ.mp (summable_fourierDecayWeight L)
  rw [tsum_pnat_eq_tsum_succ, ← Summable.sum_add_tsum_nat_add K hsum]
  have hhead : ∑ i ∈ Finset.range K, fourierDecayWeight L (i + 1) ≤
      (1 / π) * (1 + Real.log L) := by
    rcases eq_or_ne K 0 with hK0 | hK_pos
    · rw [hK0, Finset.range_zero, Finset.sum_empty]
      have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
      positivity
    · have hL_div_ge1 : 1 ≤ L / π := (Nat.one_le_floor_iff _).mp (Nat.pos_of_ne_zero hK_pos)
      calc ∑ i ∈ Finset.range K, fourierDecayWeight L (i + 1)
          ≤ ∑ i ∈ Finset.range K, (1 / π) * ((i + 1 : ℕ) : ℝ)⁻¹ :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [fourierDecayWeight_def]
              calc (1 / (π * ((i + 1 : ℕ) : ℝ))) *
                      min 1 (L ^ 2 / (π ^ 2 * ((i + 1 : ℕ) : ℝ) ^ 2))
                  ≤ (1 / (π * ((i + 1 : ℕ) : ℝ))) * 1 :=
                    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
                _ = (1 / π) * ((i + 1 : ℕ) : ℝ)⁻¹ := by ring
        _ = (1 / π) * (harmonic K : ℝ) := by
            rw [← Finset.mul_sum, harmonic, Rat.cast_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            push_cast
            rfl
        _ ≤ (1 / π) * (1 + Real.log (L / π)) :=
            mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log (L / π) hL_div_ge1)
              (by positivity)
        _ ≤ (1 / π) * (1 + Real.log L) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdiv_le : L / π ≤ L := div_le_self hL_pos.le
              (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ π)
            linarith [Real.log_le_log (by positivity) hdiv_le]
  have htail : ∑' i : ℕ, fourierDecayWeight L (i + K + 1) ≤ 2 / π := by
    have hL_lt : L < π * ((K : ℝ) + 1) := (div_lt_iff₀' Real.pi_pos).mp (Nat.lt_floor_add_one _)
    let g : ℕ → ℝ := fun i ↦ 1 / ((i + K : ℕ) + 1 / 2 : ℝ) ^ 2
    have hterm_le (i : ℕ) : fourierDecayWeight L (i + K + 1) ≤
        (L ^ 2 / (2 * π ^ 3)) * (g i - g (i + 1)) := by
      rw [fourierDecayWeight_def]
      set m : ℝ := ((i + K + 1 : ℕ) : ℝ)
      have hm_ge1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge1
      rw [show g i = 1 / (m - 1 / 2) ^ 2 by dsimp [g, m]; congr 2; push_cast; ring,
        show g (i + 1) = 1 / (m + 1 / 2) ^ 2 by dsimp [g, m]; congr 2; push_cast; ring]
      have htelesc : 2 / m ^ 3 ≤ 1 / (m - 1 / 2) ^ 2 - 1 / (m + 1 / 2) ^ 2 := by
        have hp1 : 0 < (m - 1 / 2) ^ 2 := sq_pos_of_pos (by linarith)
        have hp2 : 0 < (m + 1 / 2) ^ 2 := sq_pos_of_pos (by linarith)
        rw [div_sub_div _ _ hp1.ne' hp2.ne', div_le_div_iff₀ (pow_pos hm_pos 3) (mul_pos hp1 hp2)]
        have hdiff : (1 * (m + 1 / 2) ^ 2 - (m - 1 / 2) ^ 2 * 1) * m ^ 3 -
            2 * ((m - 1 / 2) ^ 2 * (m + 1 / 2) ^ 2) = (8 * m ^ 2 - 1) / 8 := by ring
        nlinarith
      calc (1 / (π * m)) * min 1 (L ^ 2 / (π ^ 2 * m ^ 2))
          ≤ (1 / (π * m)) * (L ^ 2 / (π ^ 2 * m ^ 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (L ^ 2 / (2 * π ^ 3)) * (2 / m ^ 3) := by ring
        _ ≤ (L ^ 2 / (2 * π ^ 3)) * (1 / (m - 1 / 2) ^ 2 - 1 / (m + 1 / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left htelesc (by positivity)
    have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 / 2) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hsq : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 / 2) ^ 2) Filter.atTop Filter.atTop :=
        (Filter.Tendsto.atTop_mul_atTop₀ hlin hlin).congr fun n ↦ (sq _).symm
      exact (tendsto_const_nhds.div_atTop hsq).comp (Filter.tendsto_add_atTop_nat K)
    have hhasSum_tel : HasSum (fun i : ℕ ↦ g i - g (i + 1)) (g 0) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (g i - g (i + 1))) =
            fun n : ℕ ↦ g 0 - g n := funext fun n ↦ by
          simpa [sub_eq_add_neg] using Finset.sum_range_sub' g n
        rw [hpart]
        simpa [sub_zero] using tendsto_const_nhds.sub hg_tendsto
      · intro i
        dsimp [g]
        have h1 : 0 < ((i + K : ℕ) + 1 / 2 : ℝ) := by positivity
        have hle : ((i + K : ℕ) + 1 / 2 : ℝ) ≤ ((i + 1 + K : ℕ) + 1 / 2 : ℝ) := by
          push_cast; linarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos h1)
          (pow_le_pow_left₀ h1.le hle 2))
    have hsum_tel := hhasSum_tel.mul_left (L ^ 2 / (2 * π ^ 3))
    have hle_tsum : ∑' i : ℕ, fourierDecayWeight L (i + K + 1) ≤
        (L ^ 2 / (2 * π ^ 3)) * g 0 := by
      refine (Summable.tsum_le_tsum (fun i ↦ ?_) ((summable_nat_add_iff K).mpr hsum)
        hsum_tel.summable).trans_eq hsum_tel.tsum_eq
      simpa [show i + 1 + K = i + K + 1 by omega] using hterm_le i
    refine hle_tsum.trans ?_
    dsimp [g]
    rw [zero_add]
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hL_le_two : L ≤ 2 * π * ((K : ℝ) + 1 / 2) := by
      calc L ≤ π * ((K : ℝ) + 1) := hL_lt.le
        _ ≤ π * (2 * ((K : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
        _ = 2 * π * ((K : ℝ) + 1 / 2) := by ring
    have hsq_le : L ^ 2 ≤ 4 * π ^ 2 * ((K : ℝ) + 1 / 2) ^ 2 := by
      have hsq := pow_le_pow_left₀ hL_pos.le hL_le_two 2
      linarith [show (2 * π * ((K : ℝ) + 1 / 2)) ^ 2 =
        4 * π ^ 2 * ((K : ℝ) + 1 / 2) ^ 2 by ring]
    have hden_pos : 0 < ((K : ℝ) + 1 / 2) ^ 2 := sq_pos_of_pos (by linarith)
    calc (L ^ 2 / (2 * π ^ 3)) * (1 / ((K : ℝ) + 1 / 2) ^ 2)
        ≤ (4 * π ^ 2 * ((K : ℝ) + 1 / 2) ^ 2 / (2 * π ^ 3)) *
            (1 / ((K : ℝ) + 1 / 2) ^ 2) := by gcongr
      _ = 2 / π := by field_simp [Real.pi_ne_zero, hden_pos.ne']; ring
  linarith

end NumberTheory.Discrepancy
