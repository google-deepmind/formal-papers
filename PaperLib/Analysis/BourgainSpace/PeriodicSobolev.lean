/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.BracketCalculus
public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scaled Periodic Sobolev Spaces and Admissible Frequency-Lattice Bounds

Scaled periodic Sobolev space $H^s(\mathbb{T}_\lambda)$ on
$\mathbb{T}_\lambda = \mathbb{R}/(2\pi\lambda\mathbb{Z})$ with frequency lattice
$\mathbb{Z}_\lambda = \lambda^{-1}\mathbb{Z}$ and normalized counting measure
$\mu_\lambda = (2\pi\lambda)^{-1}\sum_{k \in \mathbb{Z}} \delta_k$, bridged to
`TauCeti.CircleSobolev` at $\lambda = 1$ and paired with admissible frequency-band $\ell^2$ bounds.

## Main declarations

* `MeasureTheory.japBracket`, `MeasureTheory.japBracket_add_rpow_le`, `MeasureTheory.posScale`,
  `MeasureTheory.scaledFreq`, `MeasureTheory.scaledFreqWeight`, `MeasureTheory.scaledCountMeasure`,
  `MeasureTheory.tsum_scaledFreqWeight_neg_two_le`, `MeasureTheory.exists_tsum_scaledFreqWeight_le`.
* `MeasureTheory.PeriodicSobolev`, `PeriodicSobolev.toℓ2ₗᵢ`, `PeriodicSobolev.hasSum_norm_sq`,
  `PeriodicSobolev.norm_sq_eq_tsum`, `PeriodicSobolev.inner_eq_tsum`, `PeriodicSobolev.single`,
  `PeriodicSobolev.hasSum_single`, `PeriodicSobolev.dense_finite_support_coeff`.
* `PeriodicSobolev.HasZeroMean`, `PeriodicSobolev.IsRealValued`, `PeriodicSobolev.inclusion`,
  `PeriodicSobolev.deriv`, `PeriodicSobolev.norm_H1_sq_eq_L2_add_deriv_sq`,
  `PeriodicSobolev.equivCircleSobolev`.
* `PeriodicSobolev.evalPeriodic`, `PeriodicSobolev.norm_evalPeriodic_le_norm_H1`,
  `PeriodicSobolev.integral_norm_sq_evalPeriodic`, `PeriodicSobolev.integral_mul_evalPeriodic`,
  `PeriodicSobolev.integral_mul_mul_evalPeriodic`, `MeasureTheory.freqConv`,
  `PeriodicSobolev.evalPeriodic_mul_eq`, `PeriodicSobolev.rescale`,
  `PeriodicSobolev.norm_rescale_L2`, `PeriodicSobolev.norm_rescale_le`,
  `PeriodicSobolev.evalPeriodic_rescale`.
* `MeasureTheory.tsum_sq_sum_mul_sub_le`, `MeasureTheory.admissibleSet`,
  `MeasureTheory.tsum_sq_sum_admissibleSet_le`, `MeasureTheory.scaled_tsum_sq_sum_admissibleSet_le`,
  `MeasureTheory.lintegral_scaledCountMeasure_admissibleSet_le`,
  `MeasureTheory.summable_and_tsum_mul_sum_admissibleSet_le`,
  `MeasureTheory.summable_and_tsum_sq_sum_admissibleSet_mul_sub_le`.
-/

public section

noncomputable section

namespace MeasureTheory

open Complex Filter Real Set Topology
open scoped ENNReal

/-! ### Japanese bracket and scaled frequency lattice -/

section JapBracketAndLattice

/-- The Euclidean Japanese bracket $\langle x \rangle = \sqrt{1 + x^2}$ on $\mathbb{R}$. -/
def japBracket (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)

theorem japBracket_def : japBracket = fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) := by rfl

@[grind =] theorem japBracket_apply (x : ℝ) : japBracket x = Real.sqrt (1 + x ^ 2) := by rfl

theorem japBracket_sq (x : ℝ) : japBracket x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_japBracket (x : ℝ) : 1 ≤ japBracket x := by
  rw [japBracket_apply, Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg x]

theorem japBracket_pos (x : ℝ) : 0 < japBracket x := zero_lt_one.trans_le (one_le_japBracket x)

theorem japBracket_nonneg (x : ℝ) : 0 ≤ japBracket x := (japBracket_pos x).le

theorem abs_le_japBracket (x : ℝ) : |x| ≤ japBracket x := by
  rw [japBracket_apply, Real.le_sqrt (abs_nonneg x) (by positivity), sq_abs]; linarith

@[simp, grind =] theorem japBracket_zero : japBracket 0 = 1 := by simp [japBracket_apply]

@[simp, grind =] theorem japBracket_neg (x : ℝ) : japBracket (-x) = japBracket x := by
  simp [japBracket_apply]

theorem japBracket_rpow_pos (x s : ℝ) : 0 < japBracket x ^ s :=
  Real.rpow_pos_of_pos (japBracket_pos x) s

theorem japBracket_rpow_nonneg (x s : ℝ) : 0 ≤ japBracket x ^ s := (japBracket_rpow_pos x s).le

theorem japBracket_rpow_mono (x : ℝ) {s t : ℝ} (hst : s ≤ t) :
    japBracket x ^ s ≤ japBracket x ^ t :=
  Real.rpow_le_rpow_of_exponent_le (one_le_japBracket x) hst

theorem continuous_japBracket : Continuous japBracket :=
  (continuous_const.add (continuous_pow 2)).sqrt

/-- Comparability: $\sqrt{1 + x^2} \le 1 + |x|$. -/
theorem japBracket_le_absBracket (x : ℝ) : japBracket x ≤ absBracket x :=
  sqrt_one_add_sq_le_absBracket x

/-- Comparability: $1 + |x| \le \sqrt{2}\sqrt{1 + x^2}$. -/
theorem absBracket_le_sqrt_two_mul_japBracket (x : ℝ) :
    absBracket x ≤ Real.sqrt 2 * japBracket x := absBracket_le_sqrt_two_mul_sqrt_one_add_sq x

/-- Submultiplicativity: $\langle x + y \rangle \le \sqrt{2}\langle x \rangle\langle y \rangle$. -/
theorem japBracket_add_le (x y : ℝ) :
    japBracket (x + y) ≤ Real.sqrt 2 * japBracket x * japBracket y := by
  refine (pow_le_pow_iff_left₀ (japBracket_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (japBracket_nonneg x)) (japBracket_nonneg y))
    two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), japBracket_sq, japBracket_sq, japBracket_sq]
  nlinarith [sq_nonneg (x - y), sq_nonneg (x * y)]

/-- Peetre's inequality:
$\langle x + y \rangle^s \le (\sqrt{2}\langle x \rangle)^{|s|} \langle y \rangle^s$. -/
theorem japBracket_add_rpow_le (s x y : ℝ) :
    japBracket (x + y) ^ s ≤ (Real.sqrt 2 * japBracket x) ^ |s| * japBracket y ^ s := by
  have hnn {r : ℝ} (hr : 0 ≤ r) (u v : ℝ) :
      japBracket (u + v) ^ r ≤ (Real.sqrt 2 * japBracket u) ^ r * japBracket v ^ r := by
    rw [← Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg 2) (japBracket_nonneg u))
      (japBracket_nonneg v)]
    exact Real.rpow_le_rpow (japBracket_nonneg _) (japBracket_add_le u v) hr
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact hnn hs x y
  · rw [abs_of_neg hs]
    have h := hnn (neg_nonneg.2 hs.le) (-x) (x + y)
    rw [neg_add_cancel_left, japBracket_neg, Real.rpow_neg (japBracket_nonneg y),
      Real.rpow_neg (japBracket_nonneg (x + y)), inv_le_iff_one_le_mul₀ (japBracket_rpow_pos y s)]
      at h
    have h2 := japBracket_rpow_pos (x + y) s
    exact (le_mul_of_one_le_left h2.le h).trans_eq (by field_simp [h2.ne'])

/-- Positive scale guard: returns $L$ when $L > 0$ and $1$ otherwise. -/
def posScale (L : ℝ) : ℝ := if 0 < L then L else 1

theorem posScale_def (L : ℝ) : posScale L = if 0 < L then L else 1 := by rfl

@[simp, grind =] theorem posScale_of_pos {L : ℝ} (hL : 0 < L) : posScale L = L := by
  simp [posScale_def, hL]

theorem posScale_one : posScale 1 = 1 := posScale_of_pos zero_lt_one

theorem posScale_pos (L : ℝ) : 0 < posScale L := by rw [posScale_def]; split_ifs with h <;> linarith

/-- The scaled lattice frequency $k / L \in \mathbb{Z}_L$ (with positive scale guard). -/
def scaledFreq (L : ℝ) (k : ℤ) : ℝ := (k : ℝ) / posScale L

theorem scaledFreq_def (L : ℝ) : scaledFreq L = fun k : ℤ ↦ (k : ℝ) / posScale L := by rfl

@[grind =] theorem scaledFreq_apply (L : ℝ) (k : ℤ) :
    scaledFreq L k = (k : ℝ) / posScale L := by rfl

@[simp] theorem scaledFreq_zero (L : ℝ) : scaledFreq L 0 = 0 := by simp [scaledFreq_apply]

@[simp] theorem scaledFreq_neg (L : ℝ) (k : ℤ) : scaledFreq L (-k) = -scaledFreq L k := by
  simp [scaledFreq_apply, neg_div]

theorem scaledFreq_add (L : ℝ) (k m : ℤ) :
    scaledFreq L (k + m) = scaledFreq L k + scaledFreq L m := by simp [scaledFreq_apply, add_div]

theorem scaledFreq_sub (L : ℝ) (k m : ℤ) :
    scaledFreq L (k - m) = scaledFreq L k - scaledFreq L m := by simp [scaledFreq_apply, sub_div]

@[simp] theorem scaledFreq_one (k : ℤ) : scaledFreq 1 k = (k : ℝ) := by simp [scaledFreq_apply]

/-- The scaled Sobolev frequency weight $\langle k / L \rangle^s$. -/
def scaledFreqWeight (L s : ℝ) (k : ℤ) : ℝ := japBracket (scaledFreq L k) ^ s

theorem scaledFreqWeight_def (L s : ℝ) :
    scaledFreqWeight L s = fun k : ℤ ↦ japBracket (scaledFreq L k) ^ s := by rfl

@[grind =] theorem scaledFreqWeight_apply (L s : ℝ) (k : ℤ) :
    scaledFreqWeight L s k = japBracket (scaledFreq L k) ^ s := by rfl

theorem scaledFreqWeight_pos (L s : ℝ) (k : ℤ) : 0 < scaledFreqWeight L s k :=
  japBracket_rpow_pos _ _

theorem scaledFreqWeight_nonneg (L s : ℝ) (k : ℤ) : 0 ≤ scaledFreqWeight L s k :=
  (scaledFreqWeight_pos L s k).le

@[simp] theorem scaledFreqWeight_zero_right (L : ℝ) (k : ℤ) : scaledFreqWeight L 0 k = 1 :=
  Real.rpow_zero _

@[simp] theorem scaledFreqWeight_neg_freq (L s : ℝ) (k : ℤ) :
    scaledFreqWeight L s (-k) = scaledFreqWeight L s k := by
  rw [scaledFreqWeight_apply, scaledFreqWeight_apply, scaledFreq_neg, japBracket_neg]

theorem scaledFreqWeight_add_exp (L s t : ℝ) (k : ℤ) :
    scaledFreqWeight L (s + t) k = scaledFreqWeight L s k * scaledFreqWeight L t k :=
  Real.rpow_add (japBracket_pos _) s t

theorem scaledFreqWeight_neg_exp (L s : ℝ) (k : ℤ) :
    scaledFreqWeight L (-s) k = (scaledFreqWeight L s k)⁻¹ := Real.rpow_neg (japBracket_nonneg _) s

theorem scaledFreqWeight_mul_neg_exp (L s : ℝ) (k : ℤ) :
    scaledFreqWeight L s k * scaledFreqWeight L (-s) k = 1 := by
  rw [scaledFreqWeight_neg_exp, mul_inv_cancel₀ (scaledFreqWeight_pos L s k).ne']

theorem scaledFreqWeight_mono (L : ℝ) {s t : ℝ} (hst : s ≤ t) (k : ℤ) :
    scaledFreqWeight L s k ≤ scaledFreqWeight L t k := japBracket_rpow_mono _ hst

/-- Normalized counting measure $\mu_L = (2\pi L)^{-1}\sum_{k \in \mathbb{Z}} \delta_k$ on
$\mathbb{Z}$. -/
def scaledCountMeasure (L : ℝ) : Measure ℤ :=
  ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ • Measure.count

theorem scaledCountMeasure_def (L : ℝ) :
    scaledCountMeasure L = ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ • Measure.count := by rfl

@[simp] theorem scaledCountMeasure_singleton (L : ℝ) (k : ℤ) :
    scaledCountMeasure L {k} = ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ := by
  simp [scaledCountMeasure_def]

private theorem step_rpow_neg_le_sub {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hab : a < b) :
    (b - a) * (1 + b) ^ (-p) ≤
      (p - 1)⁻¹ * (1 + a) ^ (1 - p) - (p - 1)⁻¹ * (1 + b) ^ (1 - p) := by
  let g : ℝ → ℝ := fun x ↦ -(p - 1)⁻¹ * (1 + x) ^ (1 - p)
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt g ((1 + x) ^ (-p)) x := fun x hx ↦ by
    have hd := (((hasDerivAt_id' x).const_add 1).rpow_const (p := 1 - p)
      (Or.inl (by linarith [hx.1]))).const_mul (-(p - 1)⁻¹)
    convert hd using 1
    have : p - 1 ≠ 0 := by linarith
    rw [show 1 - p - 1 = -p by ring]; field_simp; ring
  have hcont : ContinuousOn g (Icc a b) := continuousOn_const.mul
    ((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
      Or.inl (by dsimp; linarith [hx.1]))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hab hcont hderiv
  have hle : (1 + b) ^ (-p) ≤ (1 + c) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [hc.1]) (by linarith [hc.2]) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hle (sub_pos.2 hab).le
  rw [hslope, mul_div_cancel₀ _ (sub_ne_zero.2 hab.ne')] at hmul; dsimp only [g] at hmul; linarith

private theorem sum_range_rpow_neg_le {p r : ℝ} (hp : 1 < p) (hr : 0 < r) (N : ℕ) :
    r⁻¹ * ∑ k ∈ Finset.range N, (1 + ((k + 1 : ℕ) : ℝ) / r) ^ (-p) ≤ (p - 1)⁻¹ := by
  let F : ℕ → ℝ := fun k ↦ -(p - 1)⁻¹ * (1 + (k : ℝ) / r) ^ (1 - p)
  have hstep (k : ℕ) : r⁻¹ * (1 + ((k + 1 : ℕ) : ℝ) / r) ^ (-p) ≤ F (k + 1) - F k := by
    have hdiff : ((k + 1 : ℕ) : ℝ) / r - (k : ℝ) / r = r⁻¹ := by push_cast; field_simp; ring
    have hlt : (k : ℝ) / r < ((k + 1 : ℕ) : ℝ) / r := by linarith [inv_pos.2 hr]
    have := step_rpow_neg_le_sub hp (div_nonneg (Nat.cast_nonneg k) hr.le) hlt
    rw [hdiff] at this; dsimp only [F]; linarith
  calc r⁻¹ * ∑ k ∈ Finset.range N, (1 + ((k + 1 : ℕ) : ℝ) / r) ^ (-p)
      = ∑ k ∈ Finset.range N, r⁻¹ * (1 + ((k + 1 : ℕ) : ℝ) / r) ^ (-p) := Finset.mul_sum ..
    _ ≤ ∑ k ∈ Finset.range N, (F (k + 1) - F k) := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = F N - F 0 := Finset.sum_range_sub F N
    _ ≤ (p - 1)⁻¹ := by
        dsimp only [F]; rw [Nat.cast_zero, zero_div, add_zero, Real.one_rpow]
        have : 0 ≤ (p - 1)⁻¹ * (1 + (N : ℝ) / r) ^ (1 - p) := by positivity
        linarith

private theorem sum_Icc_neg_even {f : ℤ → ℝ} (heven : ∀ k : ℤ, f (-k) = f k) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k = f 0 + 2 * ∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℤ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 : Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) =
        insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ, heven]
    ring

private theorem summable_and_tsum_scaledFreqWeight_neg_le (L : ℝ) {s : ℝ} (hs : 1 / 2 < s) :
    Summable (fun k : ℤ ↦ scaledFreqWeight L (-2 * s) k) ∧
      (2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, scaledFreqWeight L (-2 * s) k ≤
        (2 * Real.pi)⁻¹ * ((posScale L)⁻¹ + 2 * (Real.sqrt 2) ^ (2 * s) * (2 * s - 1)⁻¹) := by
  set r := posScale L
  have hr : 0 < r := posScale_pos L
  have hp : 1 < 2 * s := by linarith
  have hfin : ∀ F : Finset ℤ, ∑ k ∈ F, scaledFreqWeight L (-2 * s) k ≤
      r * (r⁻¹ + 2 * (Real.sqrt 2) ^ (2 * s) * (2 * s - 1)⁻¹) := fun F ↦ by
    set N : ℕ := F.sup Int.natAbs
    have hsub : F ⊆ Finset.Icc (-(N : ℤ)) N := fun k hk ↦ by
      have := Finset.le_sup (f := Int.natAbs) hk; rw [Finset.mem_Icc]; omega
    have hcomp (k : ℕ) : scaledFreqWeight L (-2 * s) ((k + 1 : ℕ) : ℤ) ≤
        (Real.sqrt 2) ^ (2 * s) * (1 + ((k + 1 : ℕ) : ℝ) / r) ^ (-(2 * s)) := by
      have h2 : (1 + ((k + 1 : ℕ) : ℝ) / r) ≤
          Real.sqrt 2 * japBracket (((k + 1 : ℕ) : ℝ) / r) := by
        simpa only [absBracket_apply, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hr.le)] using
          absBracket_le_sqrt_two_mul_japBracket (((k + 1 : ℕ) : ℝ) / r)
      have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith : -(2 * s) ≤ 0)
      rw [Real.mul_rpow (Real.sqrt_nonneg 2) (japBracket_nonneg _),
        Real.rpow_neg (Real.sqrt_nonneg 2)] at h3
      have hpos : 0 < (Real.sqrt 2) ^ (2 * s) :=
        Real.rpow_pos_of_pos (Real.sqrt_pos.2 zero_lt_two) _
      simpa only [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, scaledFreqWeight_apply,
        scaledFreq_apply, r, neg_mul, Int.cast_natCast] using mul_le_mul_of_nonneg_left h3 hpos.le
    have htail : ∑ k ∈ Finset.range N, scaledFreqWeight L (-2 * s) ((k + 1 : ℕ) : ℤ) ≤
        r * ((Real.sqrt 2) ^ (2 * s) * (2 * s - 1)⁻¹) := by
      have h1 := (Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ hcomp k).trans_eq
        (Finset.mul_sum ..).symm
      have h2 := mul_le_mul_of_nonneg_left (sum_range_rpow_neg_le hp hr N) hr.le
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h2
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
    calc ∑ k ∈ F, scaledFreqWeight L (-2 * s) k
        ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, scaledFreqWeight L (-2 * s) k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ scaledFreqWeight_nonneg _ _ _
      _ = 1 + 2 * ∑ k ∈ Finset.range N, scaledFreqWeight L (-2 * s) ((k + 1 : ℕ) : ℤ) := by
          rw [sum_Icc_neg_even (scaledFreqWeight_neg_freq L (-2 * s)) N]
          simp [scaledFreqWeight_apply]
      _ ≤ 1 + 2 * (r * ((Real.sqrt 2) ^ (2 * s) * (2 * s - 1)⁻¹)) := by linarith
      _ = r * (r⁻¹ + 2 * (Real.sqrt 2) ^ (2 * s) * (2 * s - 1)⁻¹) := by field_simp
  have hsum := summable_of_sum_le (fun _ ↦ scaledFreqWeight_nonneg _ _ _) hfin
  refine ⟨hsum, (mul_le_mul_of_nonneg_left (hsum.tsum_le_of_sum_le hfin)
    (by positivity)).trans_eq ?_⟩
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ hr.ne']

/-- For $s > 1/2$, the negative weights $\langle k / L \rangle^{-2s}$ are summable over
$\mathbb{Z}$. -/
theorem summable_scaledFreqWeight_neg_two_mul (L : ℝ) {s : ℝ} (hs : 1 / 2 < s) :
    Summable (fun k : ℤ ↦ scaledFreqWeight L (-2 * s) k) :=
  (summable_and_tsum_scaledFreqWeight_neg_le L hs).1

/-- Explicit $s = 1$ summability bound on $\mathbb{Z}_L$: for all $L \ge 1$,
$(2\pi L)^{-1}\sum_{k \in \mathbb{Z}} (1 + (k / L)^2)^{-1} \le 1$. -/
theorem tsum_scaledFreqWeight_neg_two_le {L : ℝ} (hL : 1 ≤ L) :
    (2 * Real.pi * L)⁻¹ * ∑' k : ℤ, (1 + ((k : ℝ) / L) ^ 2)⁻¹ ≤ 1 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have h := (summable_and_tsum_scaledFreqWeight_neg_le L (s := 1) (by norm_num)).2
  simp only [posScale_of_pos hL0, scaledFreqWeight_apply, scaledFreq_apply, mul_one,
    Real.rpow_neg (japBracket_nonneg _), Real.rpow_two, japBracket_sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  have h5 : L⁻¹ + 2 * 2 * (2 - 1 : ℝ)⁻¹ ≤ 5 := by
    have := inv_le_one_of_one_le₀ hL; norm_num; linarith
  have h2pi : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  exact h.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans
    (by rw [inv_mul_le_iff₀ (by positivity)]; linarith))

/-- General $s > 1/2$ uniform summability bound on $\mathbb{Z}_L$ independent of $L \ge 1$. -/
theorem exists_tsum_scaledFreqWeight_le {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C > 0, ∀ L : ℝ, 1 ≤ L →
      (2 * Real.pi * L)⁻¹ * ∑' k : ℤ, japBracket ((k : ℝ) / L) ^ (-2 * s) ≤ C := by
  have h2s : 0 < 2 * s - 1 := by linarith
  refine ⟨(2 * Real.pi)⁻¹ * (1 + 2 * (Real.sqrt 2) ^ (2 * s) * (2 * s - 1)⁻¹), by positivity,
    fun L hL ↦ ?_⟩
  have h := (summable_and_tsum_scaledFreqWeight_neg_le L hs).2
  simp only [posScale_of_pos (zero_lt_one.trans_le hL), scaledFreqWeight_apply,
    scaledFreq_apply] at h
  exact h.trans (by gcongr; exact inv_le_one_of_one_le₀ hL)

end JapBracketAndLattice

/-! ### Scaled Periodic Sobolev Space `PeriodicSobolev L s` -/

/-- The scaled periodic Sobolev space $H^s(\mathbb{T}_L)$ on $\mathbb{R}/(2\pi L\mathbb{Z})$,
with $\|f\|_{H^s}^2 = (2\pi L)^{-1}\sum_{k \in \mathbb{Z}} \langle k/L \rangle^{2s}|\hat f(k)|^2$.
-/
@[ext]
structure PeriodicSobolev (L s : ℝ) where
  /-- The $k$-th Fourier coefficient $\hat f(k)$ on $\mathbb{T}_L$. -/
  coeff : ℤ → ℂ
  /-- Square-summability of the normalized weighted coefficients. -/
  memℓ2 : Memℓp (fun k : ℤ ↦
    ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k : ℝ) • coeff k) 2

namespace PeriodicSobolev

private def normWeight (L s : ℝ) (k : ℤ) : ℝ :=
  (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k

private theorem normWeight_pos (L s : ℝ) (k : ℤ) : 0 < normWeight L s k :=
  mul_pos (Real.rpow_pos_of_pos (by positivity [posScale_pos L]) _) (scaledFreqWeight_pos L s k)

private theorem normWeight_nonneg (L s : ℝ) (k : ℤ) : 0 ≤ normWeight L s k :=
  (normWeight_pos L s k).le

private theorem normWeight_sq (L s : ℝ) (k : ℤ) :
    normWeight L s k ^ 2 = (2 * Real.pi * posScale L)⁻¹ * scaledFreqWeight L (2 * s) k := by
  unfold normWeight
  have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul h2pi.le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, sq,
    ← scaledFreqWeight_add_exp, show s + s = 2 * s by ring]

section HilbertSpace

variable {L s t : ℝ}

/-- The coefficient map `PeriodicSobolev.coeff` is injective. -/
theorem coeff_injective : Function.Injective (coeff : PeriodicSobolev L s → ℤ → ℂ) :=
  fun _ _ ↦ PeriodicSobolev.ext

instance : Zero (PeriodicSobolev L s) :=
  ⟨⟨0, by simp only [Pi.zero_apply, smul_zero]; exact zero_memℓp⟩⟩

instance : Add (PeriodicSobolev L s) :=
  ⟨fun f g ↦ ⟨f.coeff + g.coeff, by convert f.memℓ2.add g.memℓ2 using 1; ext k; simp [smul_add]⟩⟩

instance : Neg (PeriodicSobolev L s) :=
  ⟨fun f ↦ ⟨-f.coeff, by convert f.memℓ2.neg using 1; ext k; simp⟩⟩

instance : Sub (PeriodicSobolev L s) :=
  ⟨fun f g ↦ ⟨f.coeff - g.coeff, by convert f.memℓ2.sub g.memℓ2 using 1; ext k; simp [smul_sub]⟩⟩

instance : SMul ℂ (PeriodicSobolev L s) :=
  ⟨fun c f ↦ ⟨c • f.coeff, by
    convert f.memℓ2.const_smul c using 1
    ext k; simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring⟩⟩

instance : SMul ℕ (PeriodicSobolev L s) := ⟨fun n f ↦ (n : ℂ) • f⟩

instance : SMul ℤ (PeriodicSobolev L s) := ⟨fun n f ↦ (n : ℂ) • f⟩

@[simp] theorem coeff_zero : (0 : PeriodicSobolev L s).coeff = 0 := rfl

@[simp] theorem coeff_add (f g : PeriodicSobolev L s) : (f + g).coeff = f.coeff + g.coeff := rfl

@[simp] theorem coeff_neg (f : PeriodicSobolev L s) : (-f).coeff = -f.coeff := rfl

@[simp] theorem coeff_sub (f g : PeriodicSobolev L s) : (f - g).coeff = f.coeff - g.coeff := rfl

@[simp] theorem coeff_smul (c : ℂ) (f : PeriodicSobolev L s) : (c • f).coeff = c • f.coeff := rfl

instance : AddCommGroup (PeriodicSobolev L s) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

instance : Module ℂ (PeriodicSobolev L s) :=
  coeff_injective.module ℂ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Construct an element of `PeriodicSobolev L s` from an `ℓ²(ℤ, ℂ)` sequence. -/
def ofℓ2 (a : lp (fun _ : ℤ ↦ ℂ) 2) : PeriodicSobolev L s where
  coeff k := (normWeight L s k)⁻¹ • a k
  memℓ2 := by
    convert lp.memℓp a using 1; ext k
    change normWeight L s k • (normWeight L s k)⁻¹ • a k = a k
    rw [smul_smul, mul_inv_cancel₀ (normWeight_pos L s k).ne', one_smul]

/-- Linear equivalence identifying `PeriodicSobolev L s` with `ℓ²(ℤ, ℂ)`. -/
def toℓ2 : PeriodicSobolev L s ≃ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun f := ⟨fun k ↦ normWeight L s k • f.coeff k, f.memℓ2⟩
  map_add' _ _ := by ext k; exact smul_add _ _ _
  map_smul' c f := by
    ext k; exact smul_comm (normWeight L s k) c (f.coeff k)
  invFun := ofℓ2
  left_inv f := by
    ext k; change (normWeight L s k)⁻¹ • normWeight L s k • f.coeff k = f.coeff k
    rw [smul_smul, inv_mul_cancel₀ (normWeight_pos L s k).ne', one_smul]
  right_inv a := by
    ext k; change normWeight L s k • (normWeight L s k)⁻¹ • a k = a k
    rw [smul_smul, mul_inv_cancel₀ (normWeight_pos L s k).ne', one_smul]

@[simp] theorem toℓ2_apply (f : PeriodicSobolev L s) (k : ℤ) :
    toℓ2 f k =
      ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k) • f.coeff k := by rfl

instance : NormedAddCommGroup (PeriodicSobolev L s) :=
  NormedAddCommGroup.induced _ _ (toℓ2 : PeriodicSobolev L s ≃ₗ[ℂ] _) toℓ2.injective

@[simp] theorem norm_toℓ2 (f : PeriodicSobolev L s) : ‖toℓ2 f‖ = ‖f‖ := by rfl

instance : NormedSpace ℂ (PeriodicSobolev L s) :=
  NormedSpace.induced ℂ _ _ (toℓ2 : PeriodicSobolev L s ≃ₗ[ℂ] _)

instance : InnerProductSpace ℂ (PeriodicSobolev L s) :=
  InnerProductSpace.induced (toℓ2 : PeriodicSobolev L s ≃ₗ[ℂ] _)

/-- The canonical isometric isomorphism `PeriodicSobolev L s ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ)`. -/
def toℓ2ₗᵢ : PeriodicSobolev L s ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  { toℓ2 with norm_map' := fun _ ↦ rfl }

instance : CompleteSpace (PeriodicSobolev L s) :=
  (toℓ2ₗᵢ (L := L) (s := s)).toIsometryEquiv.completeSpace_iff.2 inferInstance

private theorem hasSum_sq_normWeight_mul_norm_coeff (f : PeriodicSobolev L s) :
    HasSum (fun k : ℤ ↦ (normWeight L s k * ‖f.coeff k‖) ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  convert h using 2 with k
  simp only [toℓ2_apply, norm_smul]
  change (normWeight L s k * ‖f.coeff k‖) ^ 2 = (‖normWeight L s k‖ * ‖f.coeff k‖) ^ 2
  rw [Real.norm_of_nonneg (normWeight_nonneg L s k)]

/-- For $L > 0$, the squared $H^s(\mathbb{T}_L)$ norm is the sum of
$(2\pi L)^{-1}\langle k / L \rangle^{2s}|\hat f(k)|^2$. -/
theorem hasSum_norm_sq {L : ℝ} (hL : 0 < L) {s : ℝ} (f : PeriodicSobolev L s) :
    HasSum (fun k : ℤ ↦ (2 * Real.pi * L)⁻¹ * scaledFreqWeight L (2 * s) k * ‖f.coeff k‖ ^ 2)
      (‖f‖ ^ 2) := by
  convert hasSum_sq_normWeight_mul_norm_coeff f using 2 with k
  rw [mul_pow, normWeight_sq, posScale_of_pos hL]

/-- Squared-norm `tsum` identity on $H^s(\mathbb{T}_L)$ for $L > 0$. -/
theorem norm_sq_eq_tsum {L : ℝ} (hL : 0 < L) {s : ℝ} (f : PeriodicSobolev L s) :
    ‖f‖ ^ 2 = (2 * Real.pi * L)⁻¹ * ∑' k : ℤ, scaledFreqWeight L (2 * s) k * ‖f.coeff k‖ ^ 2 := by
  rw [← (hasSum_norm_sq hL f).tsum_eq, ← tsum_mul_left]; exact tsum_congr fun k ↦ by ring

/-- Inner product `tsum` identity on $H^s(\mathbb{T}_L)$ for $L > 0$. -/
theorem inner_eq_tsum {L : ℝ} (hL : 0 < L) {s : ℝ} (f g : PeriodicSobolev L s) :
    inner ℂ f g = ((2 * Real.pi * L)⁻¹ : ℂ) *
      ∑' k : ℤ, (scaledFreqWeight L (2 * s) k : ℂ) * inner ℂ (f.coeff k) (g.coeff k) := by
  have h : HasSum (fun k : ℤ ↦ ((2 * Real.pi * L)⁻¹ : ℂ) * (scaledFreqWeight L (2 * s) k : ℂ) *
      inner ℂ (f.coeff k) (g.coeff k)) (inner ℂ f g) := by
    convert lp.hasSum_inner (toℓ2 f) (toℓ2 g) using 1; ext k
    change _ = inner ℂ (normWeight L s k • f.coeff k) (normWeight L s k • g.coeff k)
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, normWeight_sq,
      posScale_of_pos hL, Complex.ofReal_mul, Complex.ofReal_inv]
    push_cast; ring
  rw [← h.tsum_eq, ← tsum_mul_left]; exact tsum_congr fun k ↦ by ring

private theorem norm_le_of_hasSum_le {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {x : α} {y : β} {C : ℝ} (hC : 0 ≤ C) {u v : ℤ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (huv : ∀ k, u k ≤ C * v k)
    (hx : HasSum (fun k ↦ u k ^ 2) (‖x‖ ^ 2)) (hy : HasSum (fun k ↦ v k ^ 2) (‖y‖ ^ 2)) :
    ‖x‖ ≤ C * ‖y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow]
  refine hasSum_le (fun k ↦ ?_) hx (hy.mul_left (C ^ 2))
  rw [← mul_pow]; exact pow_le_pow_left₀ (hu k) (huv k) 2

private theorem norm_le_of_forall_le {L₁ L₂ s₁ s₂ : ℝ} {f : PeriodicSobolev L₁ s₁}
    {g : PeriodicSobolev L₂ s₂} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℤ, normWeight L₂ s₂ k * ‖g.coeff k‖ ≤ C * (normWeight L₁ s₁ k * ‖f.coeff k‖)) :
    ‖g‖ ≤ C * ‖f‖ :=
  norm_le_of_hasSum_le hC (fun _ ↦ mul_nonneg (normWeight_nonneg _ _ _) (norm_nonneg _)) h
    (hasSum_sq_normWeight_mul_norm_coeff g) (hasSum_sq_normWeight_mul_norm_coeff f)

private theorem memℓ2_of_forall_le {L₁ L₂ s₁ s₂ : ℝ} {f : PeriodicSobolev L₁ s₁} {c : ℤ → ℂ}
    {C : ℝ} (h : ∀ k : ℤ, normWeight L₂ s₂ k * ‖c k‖ ≤ C * (normWeight L₁ s₁ k * ‖f.coeff k‖)) :
    Memℓp (fun k : ℤ ↦ normWeight L₂ s₂ k • c k) 2 := by
  refine (f.memℓ2.const_smul C).mono' fun k ↦ ?_
  change ‖normWeight L₂ s₂ k • c k‖ ≤ ‖C • (normWeight L₁ s₁ k • f.coeff k)‖
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (normWeight_nonneg _ _ _),
    Real.norm_of_nonneg (normWeight_nonneg _ _ _), Real.norm_eq_abs]
  exact (h k).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (normWeight_nonneg _ _ _) (norm_nonneg _)))

private theorem normWeight_smul_piSingle (k m : ℤ) (c : ℂ) :
    normWeight L s m • Pi.single (M := fun _ : ℤ ↦ ℂ) k c m =
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (normWeight L s k • c) m := by
  by_cases hm : m = k <;> simp [hm]

private theorem memℓ2_single (k : ℤ) (c : ℂ) :
    Memℓp (fun m : ℤ ↦ normWeight L s m • Pi.single (M := fun _ : ℤ ↦ ℂ) k c m) 2 := by
  convert lp.memℓp (lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (normWeight L s k • c)) using 1
  exact funext fun m ↦ normWeight_smul_piSingle k m c

/-- The $k$-th Fourier monomial in $H^s(\mathbb{T}_L)$. -/
def single (k : ℤ) : ℂ →L[ℂ] PeriodicSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨Pi.single k c, memℓ2_single k c⟩
      map_add' := fun x y ↦ PeriodicSobolev.ext (Pi.single_add (f := fun _ : ℤ ↦ ℂ) k x y)
      map_smul' := fun a x ↦ PeriodicSobolev.ext (Pi.single_smul' k a x) }
    (normWeight L s k) fun c ↦ by
      have h : toℓ2 (⟨Pi.single k c, memℓ2_single k c⟩ : PeriodicSobolev L s) =
          lp.single 2 k (normWeight L s k • c) :=
        lp.ext (funext fun m ↦ normWeight_smul_piSingle k m c)
      change ‖toℓ2 (⟨Pi.single k c, memℓ2_single k c⟩ : PeriodicSobolev L s)‖ ≤ _
      rw [h, lp.norm_single (by norm_num), norm_smul, Real.norm_of_nonneg (normWeight_nonneg L s k)]

@[simp] theorem coeff_single (k : ℤ) (c : ℂ) :
    (single (L := L) (s := s) k c).coeff = Pi.single k c := by rfl

@[simp] theorem norm_single (k : ℤ) (c : ℂ) :
    ‖single (L := L) (s := s) k c‖ =
      (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k * ‖c‖ := by
  have h : toℓ2 (single (L := L) (s := s) k c) = lp.single 2 k (normWeight L s k • c) :=
    lp.ext (funext fun m ↦ normWeight_smul_piSingle k m c)
  change ‖toℓ2 (single (L := L) (s := s) k c)‖ = normWeight L s k * ‖c‖
  rw [h, lp.norm_single (by norm_num), norm_smul, Real.norm_of_nonneg (normWeight_nonneg L s k)]

/-- Every element of $H^s(\mathbb{T}_L)$ is the unconditional sum of its Fourier monomials. -/
theorem hasSum_single (f : PeriodicSobolev L s) : HasSum (fun k : ℤ ↦ single k (f.coeff k)) f := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) (toℓ2 f)).mapL
    ((toℓ2ₗᵢ (L := L) (s := s)).symm.toContinuousLinearEquiv : _ →L[ℂ] PeriodicSobolev L s)
  convert h using 1
  · funext k; apply toℓ2.injective
    have hs : toℓ2 (single (L := L) (s := s) k (f.coeff k)) =
        lp.single 2 k (normWeight L s k • f.coeff k) :=
      lp.ext (funext fun m ↦ normWeight_smul_piSingle k m (f.coeff k))
    rw [hs]; exact (toℓ2.apply_symm_apply _).symm
  · exact (toℓ2.symm_apply_apply f).symm

/-- Trigonometric polynomials are dense in $H^s(\mathbb{T}_L)$. -/
theorem dense_finite_support_coeff :
    Dense {f : PeriodicSobolev L s | (Function.support f.coeff).Finite} := by
  refine fun f ↦ mem_closure_of_tendsto (hasSum_single f) (Eventually.of_forall fun S ↦ ?_)
  refine S.finite_toSet.subset fun m hm ↦ ?_
  by_contra hmS; refine hm ?_
  have hsum : (∑ k ∈ S, single (L := L) (s := s) k (f.coeff k)).coeff =
      ∑ k ∈ S, (single (L := L) (s := s) k (f.coeff k)).coeff :=
    map_sum (⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ : PeriodicSobolev L s →+ ℤ → ℂ) _ S
  rw [hsum]; simp [Finset.sum_apply, Pi.single_apply, Finset.mem_coe.not.1 hmS]

/-! ### Zero-mean, real-valuedness, inclusions, derivative, and `CircleSobolev` bridge -/

/-- Zero-mean predicate on $H^s(\mathbb{T}_L)$: $\hat f(0) = 0$. -/
def HasZeroMean (f : PeriodicSobolev L s) : Prop := f.coeff 0 = 0

@[simp, grind =] theorem hasZeroMean_iff (f : PeriodicSobolev L s) :
    HasZeroMean f ↔ f.coeff 0 = 0 := Iff.rfl

/-- Positive nontrivial witness for `HasZeroMean`. -/
theorem hasZeroMean_single_one : HasZeroMean (single (L := L) (s := s) 1 1) := by simp [HasZeroMean]

/-- Negative witness for `HasZeroMean`. -/
theorem not_hasZeroMean_single_zero : ¬ HasZeroMean (single (L := L) (s := s) 0 1) := by
  simp [HasZeroMean]

/-- Reality predicate on $H^s(\mathbb{T}_L)$: $\hat f(-k) = \overline{\hat f(k)}$. -/
def IsRealValued (f : PeriodicSobolev L s) : Prop := ∀ k : ℤ, f.coeff (-k) = star (f.coeff k)

@[simp, grind =] theorem isRealValued_iff (f : PeriodicSobolev L s) :
    IsRealValued f ↔ ∀ k : ℤ, f.coeff (-k) = star (f.coeff k) := Iff.rfl

/-- Positive nontrivial witness for `IsRealValued`. -/
theorem isRealValued_single_zero_one : IsRealValued (single (L := L) (s := s) 0 1) := fun k ↦ by
  by_cases hk : k = 0 <;> simp [hk]

/-- Negative witness for `IsRealValued`. -/
theorem not_isRealValued_single_zero_I : ¬ IsRealValued (single (L := L) (s := s) 0 Complex.I) := by
  intro h; have h0 : Complex.I = -Complex.I := by simpa using h 0
  have := congr_arg Complex.im h0; norm_num at this

private theorem normWeight_mul_le_of_le (hts : t ≤ s) (f : PeriodicSobolev L s) (k : ℤ) :
    normWeight L t k * ‖f.coeff k‖ ≤ 1 * (normWeight L s k * ‖f.coeff k‖) := by
  rw [one_mul]; unfold normWeight
  have hpos : 0 ≤ (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (by positivity [posScale_pos L]) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scaledFreqWeight_mono L hts k) hpos)
    (norm_nonneg _)

/-- Contractive inclusion $H^s(\mathbb{T}_L) \hookrightarrow H^t(\mathbb{T}_L)$ for $t \le s$. -/
def inclusion (hts : t ≤ s) : PeriodicSobolev L s →L[ℂ] PeriodicSobolev L t :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.coeff, memℓ2_of_forall_le (normWeight_mul_le_of_le hts f)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ norm_le_of_forall_le zero_le_one (normWeight_mul_le_of_le hts f)

@[simp] theorem coeff_inclusion (hts : t ≤ s) (f : PeriodicSobolev L s) :
    (inclusion hts f).coeff = f.coeff := by rfl

theorem inclusion_injective (hts : t ≤ s) : Function.Injective (inclusion (L := L) hts) :=
  fun _ _ h ↦ PeriodicSobolev.ext (by simpa using congr_arg coeff h)

theorem norm_inclusion_le (hts : t ≤ s) (f : PeriodicSobolev L s) : ‖inclusion hts f‖ ≤ ‖f‖ := by
  simpa using norm_le_of_forall_le zero_le_one (normWeight_mul_le_of_le hts f)

private theorem normWeight_deriv_le (f : PeriodicSobolev L s) (k : ℤ) :
    normWeight L (s - 1) k * ‖Complex.I * (scaledFreq L k : ℂ) * f.coeff k‖ ≤
      1 * (normWeight L s k * ‖f.coeff k‖) := by
  rw [one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  unfold normWeight
  have hw : scaledFreqWeight L (s - 1) k * |scaledFreq L k| ≤ scaledFreqWeight L s k := by
    have hadd : scaledFreqWeight L (s - 1) k * japBracket (scaledFreq L k) =
        scaledFreqWeight L s k := by
      rw [← Real.rpow_one (japBracket _), ← scaledFreqWeight_apply L 1 k,
        ← scaledFreqWeight_add_exp, sub_add_cancel]
    rw [← hadd]
    exact mul_le_mul_of_nonneg_left (abs_le_japBracket _) (scaledFreqWeight_nonneg _ _ _)
  have hpos : 0 ≤ (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (by positivity [posScale_pos L]) _
  calc _ = (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) *
          (scaledFreqWeight L (s - 1) k * |scaledFreq L k|) * ‖f.coeff k‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hpos) (norm_nonneg _)

/-- Spatial derivative $\partial_x : H^s(\mathbb{T}_L) \to H^{s - 1}(\mathbb{T}_L)$ multiplying
the $k$-th Fourier coefficient by $i k / L$. -/
def deriv : PeriodicSobolev L s →L[ℂ] PeriodicSobolev L (s - 1) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ Complex.I * (scaledFreq L k : ℂ) * f.coeff k,
        memℓ2_of_forall_le (normWeight_deriv_le f)⟩
      map_add' := fun _ _ ↦ PeriodicSobolev.ext (funext fun _ ↦ by simp [mul_add])
      map_smul' := fun _ _ ↦ PeriodicSobolev.ext (funext fun _ ↦ by
        simp only [coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
    1 fun f ↦ norm_le_of_forall_le zero_le_one (normWeight_deriv_le f)

@[simp] theorem coeff_deriv (f : PeriodicSobolev L s) (k : ℤ) :
    (deriv f).coeff k = Complex.I * (scaledFreq L k : ℂ) * f.coeff k := by rfl

/-- Exact $H^1(\mathbb{T}_L)$ norm splitting:
$\|f\|_{H^1}^2 = \|f\|_{L^2}^2 + \|\partial_x f\|_{L^2}^2$. -/
theorem norm_H1_sq_eq_L2_add_deriv_sq {L : ℝ} (hL : 0 < L) (f : PeriodicSobolev L 1) :
    ‖f‖ ^ 2 = ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) f‖ ^ 2 + ‖deriv f‖ ^ 2 := by
  refine (hasSum_norm_sq hL f).unique ?_
  convert (hasSum_norm_sq hL (inclusion (by norm_num : (0 : ℝ) ≤ 1) f)).add
    (hasSum_norm_sq hL (deriv f)) using 2 with k
  simp only [coeff_inclusion, coeff_deriv, mul_zero, sub_self, scaledFreqWeight_zero_right, mul_one,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [scaledFreqWeight_apply, Real.rpow_two, japBracket_sq]; ring

private theorem bracket_rpow_equiv (s x : ℝ) :
    absBracket x ^ s ≤ (Real.sqrt 2) ^ |s| * japBracket x ^ s ∧
      japBracket x ^ s ≤ (Real.sqrt 2) ^ |s| * absBracket x ^ s := by
  have h1 : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    refine ⟨?_, (Real.rpow_le_rpow (japBracket_nonneg x) (japBracket_le_absBracket x) hs).trans
      (le_mul_of_one_le_left (absBracket_rpow_nonneg x s) (Real.one_le_rpow h1 hs))⟩
    rw [← Real.mul_rpow (Real.sqrt_nonneg 2) (japBracket_nonneg x)]
    exact Real.rpow_le_rpow (absBracket_nonneg x) (absBracket_le_sqrt_two_mul_japBracket x) hs
  · rw [abs_of_neg hs]
    refine ⟨(Real.rpow_le_rpow_of_nonpos (japBracket_pos x) (japBracket_le_absBracket x)
      hs.le).trans (le_mul_of_one_le_left (japBracket_rpow_nonneg x s)
      (Real.one_le_rpow h1 (by linarith))), ?_⟩
    have h := Real.rpow_le_rpow_of_nonpos (absBracket_pos x)
      (absBracket_le_sqrt_two_mul_japBracket x) hs.le
    rw [Real.mul_rpow (Real.sqrt_nonneg 2) (japBracket_nonneg x)] at h
    have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (Real.sqrt_nonneg 2) (-s))
    rwa [← mul_assoc, ← Real.rpow_add (Real.sqrt_pos.2 zero_lt_two), neg_add_cancel,
      Real.rpow_zero, one_mul] at hm

/-- Continuous linear equivalence `PeriodicSobolev 1 s ≃L[ℂ] TauCeti.CircleSobolev s ℂ` preserving
Fourier coefficients identically. -/
def equivCircleSobolev (s : ℝ) : PeriodicSobolev 1 s ≃L[ℂ] TauCeti.CircleSobolev s ℂ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let C₁ : ℝ := (Real.sqrt 2) ^ |s| * (2 * Real.pi) ^ (1 / 2 : ℝ)
  let C₂ : ℝ := (Real.sqrt 2) ^ |s| * (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hfwd (f : PeriodicSobolev 1 s) (k : ℤ) :
      TauCeti.CircleSobolev.weight s k * ‖f.coeff k‖ ≤ C₁ * (normWeight 1 s k * ‖f.coeff k‖) := by
    have hmul : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add h2pi, add_neg_cancel, Real.rpow_zero]
    rw [TauCeti.CircleSobolev.weight_def, ← absBracket_apply]
    unfold normWeight; simp only [posScale_one, mul_one, scaledFreqWeight_apply, scaledFreq_one]
    calc absBracket (k : ℝ) ^ s * ‖f.coeff k‖
        ≤ (Real.sqrt 2) ^ |s| * japBracket (k : ℝ) ^ s * ‖f.coeff k‖ :=
          mul_le_mul_of_nonneg_right (bracket_rpow_equiv s k).1 (norm_nonneg _)
      _ = (Real.sqrt 2) ^ |s| * ((2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ))) *
            japBracket (k : ℝ) ^ s * ‖f.coeff k‖ := by rw [hmul, mul_one]
      _ = C₁ * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * japBracket (k : ℝ) ^ s * ‖f.coeff k‖) := by
          dsimp only [C₁]; ring
  have hbwd (g : TauCeti.CircleSobolev s ℂ) (k : ℤ) :
      normWeight 1 s k * ‖g.coeff k‖ ≤ C₂ * (TauCeti.CircleSobolev.weight s k * ‖g.coeff k‖) := by
    unfold normWeight; simp only [posScale_one, mul_one, scaledFreqWeight_apply, scaledFreq_one]
    rw [TauCeti.CircleSobolev.weight_def, ← absBracket_apply]
    have h1 := mul_le_mul_of_nonneg_left (bracket_rpow_equiv s k).2
      (Real.rpow_nonneg h2pi.le (-(1 / 2 : ℝ)))
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by dsimp only [C₂]; ring)
  have hnn (k : ℤ) : 0 ≤ (2 * Real.pi * posScale 1) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight 1 s k :=
    mul_nonneg (Real.rpow_nonneg (by positivity [posScale_pos 1]) _) (scaledFreqWeight_nonneg 1 s k)
  let toL : PeriodicSobolev 1 s →ₗ[ℂ] TauCeti.CircleSobolev s ℂ :=
    { toFun := fun f ↦ ⟨f.coeff, (f.memℓ2.const_smul C₁).mono' fun k ↦ by
        rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, TauCeti.CircleSobolev.norm_weight,
          Real.norm_of_nonneg (by positivity : 0 ≤ C₁), Real.norm_of_nonneg (hnn k)]
        simpa only [normWeight] using hfwd f k⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invL : TauCeti.CircleSobolev s ℂ →ₗ[ℂ] PeriodicSobolev 1 s :=
    { toFun := fun g ↦ ⟨g.coeff, (g.memℓp_weight_smul_coeff.const_smul C₂).mono' fun k ↦ by
        rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, TauCeti.CircleSobolev.norm_weight,
          Real.norm_of_nonneg (by positivity : 0 ≤ C₂), Real.norm_of_nonneg (hnn k)]
        simpa only [normWeight] using hbwd g k⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ContinuousLinearEquiv.ofContinuousLinearMap
    (toL.mkContinuous C₁ fun f ↦ norm_le_of_hasSum_le (by positivity)
      (fun k ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s k) (norm_nonneg _)) (hfwd f)
      (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff (toL f))
      (hasSum_sq_normWeight_mul_norm_coeff f))
    (invL.mkContinuous C₂ fun g ↦ norm_le_of_hasSum_le (by positivity)
      (fun k ↦ mul_nonneg (normWeight_nonneg 1 s k) (norm_nonneg _)) (hbwd g)
      (hasSum_sq_normWeight_mul_norm_coeff (invL g))
      (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff g))
    (ContinuousLinearMap.ext fun _ ↦ TauCeti.CircleSobolev.ext rfl)
    (ContinuousLinearMap.ext fun _ ↦ PeriodicSobolev.ext rfl)

@[simp] theorem coeff_equivCircleSobolev (s : ℝ) (f : PeriodicSobolev 1 s) :
    (equivCircleSobolev s f).coeff = f.coeff := by rfl

@[simp] theorem coeff_equivCircleSobolev_symm (s : ℝ) (g : TauCeti.CircleSobolev s ℂ) :
    ((equivCircleSobolev s).symm g).coeff = g.coeff := by rfl

end HilbertSpace

/-! ### Spatial evaluation, Sobolev $H^1 \hookrightarrow L^\infty$, Parseval, and convolution -/

section EvaluationAndParseval

/-- Spatial Fourier reconstruction on $\mathbb{T}_L$:
$(2\pi L)^{-1}\sum_{k \in \mathbb{Z}} \hat f(k) e^{i (k / L) x}$. -/
def evalPeriodic (L : ℝ) {s : ℝ} (f : PeriodicSobolev L s) (x : ℝ) : ℂ :=
  ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
    ∑' k : ℤ, f.coeff k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)

theorem evalPeriodic_def (L : ℝ) {s : ℝ} (f : PeriodicSobolev L s) :
    evalPeriodic L f = fun x : ℝ ↦ ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
      ∑' k : ℤ, f.coeff k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x) := by rfl

@[simp, grind =] theorem evalPeriodic_apply (L : ℝ) {s : ℝ} (f : PeriodicSobolev L s) (x : ℝ) :
    evalPeriodic L f x = ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
      ∑' k : ℤ, f.coeff k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x) := by rfl

private theorem norm_cexp_scaledFreq (L : ℝ) (k : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)‖ = 1 := by
  rw [show Complex.I * (scaledFreq L k : ℂ) * (x : ℂ) = ((scaledFreq L k * x : ℝ) : ℂ) * Complex.I
    by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem cexp_scaledFreq_mul (L : ℝ) (k m : ℤ) (x : ℝ) :
    Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x) *
      Complex.exp (Complex.I * (scaledFreq L m : ℂ) * x) =
    Complex.exp (Complex.I * (scaledFreq L (k + m) : ℂ) * x) := by
  rw [← Complex.exp_add, scaledFreq_add]; congr 1; push_cast; ring

private def convEquiv : ℤ × ℤ ≃ ℤ × ℤ :=
  ⟨fun p ↦ (p.2, p.1 - p.2), fun p ↦ (p.1 + p.2, p.1), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩

private theorem summable_norm_coeff_and_tsum_le {L s : ℝ} (hs : 1 / 2 < s)
    (f : PeriodicSobolev L s) :
    Summable (fun k : ℤ ↦ ‖f.coeff k‖) ∧
      (2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, ‖f.coeff k‖ ≤
        Real.sqrt ((2 * Real.pi * posScale L)⁻¹ *
          ∑' k : ℤ, scaledFreqWeight L (-2 * s) k) * ‖f‖ := by
  have hsq (k : ℤ) : normWeight L (-s) k ^ (2 : ℝ) =
      (2 * Real.pi * posScale L)⁻¹ * scaledFreqWeight L (-2 * s) k := by
    rw [Real.rpow_two, normWeight_sq]; ring_nf
  have hf : Summable (fun k : ℤ ↦ normWeight L (-s) k ^ (2 : ℝ)) := by
    simpa only [hsq] using (summable_scaledFreqWeight_neg_two_mul L hs).mul_left _
  have hg := hasSum_sq_normWeight_mul_norm_coeff f
  simp only [← Real.rpow_two] at hg
  obtain ⟨h1, h2⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun k ↦ normWeight_nonneg L (-s) k)
    (fun k ↦ mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)) hf hg.summable
  have hprod (k : ℤ) : normWeight L (-s) k * (normWeight L s k * ‖f.coeff k‖) =
      (2 * Real.pi * posScale L)⁻¹ * ‖f.coeff k‖ := by
    unfold normWeight
    have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
    have hinv : (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) *
        (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) = (2 * Real.pi * posScale L)⁻¹ := by
      rw [← Real.rpow_add h2pi, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    calc _ = ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) *
            (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ))) *
            (scaledFreqWeight L s k * scaledFreqWeight L (-s) k) * ‖f.coeff k‖ := by ring
      _ = _ := by rw [hinv, scaledFreqWeight_mul_neg_exp, mul_one]
  simp only [hprod] at h1 h2
  have h2pi_ne : (2 * Real.pi * posScale L) ≠ 0 := by positivity [posScale_pos L]
  refine ⟨by simpa only [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] using
    h1.mul_left (2 * Real.pi * posScale L), ?_⟩
  rw [tsum_mul_left] at h2
  refine h2.trans_eq ?_
  rw [hg.tsum_eq, tsum_congr hsq, tsum_mul_left, ← Real.rpow_mul (norm_nonneg _), Real.sqrt_eq_rpow]
  norm_num

/-- For $s > 1/2$, Fourier coefficients of $f \in H^s(\mathbb{T}_L)$ are absolutely summable. -/
theorem summable_norm_coeff {L s : ℝ} (hs : 1 / 2 < s) (f : PeriodicSobolev L s) :
    Summable (fun k : ℤ ↦ ‖f.coeff k‖) := (summable_norm_coeff_and_tsum_le hs f).1

/-- Normalized $\ell^1(\mathbb{Z}_L)$ bound for $f \in H^s(\mathbb{T}_L)$ with $s > 1/2$. -/
theorem tsum_norm_coeff_le {L s : ℝ} (hs : 1 / 2 < s) (f : PeriodicSobolev L s) :
    (2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, ‖f.coeff k‖ ≤
      Real.sqrt ((2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, scaledFreqWeight L (-2 * s) k) * ‖f‖ :=
  (summable_norm_coeff_and_tsum_le hs f).2

/-- For $s > 1/2$, `evalPeriodic L f` is continuous on $\mathbb{R}$. -/
theorem continuous_evalPeriodic {L s : ℝ} (hs : 1 / 2 < s) (f : PeriodicSobolev L s) :
    Continuous (evalPeriodic L f) := by
  rw [evalPeriodic_def]
  exact continuous_const.mul (continuous_tsum (fun _ ↦ by fun_prop) (summable_norm_coeff hs f)
    fun k x ↦ by rw [norm_mul, norm_cexp_scaledFreq, mul_one])

/-- Periodicity of `evalPeriodic L f` with period $2\pi L$ for $L > 0$. -/
theorem evalPeriodic_add_period {L : ℝ} (hL : 0 < L) {s : ℝ} (f : PeriodicSobolev L s) (x : ℝ) :
    evalPeriodic L f (x + 2 * Real.pi * L) = evalPeriodic L f x := by
  simp only [evalPeriodic_apply]; congr 1; refine tsum_congr fun k ↦ ?_; congr 1
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  rw [show Complex.I * (scaledFreq L k : ℂ) * ((x + 2 * Real.pi * L : ℝ) : ℂ) =
      Complex.I * (scaledFreq L k : ℂ) * (x : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
    rw [scaledFreq_apply, posScale_of_pos hL]; push_cast; field_simp,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem star_tsum_complex {α : Type*} (u : α → ℂ) :
    star (∑' a, u a) = ∑' a, star (u a) := by
  by_cases hs : Summable u
  · exact Complex.conjCLE.toContinuousLinearMap.map_tsum hs
  · have hns : ¬ Summable (fun a ↦ star (u a)) := fun h ↦ hs <|
      (Complex.conjCLE.toContinuousLinearMap.summable h).congr fun a ↦ by simp
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, star_zero]

private theorem star_evalPeriodic_eq {L s : ℝ} (f : PeriodicSobolev L s) (x : ℝ) :
    star (evalPeriodic L f x) = ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
      ∑' k : ℤ, star (f.coeff (-k)) * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x) := by
  simp only [evalPeriodic_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  refine congrArg _ ?_
  rw [← Complex.star_def, star_tsum_complex]
  refine ((Equiv.neg ℤ).tsum_eq fun k ↦
    star (f.coeff k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x))).symm.trans
    (tsum_congr fun k ↦ ?_)
  simp only [Equiv.neg_apply, star_mul', Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, scaledFreq_neg, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
  congr 1; ring_nf

/-- If $f \in H^s(\mathbb{T}_L)$ satisfies `IsRealValued`, then `evalPeriodic L f x` is real. -/
theorem evalPeriodic_im_eq_zero_of_isRealValued {L s : ℝ} {f : PeriodicSobolev L s}
    (hf : IsRealValued f) (x : ℝ) : (evalPeriodic L f x).im = 0 := by
  have hconj : star (evalPeriodic L f x) = evalPeriodic L f x := by
    rw [star_evalPeriodic_eq, evalPeriodic_apply]
    exact congrArg _ (tsum_congr fun k ↦ by rw [hf k, star_star])
  rw [Complex.star_def] at hconj; exact Complex.conj_eq_iff_im.1 hconj

/-- Explicit constant-$1$ Sobolev embedding
$H^1(\mathbb{T}_L) \hookrightarrow L^\infty(\mathbb{T}_L)$ for all $L \ge 1$. -/
theorem norm_evalPeriodic_le_norm_H1 {L : ℝ} (hL : 1 ≤ L) (f : PeriodicSobolev L 1) (x : ℝ) :
    ‖evalPeriodic L f x‖ ≤ ‖f‖ := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hsum := summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 1) f
  have hnt (k : ℤ) : ‖f.coeff k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)‖ =
      ‖f.coeff k‖ := by rw [norm_mul, norm_cexp_scaledFreq, mul_one]
  have hle1 : ‖evalPeriodic L f x‖ ≤ (2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, ‖f.coeff k‖ := by
    rw [evalPeriodic_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [posScale_pos L])]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity [posScale_pos L])
    exact (norm_tsum_le_tsum_norm (by simpa only [hnt] using hsum)).trans_eq (tsum_congr hnt)
  have hsqrt : Real.sqrt ((2 * Real.pi * posScale L)⁻¹ *
      ∑' k : ℤ, scaledFreqWeight L (-2 * 1) k) ≤ 1 := by
    rw [posScale_of_pos hL0, Real.sqrt_le_one]
    simpa only [scaledFreqWeight_apply, scaledFreq_apply, posScale_of_pos hL0, mul_one,
      Real.rpow_neg (japBracket_nonneg _), Real.rpow_two, japBracket_sq] using
      tsum_scaledFreqWeight_neg_two_le hL
  exact (hle1.trans (tsum_norm_coeff_le (by norm_num : (1 / 2 : ℝ) < 1) f)).trans
    (mul_le_of_le_one_left (norm_nonneg f) hsqrt)

/-- Discrete Fourier convolution on $\mathbb{Z}_L$:
$(a *_L b)(k) = (2\pi L)^{-1}\sum_{k_1 \in \mathbb{Z}} a(k_1) b(k - k_1)$. -/
def freqConv (L : ℝ) (a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  ((2 * Real.pi * posScale L)⁻¹ : ℝ) * ∑' k₁ : ℤ, a k₁ * b (k - k₁)

theorem freqConv_def (L : ℝ) (a b : ℤ → ℂ) :
    freqConv L a b = fun k : ℤ ↦
      ((2 * Real.pi * posScale L)⁻¹ : ℝ) * ∑' k₁ : ℤ, a k₁ * b (k - k₁) := by rfl

@[simp, grind =] theorem freqConv_apply (L : ℝ) (a b : ℤ → ℂ) (k : ℤ) :
    freqConv L a b k = ((2 * Real.pi * posScale L)⁻¹ : ℝ) * ∑' k₁ : ℤ, a k₁ * b (k - k₁) := by rfl

/-- Fourier convolution preserves Hermitian symmetry (`IsRealValued`). -/
theorem freqConv_isRealValued (L : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = star (a k)) (hb : ∀ k : ℤ, b (-k) = star (b k)) (k : ℤ) :
    freqConv L a b (-k) = star (freqConv L a b k) := by
  simp only [freqConv_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  refine congrArg _ ?_
  rw [← Complex.star_def, star_tsum_complex]
  refine ((Equiv.neg ℤ).tsum_eq fun k₁ ↦ a k₁ * b (-k - k₁)).symm.trans (tsum_congr fun k₁ ↦ ?_)
  simp only [Equiv.neg_apply, ha, show -k - -k₁ = -(k - k₁) by ring, hb, star_mul']

private theorem summable_norm_freqConv_of_summable_norm (L : ℝ) {a b : ℤ → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖)) (hb : Summable (fun k ↦ ‖b k‖)) :
    Summable (fun k : ℤ ↦ ‖freqConv L a b k‖) := by
  have hprod' : Summable (fun p : ℤ × ℤ ↦ ‖a p.2‖ * ‖b (p.1 - p.2)‖) :=
    convEquiv.summable_iff.2 (ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  refine (hprod'.prod.mul_left (2 * Real.pi * posScale L)⁻¹).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [freqConv_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity [posScale_pos L])]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity [posScale_pos L])
  exact (norm_tsum_le_tsum_norm (by simpa only [norm_mul] using hprod'.prod_factor k)).trans_eq
    (tsum_congr fun _ ↦ norm_mul _ _)

/-- Product of two spatial reconstructions equals the Fourier reconstruction of `freqConv`
(for $s > 1/2$). -/
theorem evalPeriodic_mul_eq {L s : ℝ} (hs : 1 / 2 < s) (f g : PeriodicSobolev L s) (x : ℝ) :
    evalPeriodic L f x * evalPeriodic L g x =
      ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
        ∑' k : ℤ, freqConv L f.coeff g.coeff k *
          Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x) := by
  have hfa : Summable (fun k : ℤ ↦
      ‖f.coeff k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)‖) := by
    simpa only [norm_mul, norm_cexp_scaledFreq, mul_one] using summable_norm_coeff hs f
  have hgb : Summable (fun k : ℤ ↦
      ‖g.coeff k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)‖) := by
    simpa only [norm_mul, norm_cexp_scaledFreq, mul_one] using summable_norm_coeff hs g
  have hprod : Summable (fun p : ℤ × ℤ ↦
      (f.coeff p.1 * Complex.exp (Complex.I * (scaledFreq L p.1 : ℂ) * x)) *
        (g.coeff p.2 * Complex.exp (Complex.I * (scaledFreq L p.2 : ℂ) * x))) :=
    (hfa.mul_of_nonneg hgb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
      fun _ ↦ by rw [norm_mul]
  have hterm (p : ℤ × ℤ) :
      f.coeff (convEquiv p).1 * Complex.exp (Complex.I * (scaledFreq L (convEquiv p).1 : ℂ) * x) *
        (g.coeff (convEquiv p).2 * Complex.exp (Complex.I * (scaledFreq L (convEquiv p).2 : ℂ) * x))
      = f.coeff p.2 * g.coeff (p.1 - p.2) *
          Complex.exp (Complex.I * (scaledFreq L p.1 : ℂ) * x) := by
    simp only [convEquiv, Equiv.coe_fn_mk]
    rw [mul_mul_mul_comm, cexp_scaledFreq_mul, add_sub_cancel]
  have hprod' := (convEquiv.summable_iff.2 hprod).congr hterm
  rw [evalPeriodic_apply, evalPeriodic_apply, mul_mul_mul_comm,
    tsum_mul_tsum_of_summable_norm hfa hgb, ← convEquiv.tsum_eq, tsum_congr hterm, hprod'.tsum_prod]
  simp only [freqConv_apply, mul_assoc, ← tsum_mul_left, ← tsum_mul_right]

private theorem intervalIntegral_cexp_scaledFreq {L : ℝ} (hL : 0 < L) (m : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi * L), Complex.exp (Complex.I * (scaledFreq L m : ℂ) * x) =
      if m = 0 then (2 * Real.pi * L : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hc : Complex.I * (scaledFreq L m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.2 (div_ne_zero (Int.cast_ne_zero.2 hm) (posScale_pos L).ne'))
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
    rw [integral_exp_mul_complex hc, show Complex.I * (scaledFreq L m : ℂ) *
        ((2 * Real.pi * L : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
      rw [scaledFreq_apply, posScale_of_pos hL]; push_cast; field_simp,
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, zero_div]

private theorem integral_scaled_tsum_mul {L : ℝ} (hL : 0 < L) {a b : ℤ → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖)) (hb : Summable (fun k ↦ ‖b k‖)) :
    ∫ x in (0 : ℝ)..(2 * Real.pi * L),
      (((2 * Real.pi * L)⁻¹ : ℝ) *
        ∑' k : ℤ, a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)) *
      (((2 * Real.pi * L)⁻¹ : ℝ) *
        ∑' m : ℤ, b m * Complex.exp (Complex.I * (scaledFreq L m : ℂ) * x)) =
      ((2 * Real.pi * L)⁻¹ : ℂ) * ∑' k : ℤ, a k * b (-k) := by
  have hprod_norm := ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi * L := by positivity
  have h2pi_c : (2 * Real.pi * L : ℂ) ≠ 0 := by
    rw [show (2 * Real.pi * L : ℂ) = ((2 * Real.pi * L : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have hfun (x : ℝ) :
      (∑' k : ℤ, a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)) *
        (∑' m : ℤ, b m * Complex.exp (Complex.I * (scaledFreq L m : ℂ) * x)) =
      ∑' p : ℤ × ℤ, a p.1 * b p.2 *
        Complex.exp (Complex.I * (scaledFreq L (p.1 + p.2) : ℂ) * x) := by
    rw [tsum_mul_tsum_of_summable_norm
      (by simpa only [norm_mul, norm_cexp_scaledFreq, mul_one] using ha)
      (by simpa only [norm_mul, norm_cexp_scaledFreq, mul_one] using hb)]
    exact tsum_congr fun p ↦ by rw [mul_mul_mul_comm, cexp_scaledFreq_mul]
  have hmain : ∫ x in (0 : ℝ)..(2 * Real.pi * L),
      (∑' k : ℤ, a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)) *
        (∑' m : ℤ, b m * Complex.exp (Complex.I * (scaledFreq L m : ℂ) * x)) =
      (2 * Real.pi * L : ℂ) * ∑' k : ℤ, a k * b (-k) := by
    simp_rw [hfun]; rw [intervalIntegral.integral_of_le h2pi_nn]
    have hint (p : ℤ × ℤ) : Integrable (fun x : ℝ ↦ a p.1 * b p.2 *
        Complex.exp (Complex.I * (scaledFreq L (p.1 + p.2) : ℂ) * x))
        (volume.restrict (Ioc 0 (2 * Real.pi * L))) :=
      (by fun_prop : Continuous fun x : ℝ ↦ _).integrableOn_Ioc
    have hnorm_int (p : ℤ × ℤ) : ∫ x in Ioc (0 : ℝ) (2 * Real.pi * L),
        ‖a p.1 * b p.2 * Complex.exp (Complex.I * (scaledFreq L (p.1 + p.2) : ℂ) * x)‖ =
        (2 * Real.pi * L) * (‖a p.1‖ * ‖b p.2‖) := by
      simp only [norm_mul, norm_cexp_scaledFreq, mul_one, integral_const, smul_eq_mul,
        Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal h2pi_nn]
    rw [← integral_tsum_of_summable_integral_norm hint
      (by simpa only [hnorm_int] using hprod_norm.mul_left (2 * Real.pi * L))]
    have hterm (p : ℤ × ℤ) : (∫ x in Ioc (0 : ℝ) (2 * Real.pi * L),
        a p.1 * b p.2 * Complex.exp (Complex.I * (scaledFreq L (p.1 + p.2) : ℂ) * x)) =
        if p.1 + p.2 = 0 then (2 * Real.pi * L : ℂ) * (a p.1 * b p.2) else 0 := by
      rw [← intervalIntegral.integral_of_le h2pi_nn, intervalIntegral.integral_const_mul,
        intervalIntegral_cexp_scaledFreq hL (p.1 + p.2)]
      split_ifs <;> ring
    simp_rw [hterm]
    have hdiag : Summable (fun p : ℤ × ℤ ↦
        if p.1 + p.2 = 0 then (2 * Real.pi * L : ℂ) * (a p.1 * b p.2) else 0) :=
      (hprod_norm.mul_left (2 * Real.pi * L)).of_norm_bounded fun p ↦ by
        split_ifs
        · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hL.le]; exact le_rfl
        · rw [norm_zero]; positivity
    rw [hdiag.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_eq_single (-k) (fun m hm ↦ by simp [show k + m ≠ 0 by omega])]; simp
  have hpull : (fun x : ℝ ↦
      (((2 * Real.pi * L)⁻¹ : ℝ) *
        ∑' k : ℤ, a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)) *
      (((2 * Real.pi * L)⁻¹ : ℝ) *
        ∑' m : ℤ, b m * Complex.exp (Complex.I * (scaledFreq L m : ℂ) * x))) =
      fun x : ℝ ↦ (((2 * Real.pi * L)⁻¹ : ℝ) * ((2 * Real.pi * L)⁻¹ : ℝ) : ℂ) *
        ((∑' k : ℤ, a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)) *
          (∑' m : ℤ, b m * Complex.exp (Complex.I * (scaledFreq L m : ℂ) * x))) := by
    ext x; push_cast; ring
  rw [hpull, intervalIntegral.integral_const_mul, hmain]; push_cast; field_simp

/-- Bilinear Fourier integral identity on $\mathbb{T}_L$ for $s > 1/2$. -/
theorem integral_mul_evalPeriodic {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : 1 / 2 < s)
    (f g : PeriodicSobolev L s) :
    ∫ x in (0 : ℝ)..(2 * Real.pi * L), evalPeriodic L f x * evalPeriodic L g x =
      ((2 * Real.pi * L)⁻¹ : ℂ) * ∑' k : ℤ, f.coeff k * g.coeff (-k) := by
  simpa only [evalPeriodic_apply, posScale_of_pos hL] using
    integral_scaled_tsum_mul hL (summable_norm_coeff hs f) (summable_norm_coeff hs g)

/-- Hermitian inner-product Parseval identity on $\mathbb{T}_L$ for $s > 1/2$. -/
theorem integral_conj_mul_evalPeriodic {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : 1 / 2 < s)
    (f g : PeriodicSobolev L s) :
    ∫ x in (0 : ℝ)..(2 * Real.pi * L), star (evalPeriodic L f x) * evalPeriodic L g x =
      ((2 * Real.pi * L)⁻¹ : ℂ) * ∑' k : ℤ, star (f.coeff k) * g.coeff k := by
  have ha : Summable (fun k : ℤ ↦ ‖star (f.coeff (-k))‖) := by
    simpa only [norm_star, Function.comp_def, Equiv.neg_apply] using
      (Equiv.neg ℤ).summable_iff.2 (summable_norm_coeff hs f)
  have h := integral_scaled_tsum_mul hL ha (summable_norm_coeff hs g)
  have hneg : (∑' k : ℤ, star (f.coeff (-k)) * g.coeff (-k)) =
      ∑' k : ℤ, star (f.coeff k) * g.coeff k :=
    (Equiv.neg ℤ).tsum_eq fun k ↦ star (f.coeff k) * g.coeff k
  rw [hneg] at h
  simp_rw [star_evalPeriodic_eq]
  simpa only [evalPeriodic_apply, posScale_of_pos hL] using h

/-- Parseval's identity on $\mathbb{T}_L$ for $s > 1/2$:
$\int_0^{2\pi L} |f(x)|^2\,dx = \|f\|_{L^2(\mathbb{T}_L)}^2$. -/
theorem integral_norm_sq_evalPeriodic {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : 1 / 2 < s)
    (f : PeriodicSobolev L s) :
    ∫ x in (0 : ℝ)..(2 * Real.pi * L), ‖evalPeriodic L f x‖ ^ 2 =
      ‖inclusion (by linarith : (0 : ℝ) ≤ s) f‖ ^ 2 := by
  have h := congr_arg Complex.re (integral_conj_mul_evalPeriodic hL hs f f)
  have hstar (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hstar] at h
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_re, ← Complex.ofReal_tsum,
    show ((2 * Real.pi * L)⁻¹ : ℂ) = (((2 * Real.pi * L)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h
  rw [h, norm_sq_eq_tsum hL]
  simp only [coeff_inclusion, mul_zero, scaledFreqWeight_zero_right, one_mul]

/-- Trilinear Fourier integral identity on $\mathbb{T}_L$ for $s > 1/2$. -/
theorem integral_mul_mul_evalPeriodic {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : 1 / 2 < s)
    (f g h : PeriodicSobolev L s) :
    ∫ x in (0 : ℝ)..(2 * Real.pi * L),
      evalPeriodic L f x * evalPeriodic L g x * evalPeriodic L h x =
      ((2 * Real.pi * L)⁻¹ : ℂ) ^ 2 *
        ∑' k₁ : ℤ, ∑' k₂ : ℤ, f.coeff k₁ * g.coeff k₂ * h.coeff (-k₁ - k₂) := by
  have ha := summable_norm_coeff hs f
  have hb := summable_norm_coeff hs g
  have hc := summable_norm_coeff hs h
  have hint : ∫ x in (0 : ℝ)..(2 * Real.pi * L),
      evalPeriodic L f x * evalPeriodic L g x * evalPeriodic L h x =
      ((2 * Real.pi * L)⁻¹ : ℂ) * ∑' k : ℤ, freqConv L f.coeff g.coeff k * h.coeff (-k) := by
    simp_rw [evalPeriodic_mul_eq hs f g]
    simpa only [evalPeriodic_apply, posScale_of_pos hL] using
      integral_scaled_tsum_mul hL (summable_norm_freqConv_of_summable_norm L ha hb) hc
  rw [hint]
  have hprod : Summable (fun p : ℤ × ℤ ↦ f.coeff p.1 * g.coeff p.2 * h.coeff (-p.1 - p.2)) :=
    (((ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right
      (∑' k : ℤ, ‖h.coeff k‖)).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦
      mul_le_mul_of_nonneg_left (hc.le_tsum _ fun _ _ ↦ norm_nonneg _)
        (by positivity)).of_norm_bounded fun _ ↦ by rw [norm_mul, norm_mul]
  have he (p : ℤ × ℤ) : f.coeff (convEquiv p).1 * g.coeff (convEquiv p).2 *
      h.coeff (-(convEquiv p).1 - (convEquiv p).2) =
      f.coeff p.2 * g.coeff (p.1 - p.2) * h.coeff (-p.1) := by
    simp only [convEquiv, Equiv.coe_fn_mk, show -p.2 - (p.1 - p.2) = -p.1 by ring]
  have hprod' := (convEquiv.summable_iff.2 hprod).congr he
  have hsum : (∑' k : ℤ, (∑' k₁ : ℤ, f.coeff k₁ * g.coeff (k - k₁)) * h.coeff (-k)) =
      ∑' k₁ : ℤ, ∑' k₂ : ℤ, f.coeff k₁ * g.coeff k₂ * h.coeff (-k₁ - k₂) := by
    simp_rw [← tsum_mul_right]
    rw [← hprod'.tsum_prod, ← hprod.tsum_prod,
      ← convEquiv.tsum_eq (fun p : ℤ × ℤ ↦ f.coeff p.1 * g.coeff p.2 * h.coeff (-p.1 - p.2))]
    exact (tsum_congr he).symm
  have hpull : (∑' k : ℤ, freqConv L f.coeff g.coeff k * h.coeff (-k)) =
      ((2 * Real.pi * L)⁻¹ : ℂ) *
        ∑' k : ℤ, (∑' k₁ : ℤ, f.coeff k₁ * g.coeff (k - k₁)) * h.coeff (-k) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    simp only [freqConv_apply, posScale_of_pos hL]; push_cast; ring
  rw [hpull, hsum]; ring

end EvaluationAndParseval

/-! ### KdV / Majda–Biello spatial rescaling -/

section Rescaling

/-- Fourier-side KdV spatial rescaling of coefficients: $(\mathcal{S}_L c)(k) = L^{-1} c(k)$. -/
def rescaleCoeff (L : ℝ) (c : ℤ → ℂ) (k : ℤ) : ℂ := ((L⁻¹ : ℝ) : ℂ) * c k

theorem rescaleCoeff_def (L : ℝ) (c : ℤ → ℂ) :
    rescaleCoeff L c = fun k : ℤ ↦ ((L⁻¹ : ℝ) : ℂ) * c k := by rfl

@[simp, grind =] theorem rescaleCoeff_apply (L : ℝ) (c : ℤ → ℂ) (k : ℤ) :
    rescaleCoeff L c k = ((L⁻¹ : ℝ) : ℂ) * c k := by rfl

private theorem normWeight_rescale_le {L s : ℝ} (hL : 1 ≤ L) (hs : 0 ≤ s)
    (f : PeriodicSobolev 1 s) (k : ℤ) :
    normWeight L s k * ‖rescaleCoeff L f.coeff k‖ ≤
      L ^ (-(3 / 2 : ℝ)) * (normWeight 1 s k * ‖f.coeff k‖) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hfreq : scaledFreqWeight L s k ≤ scaledFreqWeight 1 s k := by
    rw [scaledFreqWeight_apply, scaledFreqWeight_apply]
    refine Real.rpow_le_rpow (japBracket_nonneg _) ?_ hs
    rw [japBracket_apply, japBracket_apply, scaledFreq_apply, scaledFreq_one, posScale_of_pos hL0,
      div_pow]
    exact Real.sqrt_le_sqrt (by gcongr; exact div_le_self (sq_nonneg _) (by nlinarith))
  unfold normWeight
  rw [posScale_of_pos hL0, posScale_one, mul_one, rescaleCoeff_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hL0.le),
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hL0.le]
  have hpow : L ^ (-(1 / 2 : ℝ)) * L⁻¹ = L ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL0]; congr 1; norm_num
  calc _ = L ^ (-(3 / 2 : ℝ)) * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
          scaledFreqWeight L s k * ‖f.coeff k‖) := by rw [← hpow]; ring
    _ ≤ _ := by gcongr

/-- KdV / Majda–Biello spatial rescaling $u \mapsto u^L$, where $u^L(x) = L^{-2} u(L^{-1} x)$, as
a bounded linear map $H^s(\mathbb{T}_1) \to H^s(\mathbb{T}_L)$ for $L \ge 1$ and $s \ge 0$. -/
def rescale {L s : ℝ} (hL : 1 ≤ L) (hs : 0 ≤ s) : PeriodicSobolev 1 s →L[ℂ] PeriodicSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨rescaleCoeff L f.coeff, memℓ2_of_forall_le (normWeight_rescale_le hL hs f)⟩
      map_add' := fun _ _ ↦ PeriodicSobolev.ext (funext fun _ ↦ by
        simp [rescaleCoeff_apply, mul_add])
      map_smul' := fun _ _ ↦ PeriodicSobolev.ext (funext fun _ ↦ by
        simp only [rescaleCoeff_apply, coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring) }
    (L ^ (-(3 / 2 : ℝ))) fun f ↦
      norm_le_of_forall_le (Real.rpow_nonneg (zero_le_one.trans hL) _)
        (normWeight_rescale_le hL hs f)

@[simp] theorem coeff_rescale {L s : ℝ} (hL : 1 ≤ L) (hs : 0 ≤ s) (f : PeriodicSobolev 1 s)
    (k : ℤ) : (rescale hL hs f).coeff k = ((L⁻¹ : ℝ) : ℂ) * f.coeff k := by rfl

/-- Exact $L^2$ scaling identity:
$\|u^L\|_{L^2(\mathbb{T}_L)} = L^{-3/2}\|u\|_{L^2(\mathbb{T}_1)}$. -/
theorem norm_rescale_L2 {L : ℝ} (hL : 1 ≤ L) (f : PeriodicSobolev 1 0) :
    ‖rescale hL le_rfl f‖ = L ^ (-(3 / 2 : ℝ)) * ‖f‖ := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_eq_tsum hL0, mul_pow, norm_sq_eq_tsum zero_lt_one]
  simp only [coeff_rescale, mul_zero, scaledFreqWeight_zero_right, one_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hL0.le), mul_pow, tsum_mul_left]
  have hpow : (L ^ (-(3 / 2 : ℝ))) ^ 2 = L⁻¹ * (L⁻¹) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, show -(3 / 2 : ℝ) * (2 : ℕ) = -3 by norm_num,
      ← Real.rpow_neg_one, sq, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; norm_num
  rw [hpow]; field_simp

/-- $H^s$ scaling upper bound for $L \ge 1$ and $s \ge 0$. -/
theorem norm_rescale_le {L s : ℝ} (hL : 1 ≤ L) (hs : 0 ≤ s) (f : PeriodicSobolev 1 s) :
    ‖rescale hL hs f‖ ≤ L ^ (-(3 / 2 : ℝ)) * ‖f‖ :=
  norm_le_of_forall_le (Real.rpow_nonneg (zero_le_one.trans hL) _) (normWeight_rescale_le hL hs f)

/-- Spatial identity for KdV rescaling:
`evalPeriodic L (rescale hL hs f) x = L^(-2) * evalPeriodic 1 f (x / L)`. -/
theorem evalPeriodic_rescale {L s : ℝ} (hL : 1 ≤ L) (hs : 0 ≤ s)
    (f : PeriodicSobolev 1 s) (x : ℝ) :
    evalPeriodic L (rescale hL hs f) x = ((L ^ (-2 : ℝ) : ℝ) : ℂ) * evalPeriodic 1 f (x / L) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hpow : (L ^ (-2 : ℝ) : ℝ) = L⁻¹ * L⁻¹ := by
    rw [Real.rpow_neg hL0.le, Real.rpow_two, sq, mul_inv]
  simp only [evalPeriodic_apply, coeff_rescale, posScale_of_pos hL0, posScale_one, mul_one,
    scaledFreq_apply, mul_assoc, tsum_mul_left, hpow]
  rw [show (∑' k : ℤ, f.coeff k * Complex.exp (Complex.I * (↑((k : ℝ) / L) * ↑x))) =
      ∑' k : ℤ, f.coeff k * Complex.exp (Complex.I * (↑((k : ℝ) / 1) * ↑(x / L))) from
    tsum_congr fun k ↦ by congr 2; push_cast; ring]
  push_cast; field_simp
  exact tsum_congr fun k ↦ congrArg _ (congrArg Complex.exp (by ring))

end Rescaling

end PeriodicSobolev

/-! ### General fiber-cardinality convolution and admissible frequency-band $\ell^2$ bounds -/

section LatticeSparsity

private theorem sum_sq_sum_mul_sub_le (S : ℤ → Finset ℤ) {D : ℕ}
    (hD : ∀ k : ℤ, (S k).card ≤ D) {f g : ℤ → ℝ}
    (hf : Summable (fun k : ℤ ↦ f k ^ 2)) (hg : Summable (fun k : ℤ ↦ g k ^ 2)) (F : Finset ℤ) :
    ∑ k ∈ F, (∑ k₁ ∈ S k, f k₁ * g (k - k₁)) ^ 2 ≤
      (D : ℝ) * (∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2) := by
  have hcs (k : ℤ) : (∑ k₁ ∈ S k, f k₁ * g (k - k₁)) ^ 2 ≤
      (D : ℝ) * ∑ k₁ ∈ S k, f k₁ ^ 2 * g (k - k₁) ^ 2 :=
    (sq_sum_le_card_mul_sum_sq (s := S k) (f := fun k₁ ↦ f k₁ * g (k - k₁))).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hD k))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
        (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2)))
  let K₁ : Finset ℤ := F.biUnion S
  let K₂ : Finset ℤ := F.biUnion fun k ↦ (S k).image fun k₁ ↦ k - k₁
  have hdouble : ∑ k ∈ F, ∑ k₁ ∈ S k, f k₁ ^ 2 * g (k - k₁) ^ 2 ≤
      (∑ k₁ ∈ K₁, f k₁ ^ 2) * (∑ k₂ ∈ K₂, g k₂ ^ 2) := by
    let φ : (Σ _ : ℤ, ℤ) → ℤ × ℤ := fun p ↦ (p.2, p.1 - p.2)
    have hinj : Set.InjOn φ (F.sigma S : Set (Σ _ : ℤ, ℤ)) := fun p _ q _ hpq ↦ by
      simp only [φ, Prod.mk.injEq] at hpq; exact Sigma.ext (by omega) (heq_of_eq hpq.1)
    have hsub : (F.sigma S).image φ ⊆ K₁ ×ˢ K₂ := fun q hq ↦ by
      rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_sigma.1 hp with ⟨hkF, hk₁S⟩
      exact Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨p.1, hkF, hk₁S⟩,
        Finset.mem_biUnion.2 ⟨p.1, hkF, Finset.mem_image.2 ⟨p.2, hk₁S, rfl⟩⟩⟩
    rw [Finset.sum_mul_sum, ← Finset.sum_product',
      show ∑ k ∈ F, ∑ k₁ ∈ S k, f k₁ ^ 2 * g (k - k₁) ^ 2 =
        ∑ p ∈ F.sigma S, f (φ p).1 ^ 2 * g (φ p).2 ^ 2 from
        (Finset.sum_sigma F S fun p ↦ f p.2 ^ 2 * g (p.1 - p.2) ^ 2).symm,
      ← Finset.sum_image (f := fun q : ℤ × ℤ ↦ f q.1 ^ 2 * g q.2 ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc _ ≤ (D : ℝ) * ∑ k ∈ F, ∑ k₁ ∈ S k, f k₁ ^ 2 * g (k - k₁) ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ hcs k).trans_eq (Finset.mul_sum ..).symm
    _ ≤ (D : ℝ) * ((∑ k₁ ∈ K₁, f k₁ ^ 2) * (∑ k₂ ∈ K₂, g k₂ ^ 2)) :=
        mul_le_mul_of_nonneg_left hdouble (Nat.cast_nonneg D)
    _ ≤ (D : ℝ) * ((∑' k₁ : ℤ, f k₁ ^ 2) * (∑' k₂ : ℤ, g k₂ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hf.sum_le_tsum K₁ fun _ _ ↦ sq_nonneg _)
          (hg.sum_le_tsum K₂ fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))
          (Nat.cast_nonneg D)
    _ = _ := by ring

/-- Summability of a fiber-restricted discrete convolution with uniformly bounded fiber size. -/
theorem summable_sq_sum_mul_sub (S : ℤ → Finset ℤ) {D : ℕ}
    (hD : ∀ k : ℤ, (S k).card ≤ D) {f g : ℤ → ℝ}
    (hf : Summable (fun k : ℤ ↦ f k ^ 2)) (hg : Summable (fun k : ℤ ↦ g k ^ 2)) :
    Summable (fun k : ℤ ↦ (∑ k₁ ∈ S k, f k₁ * g (k - k₁)) ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_sq_sum_mul_sub_le S hD hf hg)

/-- General fiber-cardinality convolution bound: if `#(S k) ≤ D` for all `k : ℤ`, then
$\sum_{k \in \mathbb{Z}} \bigl(\sum_{k_1 \in S(k)} f(k_1) g(k - k_1)\bigr)^2 \le
D \|f\|_{\ell^2}^2 \|g\|_{\ell^2}^2$. -/
theorem tsum_sq_sum_mul_sub_le (S : ℤ → Finset ℤ) {D : ℕ}
    (hD : ∀ k : ℤ, (S k).card ≤ D) {f g : ℤ → ℝ}
    (hf : Summable (fun k : ℤ ↦ f k ^ 2)) (hg : Summable (fun k : ℤ ↦ g k ^ 2)) :
    ∑' k : ℤ, (∑ k₁ ∈ S k, f k₁ * g (k - k₁)) ^ 2 ≤
      (D : ℝ) * (∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2) :=
  (summable_sq_sum_mul_sub S hD hf hg).tsum_le_of_sum_le (sum_sq_sum_mul_sub_le S hD hf hg)

/-- Finite set of admissible integer frequencies
$\Theta_A(k; a) = \{k_1 \in \mathbb{Z} : |k_1 - a k| \le A\}$. -/
def admissibleSet (A a : ℝ) (k : ℤ) : Finset ℤ :=
  Finset.Icc ⌈a * (k : ℝ) - A⌉ ⌊a * (k : ℝ) + A⌋

theorem admissibleSet_def (A a : ℝ) (k : ℤ) :
    admissibleSet A a k = Finset.Icc ⌈a * (k : ℝ) - A⌉ ⌊a * (k : ℝ) + A⌋ := by rfl

@[simp, grind =] theorem mem_admissibleSet_iff (A a : ℝ) (k k₁ : ℤ) :
    k₁ ∈ admissibleSet A a k ↔ |(k₁ : ℝ) - a * (k : ℝ)| ≤ A := by
  rw [admissibleSet_def, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Uniform cardinality bound $\#\Theta_A(k; a) \le 2A + 1$ for $A \ge 0$. -/
theorem card_admissibleSet_le {A : ℝ} (hA : 0 ≤ A) (a : ℝ) (k : ℤ) :
    ((admissibleSet A a k).card : ℝ) ≤ 2 * A + 1 := by
  rw [admissibleSet_def, Int.card_Icc]
  by_cases h : ⌈a * (k : ℝ) - A⌉ ≤ ⌊a * (k : ℝ) + A⌋
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast
    linarith [Int.floor_le (a * (k : ℝ) + A), Int.le_ceil (a * (k : ℝ) - A)]
  · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]; linarith

/-- Dual-fiber symmetry: for $a \ne 0$, $k_1 \in \Theta_A(k; a)$ iff
$k \in \Theta_{A/|a|}(k_1; a^{-1})$. -/
theorem mem_admissibleSet_symm_iff (A : ℝ) {a : ℝ} (ha : a ≠ 0) (k k₁ : ℤ) :
    k₁ ∈ admissibleSet A a k ↔ k ∈ admissibleSet (A / |a|) a⁻¹ k₁ := by
  rw [mem_admissibleSet_iff, mem_admissibleSet_iff, le_div_iff₀ (abs_pos.2 ha),
    show |(k : ℝ) - a⁻¹ * (k₁ : ℝ)| * |a| = |(k₁ : ℝ) - a * (k : ℝ)| by
      rw [← abs_mul, sub_mul, mul_right_comm, inv_mul_cancel₀ ha, one_mul, mul_comm (k : ℝ) a,
        abs_sub_comm]]

private theorem sum_sq_sum_admissibleSet_le {A a : ℝ} (hA : 0 ≤ A) (ha : a ≠ 0) (m : ℤ)
    {f : ℤ → ℝ} (hf : Summable (fun k : ℤ ↦ f k ^ 2)) (F : Finset ℤ) :
    ∑ k ∈ F, (∑ k₁ ∈ admissibleSet A a k, |f (k₁ + m)|) ^ 2 ≤
      (2 * A + 1) * (2 * A / |a| + 1) * ∑' k : ℤ, f k ^ 2 := by
  have hcs (k : ℤ) : (∑ k₁ ∈ admissibleSet A a k, |f (k₁ + m)|) ^ 2 ≤
      (2 * A + 1) * ∑ k₁ ∈ admissibleSet A a k, f (k₁ + m) ^ 2 :=
    (sq_sum_le_card_mul_sum_sq (s := admissibleSet A a k) (f := fun k₁ ↦ |f (k₁ + m)|)).trans
      ((mul_le_mul_of_nonneg_right (card_admissibleSet_le hA a k)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
        (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ sq_abs _)))
  let K : Finset ℤ := (F.biUnion (admissibleSet A a)).image (· + m)
  have hdouble : ∑ k ∈ F, ∑ k₁ ∈ admissibleSet A a k, f (k₁ + m) ^ 2 ≤
      (2 * A / |a| + 1) * ∑ n' ∈ K, f n' ^ 2 := by
    have hfib : ∀ k ∈ F, ∑ k₁ ∈ admissibleSet A a k, f (k₁ + m) ^ 2 =
        ∑ n' ∈ K, if n' - m ∈ admissibleSet A a k then f n' ^ 2 else 0 := fun k hkF ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_bij (fun k₁ _ ↦ k₁ + m)
        (fun k₁ hk₁ ↦ Finset.mem_filter.2 ⟨Finset.mem_image.2
          ⟨k₁, Finset.mem_biUnion.2 ⟨k, hkF, hk₁⟩, rfl⟩, by simpa using hk₁⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun n' hn' ↦ ⟨n' - m, (Finset.mem_filter.1 hn').2, by omega⟩) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hfib, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun n' _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsub : F.filter (fun k ↦ n' - m ∈ admissibleSet A a k) ⊆
        admissibleSet (A / |a|) a⁻¹ (n' - m) := fun k hk ↦
      (mem_admissibleSet_symm_iff A ha k (n' - m)).1 (Finset.mem_filter.1 hk).2
    exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
      ((card_admissibleSet_le (div_nonneg hA (abs_nonneg a)) a⁻¹ (n' - m)).trans_eq (by ring))
  calc _ ≤ (2 * A + 1) * ∑ k ∈ F, ∑ k₁ ∈ admissibleSet A a k, f (k₁ + m) ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ hcs k).trans_eq (Finset.mul_sum ..).symm
    _ ≤ (2 * A + 1) * ((2 * A / |a| + 1) * ∑ n' ∈ K, f n' ^ 2) :=
        mul_le_mul_of_nonneg_left hdouble (by linarith)
    _ ≤ (2 * A + 1) * ((2 * A / |a| + 1) * ∑' n' : ℤ, f n' ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hf.sum_le_tsum K fun _ _ ↦ sq_nonneg _) (by positivity)) (by linarith)
    _ = _ := by ring

/-- Summability in the admissible frequency-sum $\ell^2$ lemma. -/
theorem summable_sq_sum_admissibleSet {A a : ℝ} (hA : 0 ≤ A) (ha : a ≠ 0) (m : ℤ)
    {f : ℤ → ℝ} (hf : Summable (fun k : ℤ ↦ f k ^ 2)) :
    Summable (fun k : ℤ ↦ (∑ k₁ ∈ admissibleSet A a k, |f (k₁ + m)|) ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_sq_sum_admissibleSet_le hA ha m hf)

/-- Admissible frequency-sum $\ell^2$ lemma: for $A \ge 0$, $a \ne 0$, $m \in \mathbb{Z}$, and
$f \in \ell^2(\mathbb{Z})$,
$\sum_{k \in \mathbb{Z}} \bigl(\sum_{k_1 \in \Theta_A(k; a)} |f(k_1 + m)|\bigr)^2 \le
(2A + 1)(2A/|a| + 1) \sum_{k \in \mathbb{Z}} f(k)^2$. -/
theorem tsum_sq_sum_admissibleSet_le {A a : ℝ} (hA : 0 ≤ A) (ha : a ≠ 0) (m : ℤ)
    {f : ℤ → ℝ} (hf : Summable (fun k : ℤ ↦ f k ^ 2)) :
    ∑' k : ℤ, (∑ k₁ ∈ admissibleSet A a k, |f (k₁ + m)|) ^ 2 ≤
      (2 * A + 1) * (2 * A / |a| + 1) * ∑' k : ℤ, f k ^ 2 :=
  (summable_sq_sum_admissibleSet hA ha m hf).tsum_le_of_sum_le
    (sum_sq_sum_admissibleSet_le hA ha m hf)

/-- Scaled $\mathbb{Z}_L$ version of the admissible frequency-sum $\ell^2$ lemma, with constant
independent of $L$, $f$, and $m$. -/
theorem scaled_tsum_sq_sum_admissibleSet_le (L : ℝ) {A a : ℝ} (hA : 0 ≤ A) (ha : a ≠ 0) (m : ℤ)
    {f : ℤ → ℝ} (hf : Summable (fun k : ℤ ↦ f k ^ 2)) :
    (2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, (∑ k₁ ∈ admissibleSet A a k, |f (k₁ + m)|) ^ 2 ≤
      (2 * A + 1) * (2 * A / |a| + 1) * ((2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, f k ^ 2) := by
  have h := mul_le_mul_of_nonneg_left (tsum_sq_sum_admissibleSet_le hA ha m hf)
    (by positivity [posScale_pos L] : 0 ≤ (2 * Real.pi * posScale L)⁻¹)
  linarith

/-- `ℝ≥0∞` Lebesgue integral version of the admissible frequency-sum lemma for
`scaledCountMeasure L`. -/
theorem lintegral_scaledCountMeasure_admissibleSet_le (L : ℝ) {A a : ℝ} (hA : 0 ≤ A) (ha : a ≠ 0)
    (m : ℤ) {f : ℤ → ℝ} (hf : Summable (fun k : ℤ ↦ f k ^ 2)) :
    ∫⁻ k : ℤ, ENNReal.ofReal ((∑ k₁ ∈ admissibleSet A a k, |f (k₁ + m)|) ^ 2)
        ∂scaledCountMeasure L ≤
      ENNReal.ofReal ((2 * A + 1) * (2 * A / |a| + 1)) *
        ∫⁻ k : ℤ, ENNReal.ofReal (f k ^ 2) ∂scaledCountMeasure L := by
  have hL : 0 < posScale L := posScale_pos L
  rw [scaledCountMeasure_def, lintegral_smul_measure, lintegral_smul_measure, lintegral_count,
    lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (summable_sq_sum_admissibleSet hA ha m hf),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hf, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (by positivity))]
  exact ENNReal.ofReal_le_ofReal (scaled_tsum_sq_sum_admissibleSet_le L hA ha m hf)

/-- Bilinear $(k_1, k)$ admissible-band pairing for $f, g \in \ell^2(\mathbb{Z})$. -/
theorem summable_and_tsum_mul_sum_admissibleSet_le {A a : ℝ} (hA : 0 ≤ A) (ha : a ≠ 0) (m : ℤ)
    {f g : ℤ → ℝ} (hf : Summable (fun k : ℤ ↦ f k ^ 2)) (hg : Summable (fun k : ℤ ↦ g k ^ 2)) :
    Summable (fun k : ℤ ↦ |g k| * ∑ k₁ ∈ admissibleSet A a k, |f (k₁ + m)|) ∧
      ∑' k : ℤ, |g k| * ∑ k₁ ∈ admissibleSet A a k, |f (k₁ + m)| ≤
        Real.sqrt ((2 * A + 1) * (2 * A / |a| + 1)) *
          Real.sqrt (∑' k : ℤ, f k ^ 2) * Real.sqrt (∑' k : ℤ, g k ^ 2) := by
  have hcs := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun k ↦ abs_nonneg (g k)) (fun k ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (by simpa only [Real.rpow_two, sq_abs] using hg)
    (by simpa only [Real.rpow_two] using summable_sq_sum_admissibleSet hA ha m hf)
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow]
  have hb := Real.sqrt_le_sqrt (tsum_sq_sum_admissibleSet_le hA ha m hf)
  rw [Real.sqrt_mul (mul_nonneg (by linarith) (by positivity))] at hb
  exact (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Bilinear $(k_1, k - k_1)$ admissible-band convolution bound for
$f, g \in \ell^2(\mathbb{Z})$. -/
theorem summable_and_tsum_sq_sum_admissibleSet_mul_sub_le {A : ℝ} (hA : 0 ≤ A) (a : ℝ)
    {f g : ℤ → ℝ} (hf : Summable (fun k : ℤ ↦ f k ^ 2)) (hg : Summable (fun k : ℤ ↦ g k ^ 2)) :
    Summable (fun k : ℤ ↦ (∑ k₁ ∈ admissibleSet A a k, f k₁ * g (k - k₁)) ^ 2) ∧
      ∑' k : ℤ, (∑ k₁ ∈ admissibleSet A a k, f k₁ * g (k - k₁)) ^ 2 ≤
        (2 * A + 1) * (∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2) := by
  have hD : ∀ k : ℤ, (admissibleSet A a k).card ≤ ⌊2 * A + 1⌋₊ := fun k ↦
    Nat.le_floor (card_admissibleSet_le hA a k)
  exact ⟨summable_sq_sum_mul_sub (admissibleSet A a) hD hf hg,
    (tsum_sq_sum_mul_sub_le (admissibleSet A a) hD hf hg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith))
        (tsum_nonneg fun _ ↦ sq_nonneg _)) (tsum_nonneg fun _ ↦ sq_nonneg _))⟩

end LatticeSparsity

end MeasureTheory
