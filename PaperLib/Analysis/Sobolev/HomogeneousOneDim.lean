/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MetricVariation
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Whole-Line One-Dimensional Sobolev Spaces and Homogeneous Negative-Order Space

This module develops classical one-dimensional Hilbert Sobolev spaces `H^k(ℝ)` and the
homogeneous negative-order Sobolev space `\dot H^{-1}(ℝ)` on the whole real line, together with
the whole-line Sobolev–Morrey embedding, far-field vanishing, zero-mean neutrality, `BV(ℝ)`
bridges, and canonical smooth profiles.

## Main declarations

* `TauCeti.l2NormReal`, `TauCeti.l2NormReal_eq_toReal_eLpNorm`, `TauCeti.l2NormReal_add_le`,
  `TauCeti.abs_integral_mul_le_l2NormReal_mul`
* `TauCeti.linftyNormReal`, `TauCeti.abs_le_linftyNormReal`,
  `TauCeti.memLp_two_mul_of_bdd_memLp_two`, `TauCeti.l2NormReal_mul_le_linfty_mul_l2`
* `TauCeti.MemSobolevOneDim`, `TauCeti.sobolevOneDimNorm`, `TauCeti.sobolevOneDimNorm_add_le`
* `TauCeti.tendsto_zero_atTop_of_contDiff_one_memLp_two`,
  `TauCeti.tendsto_zero_atBot_of_contDiff_one_memLp_two`,
  `TauCeti.sq_le_two_mul_l2NormReal_mul_deriv`, `TauCeti.linftyNormReal_le_sobolevOneDimNorm_one`,
  `TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul`,
  `TauCeti.integral_deriv_eq_zero_of_tendsto_zero`
* `TauCeti.MemHomSobolevNegOne`, `TauCeti.eq_of_memLp_two_hasDerivAt`,
  `TauCeti.homSobolevNegOnePrimitive`, `TauCeti.homSobolevNegOneNorm`,
  `TauCeti.MemHomSobolevNegOne.integral_eq_zero`, `TauCeti.sub_eq_intervalIntegral_deriv`,
  `TauCeti.boundedVariationOn_univ_of_contDiff_one_integrable_deriv`
* `TauCeti.cauchyProfile`, `TauCeti.memSobolevOneDim_cauchyProfile`,
  `TauCeti.not_memHomSobolevNegOne_cauchyProfile`, `TauCeti.memHomSobolevNegOne_deriv_cauchyProfile`
* `TauCeti.anomalousWaveProfile`, `TauCeti.memSobolevOneDim_anomalousWaveProfile`,
  `TauCeti.not_boundedVariationOn_anomalousWaveProfile`,
  `TauCeti.not_integrable_deriv_anomalousWaveProfile`

## References

* Young-Pil Choi, Dong-ha Kim, Dowan Koo, Eitan Tadmor, *Critical thresholds in pressureless
  Euler--Poisson equations with background states*, arXiv:2402.12839 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Polynomial Set TopologicalSpace
open scoped ContDiff ENNReal Interval Topology

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  have hle := sq_le_sq.mp h
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at hle

/-! ### 1. Whole-line `L^2`, `L^∞`, and classical `H^k(ℝ)` norms and membership -/

/-- The classical whole-line `L^2(ℝ)` seminorm `√(∫ x, (f x)^2)`. -/
def l2NormReal (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x, (f x) ^ 2)

theorem l2NormReal_def (f : ℝ → ℝ) : l2NormReal f = Real.sqrt (∫ x, (f x) ^ 2) := by
  rfl

@[simp] theorem l2NormReal_nonneg (f : ℝ → ℝ) : 0 ≤ l2NormReal f := Real.sqrt_nonneg _

@[simp, grind =] theorem l2NormReal_sq (f : ℝ → ℝ) : l2NormReal f ^ 2 = ∫ x, (f x) ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

@[simp, grind =] theorem l2NormReal_zero : l2NormReal 0 = 0 := by simp [l2NormReal_def]

@[simp, grind =] theorem l2NormReal_neg (f : ℝ → ℝ) : l2NormReal (-f) = l2NormReal f := by
  simp [l2NormReal_def]

@[simp] theorem l2NormReal_abs (f : ℝ → ℝ) : l2NormReal (fun x ↦ |f x|) = l2NormReal f := by
  simp [l2NormReal_def]

/-- Pointwise scalar homogeneity of `TauCeti.l2NormReal`. -/
theorem l2NormReal_smul (c : ℝ) (f : ℝ → ℝ) : l2NormReal (c • f) = |c| * l2NormReal f := by
  rw [l2NormReal_def, l2NormReal_def]
  have h : (fun x ↦ ((c • f) x) ^ 2) = fun x ↦ c ^ 2 * (f x) ^ 2 := by
    ext x; simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [h, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem l2NormReal_const_mul (c : ℝ) (f : ℝ → ℝ) :
    l2NormReal (fun x ↦ c * f x) = |c| * l2NormReal f := l2NormReal_smul c f

/-- For `f ∈ L^2(ℝ)`, `TauCeti.l2NormReal f` agrees with `(eLpNorm f 2 volume).toReal`. -/
theorem l2NormReal_eq_toReal_eLpNorm {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    l2NormReal f = (eLpNorm f 2 volume).toReal := by
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  rw [show (2 : ℝ≥0∞).toReal = 2 by simp, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  simp_rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rfl

/-- Cauchy–Schwarz inequality on `ℝ` in terms of `TauCeti.l2NormReal`. -/
theorem abs_integral_mul_le_l2NormReal_mul {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ x, f x * g x| ≤ l2NormReal f * l2NormReal g := by
  refine le_of_sq_le_sq_nonneg (abs_nonneg _)
    (mul_nonneg (l2NormReal_nonneg f) (l2NormReal_nonneg g)) ?_
  rw [sq_abs, mul_pow, l2NormReal_sq, l2NormReal_sq]
  exact sq_integral_mul_le_integral_sq_mul_integral_sq hf hg

/-- Triangle inequality for `TauCeti.l2NormReal` on `L^2(ℝ)`. -/
theorem l2NormReal_add_le {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    l2NormReal (f + g) ≤ l2NormReal f + l2NormReal g := by
  refine le_of_sq_le_sq_nonneg (l2NormReal_nonneg _)
    (add_nonneg (l2NormReal_nonneg f) (l2NormReal_nonneg g)) ?_
  rw [l2NormReal_sq]
  have hfg : Integrable (fun x ↦ f x * g x) volume := hf.integrable_mul hg
  have hexp : (fun x ↦ ((f + g) x) ^ 2) =
      fun x ↦ ((f x) ^ 2 + 2 * (f x * g x)) + (g x) ^ 2 := by
    ext x; simp only [Pi.add_apply]; ring
  have hsum_int : Integrable (fun x ↦ (f x) ^ 2 + 2 * (f x * g x)) volume :=
    hf.integrable_sq.add (hfg.const_mul 2)
  rw [hexp, integral_add hsum_int hg.integrable_sq,
    integral_add hf.integrable_sq (hfg.const_mul 2), integral_const_mul,
    ← l2NormReal_sq f, ← l2NormReal_sq g]
  have hcs := (le_abs_self (∫ x, f x * g x)).trans (abs_integral_mul_le_l2NormReal_mul hf hg)
  nlinarith

theorem l2NormReal_sub_le {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    l2NormReal (f - g) ≤ l2NormReal f + l2NormReal g := by
  simpa [sub_eq_add_neg] using l2NormReal_add_le hf hg.neg

/-- The classical supremum norm `sup_{x ∈ ℝ} |f x|` on `ℝ`. -/
def linftyNormReal (f : ℝ → ℝ) : ℝ :=
  sSup (range fun x : ℝ ↦ |f x|)

theorem linftyNormReal_def (f : ℝ → ℝ) :
    linftyNormReal f = sSup (range fun x : ℝ ↦ |f x|) := by
  rfl

@[simp, grind =] theorem linftyNormReal_zero : linftyNormReal 0 = 0 := by
  rw [linftyNormReal_def, show (range fun x : ℝ ↦ |(0 : ℝ → ℝ) x|) = {0} by ext y; simp,
    csSup_singleton]

@[simp, grind =] theorem linftyNormReal_neg (f : ℝ → ℝ) :
    linftyNormReal (-f) = linftyNormReal f := by
  simp [linftyNormReal_def]

/-- Pointwise bound `|f x| ≤ linftyNormReal f` when `|f|` is bounded above. -/
theorem abs_le_linftyNormReal {f : ℝ → ℝ} (hbdd : BddAbove (range fun x : ℝ ↦ |f x|)) (x : ℝ) :
    |f x| ≤ linftyNormReal f := le_csSup hbdd ⟨x, rfl⟩

/-- `TauCeti.linftyNormReal` is nonnegative when `|f|` is bounded above. -/
theorem linftyNormReal_nonneg {f : ℝ → ℝ} (hbdd : BddAbove (range fun x : ℝ ↦ |f x|)) :
    0 ≤ linftyNormReal f := (abs_nonneg (f 0)).trans (abs_le_linftyNormReal hbdd 0)

/-- Least upper bound property for `TauCeti.linftyNormReal`. -/
theorem linftyNormReal_le_of_forall_abs_le {f : ℝ → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) :
    linftyNormReal f ≤ M :=
  csSup_le ⟨|f 0|, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ h x

/-- Bounded measurable multipliers preserve `MemLp · 2 volume`. -/
theorem memLp_two_mul_of_bdd_memLp_two {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : BddAbove (range fun x : ℝ ↦ |f x|))
    (hg : MemLp g 2 volume) :
    MemLp (fun x ↦ f x * g x) 2 volume := by
  refine (hg.const_mul (linftyNormReal f)).of_le (hf_meas.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (linftyNormReal_nonneg hf_bdd)]
  exact mul_le_mul_of_nonneg_right (abs_le_linftyNormReal hf_bdd x) (abs_nonneg (g x))

/-- `L^∞`–`L^2` product bound `‖f g‖_{L^2} ≤ ‖f‖_{L^∞} ‖g‖_{L^2}`. -/
theorem l2NormReal_mul_le_linfty_mul_l2 {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : BddAbove (range fun x : ℝ ↦ |f x|))
    (hg : MemLp g 2 volume) :
    l2NormReal (fun x ↦ f x * g x) ≤ linftyNormReal f * l2NormReal g := by
  have hprod := memLp_two_mul_of_bdd_memLp_two hf_meas hf_bdd hg
  refine le_of_sq_le_sq_nonneg (l2NormReal_nonneg _)
    (mul_nonneg (linftyNormReal_nonneg hf_bdd) (l2NormReal_nonneg g)) ?_
  rw [l2NormReal_sq, mul_pow, l2NormReal_sq, ← integral_const_mul]
  refine integral_mono hprod.integrable_sq (hg.integrable_sq.const_mul _) fun x ↦ ?_
  dsimp only
  rw [mul_pow, ← sq_abs (f x)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_le_linftyNormReal hf_bdd x) 2) (sq_nonneg _)

/-- Classical whole-line Hilbert Sobolev membership `f ∈ H^k(ℝ)`: `f` is `C^k` on `ℝ` and
`iteratedDeriv j f ∈ L^2(ℝ)` for all `0 ≤ j ≤ k`. -/
def MemSobolevOneDim (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (k : ℕ∞) f ∧ ∀ j ≤ k, MemLp (iteratedDeriv j f) 2 volume

theorem memSobolevOneDim_def (k : ℕ) (f : ℝ → ℝ) :
    MemSobolevOneDim k f =
      (ContDiff ℝ (k : ℕ∞) f ∧ ∀ j ≤ k, MemLp (iteratedDeriv j f) 2 volume) := by
  rfl

@[simp, grind =]
theorem memSobolevOneDim_iff {k : ℕ} {f : ℝ → ℝ} :
    MemSobolevOneDim k f ↔ ContDiff ℝ (k : ℕ∞) f ∧ ∀ j ≤ k, MemLp (iteratedDeriv j f) 2 volume :=
  Iff.rfl

theorem memSobolevOneDim_zero_iff {f : ℝ → ℝ} :
    MemSobolevOneDim 0 f ↔ Continuous f ∧ MemLp f 2 volume := by
  refine ⟨fun ⟨hc, hlp⟩ ↦ ⟨hc.continuous, by simpa [iteratedDeriv_zero] using hlp 0 le_rfl⟩,
    fun ⟨hc, hlp⟩ ↦ ⟨contDiff_zero.mpr hc, fun j hj ↦ ?_⟩⟩
  obtain rfl : j = 0 := Nat.le_zero.mp hj
  simpa [iteratedDeriv_zero] using hlp

theorem memSobolevOneDim_one_iff {f : ℝ → ℝ} :
    MemSobolevOneDim 1 f ↔ ContDiff ℝ 1 f ∧ MemLp f 2 volume ∧ MemLp (deriv f) 2 volume := by
  refine ⟨fun ⟨hc, hlp⟩ ↦ ⟨by simpa using hc,
      by simpa [iteratedDeriv_zero] using hlp 0 (Nat.zero_le 1),
      by simpa [iteratedDeriv_one] using hlp 1 le_rfl⟩,
    fun ⟨hc, h0, h1⟩ ↦ ⟨by simpa using hc, fun j hj ↦ ?_⟩⟩
  interval_cases j
  · simpa [iteratedDeriv_zero] using h0
  · simpa [iteratedDeriv_one] using h1

namespace MemSobolevOneDim

theorem contDiff {k : ℕ} {f : ℝ → ℝ} (hf : MemSobolevOneDim k f) : ContDiff ℝ (k : ℕ∞) f := hf.1

theorem continuous {k : ℕ} {f : ℝ → ℝ} (hf : MemSobolevOneDim k f) : Continuous f := hf.1.continuous

theorem memLp_iteratedDeriv {k : ℕ} {f : ℝ → ℝ} (hf : MemSobolevOneDim k f) {j : ℕ} (hj : j ≤ k) :
    MemLp (iteratedDeriv j f) 2 volume := hf.2 j hj

theorem memLp {k : ℕ} {f : ℝ → ℝ} (hf : MemSobolevOneDim k f) : MemLp f 2 volume := by
  simpa [iteratedDeriv_zero] using hf.2 0 (Nat.zero_le k)

theorem memLp_deriv {k : ℕ} {f : ℝ → ℝ} (hf : MemSobolevOneDim k f) (hk : 1 ≤ k) :
    MemLp (deriv f) 2 volume := by
  simpa [iteratedDeriv_one] using hf.2 1 hk

/-- Monotonicity of `TauCeti.MemSobolevOneDim` in the differentiation order. -/
theorem mono {m k : ℕ} {f : ℝ → ℝ} (hf : MemSobolevOneDim k f) (hmk : m ≤ k) :
    MemSobolevOneDim m f :=
  ⟨hf.1.of_le (by exact_mod_cast hmk), fun j hj ↦ hf.2 j (hj.trans hmk)⟩

private lemma iteratedDeriv_zero_fun (j : ℕ) : _root_.iteratedDeriv j (0 : ℝ → ℝ) = 0 := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih => rw [iteratedDeriv_succ, ih]; ext x; exact deriv_const x (0 : ℝ)

theorem zero (k : ℕ) : MemSobolevOneDim k 0 :=
  ⟨contDiff_const, fun j _ ↦ by rw [iteratedDeriv_zero_fun]; exact MemLp.zero⟩

theorem neg {k : ℕ} {f : ℝ → ℝ} (hf : MemSobolevOneDim k f) : MemSobolevOneDim k (-f) :=
  ⟨hf.1.neg, fun j hj ↦ by
    have hneg : _root_.iteratedDeriv j (-f) = -_root_.iteratedDeriv j f :=
      funext fun x ↦ iteratedDeriv_neg j f x
    rw [hneg]; exact (hf.2 j hj).neg⟩

theorem smul {k : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : MemSobolevOneDim k f) :
    MemSobolevOneDim k (c • f) :=
  ⟨hf.1.const_smul c, fun j hj ↦ by
    have hsmul : _root_.iteratedDeriv j (c • f) = c • _root_.iteratedDeriv j f :=
      funext fun _ ↦ iteratedDeriv_const_smul_field c f
    rw [hsmul]; exact (hf.2 j hj).const_smul c⟩

theorem const_mul {k : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : MemSobolevOneDim k f) :
    MemSobolevOneDim k (fun x ↦ c * f x) := hf.smul c

theorem add {k : ℕ} {f g : ℝ → ℝ} (hf : MemSobolevOneDim k f) (hg : MemSobolevOneDim k g) :
    MemSobolevOneDim k (f + g) := by
  refine ⟨hf.1.add hg.1, fun j hj ↦ ?_⟩
  have hadd : _root_.iteratedDeriv j (f + g) =
      _root_.iteratedDeriv j f + _root_.iteratedDeriv j g := funext fun x ↦
    iteratedDeriv_add ((hf.1.of_le (by exact_mod_cast hj)).contDiffAt (x := x))
      ((hg.1.of_le (by exact_mod_cast hj)).contDiffAt (x := x))
  rw [hadd]
  exact (hf.2 j hj).add (hg.2 j hj)

theorem sub {k : ℕ} {f g : ℝ → ℝ} (hf : MemSobolevOneDim k f) (hg : MemSobolevOneDim k g) :
    MemSobolevOneDim k (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Differentiating shifts `H^{k+1}(ℝ)` into `H^k(ℝ)`. -/
theorem deriv {k : ℕ} {f : ℝ → ℝ} (hf : MemSobolevOneDim (k + 1) f) :
    MemSobolevOneDim k (_root_.deriv f) := by
  have hcd : ContDiff ℝ ((k : ℕ∞) + 1) f := by simpa [Nat.cast_add, Nat.cast_one] using hf.1
  refine ⟨(contDiff_succ_iff_deriv.mp hcd).2.2, fun j hj ↦ ?_⟩
  rw [← iteratedDeriv_succ']
  exact hf.2 (j + 1) (Nat.add_le_add_right hj 1)

/-- Iterated differentiation shifts `H^{k+m}(ℝ)` into `H^k(ℝ)`. -/
theorem iteratedDeriv {k : ℕ} (m : ℕ) {f : ℝ → ℝ} (hf : MemSobolevOneDim (k + m) f) :
    MemSobolevOneDim k (_root_.iteratedDeriv m f) := by
  induction m generalizing k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (ih (by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hf)).deriv

end MemSobolevOneDim

/-- The classical whole-line `H^k(ℝ)` Hilbert norm
`√(∑ j ∈ Finset.range (k + 1), ∫ x, (iteratedDeriv j f x)^2)`. -/
def sobolevOneDimNorm (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (k + 1), ∫ x, (iteratedDeriv j f x) ^ 2)

theorem sobolevOneDimNorm_def (k : ℕ) (f : ℝ → ℝ) :
    sobolevOneDimNorm k f =
      Real.sqrt (∑ j ∈ Finset.range (k + 1), ∫ x, (iteratedDeriv j f x) ^ 2) := by
  rfl

@[simp] theorem sobolevOneDimNorm_nonneg (k : ℕ) (f : ℝ → ℝ) : 0 ≤ sobolevOneDimNorm k f :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem sobolevOneDimNorm_sq (k : ℕ) (f : ℝ → ℝ) :
    sobolevOneDimNorm k f ^ 2 = ∑ j ∈ Finset.range (k + 1), ∫ x, (iteratedDeriv j f x) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

theorem sobolevOneDimNorm_sq_eq_sum_l2NormReal_sq (k : ℕ) (f : ℝ → ℝ) :
    sobolevOneDimNorm k f ^ 2 =
      ∑ j ∈ Finset.range (k + 1), l2NormReal (iteratedDeriv j f) ^ 2 := by
  simp [sobolevOneDimNorm_sq]

@[simp, grind =] theorem sobolevOneDimNorm_zero_order (f : ℝ → ℝ) :
    sobolevOneDimNorm 0 f = l2NormReal f := by
  simp [sobolevOneDimNorm_def, l2NormReal_def, iteratedDeriv_zero]

theorem sobolevOneDimNorm_one_sq (f : ℝ → ℝ) :
    sobolevOneDimNorm 1 f ^ 2 = l2NormReal f ^ 2 + l2NormReal (deriv f) ^ 2 := by
  rw [sobolevOneDimNorm_sq_eq_sum_l2NormReal_sq, Finset.sum_range_succ, Finset.sum_range_one]
  simp [iteratedDeriv_zero, iteratedDeriv_one]

@[simp, grind =] theorem sobolevOneDimNorm_zero (k : ℕ) : sobolevOneDimNorm k 0 = 0 := by
  rw [sobolevOneDimNorm_def]; simp_rw [MemSobolevOneDim.iteratedDeriv_zero_fun]; simp

@[simp, grind =] theorem sobolevOneDimNorm_neg (k : ℕ) (f : ℝ → ℝ) :
    sobolevOneDimNorm k (-f) = sobolevOneDimNorm k f := by
  rw [sobolevOneDimNorm_def, sobolevOneDimNorm_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1 with x; rw [iteratedDeriv_neg, neg_sq]

/-- Scalar homogeneity of `TauCeti.sobolevOneDimNorm`. -/
theorem sobolevOneDimNorm_smul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    sobolevOneDimNorm k (c • f) = |c| * sobolevOneDimNorm k f := by
  rw [sobolevOneDimNorm_def, sobolevOneDimNorm_def]
  have hsum : (∑ j ∈ Finset.range (k + 1), ∫ x, (iteratedDeriv j (c • f) x) ^ 2) =
      c ^ 2 * ∑ j ∈ Finset.range (k + 1), ∫ x, (iteratedDeriv j f x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (fun x ↦ (iteratedDeriv j (c • f) x) ^ 2) =
        fun x ↦ c ^ 2 * (iteratedDeriv j f x) ^ 2 := by
      ext x; rw [iteratedDeriv_const_smul_field, smul_eq_mul, mul_pow]
    rw [hfun, integral_const_mul]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Each derivative `L^2` norm up to order `k` is bounded by `sobolevOneDimNorm k f`. -/
theorem l2NormReal_iteratedDeriv_le_sobolevOneDimNorm {k j : ℕ} (hj : j ≤ k) (f : ℝ → ℝ) :
    l2NormReal (iteratedDeriv j f) ≤ sobolevOneDimNorm k f := by
  refine le_of_sq_le_sq_nonneg (l2NormReal_nonneg _) (sobolevOneDimNorm_nonneg k f) ?_
  rw [sobolevOneDimNorm_sq_eq_sum_l2NormReal_sq]
  exact Finset.single_le_sum (f := fun i ↦ l2NormReal (iteratedDeriv i f) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Monotonicity of `TauCeti.sobolevOneDimNorm` with respect to the Sobolev order. -/
theorem sobolevOneDimNorm_mono {m k : ℕ} (hmk : m ≤ k) (f : ℝ → ℝ) :
    sobolevOneDimNorm m f ≤ sobolevOneDimNorm k f := by
  refine le_of_sq_le_sq_nonneg (sobolevOneDimNorm_nonneg m f) (sobolevOneDimNorm_nonneg k f) ?_
  rw [sobolevOneDimNorm_sq, sobolevOneDimNorm_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmk 1))
    (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Triangle inequality for `TauCeti.sobolevOneDimNorm` on `H^k(ℝ)`. -/
theorem sobolevOneDimNorm_add_le {k : ℕ} {f g : ℝ → ℝ}
    (hf : MemSobolevOneDim k f) (hg : MemSobolevOneDim k g) :
    sobolevOneDimNorm k (f + g) ≤ sobolevOneDimNorm k f + sobolevOneDimNorm k g := by
  refine le_of_sq_le_sq_nonneg (sobolevOneDimNorm_nonneg k _)
    (add_nonneg (sobolevOneDimNorm_nonneg k f) (sobolevOneDimNorm_nonneg k g)) ?_
  have hterm : ∀ j ∈ Finset.range (k + 1),
      l2NormReal (iteratedDeriv j (f + g)) ^ 2 ≤
        l2NormReal (iteratedDeriv j f) ^ 2 + l2NormReal (iteratedDeriv j g) ^ 2 +
          2 * (l2NormReal (iteratedDeriv j f) * l2NormReal (iteratedDeriv j g)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hadd : iteratedDeriv j (f + g) = iteratedDeriv j f + iteratedDeriv j g := funext fun x ↦
      iteratedDeriv_add ((hf.1.of_le (by exact_mod_cast hjk)).contDiffAt (x := x))
        ((hg.1.of_le (by exact_mod_cast hjk)).contDiffAt (x := x))
    rw [hadd]
    have hpow := pow_le_pow_left₀ (l2NormReal_nonneg _)
      (l2NormReal_add_le (hf.2 j hjk) (hg.2 j hjk)) 2
    linarith
  have hsum1 : sobolevOneDimNorm k (f + g) ^ 2 ≤
      sobolevOneDimNorm k f ^ 2 + sobolevOneDimNorm k g ^ 2 +
      2 * ∑ j ∈ Finset.range (k + 1),
        l2NormReal (iteratedDeriv j f) * l2NormReal (iteratedDeriv j g) := by
    rw [sobolevOneDimNorm_sq_eq_sum_l2NormReal_sq k (f + g),
      sobolevOneDimNorm_sq_eq_sum_l2NormReal_sq k f,
      sobolevOneDimNorm_sq_eq_sum_l2NormReal_sq k g]
    calc
      ∑ j ∈ Finset.range (k + 1), l2NormReal (iteratedDeriv j (f + g)) ^ 2
        ≤ ∑ j ∈ Finset.range (k + 1),
            (l2NormReal (iteratedDeriv j f) ^ 2 + l2NormReal (iteratedDeriv j g) ^ 2 +
              2 * (l2NormReal (iteratedDeriv j f) * l2NormReal (iteratedDeriv j g))) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs_le : ∑ j ∈ Finset.range (k + 1),
        l2NormReal (iteratedDeriv j f) * l2NormReal (iteratedDeriv j g) ≤
      sobolevOneDimNorm k f * sobolevOneDimNorm k g := by
    refine le_of_sq_le_sq_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (l2NormReal_nonneg _) (l2NormReal_nonneg _))
      (mul_nonneg (sobolevOneDimNorm_nonneg k f) (sobolevOneDimNorm_nonneg k g)) ?_
    rw [mul_pow, sobolevOneDimNorm_sq_eq_sum_l2NormReal_sq k f,
      sobolevOneDimNorm_sq_eq_sum_l2NormReal_sq k g]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
      (fun j ↦ l2NormReal (iteratedDeriv j f)) (fun j ↦ l2NormReal (iteratedDeriv j g))
  nlinarith

theorem sobolevOneDimNorm_sub_le {k : ℕ} {f g : ℝ → ℝ}
    (hf : MemSobolevOneDim k f) (hg : MemSobolevOneDim k g) :
    sobolevOneDimNorm k (f - g) ≤ sobolevOneDimNorm k f + sobolevOneDimNorm k g := by
  simpa [sub_eq_add_neg] using sobolevOneDimNorm_add_le hf hg.neg

/-! ### 2. Whole-line Sobolev–Morrey embedding, far-field decay, and integration by parts -/

private lemma hasDerivAt_sq_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt (fun t ↦ (f t) ^ 2) (2 * (f x * deriv f x)) x := by
  convert ((hf.differentiable one_ne_zero x).hasDerivAt).pow 2 using 1; ring

/-- **Far-field vanishing at `+∞`**: every `C¹` function `f` on `ℝ` with `f, f' ∈ L^2(ℝ)`
satisfies `lim_{x → +∞} f(x) = 0`. -/
theorem tendsto_zero_atTop_of_contDiff_one_memLp_two {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf : MemLp f 2 volume) (hdf : MemLp (deriv f) 2 volume) :
    Tendsto f atTop (𝓝 0) := by
  have hsq_zero : Tendsto (fun x ↦ (f x) ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun x _ ↦ hasDerivAt_sq_of_contDiff_one hf_cd x)
      ((hf.integrable_mul hdf).const_mul 2).integrableOn hf.integrable_sq.integrableOn
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, ← Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero

/-- **Far-field vanishing at `-∞`**: every `C¹` function `f` on `ℝ` with `f, f' ∈ L^2(ℝ)`
satisfies `lim_{x → -∞} f(x) = 0`. -/
theorem tendsto_zero_atBot_of_contDiff_one_memLp_two {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf : MemLp f 2 volume) (hdf : MemLp (deriv f) 2 volume) :
    Tendsto f atBot (𝓝 0) := by
  have hsq_zero : Tendsto (fun x ↦ (f x) ^ 2) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (fun x _ ↦ hasDerivAt_sq_of_contDiff_one hf_cd x)
      ((hf.integrable_mul hdf).const_mul 2).integrableOn hf.integrable_sq.integrableOn
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, ← Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero

theorem MemSobolevOneDim.tendsto_atTop_zero {k : ℕ} {f : ℝ → ℝ}
    (hf : MemSobolevOneDim k f) (hk : 1 ≤ k) : Tendsto f atTop (𝓝 0) := by
  have hf1 := memSobolevOneDim_one_iff.mp (hf.mono hk)
  exact tendsto_zero_atTop_of_contDiff_one_memLp_two hf1.1 hf1.2.1 hf1.2.2

theorem MemSobolevOneDim.tendsto_atBot_zero {k : ℕ} {f : ℝ → ℝ}
    (hf : MemSobolevOneDim k f) (hk : 1 ≤ k) : Tendsto f atBot (𝓝 0) := by
  have hf1 := memSobolevOneDim_one_iff.mp (hf.mono hk)
  exact tendsto_zero_atBot_of_contDiff_one_memLp_two hf1.1 hf1.2.1 hf1.2.2

/-- **Whole-line Agmon / Gagliardo–Nirenberg inequality**: for any `C¹` function `f` on `ℝ`
with `f, f' ∈ L^2(ℝ)`, `(f x)^2 ≤ 2 * l2NormReal f * l2NormReal (deriv f)`. -/
theorem sq_le_two_mul_l2NormReal_mul_deriv {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf : MemLp f 2 volume) (hdf : MemLp (deriv f) 2 volume) (x : ℝ) :
    (f x) ^ 2 ≤ 2 * l2NormReal f * l2NormReal (deriv f) := by
  have htop : Tendsto (fun t ↦ (f t) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_zero_atTop_of_contDiff_one_memLp_two hf_cd hf hdf).pow 2
  have hftc : ∫ t in Ioi x, 2 * (f t * deriv f t) = 0 - (f x) ^ 2 :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hasDerivAt_sq_of_contDiff_one hf_cd t)
      ((hf.integrable_mul hdf).const_mul 2).integrableOn htop
  rw [integral_const_mul] at hftc
  have habs_le : |∫ t in Ioi x, f t * deriv f t| ≤ l2NormReal f * l2NormReal (deriv f) := by
    calc
      |∫ t in Ioi x, f t * deriv f t|
        ≤ ∫ t in Ioi x, |f t * deriv f t| := abs_integral_le_integral_abs
      _ ≤ ∫ t, |f t * deriv f t| :=
          setIntegral_le_integral (hf.integrable_mul hdf).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ = ∫ t, |f t| * |deriv f t| := by simp_rw [abs_mul]
      _ ≤ l2NormReal (fun t ↦ |f t|) * l2NormReal (fun t ↦ |deriv f t|) := by
          have h := abs_integral_mul_le_l2NormReal_mul hf.abs hdf.abs
          rwa [abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]
            at h
      _ = l2NormReal f * l2NormReal (deriv f) := by simp
  linarith [neg_le_abs (∫ t in Ioi x, f t * deriv f t)]

/-- Pointwise bound `(f x)^2 ≤ sobolevOneDimNorm 1 f ^ 2` on the whole real line. -/
theorem sq_le_sobolevOneDimNorm_one_sq {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf : MemLp f 2 volume) (hdf : MemLp (deriv f) 2 volume) (x : ℝ) :
    (f x) ^ 2 ≤ sobolevOneDimNorm 1 f ^ 2 := by
  rw [sobolevOneDimNorm_one_sq]
  linarith [sq_le_two_mul_l2NormReal_mul_deriv hf_cd hf hdf x,
    sq_nonneg (l2NormReal f - l2NormReal (deriv f))]

/-- Pointwise bound `|f x| ≤ sobolevOneDimNorm 1 f` on the whole real line. -/
theorem abs_le_sobolevOneDimNorm_one {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf : MemLp f 2 volume) (hdf : MemLp (deriv f) 2 volume) (x : ℝ) :
    |f x| ≤ sobolevOneDimNorm 1 f :=
  le_of_sq_le_sq_nonneg (abs_nonneg _) (sobolevOneDimNorm_nonneg 1 f)
    (by rw [sq_abs]; exact sq_le_sobolevOneDimNorm_one_sq hf_cd hf hdf x)

/-- Automatic uniform boundedness of `|f|` for `C¹` functions with `f, f' ∈ L^2(ℝ)`. -/
theorem bddAbove_range_abs_of_contDiff_one_memLp_two {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf : MemLp f 2 volume) (hdf : MemLp (deriv f) 2 volume) :
    BddAbove (range fun x : ℝ ↦ |f x|) :=
  ⟨sobolevOneDimNorm 1 f, fun _ ⟨x, hx⟩ ↦ hx ▸ abs_le_sobolevOneDimNorm_one hf_cd hf hdf x⟩

/-- Sobolev–Morrey bound `linftyNormReal f ≤ √(2 * l2NormReal f * l2NormReal (deriv f))`. -/
theorem linftyNormReal_le_sqrt_two_mul_l2_deriv {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf : MemLp f 2 volume) (hdf : MemLp (deriv f) 2 volume) :
    linftyNormReal f ≤ Real.sqrt (2 * l2NormReal f * l2NormReal (deriv f)) :=
  linftyNormReal_le_of_forall_abs_le fun x ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_le_two_mul_l2NormReal_mul_deriv hf_cd hf hdf x)

/-- Sobolev–Morrey embedding bound `linftyNormReal f ≤ sobolevOneDimNorm 1 f`. -/
theorem linftyNormReal_le_sobolevOneDimNorm_one {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf : MemLp f 2 volume) (hdf : MemLp (deriv f) 2 volume) :
    linftyNormReal f ≤ sobolevOneDimNorm 1 f :=
  linftyNormReal_le_of_forall_abs_le (abs_le_sobolevOneDimNorm_one hf_cd hf hdf)

theorem MemSobolevOneDim.bddAbove_range_abs {k : ℕ} {f : ℝ → ℝ}
    (hf : MemSobolevOneDim k f) (hk : 1 ≤ k) : BddAbove (range fun x : ℝ ↦ |f x|) := by
  have hf1 := memSobolevOneDim_one_iff.mp (hf.mono hk)
  exact bddAbove_range_abs_of_contDiff_one_memLp_two hf1.1 hf1.2.1 hf1.2.2

theorem MemSobolevOneDim.linftyNormReal_le {k : ℕ} {f : ℝ → ℝ}
    (hf : MemSobolevOneDim k f) (hk : 1 ≤ k) : linftyNormReal f ≤ sobolevOneDimNorm k f := by
  have hf1 := memSobolevOneDim_one_iff.mp (hf.mono hk)
  exact (linftyNormReal_le_sobolevOneDimNorm_one hf1.1 hf1.2.1 hf1.2.2).trans
    (sobolevOneDimNorm_mono hk f)

/-- **Whole-line `H^1(ℝ)` integration by parts**: boundary terms at `±∞` vanish automatically. -/
theorem integral_mul_deriv_eq_neg_integral_deriv_mul {f g : ℝ → ℝ}
    (hf : MemSobolevOneDim 1 f) (hg : MemSobolevOneDim 1 g) :
    ∫ x, f x * deriv g x = -∫ x, deriv f x * g x := by
  have hf' := memSobolevOneDim_one_iff.mp hf
  have hg' := memSobolevOneDim_one_iff.mp hg
  have hbot : Tendsto (f * g) atBot (𝓝 (0 : ℝ)) := by
    change Tendsto (fun x ↦ f x * g x) atBot (𝓝 0)
    simpa using (hf.tendsto_atBot_zero le_rfl).mul (hg.tendsto_atBot_zero le_rfl)
  have htop : Tendsto (f * g) atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun x ↦ f x * g x) atTop (𝓝 0)
    simpa using (hf.tendsto_atTop_zero le_rfl).mul (hg.tendsto_atTop_zero le_rfl)
  simpa using integral_mul_deriv_eq_deriv_mul
    (u := f) (v := g) (u' := deriv f) (v' := deriv g) (a' := 0) (b' := 0)
    (fun x _ ↦ (hf'.1.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hg'.1.differentiable one_ne_zero x).hasDerivAt)
    (hf'.2.1.integrable_mul hg'.2.2) (hf'.2.2.integrable_mul hg'.2.1) hbot htop

/-- If `f` is `C¹` on `ℝ`, `f(±∞) = 0`, and `deriv f ∈ L^1(ℝ)`, then `∫ x, deriv f x = 0`. -/
theorem integral_deriv_eq_zero_of_tendsto_zero {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hdf_int : Integrable (deriv f) volume)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 0)) :
    ∫ x, deriv f x = 0 := by
  simpa using integral_of_hasDerivAt_of_tendsto
    (fun x ↦ (hf_cd.differentiable one_ne_zero x).hasDerivAt) hdf_int hbot htop

/-- For `f ∈ H^1(ℝ)` with `deriv f ∈ L^1(ℝ)`, the total integral of `deriv f` vanishes. -/
theorem MemSobolevOneDim.integral_deriv_eq_zero {f : ℝ → ℝ}
    (hf : MemSobolevOneDim 1 f) (hdf_int : Integrable (_root_.deriv f) volume) :
    ∫ x, _root_.deriv f x = 0 :=
  integral_deriv_eq_zero_of_tendsto_zero (memSobolevOneDim_one_iff.mp hf).1 hdf_int
    (hf.tendsto_atBot_zero le_rfl) (hf.tendsto_atTop_zero le_rfl)

/-! ### 3. Homogeneous Sobolev space `\dot H^{-1}(ℝ)`, neutrality, and whole-line `BV` bridge -/

/-- Classical membership in the homogeneous negative-order Sobolev space `\dot H^{-1}(ℝ)`:
`f` is the classical derivative of a `C¹` function `F ∈ L^2(ℝ)`. -/
def MemHomSobolevNegOne (f : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ MemLp F 2 volume ∧ ∀ x, HasDerivAt F (f x) x

theorem memHomSobolevNegOne_def (f : ℝ → ℝ) :
    MemHomSobolevNegOne f =
      (∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ MemLp F 2 volume ∧ ∀ x, HasDerivAt F (f x) x) := by
  rfl

@[simp, grind =]
theorem memHomSobolevNegOne_iff {f : ℝ → ℝ} :
    MemHomSobolevNegOne f ↔
      ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ MemLp F 2 volume ∧ ∀ x, HasDerivAt F (f x) x :=
  Iff.rfl

/-- **Uniqueness of the `L^2(ℝ)` primitive**: any two `L^2(ℝ)` primitives of `f` on `ℝ` coincide
everywhere. -/
theorem eq_of_memLp_two_hasDerivAt {f F₁ F₂ : ℝ → ℝ}
    (hF₁_lp : MemLp F₁ 2 volume) (hF₂_lp : MemLp F₂ 2 volume)
    (hF₁_deriv : ∀ x, HasDerivAt F₁ (f x) x) (hF₂_deriv : ∀ x, HasDerivAt F₂ (f x) x) :
    F₁ = F₂ := by
  let D : ℝ → ℝ := F₁ - F₂
  have hconst : ∀ x, D x = D 0 := fun x ↦ is_const_of_deriv_eq_zero
    (fun y ↦ ((hF₁_deriv y).sub (hF₂_deriv y)).differentiableAt)
    (fun y ↦ by simpa [sub_self] using ((hF₁_deriv y).sub (hF₂_deriv y)).deriv) x 0
  have hconst_int : Integrable (fun _ : ℝ ↦ (D 0) ^ 2) volume :=
    (show (fun x ↦ (D x) ^ 2) = fun _ ↦ (D 0) ^ 2 from funext fun x ↦ by rw [hconst x]) ▸
      (hF₁_lp.sub hF₂_lp).integrable_sq
  have hD0_sq : (D 0) ^ 2 = 0 := by
    by_contra hne
    exact (((integrable_const_iff.mp hconst_int).resolve_left hne).measure_univ_lt_top).ne (by simp)
  ext x
  exact sub_eq_zero.mp ((hconst x).trans (sq_eq_zero_iff.mp hD0_sq))

/-- The canonical `L^2(ℝ)` primitive of `f ∈ \dot H^{-1}(ℝ)`, totalized by `0` outside
`MemHomSobolevNegOne`. -/
def homSobolevNegOnePrimitive (f : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if h : MemHomSobolevNegOne f then h.choose else 0

theorem homSobolevNegOnePrimitive_of_not_mem {f : ℝ → ℝ} (hf : ¬ MemHomSobolevNegOne f) :
    homSobolevNegOnePrimitive f = 0 := by
  unfold homSobolevNegOnePrimitive; split_ifs; rfl

private lemma homSobolevNegOnePrimitive_eq_choose {f : ℝ → ℝ} (hf : MemHomSobolevNegOne f) :
    homSobolevNegOnePrimitive f = hf.choose := by
  unfold homSobolevNegOnePrimitive; split_ifs; rfl

theorem MemHomSobolevNegOne.contDiff_primitive {f : ℝ → ℝ} (hf : MemHomSobolevNegOne f) :
    ContDiff ℝ 1 (homSobolevNegOnePrimitive f) :=
  homSobolevNegOnePrimitive_eq_choose hf ▸ hf.choose_spec.1

theorem MemHomSobolevNegOne.memLp_primitive {f : ℝ → ℝ} (hf : MemHomSobolevNegOne f) :
    MemLp (homSobolevNegOnePrimitive f) 2 volume :=
  homSobolevNegOnePrimitive_eq_choose hf ▸ hf.choose_spec.2.1

theorem MemHomSobolevNegOne.hasDerivAt_primitive {f : ℝ → ℝ}
    (hf : MemHomSobolevNegOne f) (x : ℝ) : HasDerivAt (homSobolevNegOnePrimitive f) (f x) x :=
  homSobolevNegOnePrimitive_eq_choose hf ▸ hf.choose_spec.2.2 x

theorem MemHomSobolevNegOne.deriv_primitive {f : ℝ → ℝ} (hf : MemHomSobolevNegOne f) :
    deriv (homSobolevNegOnePrimitive f) = f := funext fun x ↦ (hf.hasDerivAt_primitive x).deriv

/-- Exact identification of `TauCeti.homSobolevNegOnePrimitive f` with any `C¹` `L^2(ℝ)` primitive
`F` of `f`. -/
theorem homSobolevNegOnePrimitive_eq {f F : ℝ → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_lp : MemLp F 2 volume) (hF_deriv : ∀ x, HasDerivAt F (f x) x) :
    homSobolevNegOnePrimitive f = F :=
  have hf : MemHomSobolevNegOne f := ⟨F, hF_cd, hF_lp, hF_deriv⟩
  eq_of_memLp_two_hasDerivAt hf.memLp_primitive hF_lp hf.hasDerivAt_primitive hF_deriv

/-- The homogeneous `\dot H^{-1}(ℝ)` norm `‖F‖_{L^2(ℝ)}` of the unique `L^2` primitive `F`
of `f`. -/
def homSobolevNegOneNorm (f : ℝ → ℝ) : ℝ := l2NormReal (homSobolevNegOnePrimitive f)

theorem homSobolevNegOneNorm_def (f : ℝ → ℝ) :
    homSobolevNegOneNorm f = l2NormReal (homSobolevNegOnePrimitive f) := by
  rfl

@[simp] theorem homSobolevNegOneNorm_nonneg (f : ℝ → ℝ) : 0 ≤ homSobolevNegOneNorm f :=
  l2NormReal_nonneg _

theorem homSobolevNegOneNorm_eq {f F : ℝ → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_lp : MemLp F 2 volume) (hF_deriv : ∀ x, HasDerivAt F (f x) x) :
    homSobolevNegOneNorm f = l2NormReal F := by
  rw [homSobolevNegOneNorm_def, homSobolevNegOnePrimitive_eq hF_cd hF_lp hF_deriv]

theorem MemHomSobolevNegOne.zero : MemHomSobolevNegOne 0 :=
  ⟨0, contDiff_const, MemLp.zero, fun x ↦ hasDerivAt_const x (0 : ℝ)⟩

@[simp, grind =] theorem homSobolevNegOnePrimitive_zero : homSobolevNegOnePrimitive 0 = 0 :=
  homSobolevNegOnePrimitive_eq contDiff_const MemLp.zero (fun x ↦ hasDerivAt_const x (0 : ℝ))

@[simp, grind =] theorem homSobolevNegOneNorm_zero : homSobolevNegOneNorm 0 = 0 := by
  rw [homSobolevNegOneNorm_def, homSobolevNegOnePrimitive_zero, l2NormReal_zero]

theorem MemHomSobolevNegOne.neg {f : ℝ → ℝ} (hf : MemHomSobolevNegOne f) :
    MemHomSobolevNegOne (-f) :=
  ⟨-homSobolevNegOnePrimitive f, hf.contDiff_primitive.neg, hf.memLp_primitive.neg,
    fun x ↦ (hf.hasDerivAt_primitive x).neg⟩

theorem homSobolevNegOnePrimitive_neg {f : ℝ → ℝ} (hf : MemHomSobolevNegOne f) :
    homSobolevNegOnePrimitive (-f) = -homSobolevNegOnePrimitive f :=
  homSobolevNegOnePrimitive_eq hf.contDiff_primitive.neg hf.memLp_primitive.neg
    (fun x ↦ (hf.hasDerivAt_primitive x).neg)

theorem homSobolevNegOneNorm_neg {f : ℝ → ℝ} (hf : MemHomSobolevNegOne f) :
    homSobolevNegOneNorm (-f) = homSobolevNegOneNorm f := by
  rw [homSobolevNegOneNorm_def, homSobolevNegOnePrimitive_neg hf, l2NormReal_neg,
    ← homSobolevNegOneNorm_def]

theorem MemHomSobolevNegOne.smul (c : ℝ) {f : ℝ → ℝ} (hf : MemHomSobolevNegOne f) :
    MemHomSobolevNegOne (c • f) :=
  ⟨c • homSobolevNegOnePrimitive f, hf.contDiff_primitive.const_smul c,
    hf.memLp_primitive.const_smul c, fun x ↦ (hf.hasDerivAt_primitive x).const_smul c⟩

theorem homSobolevNegOnePrimitive_smul (c : ℝ) {f : ℝ → ℝ} (hf : MemHomSobolevNegOne f) :
    homSobolevNegOnePrimitive (c • f) = c • homSobolevNegOnePrimitive f :=
  homSobolevNegOnePrimitive_eq (hf.contDiff_primitive.const_smul c)
    (hf.memLp_primitive.const_smul c) (fun x ↦ (hf.hasDerivAt_primitive x).const_smul c)

theorem homSobolevNegOneNorm_smul (c : ℝ) {f : ℝ → ℝ} (hf : MemHomSobolevNegOne f) :
    homSobolevNegOneNorm (c • f) = |c| * homSobolevNegOneNorm f := by
  rw [homSobolevNegOneNorm_def, homSobolevNegOnePrimitive_smul c hf, l2NormReal_smul,
    ← homSobolevNegOneNorm_def]

theorem MemHomSobolevNegOne.add {f g : ℝ → ℝ}
    (hf : MemHomSobolevNegOne f) (hg : MemHomSobolevNegOne g) : MemHomSobolevNegOne (f + g) :=
  ⟨homSobolevNegOnePrimitive f + homSobolevNegOnePrimitive g,
    hf.contDiff_primitive.add hg.contDiff_primitive,
    hf.memLp_primitive.add hg.memLp_primitive,
    fun x ↦ (hf.hasDerivAt_primitive x).add (hg.hasDerivAt_primitive x)⟩

theorem homSobolevNegOnePrimitive_add {f g : ℝ → ℝ}
    (hf : MemHomSobolevNegOne f) (hg : MemHomSobolevNegOne g) :
    homSobolevNegOnePrimitive (f + g) =
      homSobolevNegOnePrimitive f + homSobolevNegOnePrimitive g :=
  homSobolevNegOnePrimitive_eq (hf.contDiff_primitive.add hg.contDiff_primitive)
    (hf.memLp_primitive.add hg.memLp_primitive)
    (fun x ↦ (hf.hasDerivAt_primitive x).add (hg.hasDerivAt_primitive x))

theorem homSobolevNegOneNorm_add_le {f g : ℝ → ℝ}
    (hf : MemHomSobolevNegOne f) (hg : MemHomSobolevNegOne g) :
    homSobolevNegOneNorm (f + g) ≤ homSobolevNegOneNorm f + homSobolevNegOneNorm g := by
  rw [homSobolevNegOneNorm_def, homSobolevNegOnePrimitive_add hf hg]
  exact l2NormReal_add_le hf.memLp_primitive hg.memLp_primitive

theorem MemHomSobolevNegOne.sub {f g : ℝ → ℝ}
    (hf : MemHomSobolevNegOne f) (hg : MemHomSobolevNegOne g) : MemHomSobolevNegOne (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem homSobolevNegOnePrimitive_sub {f g : ℝ → ℝ}
    (hf : MemHomSobolevNegOne f) (hg : MemHomSobolevNegOne g) :
    homSobolevNegOnePrimitive (f - g) =
      homSobolevNegOnePrimitive f - homSobolevNegOnePrimitive g := by
  simpa [sub_eq_add_neg] using (homSobolevNegOnePrimitive_add hf hg.neg).trans
    (by rw [homSobolevNegOnePrimitive_neg hg])

theorem homSobolevNegOneNorm_sub_le {f g : ℝ → ℝ}
    (hf : MemHomSobolevNegOne f) (hg : MemHomSobolevNegOne g) :
    homSobolevNegOneNorm (f - g) ≤ homSobolevNegOneNorm f + homSobolevNegOneNorm g := by
  simpa [sub_eq_add_neg] using (homSobolevNegOneNorm_add_le hf hg.neg).trans_eq
    (by rw [homSobolevNegOneNorm_neg hg])

/-- Differentiating any `F ∈ C²(ℝ)` with `F ∈ L^2(ℝ)` produces an element of `\dot H^{-1}(ℝ)`. -/
theorem memHomSobolevNegOne_deriv_of_contDiff_two_memLp {F : ℝ → ℝ}
    (hF_cd : ContDiff ℝ 2 F) (hF_lp : MemLp F 2 volume) : MemHomSobolevNegOne (deriv F) :=
  ⟨F, hF_cd.of_le one_le_two, hF_lp,
    fun x ↦ ((hF_cd.of_le one_le_two).differentiable one_ne_zero x).hasDerivAt⟩

private lemma eq_zero_of_memLp_two_of_tendsto_atTop {F : ℝ → ℝ} {L : ℝ}
    (hF_lp : MemLp F 2 volume) (htop : Tendsto F atTop (𝓝 L)) : L = 0 := by
  by_contra hne
  have hpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hne)
  obtain ⟨M, hM⟩ := eventually_atTop.mp <|
    ((continuous_abs.tendsto L).comp htop).eventually
      (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hne)))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (|L| / 2) ^ 2) (Ioi M) volume := by
    refine hF_lp.integrable_sq.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (F x)]
    exact pow_le_pow_left₀ hpos.le (hM x hx.le).le 2
  have hfin := ((integrable_const_iff.mp hconst_int).resolve_left
    (pow_ne_zero 2 hpos.ne')).measure_univ_lt_top
  rw [Measure.restrict_apply_univ] at hfin
  exact hfin.ne (by simp)

/-- **Zero-mean neutrality theorem for `\dot H^{-1}(ℝ) ∩ L^1(ℝ)`**: every integrable function
belonging to the homogeneous space `\dot H^{-1}(ℝ)` has vanishing total integral `∫ x, f x = 0`. -/
theorem MemHomSobolevNegOne.integral_eq_zero {f : ℝ → ℝ}
    (hf_hom : MemHomSobolevNegOne f) (hf_int : Integrable f volume) : ∫ x, f x = 0 := by
  let F := homSobolevNegOnePrimitive f
  have htop_lim : Tendsto F atTop (𝓝 (limUnder atTop F)) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun x _ ↦ hf_hom.hasDerivAt_primitive x) hf_int.integrableOn
  have hbot_lim : Tendsto F atBot (𝓝 (limUnder atBot F)) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (fun x _ ↦ hf_hom.hasDerivAt_primitive x) hf_int.integrableOn
  have hL_top : limUnder atTop F = 0 :=
    eq_zero_of_memLp_two_of_tendsto_atTop hf_hom.memLp_primitive htop_lim
  have hL_bot : limUnder atBot F = 0 :=
    eq_zero_of_memLp_two_of_tendsto_atTop
      (hf_hom.memLp_primitive.comp_measurePreserving (Measure.measurePreserving_neg volume))
      (hbot_lim.comp tendsto_neg_atTop_atBot)
  rw [hL_top] at htop_lim; rw [hL_bot] at hbot_lim
  simpa using integral_of_hasDerivAt_of_tendsto hf_hom.hasDerivAt_primitive hf_int hbot_lim htop_lim

/-- Whole-line fundamental theorem of calculus for `C¹(ℝ)` functions. -/
theorem sub_eq_intervalIntegral_deriv {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (a b : ℝ) :
    f b - f a = ∫ x in a..b, deriv f x :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hf_cd.differentiable one_ne_zero x).hasDerivAt)
    ((hf_cd.continuous_deriv le_rfl).intervalIntegrable a b)).symm

/-- **Whole-line `BV(ℝ)` / `L^1`-derivative bridge**: any `C¹(ℝ)` function whose classical
derivative is integrable on `ℝ` has bounded variation on `Set.univ`. -/
theorem boundedVariationOn_univ_of_contDiff_one_integrable_deriv {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hdf_int : Integrable (deriv f) volume) :
    BoundedVariationOn f univ := by
  have hle : eVariationOn f univ ≤ ∫⁻ x, ‖deriv f x‖ₑ := by
    rw [eVariationOn.eq_biSup_inter_Icc]
    refine iSup₂_le fun ⟨a, b⟩ _ ↦ ?_
    rw [univ_inter, eVariationOn_eq_lintegral_enorm_derivWithin hf_cd.contDiffOn,
      ← restrict_Ioo_eq_restrict_Icc,
      setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)])]
    exact setLIntegral_le_lintegral (Ioo a b) (fun t ↦ ‖deriv f t‖ₑ)
  exact ne_top_of_le_ne_top hdf_int.2.ne hle

/-! ### 4. Canonical explicit profiles: Cauchy–Lorentz, its derivative, and oscillatory `H^k` -/

/-- The smooth Cauchy–Lorentz profile `x ↦ (1 + x^2)⁻¹` on `ℝ`. -/
def cauchyProfile (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

theorem cauchyProfile_def (x : ℝ) : cauchyProfile x = (1 + x ^ 2)⁻¹ := by rfl

@[simp, grind =] theorem cauchyProfile_zero : cauchyProfile 0 = 1 := by
  norm_num [cauchyProfile_def]

@[simp] theorem cauchyProfile_neg (x : ℝ) : cauchyProfile (-x) = cauchyProfile x := by
  simp [cauchyProfile_def]

theorem cauchyProfile_pos (x : ℝ) : 0 < cauchyProfile x := by rw [cauchyProfile_def]; positivity

theorem cauchyProfile_le_one (x : ℝ) : cauchyProfile x ≤ 1 := by
  rw [cauchyProfile_def]; exact inv_le_one_of_one_le₀ (by nlinarith)

/-- `TauCeti.cauchyProfile` is `C^∞` on `ℝ`. -/
theorem contDiff_cauchyProfile : ContDiff ℝ ⊤ cauchyProfile :=
  (contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity

/-- `TauCeti.cauchyProfile` is integrable on `ℝ`. -/
theorem integrable_cauchyProfile : Integrable cauchyProfile volume := integrable_inv_one_add_sq

/-- Total mass of `TauCeti.cauchyProfile`: `∫ x, (1 + x^2)⁻¹ = π`. -/
@[simp] theorem integral_cauchyProfile : ∫ x, cauchyProfile x = Real.pi :=
  integral_univ_inv_one_add_sq

private lemma abs_le_sqrt_one_add_sq (x : ℝ) : |x| ≤ (1 + x ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)

private lemma exists_bound_eval_polynomial {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |P.eval x| ≤ C * (1 + x ^ 2) ^ ((n : ℝ) / 2) := by
  refine ⟨∑ i ∈ Finset.range (n + 1), |P.coeff i|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hin : (i : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    |x| ^ i ≤ ((1 + x ^ 2) ^ ((1 : ℝ) / 2)) ^ i :=
      pow_le_pow_left₀ (abs_nonneg x) (abs_le_sqrt_one_add_sq x) i
    _ = (1 + x ^ 2) ^ ((i : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    _ ≤ (1 + x ^ 2) ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)

private lemma hasDerivAt_one_add_sq_rpow (r x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ r) (r * (1 + x ^ 2) ^ (r - 1) * (2 * x)) x := by
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  simpa [Function.comp_def, mul_assoc] using
    (Real.hasDerivAt_rpow_const (p := r) (Or.inl (by positivity))).comp x hbase

private lemma deriv_poly_mul_rpow_one_add_sq (P : ℝ[X]) (r : ℝ) :
    deriv (fun x : ℝ ↦ P.eval x * (1 + x ^ 2) ^ r) = fun x : ℝ ↦
      (P.derivative * (1 + X ^ 2) + Polynomial.C (2 * r) * X * P).eval x *
        (1 + x ^ 2) ^ (r - 1) := by
  ext x
  have hd : deriv (fun t : ℝ ↦ P.eval t * (1 + t ^ 2) ^ r) x =
      P.derivative.eval x * (1 + x ^ 2) ^ r +
        P.eval x * (r * (1 + x ^ 2) ^ (r - 1) * (2 * x)) :=
    ((P.hasDerivAt x).mul (hasDerivAt_one_add_sq_rpow r x)).deriv
  have hrpow : (1 + x ^ 2) ^ r = (1 + x ^ 2) * (1 + x ^ 2) ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by ring]
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  rw [hd, hrpow]
  simp only [eval_add, eval_mul, eval_one, eval_pow, eval_X, eval_C]
  ring

private lemma natDegree_next_poly_le {P : ℝ[X]} {k : ℕ} (hdeg : P.natDegree ≤ k) {c : ℝ} :
    (P.derivative * (1 + X ^ 2) + Polynomial.C c * X * P).natDegree ≤ k + 1 := by
  have hX2 : (1 + (X : ℝ[X]) ^ 2).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hCX : (Polynomial.C c * (X : ℝ[X])).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_C, natDegree_X])
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by omega)))
  by_cases hP0 : P.derivative = 0
  · simp [hP0]
  · refine natDegree_mul_le.trans ?_
    have hd : P.derivative.natDegree ≤ k - 1 :=
      (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hdeg 1)
    rcases k with _ | k'
    · exact False.elim (hP0 (derivative_of_natDegree_zero (Nat.le_zero.mp hdeg)))
    · omega

private lemma iteratedDeriv_cauchyProfile_form (k : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ k ∧
      iteratedDeriv k cauchyProfile = fun x ↦ P.eval x * (1 + x ^ 2) ^ (-(k + 1 : ℝ)) := by
  induction k with
  | zero =>
    refine ⟨1, by simp, funext fun x ↦ ?_⟩
    simp [iteratedDeriv_zero, cauchyProfile_def, Real.rpow_neg_one]
  | succ k ih =>
    obtain ⟨P, hdeg, hform⟩ := ih
    refine ⟨P.derivative * (1 + X ^ 2) + Polynomial.C (2 * -(k + 1 : ℝ)) * X * P,
      natDegree_next_poly_le hdeg, ?_⟩
    rw [iteratedDeriv_succ, hform, deriv_poly_mul_rpow_one_add_sq]
    ext x; congr 2; push_cast; ring

/-- `TauCeti.cauchyProfile` belongs to `H^k(ℝ)` for every `k : ℕ`. -/
theorem memSobolevOneDim_cauchyProfile (k : ℕ) : MemSobolevOneDim k cauchyProfile := by
  refine ⟨contDiff_cauchyProfile.of_le le_top, fun j _ ↦ ?_⟩
  obtain ⟨P, hdeg, hform⟩ := iteratedDeriv_cauchyProfile_form j
  obtain ⟨C, _, hbound⟩ := exists_bound_eval_polynomial hdeg
  have hmeas : AEStronglyMeasurable (iteratedDeriv j cauchyProfile) volume :=
    ((contDiff_cauchyProfile.of_le (le_top : ((j : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).continuous_iteratedDeriv
      j le_rfl).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (integrable_inv_one_add_sq.const_mul (C ^ 2)).mono' (hmeas.pow 2)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), hform]; dsimp only
  have hrpos : 0 < (1 + x ^ 2) ^ (-(j + 1 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  have hprod_abs : |P.eval x * (1 + x ^ 2) ^ (-(j + 1 : ℝ))| ≤ C * (1 + x ^ 2)⁻¹ := by
    rw [abs_mul, abs_of_pos hrpos]
    calc
      |P.eval x| * (1 + x ^ 2) ^ (-(j + 1 : ℝ))
        ≤ (C * (1 + x ^ 2) ^ ((j : ℝ) / 2)) * (1 + x ^ 2) ^ (-(j + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hbound x) hrpos.le
      _ = C * (1 + x ^ 2) ^ ((j : ℝ) / 2 - (j + 1 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]; ring_nf
      _ ≤ C * (1 + x ^ 2) ^ (-1 : ℝ) := by
          gcongr; · nlinarith
          · have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
      _ = C * (1 + x ^ 2)⁻¹ := by rw [Real.rpow_neg_one]
  have hinv_sq : ((1 + x ^ 2)⁻¹) ^ 2 ≤ (1 + x ^ 2)⁻¹ := by
    rw [sq]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by nlinarith))
  calc
    (P.eval x * (1 + x ^ 2) ^ (-(j + 1 : ℝ))) ^ 2
      ≤ (C * (1 + x ^ 2)⁻¹) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hprod_abs 2
    _ = C ^ 2 * ((1 + x ^ 2)⁻¹) ^ 2 := mul_pow _ _ 2
    _ ≤ C ^ 2 * (1 + x ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_sq (sq_nonneg C)

/-- `TauCeti.cauchyProfile` does NOT belong to `\dot H^{-1}(ℝ)` because its integral is `π ≠ 0`. -/
theorem not_memHomSobolevNegOne_cauchyProfile : ¬ MemHomSobolevNegOne cauchyProfile := fun hhom ↦
  Real.pi_ne_zero (integral_cauchyProfile ▸ hhom.integral_eq_zero integrable_cauchyProfile)

theorem deriv_cauchyProfile (x : ℝ) :
    deriv cauchyProfile x = -(2 * x) * (1 + x ^ 2) ^ (-2 : ℝ) := by
  have h := congrFun (deriv_poly_mul_rpow_one_add_sq 1 (-1)) x
  have hfun : (fun t : ℝ ↦ (1 : ℝ[X]).eval t * (1 + t ^ 2) ^ (-1 : ℝ)) = cauchyProfile :=
    funext fun t ↦ by simp [cauchyProfile_def, Real.rpow_neg_one]
  rw [hfun] at h
  rw [h]; simp only [derivative_one, zero_mul, zero_add, mul_one, eval_mul, eval_C, eval_X]
  norm_num

/-- `deriv cauchyProfile` belongs to `\dot H^{-1}(ℝ)` (with `L^2` primitive `cauchyProfile`). -/
theorem memHomSobolevNegOne_deriv_cauchyProfile : MemHomSobolevNegOne (deriv cauchyProfile) :=
  memHomSobolevNegOne_deriv_of_contDiff_two_memLp
    (contDiff_cauchyProfile.of_le le_top) (memSobolevOneDim_cauchyProfile 0).memLp

/-- `deriv cauchyProfile` is integrable on `ℝ`. -/
theorem integrable_deriv_cauchyProfile : Integrable (deriv cauchyProfile) volume := by
  have hcd := (contDiff_cauchyProfile.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_deriv le_rfl
  refine ((integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3)
    (by simp : (Module.finrank ℝ ℝ : ℝ) < 3)).const_mul 2).mono'
    hcd.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hrpos : 0 < (1 + x ^ 2) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.norm_eq_abs, deriv_cauchyProfile, abs_mul, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hrpos]
  calc
    2 * |x| * (1 + x ^ 2) ^ (-2 : ℝ)
      ≤ 2 * (1 + x ^ 2) ^ ((1 : ℝ) / 2) * (1 + x ^ 2) ^ (-2 : ℝ) := by
        gcongr; exact abs_le_sqrt_one_add_sq x
    _ = 2 * (1 + ‖x‖ ^ 2) ^ (-3 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity), Real.norm_eq_abs, sq_abs]
        congr 2; norm_num

/-- Total integral of `deriv cauchyProfile` vanishes (`∫ deriv cauchyProfile = 0`). -/
@[simp] theorem integral_deriv_cauchyProfile : ∫ x, deriv cauchyProfile x = 0 :=
  memHomSobolevNegOne_deriv_cauchyProfile.integral_eq_zero integrable_deriv_cauchyProfile

/-- `TauCeti.cauchyProfile` has globally bounded variation on `ℝ`. -/
theorem boundedVariationOn_cauchyProfile : BoundedVariationOn cauchyProfile univ :=
  boundedVariationOn_univ_of_contDiff_one_integrable_deriv
    (contDiff_cauchyProfile.of_le le_top) integrable_deriv_cauchyProfile

/-- Smooth oscillatory profile `x ↦ sin x * (1 + x^2)^{-3/8}` lying in `H^k(ℝ)` for every `k : ℕ`,
yet failing to belong to `BV(ℝ)` because `deriv anomalousWaveProfile ∉ L^1(ℝ)`. -/
def anomalousWaveProfile (x : ℝ) : ℝ :=
  Real.sin x * (1 + x ^ 2) ^ (-(3 : ℝ) / 8)

theorem anomalousWaveProfile_def (x : ℝ) :
    anomalousWaveProfile x = Real.sin x * (1 + x ^ 2) ^ (-(3 : ℝ) / 8) := by rfl

@[simp, grind =] theorem anomalousWaveProfile_zero : anomalousWaveProfile 0 = 0 := by
  simp [anomalousWaveProfile_def]

@[simp] theorem anomalousWaveProfile_neg (x : ℝ) :
    anomalousWaveProfile (-x) = -anomalousWaveProfile x := by
  simp [anomalousWaveProfile_def]

/-- `TauCeti.anomalousWaveProfile` is `C^∞` on `ℝ`. -/
theorem contDiff_anomalousWaveProfile : ContDiff ℝ ⊤ anomalousWaveProfile :=
  Real.contDiff_sin.mul <|
    (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun x ↦ by positivity

private lemma natDegree_osc_step_le {A B : ℝ[X]} {m : ℕ} (hA : A.natDegree ≤ m)
    (hB : B.natDegree ≤ m) {c : ℝ} :
    ((A.derivative + B) * (1 + X ^ 2) + Polynomial.C c * X * A).natDegree ≤ m + 2 := by
  have hX2 : (1 + (X : ℝ[X]) ^ 2).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hCX : (Polynomial.C c * (X : ℝ[X])).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_C, natDegree_X])
  have hAB : (A.derivative + B).natDegree ≤ m :=
    (natDegree_add_le _ _).trans
      (max_le ((natDegree_derivative_le A).trans ((Nat.sub_le A.natDegree 1).trans hA)) hB)
  exact (natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))

private lemma iteratedDeriv_anomalousWaveProfile_form (k : ℕ) :
    ∃ P Q : ℝ[X], P.natDegree ≤ 2 * k ∧ Q.natDegree ≤ 2 * k ∧
      iteratedDeriv k anomalousWaveProfile = fun x ↦
        (Real.sin x * P.eval x + Real.cos x * Q.eval x) * (1 + x ^ 2) ^ (-(3 : ℝ) / 8 - k) := by
  induction k with
  | zero =>
    refine ⟨1, 0, by simp, by simp, funext fun x ↦ ?_⟩
    simp [iteratedDeriv_zero, anomalousWaveProfile_def]
  | succ k ih =>
    obtain ⟨P, Q, hP, hQ, hform⟩ := ih
    let r : ℝ := -(3 : ℝ) / 8 - k
    refine ⟨(P.derivative + (-Q)) * (1 + X ^ 2) + Polynomial.C (2 * r) * X * P,
      (Q.derivative + P) * (1 + X ^ 2) + Polynomial.C (2 * r) * X * Q,
      by simpa [Nat.mul_add] using natDegree_osc_step_le hP (by simpa using hQ) (c := 2 * r),
      by simpa [Nat.mul_add] using natDegree_osc_step_le hQ hP (c := 2 * r), ?_⟩
    rw [iteratedDeriv_succ, hform]
    ext x
    have htrig := ((Real.hasDerivAt_sin x).mul (P.hasDerivAt x)).add
      ((Real.hasDerivAt_cos x).mul (Q.hasDerivAt x))
    have hderiv : deriv
        (fun t ↦ (Real.sin t * P.eval t + Real.cos t * Q.eval t) * (1 + t ^ 2) ^ r) x =
        ((Real.cos x * P.eval x + Real.sin x * P.derivative.eval x) +
          (-Real.sin x * Q.eval x + Real.cos x * Q.derivative.eval x)) * (1 + x ^ 2) ^ r +
        (Real.sin x * P.eval x + Real.cos x * Q.eval x) *
          (r * (1 + x ^ 2) ^ (r - 1) * (2 * x)) :=
      (htrig.mul (hasDerivAt_one_add_sq_rpow r x)).deriv
    change deriv
      (fun t ↦ (Real.sin t * P.eval t + Real.cos t * Q.eval t) * (1 + t ^ 2) ^ r) x = _
    have hrpow : (1 + x ^ 2) ^ r = (1 + x ^ 2) * (1 + x ^ 2) ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by ring]
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    rw [hderiv, hrpow, show r - 1 = -(3 : ℝ) / 8 - (k + 1 : ℕ) by dsimp [r]; push_cast; ring]
    simp only [eval_add, eval_neg, eval_mul, eval_one, eval_pow, eval_X, eval_C]
    ring

/-- `TauCeti.anomalousWaveProfile` belongs to `H^k(ℝ)` for every `k : ℕ`. -/
theorem memSobolevOneDim_anomalousWaveProfile (k : ℕ) :
    MemSobolevOneDim k anomalousWaveProfile := by
  refine ⟨contDiff_anomalousWaveProfile.of_le le_top, fun j _ ↦ ?_⟩
  obtain ⟨P, Q, hP, hQ, hform⟩ := iteratedDeriv_anomalousWaveProfile_form j
  obtain ⟨CP, _, hP_bd⟩ := exists_bound_eval_polynomial hP
  obtain ⟨CQ, _, hQ_bd⟩ := exists_bound_eval_polynomial hQ
  have hmeas : AEStronglyMeasurable (iteratedDeriv j anomalousWaveProfile) volume :=
    ((contDiff_anomalousWaveProfile.of_le
      (le_top : ((j : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).continuous_iteratedDeriv
      j le_rfl).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hint_weight : Integrable (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 4)) volume := by
    have hr := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2)
      (by norm_num [Module.finrank_self] : (Module.finrank ℝ ℝ : ℝ) < 3 / 2)
    convert hr using 3; norm_num
  refine (hint_weight.const_mul ((CP + CQ) ^ 2)).mono' (hmeas.pow 2)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), hform]; dsimp only
  have h2j : ((2 * j : ℕ) : ℝ) / 2 = (j : ℝ) := by push_cast; ring
  have htrig_bd : |Real.sin x * P.eval x + Real.cos x * Q.eval x| ≤
      (CP + CQ) * (1 + x ^ 2) ^ (j : ℝ) := by
    have hsinP : |Real.sin x * P.eval x| ≤ CP * (1 + x ^ 2) ^ (j : ℝ) := by
      rw [abs_mul]; simpa [h2j] using
        mul_le_mul (Real.abs_sin_le_one x) (hP_bd x) (abs_nonneg _) zero_le_one
    have hcosQ : |Real.cos x * Q.eval x| ≤ CQ * (1 + x ^ 2) ^ (j : ℝ) := by
      rw [abs_mul]; simpa [h2j] using
        mul_le_mul (Real.abs_cos_le_one x) (hQ_bd x) (abs_nonneg _) zero_le_one
    calc
      |Real.sin x * P.eval x + Real.cos x * Q.eval x|
        ≤ |Real.sin x * P.eval x| + |Real.cos x * Q.eval x| := abs_add_le _ _
      _ ≤ CP * (1 + x ^ 2) ^ (j : ℝ) + CQ * (1 + x ^ 2) ^ (j : ℝ) := add_le_add hsinP hcosQ
      _ = (CP + CQ) * (1 + x ^ 2) ^ (j : ℝ) := by ring
  have hrpos : 0 < (1 + x ^ 2) ^ (-(3 : ℝ) / 8 - j) := Real.rpow_pos_of_pos (by positivity) _
  have hprod_abs :
      |(Real.sin x * P.eval x + Real.cos x * Q.eval x) * (1 + x ^ 2) ^ (-(3 : ℝ) / 8 - j)| ≤
        (CP + CQ) * (1 + x ^ 2) ^ (-(3 : ℝ) / 8) := by
    rw [abs_mul, abs_of_pos hrpos]
    calc
      |Real.sin x * P.eval x + Real.cos x * Q.eval x| * (1 + x ^ 2) ^ (-(3 : ℝ) / 8 - j)
        ≤ ((CP + CQ) * (1 + x ^ 2) ^ (j : ℝ)) * (1 + x ^ 2) ^ (-(3 : ℝ) / 8 - j) :=
          mul_le_mul_of_nonneg_right htrig_bd hrpos.le
      _ = (CP + CQ) * (1 + x ^ 2) ^ (-(3 : ℝ) / 8) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
  calc
    ((Real.sin x * P.eval x + Real.cos x * Q.eval x) * (1 + x ^ 2) ^ (-(3 : ℝ) / 8 - j)) ^ 2
      ≤ ((CP + CQ) * (1 + x ^ 2) ^ (-(3 : ℝ) / 8)) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hprod_abs 2
    _ = (CP + CQ) ^ 2 * ((1 + x ^ 2) ^ (-(3 : ℝ) / 8)) ^ (2 : ℝ) := by
        rw [mul_pow, Real.rpow_two]
    _ = (CP + CQ) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 4) := by
        rw [← Real.rpow_mul (by positivity), Real.norm_eq_abs, sq_abs]; congr 2; norm_num

/-- Far-field decay of `TauCeti.anomalousWaveProfile` at `+∞`. -/
theorem tendsto_anomalousWaveProfile_atTop : Tendsto anomalousWaveProfile atTop (𝓝 0) :=
  (memSobolevOneDim_anomalousWaveProfile 1).tendsto_atTop_zero le_rfl

/-- Far-field decay of `TauCeti.anomalousWaveProfile` at `-∞`. -/
theorem tendsto_anomalousWaveProfile_atBot : Tendsto anomalousWaveProfile atBot (𝓝 0) :=
  (memSobolevOneDim_anomalousWaveProfile 1).tendsto_atBot_zero le_rfl

/-- `TauCeti.anomalousWaveProfile` does NOT have globally bounded variation on `ℝ`. -/
theorem not_boundedVariationOn_anomalousWaveProfile :
    ¬ BoundedVariationOn anomalousWaveProfile univ := by
  intro hbv
  let B : ℝ := (eVariationOn anomalousWaveProfile univ).toReal
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  let u : ℕ → ℝ := fun m ↦ (m : ℝ) * Real.pi + Real.pi / 2
  have hu_mono : Monotone u := fun i j hij ↦ by
    dsimp [u]; have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij; nlinarith
  have hterm (k : ℕ) : (1 / 10 : ℝ) * (1 / ((k : ℝ) + 1)) ≤
      |anomalousWaveProfile (u (2 * k + 1)) - anomalousWaveProfile (u (2 * k))| := by
    have hsin_even : Real.sin (u (2 * k)) = 1 := by
      rw [show u (2 * k) = Real.pi / 2 + ((k : ℕ) : ℝ) * (2 * Real.pi) by
          dsimp [u]; push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hsin_odd : Real.sin (u (2 * k + 1)) = -1 := by
      rw [show u (2 * k + 1) = (Real.pi / 2 + Real.pi) + ((k : ℕ) : ℝ) * (2 * Real.pi) by
          dsimp [u]; push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    have hw_pos : 0 < (1 + (u (2 * k)) ^ 2) ^ (-(3 : ℝ) / 8) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hw_pos' : 0 < (1 + (u (2 * k + 1)) ^ 2) ^ (-(3 : ℝ) / 8) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hdiff_ge : (1 + (u (2 * k)) ^ 2) ^ (-(3 : ℝ) / 8) ≤
        |anomalousWaveProfile (u (2 * k + 1)) - anomalousWaveProfile (u (2 * k))| := by
      rw [anomalousWaveProfile_def, anomalousWaveProfile_def, hsin_even, hsin_odd]
      have habs : (1 + (u (2 * k)) ^ 2) ^ (-(3 : ℝ) / 8) ≤
          |-((-1 : ℝ) * (1 + (u (2 * k + 1)) ^ 2) ^ (-(3 : ℝ) / 8) -
            1 * (1 + (u (2 * k)) ^ 2) ^ (-(3 : ℝ) / 8))| := by
        rw [abs_of_nonneg (by linarith)]; linarith
      simpa only [abs_neg] using habs
    have hbase_ub : 1 + (u (2 * k)) ^ 2 ≤ (10 * ((k : ℝ) + 1)) ^ (8 / 3 : ℝ) := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hquad : 1 + (u (2 * k)) ^ 2 ≤ (10 * ((k : ℝ) + 1)) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        have hu_ub : u (2 * k) ≤ 8 * (k : ℝ) + 2 := by dsimp [u]; push_cast; nlinarith
        have hu_nn : 0 ≤ u (2 * k) := by dsimp [u]; positivity
        nlinarith
      exact hquad.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hinv : (10 * ((k : ℝ) + 1))⁻¹ ≤ (1 + (u (2 * k)) ^ 2) ^ (-(3 : ℝ) / 8) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hbase_ub
        (by norm_num : -(3 : ℝ) / 8 ≤ 0)
      have h2 : ((10 * ((k : ℝ) + 1)) ^ (8 / 3 : ℝ)) ^ (-(3 : ℝ) / 8) =
          (10 * ((k : ℝ) + 1))⁻¹ := by
        rw [← Real.rpow_mul (by positivity),
          show (8 / 3 : ℝ) * (-(3 : ℝ) / 8) = -1 by norm_num, Real.rpow_neg_one]
      rwa [h2] at h1
    exact (show (1 / 10 : ℝ) * (1 / ((k : ℝ) + 1)) = (10 * ((k : ℝ) + 1))⁻¹ by field_simp) ▸
      hinv.trans hdiff_ge
  have hpair (N : ℕ) : ∑ k ∈ Finset.range N,
      |anomalousWaveProfile (u (2 * k + 1)) - anomalousWaveProfile (u (2 * k))| ≤
    ∑ i ∈ Finset.range (2 * N),
      |anomalousWaveProfile (u (i + 1)) - anomalousWaveProfile (u i)| := by
    induction N with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [abs_nonneg (anomalousWaveProfile (u (2 * n + 1 + 1)) -
        anomalousWaveProfile (u (2 * n + 1)))]
  have hsum_le (N : ℕ) : ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ≤ 10 * B := by
    have hvar : ENNReal.ofReal (∑ i ∈ Finset.range (2 * N),
        |anomalousWaveProfile (u (i + 1)) - anomalousWaveProfile (u i)|) ≤
        eVariationOn anomalousWaveProfile univ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
      simpa only [← Real.dist_eq, ← edist_dist] using
        eVariationOn.sum_le (f := anomalousWaveProfile) (n := 2 * N) hu_mono fun _ ↦ mem_univ _
    have hvar_real : ∑ i ∈ Finset.range (2 * N),
        |anomalousWaveProfile (u (i + 1)) - anomalousWaveProfile (u i)| ≤ B := by
      have htr := ENNReal.toReal_mono hbv hvar
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at htr
    have h1 : (1 / 10 : ℝ) * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.range N,
          |anomalousWaveProfile (u (2 * k + 1)) - anomalousWaveProfile (u (2 * k))| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm k
    linarith [hpair N]
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
    (10 * B + 1)).exists
  linarith [hsum_le N]

/-- The classical derivative of `TauCeti.anomalousWaveProfile` is NOT integrable on `ℝ`
(providing an explicit smooth `H^∞(ℝ)` counterexample with `deriv f ∉ L^1(ℝ)`). -/
theorem not_integrable_deriv_anomalousWaveProfile :
    ¬ Integrable (deriv anomalousWaveProfile) volume := fun hdf_int ↦
  not_boundedVariationOn_anomalousWaveProfile
    (boundedVariationOn_univ_of_contDiff_one_integrable_deriv
      (contDiff_anomalousWaveProfile.of_le le_top) hdf_int)

end TauCeti
