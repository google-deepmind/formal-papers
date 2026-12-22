/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Spiral Slit Geometry and Explicit Cut-Plane Holomorphic Square Roots

This module constructs the spiral branch-cut geometry and explicit holomorphic square root
$\sqrt{c \prod_{k=0}^{2g} (x - r_k)}$ on the cut complex plane for an ordered-modulus tuple of
branch points $r_0, \dots, r_{2g} \in \mathbb{C}$ with $|r_0| < |r_1| < \cdots < |r_{2g}|$.

## Main declarations

- `Hyperelliptic.IsOrderedModuli`: strict modulus ordering `StrictMono (fun k ↦ ‖r k‖)` on
  `Fin (2 * g + 1) → ℂ`, with `_def`, `_iff`, `injective`, `norm_pos_of_ne_zero`,
  `norm_lt_norm_of_lt`, and `ne_zero_of_ne_zero`.
- `Hyperelliptic.spiralArg`, `Hyperelliptic.spiralSeg`, `Hyperelliptic.spiralSegDeriv`,
  `Hyperelliptic.spiralRay`, `Hyperelliptic.spiralAngle`, `Hyperelliptic.spiralPolar`,
  `Hyperelliptic.spiralSlit`, `Hyperelliptic.bijOn_spiralPolar`: polar-linear spiral arcs, outer
  branch ray, continuous piecewise-linear spiral angle function, and bijective spiral-polar
  parametrization of `ℂ \ spiralSlit r`.
- `Hyperelliptic.cutLog`, `Hyperelliptic.cutSqrt`, `Hyperelliptic.hasDerivAt_cutLog`,
  `Hyperelliptic.differentiableAt_cutSqrt`, `Hyperelliptic.hasDerivAt_cutSqrt`,
  `Hyperelliptic.cutSqrt_eq_outer`, `Hyperelliptic.cutSqrt_eq_inner`,
  `Hyperelliptic.cutSqrt_sq_of_notMem_spiralSeg`: explicit cut-plane square root along a spiral
  segment, outer/inner expansions, and exact squaring identity.
- `Hyperelliptic.raySqrt`, `Hyperelliptic.differentiableAt_raySqrt`, `Hyperelliptic.raySqrt_sq`,
  `Hyperelliptic.hasDerivAt_raySqrt`, `Hyperelliptic.raySqrt_eq_inner`: explicit branch of
  `√(x - rLast)` with branch cut along the outer ray.
- `Hyperelliptic.spiralBranchCuts`, `Hyperelliptic.spiralSqrt`,
  `Hyperelliptic.differentiableAt_spiralSqrt`, `Hyperelliptic.spiralSqrt_sq`,
  `Hyperelliptic.spiralSqrt_ne_zero`, `Hyperelliptic.hasDerivAt_spiralSqrt`: full cut-plane
  holomorphic square root with `(spiralSqrt c r x) ^ 2 = c * ∏ k, (x - r k)` and logarithmic
  derivative formula.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Interval Real

noncomputable section

namespace Hyperelliptic

/-! ### 1. Ordered-modulus root tuples and spiral slit geometry -/

section OrderedModuli

/-- A tuple of `2 * g + 1` complex branch points has strictly increasing moduli. -/
def IsOrderedModuli {g : ℕ} (r : Fin (2 * g + 1) → ℂ) : Prop := StrictMono (fun k ↦ ‖r k‖)

theorem isOrderedModuli_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) :
    IsOrderedModuli r = StrictMono (fun k ↦ ‖r k‖) := rfl

@[simp, grind =]
theorem isOrderedModuli_iff {g : ℕ} {r : Fin (2 * g + 1) → ℂ} :
    IsOrderedModuli r ↔ ∀ ⦃i j : Fin (2 * g + 1)⦄, i < j → ‖r i‖ < ‖r j‖ := Iff.rfl

/-- Ordered-modulus root tuples have pairwise distinct entries. -/
theorem IsOrderedModuli.injective {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) : Function.Injective r := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd (congrArg norm hij) (hr hlt).ne
  · exact heq
  · exact absurd (congrArg norm hij) (hr hgt).ne'

/-- Every non-initial branch point in an ordered-modulus tuple has strictly positive norm. -/
theorem IsOrderedModuli.norm_pos_of_ne_zero {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {k : Fin (2 * g + 1)} (hk : k ≠ 0) : 0 < ‖r k‖ :=
  (norm_nonneg (r 0)).trans_lt (hr (Fin.pos_iff_ne_zero.mpr hk))

/-- Strictly ordered indices have strictly ordered branch-point moduli. -/
theorem IsOrderedModuli.norm_lt_norm_of_lt {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {i j : Fin (2 * g + 1)} (hij : i < j) : ‖r i‖ < ‖r j‖ := hr hij

/-- Every non-initial branch point in an ordered-modulus tuple is nonzero. -/
theorem IsOrderedModuli.ne_zero_of_ne_zero {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {k : Fin (2 * g + 1)} (hk : k ≠ 0) : r k ≠ 0 :=
  norm_pos_iff.mp (hr.norm_pos_of_ne_zero hk)

/-- The polar angle assigned to branch point `r k`; if `r 0 = 0` and `g ≥ 1`, the initial point
inherits the argument of `r 1` so the first spiral segment is a straight radial segment. -/
def spiralArg {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g + 1)) : ℝ :=
  if k.val = 0 ∧ r 0 = 0 then
    if h : 1 < 2 * g + 1 then Complex.arg (r ⟨1, h⟩) else 0
  else Complex.arg (r k)

theorem spiralArg_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g + 1)) :
    spiralArg r k = if k.val = 0 ∧ r 0 = 0 then
      if h : 1 < 2 * g + 1 then Complex.arg (r ⟨1, h⟩) else 0
    else Complex.arg (r k) := rfl

/-- Polar representation `r k = ‖r k‖ * exp (I * spiralArg r k)` holds for every index `k`. -/
theorem eq_norm_mul_exp_spiralArg {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g + 1)) :
    r k = (‖r k‖ : ℂ) * Complex.exp (Complex.I * (spiralArg r k : ℂ)) := by
  by_cases h : k.val = 0 ∧ r 0 = 0
  · rw [show k = 0 from Fin.ext h.1, h.2, norm_zero, ofReal_zero, zero_mul]
  · rw [spiralArg_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h), mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I (r k)).symm

/-- When `r 0 = 0` and `1 ≤ g`, the spiral angle at index `0` equals the spiral angle at `1`. -/
theorem spiralArg_zero_eq_one {g : ℕ} (r : Fin (2 * g + 1) → ℂ)
    (hr0 : r 0 = 0) (hg : 1 ≤ g) : spiralArg r 0 = spiralArg r ⟨1, by omega⟩ := by
  have h1 : 1 < 2 * g + 1 := by omega
  simp [spiralArg_def, hr0, h1]

/-- Polar-linear spiral arc connecting `r k.castSucc` (at `t = 0`) to `r k.succ` (at `t = 1`). -/
def spiralSeg {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g)) (t : ℝ) : ℂ :=
  (((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ : ℝ) : ℂ) *
    Complex.exp (Complex.I *
      (((1 - t) * spiralArg r k.castSucc + t * spiralArg r k.succ : ℝ) : ℂ))

theorem spiralSeg_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g)) (t : ℝ) :
    spiralSeg r k t = (((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        (((1 - t) * spiralArg r k.castSucc + t * spiralArg r k.succ : ℝ) : ℂ)) := rfl

/-- The explicit derivative of `spiralSeg r k` with respect to `t`. -/
def spiralSegDeriv {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g)) (t : ℝ) : ℂ :=
  ((‖r k.succ‖ - ‖r k.castSucc‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        (((1 - t) * spiralArg r k.castSucc + t * spiralArg r k.succ : ℝ) : ℂ)) +
    (((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ : ℝ) : ℂ) *
      (Complex.I * ((spiralArg r k.succ - spiralArg r k.castSucc : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          (((1 - t) * spiralArg r k.castSucc + t * spiralArg r k.succ : ℝ) : ℂ)))

theorem spiralSegDeriv_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g)) (t : ℝ) :
    spiralSegDeriv r k t =
      ((‖r k.succ‖ - ‖r k.castSucc‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((1 - t) * spiralArg r k.castSucc + t * spiralArg r k.succ : ℝ) : ℂ)) +
        (((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ : ℝ) : ℂ) *
          (Complex.I * ((spiralArg r k.succ - spiralArg r k.castSucc : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              (((1 - t) * spiralArg r k.castSucc + t * spiralArg r k.succ : ℝ) : ℂ))) := rfl

@[simp, grind =]
theorem spiralSeg_zero {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g)) :
    spiralSeg r k 0 = r k.castSucc := by
  simp only [spiralSeg_def, sub_zero, one_mul, zero_mul, add_zero]
  exact (eq_norm_mul_exp_spiralArg r k.castSucc).symm

@[simp, grind =]
theorem spiralSeg_one {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g)) :
    spiralSeg r k 1 = r k.succ := by
  simp only [spiralSeg_def, sub_self, zero_mul, one_mul, zero_add]
  exact (eq_norm_mul_exp_spiralArg r k.succ).symm

/-- `spiralSeg r k` has derivative `spiralSegDeriv r k t` at every `t : ℝ`. -/
theorem hasDerivAt_spiralSeg {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g)) (t : ℝ) :
    HasDerivAt (spiralSeg r k) (spiralSegDeriv r k t) t := by
  have hlin : ∀ (a b : ℝ), HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) t := fun a b ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const a
    have h2 := (hasDerivAt_id t).mul_const b
    simpa [sub_eq_add_neg, add_comm] using h1.fun_add h2
  have hρ := (hlin ‖r k.castSucc‖ ‖r k.succ‖).ofReal_comp
  have hθ := ((hlin (spiralArg r k.castSucc) (spiralArg r k.succ)).ofReal_comp).const_mul Complex.I
  exact (hρ.fun_mul hθ.cexp).congr_deriv (by rw [spiralSegDeriv_def]; ring)

/-- Continuity of `spiralSeg r k`. -/
theorem continuous_spiralSeg {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g)) :
    Continuous (spiralSeg r k) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_spiralSeg r k t).continuousAt

/-- Continuity of `spiralSegDeriv r k`. -/
theorem continuous_spiralSegDeriv {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g)) :
    Continuous (spiralSegDeriv r k) := by unfold spiralSegDeriv; fun_prop

/-- The modulus along `spiralSeg r k` interpolates linearly for `t ∈ [0, 1]`. -/
theorem norm_spiralSeg_eq {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖spiralSeg r k t‖ = (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ := by
  rw [spiralSeg_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg _))
    (mul_nonneg ht.1 (norm_nonneg _))

/-- For `t ∈ (0, 1)` and ordered moduli, `‖spiralSeg r k t‖` lies strictly between
`‖r k.castSucc‖` and `‖r k.succ‖`. -/
theorem norm_spiralSeg_mem_Ioo {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (k : Fin (2 * g)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖spiralSeg r k t‖ ∈ Ioo ‖r k.castSucc‖ ‖r k.succ‖ := by
  have hlt : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ
  rw [norm_spiralSeg_eq r k (Ioo_subset_Icc_self ht)]
  constructor <;> nlinarith [ht.1, ht.2]

/-- On `[0, 1]`, the spiral segment `spiralSeg r k` is injective whenever `IsOrderedModuli r`. -/
theorem spiralSeg_injOn_Icc {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (k : Fin (2 * g)) : InjOn (spiralSeg r k) (Icc 0 1) := fun s hs t ht heq ↦ by
  have hnorm : ‖spiralSeg r k s‖ = ‖spiralSeg r k t‖ := congrArg norm heq
  rw [norm_spiralSeg_eq r k hs, norm_spiralSeg_eq r k ht] at hnorm
  have hlt : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ; nlinarith

/-- The outer branch ray extending radially from `r (Fin.last _)` to infinity at angle
`spiralArg r (Fin.last _)`. -/
def spiralRay {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (t : ℝ) : ℂ :=
  ((‖r (Fin.last (2 * g))‖ + t : ℝ) : ℂ) *
    Complex.exp (Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ))

theorem spiralRay_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (t : ℝ) :
    spiralRay r t = ((‖r (Fin.last (2 * g))‖ + t : ℝ) : ℂ) *
      Complex.exp (Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ)) := rfl

@[simp, grind =]
theorem spiralRay_zero {g : ℕ} (r : Fin (2 * g + 1) → ℂ) :
    spiralRay r 0 = r (Fin.last (2 * g)) := by
  simp only [spiralRay_def, add_zero]
  exact (eq_norm_mul_exp_spiralArg r (Fin.last (2 * g))).symm

/-- For `t ≥ 0`, the modulus along `spiralRay r` is `‖r (Fin.last _)‖ + t`. -/
theorem norm_spiralRay_eq {g : ℕ} (r : Fin (2 * g + 1) → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖spiralRay r t‖ = ‖r (Fin.last (2 * g))‖ + t := by
  rw [spiralRay_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) ht)]

/-- `spiralRay r` has constant velocity `exp (I * spiralArg r (Fin.last _))`. -/
theorem hasDerivAt_spiralRay {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (t : ℝ) :
    HasDerivAt (spiralRay r)
      (Complex.exp (Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ))) t := by
  have h1 := ((hasDerivAt_const t ‖r (Fin.last (2 * g))‖).fun_add (hasDerivAt_id t)).ofReal_comp
  exact (h1.mul_const (Complex.exp (Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ)))).congr_deriv
    (by simp)

/-- Continuous piecewise-linear spiral angle function interpolating `spiralArg r k` over the
moduli `‖r k‖`: constant `spiralArg r 0` for `ρ ≤ ‖r 0‖`, affine on each `[‖r k‖, ‖r (k+1)‖]`, and
constant `spiralArg r (Fin.last _)` for `ρ ≥ ‖r (Fin.last _)‖`. -/
def spiralAngle {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ : ℝ) : ℝ :=
  spiralArg r 0 + ∑ k : Fin (2 * g),
    (spiralArg r k.succ - spiralArg r k.castSucc) *
      max 0 (min 1 ((ρ - ‖r k.castSucc‖) / (‖r k.succ‖ - ‖r k.castSucc‖)))

theorem spiralAngle_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ : ℝ) :
    spiralAngle r ρ = spiralArg r 0 + ∑ k : Fin (2 * g),
      (spiralArg r k.succ - spiralArg r k.castSucc) *
        max 0 (min 1 ((ρ - ‖r k.castSucc‖) / (‖r k.succ‖ - ‖r k.castSucc‖))) := rfl

/-- `spiralAngle r` is continuous on `ℝ`. -/
theorem continuous_spiralAngle {g : ℕ} (r : Fin (2 * g + 1) → ℂ) : Continuous (spiralAngle r) := by
  unfold spiralAngle
  refine continuous_const.add (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul ?_)
  exact continuous_const.max
    (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

private lemma sum_spiralArg_sub {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (m : Fin (2 * g + 1)) :
    spiralArg r 0 + ∑ k : Fin (2 * g) with k.castSucc < m,
      (spiralArg r k.succ - spiralArg r k.castSucc) = spiralArg r m := by
  obtain ⟨n, hn⟩ := m
  induction n with
  | zero => simp [show (⟨0, hn⟩ : Fin (2 * g + 1)) = 0 from rfl]
  | succ n ih =>
    have hsplit : (Finset.univ.filter fun k : Fin (2 * g) ↦ k.castSucc < ⟨n + 1, hn⟩) =
        insert ⟨n, by omega⟩ (Finset.univ.filter fun k : Fin (2 * g) ↦
          k.castSucc < ⟨n, by omega⟩) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.val_castSucc, Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp [Fin.lt_def])]
    have hih := ih (by omega)
    have h1 : (⟨n, by omega⟩ : Fin (2 * g)).castSucc = ⟨n, by omega⟩ := rfl
    have h2 : (⟨n, by omega⟩ : Fin (2 * g)).succ = ⟨n + 1, hn⟩ := rfl
    rw [h1, h2]; linarith

/-- For `ρ ≤ ‖r 0‖`, `spiralAngle r ρ = spiralArg r 0`. -/
theorem spiralAngle_of_le_first {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {ρ : ℝ} (hρ : ρ ≤ ‖r 0‖) : spiralAngle r ρ = spiralArg r 0 := by
  rw [spiralAngle_def]
  have hzero : ∀ k : Fin (2 * g),
      max (0 : ℝ) (min 1 ((ρ - ‖r k.castSucc‖) / (‖r k.succ‖ - ‖r k.castSucc‖))) = 0 := fun k ↦ by
    have hpos : 0 < ‖r k.succ‖ - ‖r k.castSucc‖ := sub_pos.mpr (hr Fin.castSucc_lt_succ)
    have hle0 := hr.monotone (Fin.zero_le k.castSucc)
    have hdiv := div_nonpos_of_nonpos_of_nonneg (by linarith : ρ - ‖r k.castSucc‖ ≤ 0) hpos.le
    rw [min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]
  simp_rw [hzero, mul_zero, Finset.sum_const_zero, add_zero]

/-- For `ρ ≥ ‖r (Fin.last _)‖`, `spiralAngle r ρ = spiralArg r (Fin.last _)`. -/
theorem spiralAngle_of_last_le {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {ρ : ℝ} (hρ : ‖r (Fin.last (2 * g))‖ ≤ ρ) :
    spiralAngle r ρ = spiralArg r (Fin.last (2 * g)) := by
  rw [spiralAngle_def]
  have hone : ∀ k : Fin (2 * g),
      max (0 : ℝ) (min 1 ((ρ - ‖r k.castSucc‖) / (‖r k.succ‖ - ‖r k.castSucc‖))) = 1 := fun k ↦ by
    have hpos : 0 < ‖r k.succ‖ - ‖r k.castSucc‖ := sub_pos.mpr (hr Fin.castSucc_lt_succ)
    have hle := hr.monotone (Fin.le_last k.succ)
    have hdiv := (one_le_div hpos).mpr
      (by linarith : ‖r k.succ‖ - ‖r k.castSucc‖ ≤ ρ - ‖r k.castSucc‖)
    rw [min_eq_left hdiv, max_eq_right zero_le_one]
  simp_rw [hone, mul_one]
  have hall : (Finset.univ : Finset (Fin (2 * g))) =
      Finset.univ.filter (fun k : Fin (2 * g) ↦ k.castSucc < Fin.last (2 * g)) := by
    ext k; simp [Fin.lt_def]
  rw [hall]; exact sum_spiralArg_sub r (Fin.last (2 * g))

/-- On each interval `[‖r k.castSucc‖, ‖r k.succ‖]`, `spiralAngle r` agrees with the affine
interpolation of `spiralArg r`. -/
theorem spiralAngle_interp {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (k : Fin (2 * g)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    spiralAngle r ((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖) =
      (1 - t) * spiralArg r k.castSucc + t * spiralArg r k.succ := by
  set ρ := (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖
  have hlt_k : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ
  have hρ_lo : ‖r k.castSucc‖ ≤ ρ := by nlinarith [ht.1, ht.2]
  have hρ_hi : ρ ≤ ‖r k.succ‖ := by nlinarith [ht.1, ht.2]
  rw [spiralAngle_def]
  have hterm : ∀ j : Fin (2 * g),
      (spiralArg r j.succ - spiralArg r j.castSucc) *
        max 0 (min 1 ((ρ - ‖r j.castSucc‖) / (‖r j.succ‖ - ‖r j.castSucc‖))) =
      (if j.castSucc < k.castSucc then spiralArg r j.succ - spiralArg r j.castSucc else 0) +
      (if j = k then (spiralArg r k.succ - spiralArg r k.castSucc) * t else 0) := fun j ↦ by
    have hjpos : 0 < ‖r j.succ‖ - ‖r j.castSucc‖ := sub_pos.mpr (hr Fin.castSucc_lt_succ)
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hle := hr.monotone (Fin.succ_le_castSucc_iff.mpr hjk)
      have hdiv := (one_le_div hjpos).mpr
        (by linarith : ‖r j.succ‖ - ‖r j.castSucc‖ ≤ ρ - ‖r j.castSucc‖)
      simp [Fin.castSucc_lt_castSucc_iff.mpr hjk, hjk.ne, min_eq_left hdiv]
    · have hdiv : (ρ - ‖r j.castSucc‖) / (‖r j.succ‖ - ‖r j.castSucc‖) = t := by
        rw [div_eq_iff hjpos.ne']; dsimp only [ρ]; ring
      rw [hdiv, min_eq_right ht.2, max_eq_right ht.1]; simp
    · have hnotlt : ¬ j.castSucc < k.castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff]; exact hkj.not_gt
      have hle := hr.monotone (Fin.succ_le_castSucc_iff.mpr hkj)
      have hdiv := div_nonpos_of_nonpos_of_nonneg (by linarith : ρ - ‖r j.castSucc‖ ≤ 0) hjpos.le
      simp [hnotlt, hkj.ne', min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
  rw [← add_assoc, sum_spiralArg_sub r k.castSucc]; ring

/-- `spiralAngle r` agrees with `spiralArg r` at every branch-point modulus `‖r k‖`. -/
theorem spiralAngle_norm_eq {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (k : Fin (2 * g + 1)) : spiralAngle r ‖r k‖ = spiralArg r k := by
  by_cases hlast : k = Fin.last (2 * g)
  · rw [hlast]; exact spiralAngle_of_last_le hr le_rfl
  · have hlt : k.val < 2 * g := by
      have hk := k.isLt; have hne : k.val ≠ 2 * g := fun h ↦ hlast (Fin.ext h); omega
    let k' : Fin (2 * g) := ⟨k.val, hlt⟩
    simpa [show k'.castSucc = k from Fin.ext rfl] using
      spiralAngle_interp hr k' (t := 0) ⟨le_rfl, zero_le_one⟩

/-- Spiral-polar coordinate map `(ρ, φ) ↦ ρ * exp (I * (spiralAngle r ρ + φ))`. -/
def spiralPolar {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ φ : ℝ) : ℂ :=
  (ρ : ℂ) * Complex.exp (Complex.I * ((spiralAngle r ρ + φ : ℝ) : ℂ))

theorem spiralPolar_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ φ : ℝ) :
    spiralPolar r ρ φ = (ρ : ℂ) * Complex.exp (Complex.I * ((spiralAngle r ρ + φ : ℝ) : ℂ)) := rfl

/-- Modulus of `spiralPolar r ρ φ` for `ρ ≥ 0`. -/
theorem norm_spiralPolar {g : ℕ} (r : Fin (2 * g + 1) → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    ‖spiralPolar r ρ φ‖ = ρ := by
  rw [spiralPolar_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

/-- `spiralPolar r` is continuous in `(ρ, φ)`. -/
theorem continuous_spiralPolar {g : ℕ} (r : Fin (2 * g + 1) → ℂ) :
    Continuous (fun p : ℝ × ℝ ↦ spiralPolar r p.1 p.2) := by
  unfold spiralPolar
  have h1 : Continuous (fun p : ℝ × ℝ ↦ spiralAngle r p.1) :=
    (continuous_spiralAngle r).comp continuous_fst
  fun_prop

/-- The full spiral slit from `0` through all `r k` to `∞`. -/
def spiralSlit {g : ℕ} (r : Fin (2 * g + 1) → ℂ) : Set ℂ :=
  {x | x = 0 ∨ ∃ ρ : ℝ, 0 < ρ ∧ x = (ρ : ℂ) * Complex.exp (Complex.I * (spiralAngle r ρ : ℂ))}

theorem spiralSlit_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) :
    spiralSlit r = {x | x = 0 ∨ ∃ ρ : ℝ, 0 < ρ ∧
      x = (ρ : ℂ) * Complex.exp (Complex.I * (spiralAngle r ρ : ℂ))} := rfl

@[simp, grind =]
theorem mem_spiralSlit_iff {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    x ∈ spiralSlit r ↔ x = 0 ∨ ∃ ρ : ℝ, 0 < ρ ∧
      x = (ρ : ℂ) * Complex.exp (Complex.I * (spiralAngle r ρ : ℂ)) := Iff.rfl

/-- Every spiral segment `spiralSeg r k '' Icc 0 1` lies inside `spiralSlit r`. -/
theorem spiralSeg_subset_spiralSlit {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (k : Fin (2 * g)) : spiralSeg r k '' Icc 0 1 ⊆ spiralSlit r := by
  rintro x ⟨t, ht, rfl⟩; rw [mem_spiralSlit_iff]
  have hρ_nonneg : 0 ≤ (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg _)) (mul_nonneg ht.1 (norm_nonneg _))
  rcases hρ_nonneg.eq_or_lt with h0 | hpos
  · exact Or.inl (by rw [spiralSeg_def, ← h0, ofReal_zero, zero_mul])
  · exact Or.inr ⟨(1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖, hpos,
      by rw [spiralSeg_def, spiralAngle_interp hr k ht]⟩

/-- The outer branch ray `spiralRay r '' Ici 0` lies inside `spiralSlit r`. -/
theorem spiralRay_subset_spiralSlit {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    spiralRay r '' Ici 0 ⊆ spiralSlit r := by
  rintro x ⟨t, ht, rfl⟩; rw [mem_spiralSlit_iff]
  have ht0 : 0 ≤ t := ht
  rcases (add_nonneg (norm_nonneg (r (Fin.last (2 * g)))) ht0).eq_or_lt with h0 | hpos
  · exact Or.inl (by rw [spiralRay_def, ← h0, ofReal_zero, zero_mul])
  · exact Or.inr ⟨‖r (Fin.last (2 * g))‖ + t, hpos,
      by rw [spiralRay_def, spiralAngle_of_last_le hr (by linarith)]⟩

private lemma eq_of_exp_I_mul_eq {α β : ℝ}
    (h : Complex.exp (Complex.I * (α : ℂ)) = Complex.exp (Complex.I * (β : ℂ)))
    (hlo : -(2 * Real.pi) < α - β) (hhi : α - β < 2 * Real.pi) : α = β := by
  have h1 : Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) = 1 := by
    rw [ofReal_sub, mul_sub, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have him : α - β = (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add,
      mul_assoc, mul_re, sub_zero, intCast_re, intCast_im] at this
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn_lt : n < 1 := by exact_mod_cast (by nlinarith : (n : ℝ) < 1)
  have hn_gt : -1 < n := by exact_mod_cast (by nlinarith : (-1 : ℝ) < (n : ℝ))
  rw [show n = 0 by omega, Int.cast_zero, zero_mul] at him; linarith

private lemma norm_ofReal_mul_exp_I {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = ρ := by
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]

/-- The spiral-polar map `(ρ, φ) ↦ spiralPolar r ρ φ` restricts to a bijection from
`Ioi 0 ×ˢ Ioo 0 (2 * π)` onto the slit complement `ℂ \ spiralSlit r`. -/
theorem bijOn_spiralPolar {g : ℕ} (r : Fin (2 * g + 1) → ℂ) :
    BijOn (fun p : ℝ × ℝ ↦ spiralPolar r p.1 p.2) (Ioi 0 ×ˢ Ioo 0 (2 * Real.pi))
      (Set.univ \ spiralSlit r) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ρ, φ⟩ ⟨hρ, hφ⟩
    refine ⟨mem_univ _, ?_⟩; rw [mem_spiralSlit_iff]; push Not
    refine ⟨mul_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hρ)) (Complex.exp_ne_zero _),
      fun ρ' hρ' heq ↦ ?_⟩
    have hnorm : ρ = ρ' := by
      have := congrArg norm heq; rwa [norm_spiralPolar r (le_of_lt hρ),
        norm_ofReal_mul_exp_I hρ'] at this
    subst hnorm
    have hexp := mul_left_cancel₀ (ofReal_ne_zero.mpr (ne_of_gt hρ)) heq
    have := eq_of_exp_I_mul_eq hexp (by linarith [hφ.1, Real.pi_pos]) (by linarith [hφ.2])
    linarith [hφ.1]
  · rintro ⟨ρ₁, φ₁⟩ ⟨hρ₁, hφ₁⟩ ⟨ρ₂, φ₂⟩ ⟨hρ₂, hφ₂⟩ heq
    have hρ : ρ₁ = ρ₂ := by
      have := congrArg norm heq
      rwa [norm_spiralPolar r (le_of_lt hρ₁), norm_spiralPolar r (le_of_lt hρ₂)] at this
    subst hρ
    have hexp := mul_left_cancel₀ (ofReal_ne_zero.mpr (ne_of_gt hρ₁)) heq
    have := eq_of_exp_I_mul_eq hexp (by linarith [hφ₁.1, hφ₂.2]) (by linarith [hφ₁.2, hφ₂.1])
    exact Prod.ext rfl (by linarith)
  · intro x ⟨_, hx⟩
    rw [mem_spiralSlit_iff] at hx; push Not at hx
    obtain ⟨hx0, hnot⟩ := hx
    have hρ : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set θ₀ := spiralAngle r ‖x‖
    set δ := Complex.arg x - θ₀
    set m : ℤ := ⌊δ / (2 * Real.pi)⌋
    set φ : ℝ := δ - (m : ℝ) * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hφ_nonneg : 0 ≤ φ := by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (δ / (2 * Real.pi)))]
    have hφ_lt : φ < 2 * Real.pi := by
      linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (δ / (2 * Real.pi)))]
    have heq : spiralPolar r ‖x‖ φ = x := by
      rw [spiralPolar_def, show θ₀ + φ = Complex.arg x - (m : ℝ) * (2 * Real.pi) by
        dsimp only [φ, δ]; ring, ofReal_sub, mul_sub, Complex.exp_sub]
      have hper : Complex.exp (Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
        rw [Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
      rw [hper, div_one, mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I x
    have hφ_pos : 0 < φ := hφ_nonneg.lt_of_ne' fun h0 ↦ hnot ‖x‖ hρ <|
      heq.symm.trans (by rw [spiralPolar_def, h0, add_zero])
    exact ⟨(‖x‖, φ), ⟨hρ, hφ_pos, hφ_lt⟩, heq⟩

end OrderedModuli

/-! ### 2. Explicit holomorphic square root on the cut plane -/

section CutSqrt

/-- The Cauchy-type logarithmic potential `∫ t in 0..1, γ' t / (x - γ t)`. -/
def cutLog (γ γ' : ℝ → ℂ) (x : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, γ' t / (x - γ t)

theorem cutLog_def (γ γ' : ℝ → ℂ) (x : ℂ) :
    cutLog γ γ' x = ∫ t in (0 : ℝ)..1, γ' t / (x - γ t) := rfl

/-- Explicit cut-plane square root `(x - q) * exp ((1 / 2) * cutLog γ γ' x)` for a branch cut
joining `γ 0` to `q = γ 1`. -/
def cutSqrt (γ γ' : ℝ → ℂ) (q x : ℂ) : ℂ :=
  (x - q) * Complex.exp ((1 / 2 : ℂ) * cutLog γ γ' x)

theorem cutSqrt_def (γ γ' : ℝ → ℂ) (q x : ℂ) :
    cutSqrt γ γ' q x = (x - q) * Complex.exp ((1 / 2 : ℂ) * cutLog γ γ' x) := rfl

private lemma exists_dist_pos_of_notMem_image_Icc {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    {x : ℂ} (hx : x ∉ γ '' Icc 0 1) : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ ‖x - γ t‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isCompact_Icc.image_of_continuousOn hγ).isClosed.isOpen_compl x hx
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) ⟨t, ht, rfl⟩

/-- Differentiating `cutLog γ γ'` with respect to `x` off the curve `γ '' Icc 0 1` yields
`(x - γ 0)⁻¹ - (x - γ 1)⁻¹`. -/
theorem hasDerivAt_cutLog {γ γ' : ℝ → ℂ}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    {x : ℂ} (hx : x ∉ γ '' Icc 0 1) :
    HasDerivAt (cutLog γ γ') ((x - γ 0)⁻¹ - (x - γ 1)⁻¹) x := by
  have hγ_cont : ContinuousOn γ (Icc 0 1) := fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hdist⟩ := exists_dist_pos_of_notMem_image_Icc hγ_cont hx
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hγ').isBounded.subset_closedBall 0
  have hM_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ' t‖ ≤ max M 0 := fun t ht ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨t, ht, rfl⟩ : ‖γ' t‖ ≤ M).trans
      (le_max_left _ _)
  have hbound_rad : ∀ y ∈ Metric.ball x (δ / 2), ∀ t ∈ Icc (0 : ℝ) 1, δ / 2 ≤ ‖y - γ t‖ := by
    intro y hy t ht
    have h1 : ‖y - x‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h3 : ‖x - γ t‖ ≤ ‖y - x‖ + ‖y - γ t‖ := by
      calc ‖x - γ t‖ = ‖(x - y) + (y - γ t)‖ := by ring_nf
        _ ≤ ‖x - y‖ + ‖y - γ t‖ := norm_add_le _ _
        _ = ‖y - x‖ + ‖y - γ t‖ := by rw [norm_sub_rev]
    linarith [hdist t ht]
  have hderiv_param :
      HasDerivAt (cutLog γ γ') (∫ t in (0 : ℝ)..1, -(γ' t / (x - γ t) ^ 2)) x := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y t ↦ γ' t / (y - γ t)) (F' := fun y t ↦ -(γ' t / (y - γ t) ^ 2))
      (s := Metric.ball x (δ / 2)) (bound := fun _ ↦ max M 0 / (δ / 2) ^ 2)
      (Metric.ball_mem_nhds x (half_pos hδ)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [Metric.ball_mem_nhds x (half_pos hδ)] with y hy
      rw [Set.uIoc_of_le zero_le_one]
      exact ((hγ'.div (continuousOn_const.sub hγ_cont) fun t ht ↦
        norm_pos_iff.mp ((half_pos hδ).trans_le (hbound_rad y hy t ht))).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact (hγ'.div (continuousOn_const.sub hγ_cont) fun t ht ↦
        norm_pos_iff.mp (hδ.trans_le (hdist t ht))).intervalIntegrable_of_Icc zero_le_one
    · rw [Set.uIoc_of_le zero_le_one]
      exact (((hγ'.div ((continuousOn_const.sub hγ_cont).pow 2) fun t ht ↦
        pow_ne_zero 2 (norm_pos_iff.mp (hδ.trans_le (hdist t ht)))).neg).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun t ht y hy ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hnorm := hbound_rad y hy t (Ioc_subset_Icc_self ht)
      rw [norm_neg, norm_div, norm_pow]
      exact div_le_div₀ (le_max_right M 0) (hM_le t (Ioc_subset_Icc_self ht))
        (sq_pos_of_pos (half_pos hδ)) (by nlinarith [half_pos hδ])
    · refine Filter.Eventually.of_forall fun t ht y hy ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hne : y - γ t ≠ 0 :=
        norm_pos_iff.mp ((half_pos hδ).trans_le (hbound_rad y hy t (Ioc_subset_Icc_self ht)))
      have hsub : HasDerivAt (fun z : ℂ ↦ z - γ t) 1 y := (hasDerivAt_id y).sub_const (γ t)
      exact ((hasDerivAt_const y (γ' t)).fun_div hsub hne).congr_deriv (by ring)
  have hftc : (∫ t in (0 : ℝ)..1, -(γ' t / (x - γ t) ^ 2)) = (x - γ 0)⁻¹ - (x - γ 1)⁻¹ := by
    have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(x - γ s)⁻¹) (-(γ' t / (x - γ t) ^ 2)) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hne : x - γ t ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hdist t ht))
      simpa only [zero_sub, neg_neg, neg_div] using
        (((hasDerivAt_const t x).fun_sub (hγ t ht)).fun_inv hne).fun_neg
    have hint : IntervalIntegrable (fun t : ℝ ↦ -(γ' t / (x - γ t) ^ 2)) volume 0 1 :=
      (hγ'.div ((continuousOn_const.sub hγ_cont).pow 2) fun t ht ↦
        pow_ne_zero 2 (norm_pos_iff.mp (hδ.trans_le (hdist t ht)))).neg.intervalIntegrable_of_Icc
        zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hint]; ring
  rwa [hftc] at hderiv_param

/-- `cutSqrt γ γ' q` is complex-differentiable at every `x ∉ γ '' Icc 0 1`. -/
theorem differentiableAt_cutSqrt {γ γ' : ℝ → ℂ}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1)) (q : ℂ)
    {x : ℂ} (hx : x ∉ γ '' Icc 0 1) : DifferentiableAt ℂ (cutSqrt γ γ' q) x := by
  unfold cutSqrt
  exact (differentiableAt_id.sub_const q).mul
    (((hasDerivAt_cutLog hγ hγ' hx).differentiableAt.const_mul _).cexp)

/-- Derivative of `cutSqrt γ γ' (γ 1)` off `γ '' Icc 0 1`. -/
theorem hasDerivAt_cutSqrt {γ γ' : ℝ → ℂ}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    {x : ℂ} (hx : x ∉ γ '' Icc 0 1) :
    HasDerivAt (cutSqrt γ γ' (γ 1))
      ((1 / 2 : ℂ) * ((x - γ 0)⁻¹ + (x - γ 1)⁻¹) * cutSqrt γ γ' (γ 1) x) x := by
  have hx1 : x - γ 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hx ⟨1, ⟨zero_le_one, le_rfl⟩, h.symm⟩
  exact (((hasDerivAt_id x).sub_const (γ 1)).fun_mul
    (((hasDerivAt_cutLog hγ hγ' hx).const_mul (1 / 2 : ℂ)).cexp)).congr_deriv
    (by simp only [id_eq]; rw [cutSqrt_def]; field_simp [hx1]; ring)

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  rw [show ((1 : ℂ) / 2) = (2⁻¹ : ℂ) by norm_num]; exact Complex.cpow_ofNat_inv_pow z 2

private lemma one_sub_div_ne_zero_of_norm_lt {a b : ℂ} (h : ‖a‖ < ‖b‖) :
    1 - a / b ≠ 0 := fun h0 ↦ by
  have hb : b ≠ 0 := norm_pos_iff.mp ((norm_nonneg a).trans_lt h)
  have h1 : a / b = 1 := by linear_combination -h0
  linarith [congrArg norm ((div_eq_one_iff_eq hb).mp h1)]

private lemma cutLog_eq_log_div_of_norm_gt {γ γ' : ℝ → ℂ}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    {x : ℂ} (hx : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < ‖x‖) :
    cutLog γ γ' x = Complex.log (1 - γ 0 / x) - Complex.log (1 - γ 1 / x) := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hx 0 ⟨le_rfl, zero_le_one⟩))
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, 1 - γ t / x ∈ Complex.slitPlane := fun t ht ↦ by
    simpa [sub_eq_add_neg, neg_div] using
      TauCeti.one_add_div_mem_slitPlane (a := -γ t) (z := x) (by simpa using hx t ht)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -Complex.log (1 - γ s / x)) (γ' t / (x - γ t)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hsub := (hasDerivAt_const t (1 : ℂ)).fun_sub ((hγ t ht).div_const x)
    have hne : x - γ t ≠ 0 := fun h ↦ (hx t ht).ne' (congrArg norm (sub_eq_zero.mp h))
    exact (hsub.clog_real (hslit t ht)).fun_neg.congr_deriv (by field_simp [hx0, hne]; ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ γ' t / (x - γ t)) volume 0 1 :=
    (hγ'.div (continuousOn_const.sub fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt)
      fun t ht h ↦ (hx t ht).ne' (congrArg norm (sub_eq_zero.mp h))).intervalIntegrable_of_Icc
      zero_le_one
  rw [cutLog_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

private lemma cutLog_sub_zero_of_norm_lt {γ γ' : ℝ → ℂ}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    {R : ℝ} (hR : 0 < R) (hγR : ∀ t ∈ Icc (0 : ℝ) 1, R ≤ ‖γ t‖) {x : ℂ} (hx : ‖x‖ < R) :
    cutLog γ γ' x - cutLog γ γ' 0 = Complex.log (1 - x / γ 0) - Complex.log (1 - x / γ 1) := by
  let F : ℂ → ℂ := fun z ↦
    cutLog γ γ' z - (Complex.log (1 - z / γ 0) - Complex.log (1 - z / γ 1))
  have hnot : ∀ z ∈ Metric.ball (0 : ℂ) R, z ∉ γ '' Icc 0 1 := by
    rintro z hz ⟨t, ht, rfl⟩; rw [mem_ball_zero_iff] at hz; linarith [hγR t ht]
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) R, HasDerivAt F 0 z := fun z hz ↦ by
    have hz_norm : ‖z‖ < R := mem_ball_zero_iff.mp hz
    have hlog_d : ∀ (q : ℂ), R ≤ ‖q‖ →
        HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w / q)) ((z - q)⁻¹) z := fun q hq ↦ by
      have hq_ne : q ≠ 0 := norm_pos_iff.mp (hR.trans_le hq)
      have hslit : 1 - z / q ∈ Complex.slitPlane := by
        simpa [sub_eq_add_neg, neg_div] using
          TauCeti.one_add_div_mem_slitPlane (a := -z) (z := q) (by simpa using hz_norm.trans_le hq)
      have hne : z - q ≠ 0 := fun h ↦ by linarith [congrArg norm (sub_eq_zero.mp h)]
      have hne' : q - z ≠ 0 := fun h ↦ hne (by linear_combination -h)
      exact (((hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).div_const q)).clog
        hslit).congr_deriv (by simp only [id_eq]; field_simp [hq_ne, hne, hne']; ring)
    exact ((hasDerivAt_cutLog hγ hγ' (hnot z hz)).fun_sub
      ((hlog_d (γ 0) (hγR 0 ⟨le_rfl, zero_le_one⟩)).fun_sub
        (hlog_d (γ 1) (hγR 1 ⟨zero_le_one, le_rfl⟩)))).congr_deriv (by ring)
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected
    (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hderiv z hz).deriv) (mem_ball_zero_iff.mpr hx) (Metric.mem_ball_self hR)
  simp only [F, zero_div, sub_zero, Complex.log_one] at hconst; linear_combination hconst

/-- Outer expansion of `cutSqrt` along `spiralSeg r k` for `‖r k.succ‖ < ‖x‖`. -/
theorem cutSqrt_eq_outer {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (k : Fin (2 * g)) {x : ℂ} (hx : ‖r k.succ‖ < ‖x‖) :
    cutSqrt (spiralSeg r k) (spiralSegDeriv r k) (r k.succ) x =
      x * (1 - r k.castSucc / x) ^ ((1 : ℂ) / 2) * (1 - r k.succ / x) ^ ((1 : ℂ) / 2) := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hx)
  have hord : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1, ‖spiralSeg r k t‖ < ‖x‖ := fun t ht ↦ by
    rw [norm_spiralSeg_eq r k ht]; nlinarith [ht.1, ht.2]
  have hlog := cutLog_eq_log_div_of_norm_gt
    (fun t _ ↦ hasDerivAt_spiralSeg r k t) (continuous_spiralSegDeriv r k).continuousOn hlt
  rw [spiralSeg_zero, spiralSeg_one] at hlog
  have hne0 := one_sub_div_ne_zero_of_norm_lt (hord.trans hx)
  have hne1 := one_sub_div_ne_zero_of_norm_lt hx
  set s0 := (1 - r k.castSucc / x) ^ ((1 : ℂ) / 2)
  set s1 := (1 - r k.succ / x) ^ ((1 : ℂ) / 2)
  have hsq1 : s1 * s1 = 1 - r k.succ / x := by rw [← sq]; exact cpow_half_sq _
  have hs1_ne : s1 ≠ 0 := fun h ↦ by rw [h, mul_zero] at hsq1; exact hne1 hsq1.symm
  have hp0 : Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - r k.castSucc / x)) = s0 := by
    rw [mul_comm, ← Complex.cpow_def_of_ne_zero hne0]
  have hp1 : Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - r k.succ / x)) = s1 := by
    rw [mul_comm, ← Complex.cpow_def_of_ne_zero hne1]
  have hxsub : x - r k.succ = x * (s1 * s1) := by rw [hsq1]; field_simp [hx0]
  rw [cutSqrt_def, hlog, mul_sub, Complex.exp_sub, hp0, hp1, hxsub]
  field_simp [hs1_ne]

/-- Inner expansion of `cutSqrt` along `spiralSeg r k` for `0 < ‖r k.castSucc‖` and
`‖x‖ < ‖r k.castSucc‖`. -/
theorem cutSqrt_eq_inner {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (k : Fin (2 * g)) (hk0 : 0 < ‖r k.castSucc‖) {x : ℂ} (hx : ‖x‖ < ‖r k.castSucc‖) :
    cutSqrt (spiralSeg r k) (spiralSegDeriv r k) (r k.succ) x =
      cutSqrt (spiralSeg r k) (spiralSegDeriv r k) (r k.succ) 0 *
        (1 - x / r k.castSucc) ^ ((1 : ℂ) / 2) * (1 - x / r k.succ) ^ ((1 : ℂ) / 2) := by
  have hord : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ
  have hlog := cutLog_sub_zero_of_norm_lt
    (fun t _ ↦ hasDerivAt_spiralSeg r k t) (continuous_spiralSegDeriv r k).continuousOn hk0
    (fun t ht ↦ by rw [norm_spiralSeg_eq r k ht]; nlinarith [ht.1, ht.2]) hx
  rw [spiralSeg_zero, spiralSeg_one] at hlog
  have hrc1 : r k.succ ≠ 0 := norm_pos_iff.mp (hk0.trans hord)
  have hne0 := one_sub_div_ne_zero_of_norm_lt hx
  have hne1 := one_sub_div_ne_zero_of_norm_lt (hx.trans hord)
  set s0 := (1 - x / r k.castSucc) ^ ((1 : ℂ) / 2)
  set s1 := (1 - x / r k.succ) ^ ((1 : ℂ) / 2)
  have hsq1 : s1 * s1 = 1 - x / r k.succ := by rw [← sq]; exact cpow_half_sq _
  have hs1_ne : s1 ≠ 0 := fun h ↦ by rw [h, mul_zero] at hsq1; exact hne1 hsq1.symm
  have hp0 : Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - x / r k.castSucc)) = s0 := by
    rw [mul_comm, ← Complex.cpow_def_of_ne_zero hne0]
  have hp1 : Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - x / r k.succ)) = s1 := by
    rw [mul_comm, ← Complex.cpow_def_of_ne_zero hne1]
  have hexp :
      Complex.exp ((1 / 2 : ℂ) * cutLog (spiralSeg r k) (spiralSegDeriv r k) x) =
        Complex.exp ((1 / 2 : ℂ) * cutLog (spiralSeg r k) (spiralSegDeriv r k) 0) * (s0 / s1) := by
    have hsum : cutLog (spiralSeg r k) (spiralSegDeriv r k) x =
        cutLog (spiralSeg r k) (spiralSegDeriv r k) 0 +
          (Complex.log (1 - x / r k.castSucc) - Complex.log (1 - x / r k.succ)) := by
      linear_combination hlog
    rw [hsum, mul_add, Complex.exp_add, mul_sub, Complex.exp_sub, hp0, hp1]
  have hxsub : x - r k.succ = (0 - r k.succ) * (s1 * s1) := by
    rw [hsq1]; field_simp [hrc1]; ring
  rw [cutSqrt_def, cutSqrt_def, hexp, hxsub]
  field_simp [hs1_ne]

private lemma isConnected_compl_spiralSeg {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) (k : Fin (2 * g)) : IsConnected (spiralSeg r k '' Icc 0 1)ᶜ := by
  set R := ‖r k.succ‖ + 1
  have hR_pos : 0 < R := by positivity
  have hz0 : (R : ℂ) ∈ (spiralSeg r k '' Icc 0 1)ᶜ := by
    rintro ⟨t, ht, heq⟩; have hnorm := congrArg norm heq
    rw [norm_spiralSeg_eq r k ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos] at hnorm
    have hord : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ; nlinarith [ht.1, ht.2]
  refine ⟨⟨(R : ℂ), hz0⟩, ?_⟩
  have hpre : IsPreconnected (Set.univ \ spiralSlit r) := by
    rw [← (bijOn_spiralPolar r).image_eq]
    exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image _
      (continuous_spiralPolar r).continuousOn
  refine hpre.subset_closure (fun _ hz hmem ↦ hz.2 (spiralSeg_subset_spiralSlit hr k hmem)) ?_
  intro z _; rw [Metric.mem_closure_iff]; intro ε hε
  by_cases hz0' : z = 0
  · refine ⟨spiralPolar r (ε / 2) Real.pi, (bijOn_spiralPolar r).mapsTo
      (show (ε / 2, Real.pi) ∈ Ioi 0 ×ˢ Ioo 0 (2 * Real.pi) from
        ⟨half_pos hε, Real.pi_pos, by linarith [Real.pi_pos]⟩), ?_⟩
    rw [hz0', dist_zero_left, norm_spiralPolar r (half_pos hε).le]; linarith
  · have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz0'
    set δ := min (Real.pi / 2) (ε / (4 * ‖z‖))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hdist_rot : ∀ s : ℝ, |s| ≤ δ →
        dist z ((‖z‖ : ℂ) * Complex.exp (Complex.I * ((Complex.arg z + s : ℝ) : ℂ))) < ε := by
      intro s hs; rw [dist_eq_norm]
      have hz_eq : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
        rw [mul_comm Complex.I]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
      have hdiff : z - (‖z‖ : ℂ) * Complex.exp (Complex.I * ((Complex.arg z + s : ℝ) : ℂ)) =
          -((‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) *
            (Complex.exp (Complex.I * (s : ℂ)) - 1)) := by
        calc z - (‖z‖ : ℂ) * Complex.exp (Complex.I * ((Complex.arg z + s : ℝ) : ℂ))
            = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) -
              (‖z‖ : ℂ) * (Complex.exp (Complex.I * (Complex.arg z : ℂ)) *
                Complex.exp (Complex.I * (s : ℂ))) := by
              rw [← hz_eq, ofReal_add, mul_add, Complex.exp_add]
          _ = -((‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) *
                (Complex.exp (Complex.I * (s : ℂ)) - 1)) := by ring
      have hsin : ‖Complex.exp (Complex.I * (s : ℂ)) - 1‖ ≤ |s| := by
        rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
        have h1 : |Real.sin (s / 2)| ≤ |s / 2| := by
          simpa [Real.sin_zero, sub_zero] using Real.abs_sin_sub_sin_le (s / 2) 0
        rw [abs_div, abs_two] at h1; linarith
      rw [hdiff, norm_neg, norm_mul, norm_ofReal_mul_exp_I hρ]
      calc ‖z‖ * ‖Complex.exp (Complex.I * (s : ℂ)) - 1‖ ≤ ‖z‖ * |s| :=
            mul_le_mul_of_nonneg_left hsin hρ.le
        _ ≤ ‖z‖ * δ := mul_le_mul_of_nonneg_left hs hρ.le
        _ ≤ ‖z‖ * (ε / (4 * ‖z‖)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hρ.le
        _ = ε / 4 := by field_simp [hρ.ne']
        _ < ε := by linarith
    set w₁ := (‖z‖ : ℂ) * Complex.exp (Complex.I * ((Complex.arg z + δ : ℝ) : ℂ))
    set w₂ := (‖z‖ : ℂ) * Complex.exp (Complex.I * ((Complex.arg z + (-δ) : ℝ) : ℂ))
    by_cases hw₁ : w₁ ∈ Set.univ \ spiralSlit r
    · exact ⟨w₁, hw₁, hdist_rot δ (by rw [abs_of_pos hδ_pos])⟩
    · refine ⟨w₂, ⟨mem_univ _, ?_⟩, hdist_rot (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])⟩
      rw [mem_spiralSlit_iff]; push Not
      refine ⟨mul_ne_zero (ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _),
        fun ρ' hρ' heq₂ ↦ ?_⟩
      have hnorm' : ‖z‖ = ρ' := by
        have := congrArg norm heq₂
        rwa [norm_ofReal_mul_exp_I hρ, norm_ofReal_mul_exp_I hρ'] at this
      subst hnorm'
      have hw₁_slit : w₁ ∈ spiralSlit r := by by_contra hnot; exact hw₁ ⟨mem_univ _, hnot⟩
      rw [mem_spiralSlit_iff] at hw₁_slit
      rcases hw₁_slit with hw0 | ⟨ρ'', hρ'', heq₁⟩
      · exact mul_ne_zero (ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _) hw0
      · have hnorm'' : ‖z‖ = ρ'' := by
          have := congrArg norm heq₁
          rwa [norm_ofReal_mul_exp_I hρ, norm_ofReal_mul_exp_I hρ''] at this
        subst hnorm''
        have he12 : Complex.exp (Complex.I * ((Complex.arg z + δ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((Complex.arg z + (-δ) : ℝ) : ℂ)) :=
          (mul_left_cancel₀ (ofReal_ne_zero.mpr hρ.ne') heq₁).trans
            (mul_left_cancel₀ (ofReal_ne_zero.mpr hρ.ne') heq₂).symm
        have hδle : δ ≤ Real.pi / 2 := min_le_left _ _
        linarith [eq_of_exp_I_mul_eq he12 (by linarith [Real.pi_pos]) (by linarith)]

/-- Squaring identity for `cutSqrt` along `spiralSeg r k`: for every
`x ∉ spiralSeg r k '' Icc 0 1`,
`(cutSqrt (spiralSeg r k) (spiralSegDeriv r k) (r k.succ) x)^2 =
(x - r k.castSucc) * (x - r k.succ)`. -/
theorem cutSqrt_sq_of_notMem_spiralSeg {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (k : Fin (2 * g)) {x : ℂ} (hx : x ∉ spiralSeg r k '' Icc 0 1) :
    (cutSqrt (spiralSeg r k) (spiralSegDeriv r k) (r k.succ) x) ^ 2 =
      (x - r k.castSucc) * (x - r k.succ) := by
  let U := (spiralSeg r k '' Icc 0 1)ᶜ
  have hU_open : IsOpen U := (isCompact_Icc.image (continuous_spiralSeg r k)).isClosed.isOpen_compl
  have hU_conn : IsPreconnected U := (isConnected_compl_spiralSeg hr k).isPreconnected
  let G : ℂ → ℂ := fun z ↦
    (cutSqrt (spiralSeg r k) (spiralSegDeriv r k) (r k.succ) z) ^ 2 /
      ((z - r k.castSucc) * (z - r k.succ))
  have hne_prod : ∀ z ∈ U, (z - r k.castSucc) * (z - r k.succ) ≠ 0 := fun z hz hprod ↦ by
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact hz ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [spiralSeg_zero]; exact (sub_eq_zero.mp h0).symm⟩
    · exact hz ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [spiralSeg_one]; exact (sub_eq_zero.mp h1).symm⟩
  have hderiv : ∀ z ∈ U, HasDerivAt G 0 z := fun z hz ↦ by
    have hlog := hasDerivAt_cutLog (fun t _ ↦ hasDerivAt_spiralSeg r k t)
      (continuous_spiralSegDeriv r k).continuousOn hz
    rw [spiralSeg_zero, spiralSeg_one] at hlog
    have hG_eq : G = fun w ↦
        (w - r k.succ) * Complex.exp (cutLog (spiralSeg r k) (spiralSegDeriv r k) w) /
          (w - r k.castSucc) := by
      funext w; dsimp only [G]
      rw [cutSqrt_def, mul_pow, ← exp_natCast_mul,
        show (2 : ℕ) * ((1 / 2 : ℂ) * cutLog (spiralSeg r k) (spiralSegDeriv r k) w) =
          cutLog (spiralSeg r k) (spiralSegDeriv r k) w by push_cast; ring]
      by_cases hw1 : w - r k.succ = 0
      · simp [hw1]
      · field_simp [hw1]
    have hne0 := left_ne_zero_of_mul (hne_prod z hz)
    have hne1 := right_ne_zero_of_mul (hne_prod z hz)
    rw [hG_eq]
    exact ((((hasDerivAt_id z).sub_const (r k.succ)).fun_mul hlog.cexp).fun_div
      ((hasDerivAt_id z).sub_const (r k.castSucc)) hne0).congr_deriv
      (by simp only [id_eq]; field_simp [hne0, hne1]; ring)
  set R := ‖r k.succ‖ + 1
  have hR_pos : 0 < R := by positivity
  have hR_gt : ‖r k.succ‖ < ‖(R : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]; linarith
  have hz0_mem : (R : ℂ) ∈ U := by
    rintro ⟨t, ht, heq⟩; have hnorm := congrArg norm heq
    rw [norm_spiralSeg_eq r k ht] at hnorm
    have hord : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ
    nlinarith [ht.1, ht.2, hR_gt]
  have hGz0 : G (R : ℂ) = 1 := by
    dsimp only [G]; rw [cutSqrt_eq_outer hr k hR_gt]
    have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR_pos.ne'
    have hnum : ((R : ℂ) * (1 - r k.castSucc / (R : ℂ)) ^ ((1 : ℂ) / 2) *
        (1 - r k.succ / (R : ℂ)) ^ ((1 : ℂ) / 2)) ^ 2 =
        ((R : ℂ) - r k.castSucc) * ((R : ℂ) - r k.succ) := by
      calc ((R : ℂ) * (1 - r k.castSucc / (R : ℂ)) ^ ((1 : ℂ) / 2) *
              (1 - r k.succ / (R : ℂ)) ^ ((1 : ℂ) / 2)) ^ 2
          = (R : ℂ) ^ 2 * ((1 - r k.castSucc / (R : ℂ)) ^ ((1 : ℂ) / 2)) ^ 2 *
              ((1 - r k.succ / (R : ℂ)) ^ ((1 : ℂ) / 2)) ^ 2 := by ring
        _ = (R : ℂ) ^ 2 * (1 - r k.castSucc / (R : ℂ)) * (1 - r k.succ / (R : ℂ)) := by
            rw [cpow_half_sq, cpow_half_sq]
        _ = ((R : ℂ) - r k.castSucc) * ((R : ℂ) - r k.succ) := by field_simp [hR0]
    rw [hnum, div_self (hne_prod (R : ℂ) hz0_mem)]
  have hGx := hU_open.is_const_of_deriv_eq_zero hU_conn
    (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hderiv z hz).deriv) hx hz0_mem
  rw [hGz0] at hGx; exact (div_eq_one_iff_eq (hne_prod x hx)).mp hGx

/-- `cutSqrt` along `spiralSeg r k` is nonzero off `spiralSeg r k '' Icc 0 1`. -/
theorem cutSqrt_ne_zero_of_notMem_spiralSeg {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) (k : Fin (2 * g)) {x : ℂ} (hx : x ∉ spiralSeg r k '' Icc 0 1) :
    cutSqrt (spiralSeg r k) (spiralSegDeriv r k) (r k.succ) x ≠ 0 := fun h0 ↦ by
  have hsq := cutSqrt_sq_of_notMem_spiralSeg hr k hx; rw [h0, zero_pow two_ne_zero] at hsq
  rcases mul_eq_zero.mp hsq.symm with h1 | h2
  · exact hx ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [spiralSeg_zero]; exact (sub_eq_zero.mp h1).symm⟩
  · exact hx ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [spiralSeg_one]; exact (sub_eq_zero.mp h2).symm⟩

/-- Branch of `√(x - rLast)` with branch cut along `{rLast + t * exp (I * α) | t ≥ 0}`. -/
def raySqrt (rLast : ℂ) (α : ℝ) (x : ℂ) : ℂ :=
  Complex.exp (Complex.I * (((α + Real.pi) / 2 : ℝ) : ℂ)) *
    ((x - rLast) * Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ))) ^ ((1 : ℂ) / 2)

theorem raySqrt_def (rLast : ℂ) (α : ℝ) (x : ℂ) :
    raySqrt rLast α x = Complex.exp (Complex.I * (((α + Real.pi) / 2 : ℝ) : ℂ)) *
      ((x - rLast) * Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ))) ^ ((1 : ℂ) / 2) := rfl

/-- `(x - rLast) * exp (-I * (α + π))` lies in `Complex.slitPlane` off the branch ray. -/
lemma raySqrt_arg_mem_slitPlane {rLast : ℂ} {α : ℝ} {x : ℂ}
    (hx : ∀ t : ℝ, 0 ≤ t → x ≠ rLast + (t : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    (x - rLast) * Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_contra hnot; push Not at hnot
  obtain ⟨hre, him⟩ := hnot
  set w := (x - rLast) * Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ))
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
  apply hx (-w.re) (neg_nonneg.mpr hre)
  have h1 : x - rLast = w * Complex.exp (Complex.I * ((α + Real.pi : ℝ) : ℂ)) := by
    dsimp only [w]
    rw [mul_assoc, ← Complex.exp_add,
      show -Complex.I * ((α + Real.pi : ℝ) : ℂ) + Complex.I * ((α + Real.pi : ℝ) : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one]
  have h2 : Complex.exp (Complex.I * ((α + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (α : ℂ)) := by
    rw [ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]; ring
  rw [h2, hw_eq] at h1; push_cast; linear_combination h1

/-- `raySqrt rLast α` is complex-differentiable off `{rLast + t * exp (I * α) | t ≥ 0}`. -/
theorem differentiableAt_raySqrt {rLast : ℂ} {α : ℝ} {x : ℂ}
    (hx : ∀ t : ℝ, 0 ≤ t → x ≠ rLast + (t : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    DifferentiableAt ℂ (raySqrt rLast α) x := by
  unfold raySqrt
  have hlin := ((hasDerivAt_id x).sub_const rLast).mul_const
    (Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ)))
  exact ((hlin.cpow_const (raySqrt_arg_mem_slitPlane hx)).differentiableAt).const_mul _

/-- Squaring identity: `(raySqrt rLast α x) ^ 2 = x - rLast` for all `x : ℂ`. -/
theorem raySqrt_sq (rLast : ℂ) (α : ℝ) (x : ℂ) : (raySqrt rLast α x) ^ 2 = x - rLast := by
  rw [raySqrt_def, mul_pow, ← exp_natCast_mul, cpow_half_sq,
    mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add,
    show -Complex.I * ((α + Real.pi : ℝ) : ℂ) +
      (2 : ℕ) * (Complex.I * (((α + Real.pi) / 2 : ℝ) : ℂ)) = 0 by push_cast; ring,
    Complex.exp_zero, mul_one]

/-- Derivative of `raySqrt rLast α` off the branch ray. -/
theorem hasDerivAt_raySqrt {rLast : ℂ} {α : ℝ} {x : ℂ}
    (hx : ∀ t : ℝ, 0 ≤ t → x ≠ rLast + (t : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    HasDerivAt (raySqrt rLast α) ((1 / 2 : ℂ) * (x - rLast)⁻¹ * raySqrt rLast α x) x := by
  have hd := differentiableAt_raySqrt hx
  have hsq : HasDerivAt (fun z ↦ (raySqrt rLast α z) ^ 2) 1 x := by
    rw [show (fun z ↦ (raySqrt rLast α z) ^ 2) = fun z ↦ z - rLast from funext (raySqrt_sq rLast α)]
    exact (hasDerivAt_id x).sub_const rLast
  have heq_d := ((hd.hasDerivAt).pow 2).unique hsq
  have hne : x - rLast ≠ 0 := sub_ne_zero.mpr (by simpa using hx 0 le_rfl)
  have hr_ne : raySqrt rLast α x ≠ 0 := fun h0 ↦ by
    have := raySqrt_sq rLast α x; rw [h0, zero_pow two_ne_zero] at this; exact hne this.symm
  have hderiv_val : deriv (raySqrt rLast α) x =
      (1 / 2 : ℂ) * (x - rLast)⁻¹ * raySqrt rLast α x := by
    have hsq_val : raySqrt rLast α x * raySqrt rLast α x = x - rLast := by
      simpa [sq] using raySqrt_sq rLast α x
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at heq_d
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hr_ne)
    calc (2 : ℂ) * raySqrt rLast α x * deriv (raySqrt rLast α) x = 1 := heq_d
      _ = (2 : ℂ) * raySqrt rLast α x * ((1 / 2 : ℂ) * (x - rLast)⁻¹ * raySqrt rLast α x) := by
        field_simp [hne]; linear_combination -hsq_val
  rw [← hderiv_val]; exact hd.hasDerivAt

/-- Inner expansion of `raySqrt rLast α` on `‖x‖ < ‖rLast‖` when `rLast ≠ 0` and
`rLast = ‖rLast‖ * exp (I * α)`: `raySqrt rLast α x = raySqrt rLast α 0 * (1 - x / rLast)^(1/2)`. -/
theorem raySqrt_eq_inner {rLast : ℂ} {α : ℝ} (hrLast : rLast ≠ 0)
    (hpolar : rLast = (‖rLast‖ : ℂ) * Complex.exp (Complex.I * (α : ℂ)))
    {x : ℂ} (hx : ‖x‖ < ‖rLast‖) :
    raySqrt rLast α x = raySqrt rLast α 0 * (1 - x / rLast) ^ ((1 : ℂ) / 2) := by
  have hnorm_pos : 0 < ‖rLast‖ := norm_pos_iff.mpr hrLast
  have hfactor : ∀ z : ℂ, (z - rLast) * Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ)) =
      (‖rLast‖ : ℂ) * (1 - z / rLast) := fun z ↦ by
    have hexp_neg : Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ)) =
        -Complex.exp (-Complex.I * (α : ℂ)) := by
      rw [ofReal_add, mul_add, Complex.exp_add,
        show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]; ring
    have hinv : rLast * Complex.exp (-Complex.I * (α : ℂ)) = (‖rLast‖ : ℂ) := by
      conv_lhs => rw [hpolar]
      rw [mul_assoc, ← Complex.exp_add,
        show Complex.I * (α : ℂ) + -Complex.I * (α : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
    rw [hexp_neg]
    calc (z - rLast) * -Complex.exp (-Complex.I * (α : ℂ))
        = (rLast * Complex.exp (-Complex.I * (α : ℂ))) * (1 - z / rLast) := by
          field_simp [hrLast]; ring
      _ = (‖rLast‖ : ℂ) * (1 - z / rLast) := by rw [hinv]
  have hne := one_sub_div_ne_zero_of_norm_lt hx
  have hmul_cpow : ((‖rLast‖ : ℂ) * (1 - x / rLast)) ^ ((1 : ℂ) / 2) =
      (‖rLast‖ : ℂ) ^ ((1 : ℂ) / 2) * (1 - x / rLast) ^ ((1 : ℂ) / 2) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hnorm_pos.ne') hne),
      Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hnorm_pos.ne'),
      Complex.cpow_def_of_ne_zero hne, ← Complex.exp_add, ← add_mul, mul_comm (‖rLast‖ : ℂ),
      Complex.log_mul_ofReal ‖rLast‖ hnorm_pos (1 - x / rLast) hne,
      Complex.ofReal_log hnorm_pos.le, add_comm]
  rw [raySqrt_def, raySqrt_def, hfactor x, hfactor 0, zero_div, sub_zero, mul_one, hmul_cpow,
    mul_assoc]

/-- The union of branch cuts for `spiralSqrt`: the `g` even spiral segments `[r_{2m}, r_{2m+1}]`
together with the outer ray from `r_{2g}` to `∞`. -/
def spiralBranchCuts {g : ℕ} (r : Fin (2 * g + 1) → ℂ) : Set ℂ :=
  (⋃ m : Fin g, spiralSeg r ⟨2 * m.val, by omega⟩ '' Icc 0 1) ∪ (spiralRay r '' Ici 0)

theorem spiralBranchCuts_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) :
    spiralBranchCuts r =
      (⋃ m : Fin g, spiralSeg r ⟨2 * m.val, by omega⟩ '' Icc 0 1) ∪ (spiralRay r '' Ici 0) := rfl

/-- `spiralBranchCuts r` is contained in `spiralSlit r`. -/
theorem spiralBranchCuts_subset_spiralSlit {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) : spiralBranchCuts r ⊆ spiralSlit r :=
  Set.union_subset (Set.iUnion_subset fun _ ↦ spiralSeg_subset_spiralSlit hr _)
    (spiralRay_subset_spiralSlit hr)

/-- The explicit holomorphic square root of `c * ∏ k, (x - r k)` on `ℂ \ spiralBranchCuts r`. -/
def spiralSqrt {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) : ℂ :=
  c ^ ((1 : ℂ) / 2) *
    raySqrt (r (Fin.last (2 * g))) (spiralArg r (Fin.last (2 * g))) x *
    ∏ m : Fin g, cutSqrt (spiralSeg r ⟨2 * m.val, by omega⟩)
      (spiralSegDeriv r ⟨2 * m.val, by omega⟩) (r ⟨2 * m.val + 1, by omega⟩) x

theorem spiralSqrt_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    spiralSqrt c r x = c ^ ((1 : ℂ) / 2) *
      raySqrt (r (Fin.last (2 * g))) (spiralArg r (Fin.last (2 * g))) x *
      ∏ m : Fin g, cutSqrt (spiralSeg r ⟨2 * m.val, by omega⟩)
        (spiralSegDeriv r ⟨2 * m.val, by omega⟩) (r ⟨2 * m.val + 1, by omega⟩) x := rfl

private lemma spiralRay_eq_add {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (t : ℝ) :
    spiralRay r t = r (Fin.last (2 * g)) +
      (t : ℂ) * Complex.exp (Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ)) := by
  rw [spiralRay_def, ofReal_add, add_mul, ← eq_norm_mul_exp_spiralArg]

/-- `spiralSqrt c r` is complex-differentiable at every point `x ∉ spiralBranchCuts r`. -/
theorem differentiableAt_spiralSqrt {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ)
    {x : ℂ} (hx : x ∉ spiralBranchCuts r) : DifferentiableAt ℂ (spiralSqrt c r) x := by
  rw [spiralBranchCuts_def, Set.mem_union, not_or] at hx
  obtain ⟨hx_seg, hx_ray⟩ := hx
  rw [Set.mem_iUnion, not_exists] at hx_seg
  unfold spiralSqrt
  have hray : DifferentiableAt ℂ
      (raySqrt (r (Fin.last (2 * g))) (spiralArg r (Fin.last (2 * g)))) x :=
    differentiableAt_raySqrt fun t ht heq ↦
      hx_ray ⟨t, ht, by rw [spiralRay_eq_add]; exact heq.symm⟩
  have hprod : DifferentiableAt ℂ (fun z ↦ ∏ m : Fin g,
      cutSqrt (spiralSeg r ⟨2 * m.val, by omega⟩)
        (spiralSegDeriv r ⟨2 * m.val, by omega⟩) (r ⟨2 * m.val + 1, by omega⟩) z) x :=
    DifferentiableAt.fun_finsetProd fun m _ ↦
      differentiableAt_cutSqrt (fun t _ ↦ hasDerivAt_spiralSeg r _ t)
        (continuous_spiralSegDeriv r _).continuousOn _ (hx_seg m)
  exact ((differentiableAt_const _).mul hray).mul hprod

private lemma prod_fin_two_mul_add_one {g : ℕ} (f : Fin (2 * g + 1) → ℂ) :
    ∏ k : Fin (2 * g + 1), f k = f (Fin.last (2 * g)) *
      ∏ m : Fin g, (f ⟨2 * m.val, by omega⟩ * f ⟨2 * m.val + 1, by omega⟩) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h1 := Fin.prod_univ_castSucc (n := 2 * (g + 1)) f
    have h2 := Fin.prod_univ_castSucc (n := 2 * g + 1)
      (fun k : Fin (2 * g + 2) ↦ f ⟨k.val, by omega⟩)
    have hstep := ih (fun k : Fin (2 * g + 1) ↦ f ⟨k.val, by omega⟩)
    have hsplit : ∏ k : Fin (2 * (g + 1) + 1), f k =
        (∏ k : Fin (2 * g + 1), f ⟨k.val, by omega⟩) *
          f ⟨2 * g + 1, by omega⟩ * f (Fin.last (2 * (g + 1))) := by rw [h1]; congr 1
    rw [hsplit, hstep, Fin.prod_univ_castSucc]
    have hlast_g : (Fin.last g : Fin (g + 1)).val = g := rfl
    have hlast_2g : (Fin.last (2 * g) : Fin (2 * g + 1)).val = 2 * g := rfl
    simp only [Fin.val_castSucc, hlast_g, hlast_2g]; ring

/-- Squaring identity: for `IsOrderedModuli r` and `x ∉ spiralBranchCuts r`,
`(spiralSqrt c r x) ^ 2 = c * ∏ k : Fin (2 * g + 1), (x - r k)`. -/
theorem spiralSqrt_sq {g : ℕ} (c : ℂ) {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {x : ℂ} (hx : x ∉ spiralBranchCuts r) :
    (spiralSqrt c r x) ^ 2 = c * ∏ k : Fin (2 * g + 1), (x - r k) := by
  rw [spiralBranchCuts_def, Set.mem_union, not_or] at hx
  obtain ⟨hx_seg, _⟩ := hx; rw [Set.mem_iUnion, not_exists] at hx_seg
  rw [spiralSqrt_def, mul_pow, mul_pow, cpow_half_sq, raySqrt_sq, ← Finset.prod_pow]
  have hprod : ∏ m : Fin g,
      (cutSqrt (spiralSeg r ⟨2 * m.val, by omega⟩)
        (spiralSegDeriv r ⟨2 * m.val, by omega⟩) (r ⟨2 * m.val + 1, by omega⟩) x) ^ 2 =
      ∏ m : Fin g, ((x - r ⟨2 * m.val, by omega⟩) * (x - r ⟨2 * m.val + 1, by omega⟩)) :=
    Finset.prod_congr rfl fun m _ ↦
      cutSqrt_sq_of_notMem_spiralSeg hr ⟨2 * m.val, by omega⟩ (hx_seg m)
  rw [hprod, prod_fin_two_mul_add_one (fun k ↦ x - r k), mul_assoc]

/-- Nonvanishing of `spiralSqrt c r x` for `c ≠ 0` and `x ∉ spiralBranchCuts r`. -/
theorem spiralSqrt_ne_zero {g : ℕ} {c : ℂ} (hc : c ≠ 0) {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {x : ℂ} (hx : x ∉ spiralBranchCuts r) : spiralSqrt c r x ≠ 0 := by
  intro h0; have hsq := spiralSqrt_sq c hr hx; rw [h0, zero_pow two_ne_zero] at hsq
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hsq.symm).resolve_left hc)
  have hxk : x = r k := sub_eq_zero.mp hk; apply hx; rw [spiralBranchCuts_def]
  by_cases hlast : k = Fin.last (2 * g)
  · exact Or.inr ⟨0, le_rfl, by rw [spiralRay_zero, ← hlast, hxk]⟩
  · left; rw [Set.mem_iUnion]
    have hlt : k.val < 2 * g := by
      have hk' := k.isLt; have hne : k.val ≠ 2 * g := fun h ↦ hlast (Fin.ext h); omega
    refine ⟨⟨k.val / 2, by omega⟩, ?_⟩
    by_cases heven : k.val % 2 = 0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
        rw [spiralSeg_zero, hxk]; congr 1; ext; simp only [Fin.val_castSucc]; omega⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by
        rw [spiralSeg_one, hxk]; congr 1; ext; simp only [Fin.val_succ]; omega⟩

/-- Logarithmic derivative of `spiralSqrt c r` at `x ∉ spiralBranchCuts r`:
`HasDerivAt (spiralSqrt c r) (((1 / 2) * ∑ k, (x - r k)⁻¹) * spiralSqrt c r x) x`. -/
theorem hasDerivAt_spiralSqrt {g : ℕ} (c : ℂ) {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {x : ℂ} (hx : x ∉ spiralBranchCuts r) :
    HasDerivAt (spiralSqrt c r)
      (((1 / 2 : ℂ) * ∑ k : Fin (2 * g + 1), (x - r k)⁻¹) * spiralSqrt c r x) x := by
  by_cases hc : c = 0
  · subst hc
    have hzero : spiralSqrt 0 r = fun _ ↦ 0 := funext fun _ ↦ by simp [spiralSqrt_def]
    rw [hzero]
    simpa using hasDerivAt_const x (0 : ℂ)
  · have hd := differentiableAt_spiralSqrt c r hx
    have hne := spiralSqrt_ne_zero hc hr hx
    have hopen : IsOpen (spiralBranchCuts r)ᶜ := by
      rw [spiralBranchCuts_def, Set.compl_union]
      refine IsOpen.inter (by rw [Set.compl_iUnion]; exact isOpen_iInter_of_finite fun _ ↦
          (isCompact_Icc.image (continuous_spiralSeg r _)).isClosed.isOpen_compl) ?_
      let rot : ℂ → ℂ := fun z ↦ (z - r (Fin.last (2 * g))) *
        Complex.exp (-Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ))
      have hrot_cont : Continuous rot := (continuous_id.sub continuous_const).mul continuous_const
      have heq : spiralRay r '' Ici 0 = {z : ℂ | (rot z).im = 0 ∧ 0 ≤ (rot z).re} := by
        ext z; simp only [Set.mem_image, Set.mem_Ici, Set.mem_ofPred_eq, rot]
        constructor
        · rintro ⟨t, ht, rfl⟩
          rw [spiralRay_eq_add, add_sub_cancel_left, mul_assoc, ← Complex.exp_add,
            show Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ) +
              -Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ) = 0 by ring,
            Complex.exp_zero, mul_one]; simp [ht]
        · rintro ⟨him, hre⟩
          set w := (z - r (Fin.last (2 * g))) *
            Complex.exp (-Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ))
          refine ⟨w.re, hre, ?_⟩
          have hw : (w.re : ℂ) = w := Complex.ext rfl (by simp [him])
          rw [spiralRay_eq_add, hw]
          dsimp only [w]
          rw [mul_assoc, ← Complex.exp_add,
            show -Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ) +
              Complex.I * (spiralArg r (Fin.last (2 * g)) : ℂ) = 0 by ring,
            Complex.exp_zero, mul_one, add_sub_cancel]
      rw [heq]
      exact ((isClosed_eq (Complex.continuous_im.comp hrot_cont) continuous_const).inter
        (isClosed_le continuous_const (Complex.continuous_re.comp hrot_cont))).isOpen_compl
    have hev : (fun z ↦ c * ∏ k : Fin (2 * g + 1), (z - r k)) =ᶠ[𝓝 x]
        fun z ↦ (spiralSqrt c r z) ^ 2 := by
      filter_upwards [hopen.mem_nhds hx] with z hz; exact (spiralSqrt_sq c hr hz).symm
    have hprod_ne : ∀ k : Fin (2 * g + 1), x - r k ≠ 0 := fun k hk ↦ by
      have hsq := spiralSqrt_sq c hr hx
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, mul_zero] at hsq
      exact hne (eq_zero_of_pow_eq_zero hsq)
    have hderiv_prod : HasDerivAt (fun z ↦ c * ∏ k : Fin (2 * g + 1), (z - r k))
        (c * ∑ k : Fin (2 * g + 1), ∏ j ∈ Finset.univ.erase k, (x - r j)) x := by
      simpa using (HasDerivAt.fun_finsetProd fun k _ ↦
        (hasDerivAt_id x).sub_const (r k)).const_mul c
    have heq_d := ((hd.hasDerivAt).pow 2).unique (hderiv_prod.congr_of_eventuallyEq hev.symm)
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at heq_d
    have hsum_eq : c * ∑ k : Fin (2 * g + 1), ∏ j ∈ Finset.univ.erase k, (x - r j) =
        (∑ k : Fin (2 * g + 1), (x - r k)⁻¹) * (spiralSqrt c r x) ^ 2 := by
      rw [spiralSqrt_sq c hr hx, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x - r j) (Finset.mem_univ k)]
      field_simp [hprod_ne k]
    have hderiv_val : deriv (spiralSqrt c r) x =
        ((1 / 2 : ℂ) * ∑ k : Fin (2 * g + 1), (x - r k)⁻¹) * spiralSqrt c r x := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hne); rw [heq_d, hsum_eq]; ring
    rw [← hderiv_val]; exact hd.hasDerivAt

end CutSqrt

end Hyperelliptic
