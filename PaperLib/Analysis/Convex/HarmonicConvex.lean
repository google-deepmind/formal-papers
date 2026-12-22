/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import PaperLib.Analysis.Convex.IntegralInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Harmonically Convex Functions and Harmonic Hermite–Hadamard Inequalities

This module develops harmonically convex and harmonically concave real functions on subsets of
`ℝ \ {0}`, proving cone and monotone-convex composition stability, reciprocal convexity duality on
`[a, b] ⊆ (0, ∞)`, `[a, b] ⊆ (-∞, 0)`, and `(0, ∞)`, the reciprocal Jacobian change-of-variables
formula, the harmonic Hermite–Hadamard double inequality, and subadditive fractional power bounds,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.HarmonicallyConvexOn`: harmonic convexity of `f : ℝ → ℝ` on `s ⊆ ℝ \ {0}`.
* `PaperLib.HarmonicallyConcaveOn`: harmonic concavity of `f : ℝ → ℝ` on `s ⊆ ℝ \ {0}`.

## Main results

* `PaperLib.harmonicallyConcaveOn_iff_neg`, `PaperLib.HarmonicallyConvexOn.harmonicMean_le`,
  `PaperLib.HarmonicallyConvexOn.add`, `PaperLib.HarmonicallyConvexOn.smul`,
  `PaperLib.convexOn_comp_harmonicallyConvexOn`: negation duality, harmonic-mean midpoint bound,
  cone closure, and monotone-convex composition.
* `PaperLib.harmonicallyConvexOn_iff_convexOn_inv_Icc_pos`,
  `PaperLib.harmonicallyConvexOn_iff_convexOn_inv_Icc_neg`,
  `PaperLib.harmonicallyConvexOn_Ioi_zero_iff_convexOn_inv`: reciprocal convexity duality on
  positive intervals, negative intervals, and `(0, ∞)`.
* `PaperLib.concaveOn_hermiteHadamard_bounds`, `PaperLib.intervalIntegrable_div_sq_of_zero_notMem`,
  `PaperLib.integral_div_sq_eq_integral_inv`,
  `PaperLib.HarmonicallyConvexOn.hermiteHadamard_bounds`,
  `PaperLib.HarmonicallyConvexOn.hermiteHadamard_bounds_of_mem`,
  `PaperLib.HarmonicallyConcaveOn.hermiteHadamard_bounds`: reciprocal Jacobian substitution and
  İşcan's harmonic Hermite–Hadamard double inequalities.
* `PaperLib.abs_rpow_sub_rpow_le_of_lt`, `PaperLib.abs_one_sub_rpow_sub_rpow_le`,
  `PaperLib.exists_abs_rpow_sub_rpow_gt_of_one_lt`,
  `PaperLib.exists_harmonicallyConvexOn_and_not_harmonicallyConvexOn`: subadditive fractional
  power bounds, exponent sharpness at `α > 1`, and non-vacuity witnesses.

## References

* İ. İşcan (2014), *Hermite–Hadamard type inequalities for harmonically convex functions*,
  Hacettepe Journal of Mathematics and Statistics.
* C. P. Niculescu and L.-E. Persson (2004), *Old and New on the Hermite–Hadamard Inequality*,
  Real Analysis Exchange 29(2), `doi:10.14321/realanalexch.29.2.0663`.
* C. P. Niculescu and L.-E. Persson (2018), *Convex Functions and Their Applications*, Springer,
  `doi:10.1007/978-3-319-78337-6`.
* Y.-M. Chu, G. Wang, and X.-H. Zhang (2011), *The Schur multiplicative and harmonic convexities
  of the complete symmetric function*, Mathematische Nachrichten,
  `doi:10.1002/mana.200810197`.
* M. Emin Özdemir, *Some integral inequalities via Caputo and Liouville fractional integral
  operators for m-convex functions*, arXiv:2404.14892 (2024) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory Set

namespace PaperLib

/-! ### 1. Harmonically Convex and Harmonically Concave Functions -/

section Defs

/-- A real-valued function $f$ is *harmonically convex* on $s \subseteq \mathbb{R}$ if
$0 \notin s$, every harmonic combination $\frac{x y}{t x + (1 - t) y}$ of points $x, y \in s$
with $t \in [0, 1]$ has nonzero denominator and belongs to $s$, and
$f\left(\frac{x y}{t x + (1 - t) y}\right) \le t f(y) + (1 - t) f(x)$. -/
@[expose]
def HarmonicallyConvexOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (0 : ℝ) ∉ s ∧
    (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f (x * y / (t * x + (1 - t) * y)) ≤ t * f y + (1 - t) * f x

/-- Definitional unfolding of `PaperLib.HarmonicallyConvexOn`. -/
theorem harmonicallyConvexOn_def (s : Set ℝ) (f : ℝ → ℝ) :
    HarmonicallyConvexOn s f =
      ((0 : ℝ) ∉ s ∧
        (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (x * y / (t * x + (1 - t) * y)) ≤ t * f y + (1 - t) * f x) := rfl

/-- Characterization of `PaperLib.HarmonicallyConvexOn`. -/
@[grind =]
theorem harmonicallyConvexOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyConvexOn s f ↔
      (0 : ℝ) ∉ s ∧
        (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (x * y / (t * x + (1 - t) * y)) ≤ t * f y + (1 - t) * f x := Iff.rfl

/-- A real-valued function $f$ is *harmonically concave* on $s \subseteq \mathbb{R}$ if
$0 \notin s$, $s$ is harmonically closed, and
$t f(y) + (1 - t) f(x) \le f\left(\frac{x y}{t x + (1 - t) y}\right)$ for all $x, y \in s$ and
$t \in [0, 1]$. -/
@[expose]
def HarmonicallyConcaveOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (0 : ℝ) ∉ s ∧
    (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * f y + (1 - t) * f x ≤ f (x * y / (t * x + (1 - t) * y))

/-- Definitional unfolding of `PaperLib.HarmonicallyConcaveOn`. -/
theorem harmonicallyConcaveOn_def (s : Set ℝ) (f : ℝ → ℝ) :
    HarmonicallyConcaveOn s f =
      ((0 : ℝ) ∉ s ∧
        (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * f y + (1 - t) * f x ≤ f (x * y / (t * x + (1 - t) * y))) := rfl

/-- Characterization of `PaperLib.HarmonicallyConcaveOn`. -/
@[grind =]
theorem harmonicallyConcaveOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyConcaveOn s f ↔
      (0 : ℝ) ∉ s ∧
        (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * f y + (1 - t) * f x ≤ f (x * y / (t * x + (1 - t) * y)) := Iff.rfl

/-- Negation duality: $f$ is harmonically concave on $s$ iff $-f$ is harmonically convex on $s$. -/
theorem harmonicallyConcaveOn_iff_neg {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyConcaveOn s f ↔ HarmonicallyConvexOn s (-f) := by
  rw [harmonicallyConcaveOn_iff, harmonicallyConvexOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ forall₂_congr fun t _ ↦ ?_
  simp only [Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- Pointwise inequality extracted from `PaperLib.HarmonicallyConvexOn`. -/
theorem HarmonicallyConvexOn.apply_le {s : Set ℝ} {f : ℝ → ℝ} (hf : HarmonicallyConvexOn s f)
    {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    f (x * y / (t * x + (1 - t) * y)) ≤ t * f y + (1 - t) * f x :=
  hf.2.2 hx hy ht

/-- Harmonic-mean midpoint bound
$f\left(\frac{2 x y}{x + y}\right) \le \frac{f(x) + f(y)}{2}$ for harmonically convex functions. -/
theorem HarmonicallyConvexOn.harmonicMean_le {s : Set ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyConvexOn s f) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f (2 * x * y / (x + y)) ≤ (f x + f y) / 2 := by
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := hf.2.2 hx hy h12
  have harg : x * y / ((1 / 2 : ℝ) * x + (1 - 1 / 2) * y) = 2 * x * y / (x + y) := by
    rw [show (1 / 2 : ℝ) * x + (1 - 1 / 2) * y = (x + y) / 2 by ring, div_div_eq_mul_div]
    ring
  rw [harg] at h
  linarith

/-- Sum of two harmonically convex functions on $s$ is harmonically convex on $s$. -/
theorem HarmonicallyConvexOn.add {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : HarmonicallyConvexOn s f) (hg : HarmonicallyConvexOn s g) :
    HarmonicallyConvexOn s (f + g) :=
  ⟨hf.1, hf.2.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.add_apply]
    linarith [hf.2.2 hx hy ht, hg.2.2 hx hy ht]⟩

/-- Scaling a harmonically convex function by a nonnegative constant preserves harmonic
convexity. -/
theorem HarmonicallyConvexOn.smul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : HarmonicallyConvexOn s f) : HarmonicallyConvexOn s (c • f) :=
  ⟨hf.1, hf.2.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (hf.2.2 hx hy ht) hc
    linarith⟩

/-- Composing a harmonically convex function $f : \mathbb{R} \to \mathbb{R}$ with a monotone
Euclidean-convex function $\Phi : \mathbb{R} \to \mathbb{R}$ yields a harmonically convex
function. -/
theorem convexOn_comp_harmonicallyConvexOn {s : Set ℝ} {f Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ univ Φ) (hmono : Monotone Φ) (hf : HarmonicallyConvexOn s f) :
    HarmonicallyConvexOn s (Φ ∘ f) := by
  refine ⟨hf.1, hf.2.1, fun x hx y hy t ht ↦ ?_⟩
  have hstep1 : Φ (f (x * y / (t * x + (1 - t) * y))) ≤ Φ (t * f y + (1 - t) * f x) :=
    hmono (hf.2.2 hx hy ht)
  have hstep2 : Φ (t * f y + (1 - t) * f x) ≤ t * Φ (f y) + (1 - t) * Φ (f x) := by
    simpa only [smul_eq_mul] using
      hΦ.2 (mem_univ (f y)) (mem_univ (f x)) ht.1 (sub_nonneg.mpr ht.2) (by ring)
  exact hstep1.trans hstep2

end Defs

/-! ### 2. Fundamental Inversion Duality on Positive and Negative Intervals -/

section InversionDuality

private lemma inv_le_inv_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) (h : x ≤ y) : y⁻¹ ≤ x⁻¹ :=
  (inv_le_inv_of_neg hy hx).mpr h

private lemma inv_lt_inv_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) (h : x < y) : y⁻¹ < x⁻¹ :=
  (inv_lt_inv_of_neg hy hx).mpr h

private lemma harmonic_comb_mem_Icc_pos {a b x y t : ℝ} (ha : 0 < a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ Icc a b := by
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hy_pos : 0 < y := ha.trans_le hy.1
  have hden_pos : 0 < t * x + (1 - t) * y := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hy_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos hx_pos)
        (mul_nonneg (sub_nonneg.mpr ht.2) hy_pos.le)
  refine ⟨hden_pos.ne', ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hden_pos]
    have h1 : t * a * x ≤ t * y * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 ht.1) hx_pos.le
    have h2 : (1 - t) * a * y ≤ (1 - t) * x * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht.2)) hy_pos.le
    linarith
  · rw [div_le_iff₀ hden_pos]
    have h1 : t * x * y ≤ t * x * b :=
      mul_le_mul_of_nonneg_left hy.2 (mul_nonneg ht.1 hx_pos.le)
    have h2 : (1 - t) * x * y ≤ (1 - t) * b * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2)) hy_pos.le
    linarith

private lemma harmonic_comb_mem_Icc_neg {a b x y t : ℝ} (hb : b < 0)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ Icc a b := by
  have hpos_a : 0 < -b := neg_pos.mpr hb
  have hnx : -x ∈ Icc (-b) (-a) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have hny : -y ∈ Icc (-b) (-a) := ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
  obtain ⟨hden, hmem⟩ := harmonic_comb_mem_Icc_pos hpos_a hnx hny ht
  have hden' : t * x + (1 - t) * y ≠ 0 := by
    intro h0
    apply hden
    linarith
  have heq : (-x) * (-y) / (t * (-x) + (1 - t) * (-y)) = -(x * y / (t * x + (1 - t) * y)) := by
    rw [show (-x) * (-y) = x * y by ring,
      show t * (-x) + (1 - t) * (-y) = -(t * x + (1 - t) * y) by ring, div_neg]
  rw [heq] at hmem
  exact ⟨hden', ⟨by linarith [hmem.2], by linarith [hmem.1]⟩⟩

private lemma harmonic_comb_pos_of_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < t * x + (1 - t) * y := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos hx)
      (mul_nonneg (sub_nonneg.mpr ht.2) hy.le)

/-- **Inversion Duality on Positive Intervals**: for $0 < a \le b$, $f$ is harmonically convex on
$[a, b]$ if and only if $u \mapsto f(u^{-1})$ is convex on $[b^{-1}, a^{-1}]$. -/
theorem harmonicallyConvexOn_iff_convexOn_inv_Icc_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} :
    HarmonicallyConvexOn (Icc a b) f ↔ ConvexOn ℝ (Icc b⁻¹ a⁻¹) (fun u ↦ f u⁻¹) := by
  have hb : 0 < b := ha.trans_le hab
  have h0_not_mem : (0 : ℝ) ∉ Icc a b := fun h ↦ (ha.trans_le h.1).false
  constructor
  · intro hf
    refine ⟨convex_Icc _ _, fun u hu v hv s t hs ht hst ↦ ?_⟩
    have hu_pos : 0 < u := (inv_pos.mpr hb).trans_le hu.1
    have hv_pos : 0 < v := (inv_pos.mpr hb).trans_le hv.1
    have hxu : u⁻¹ ∈ Icc a b :=
      ⟨(le_inv_comm₀ ha hu_pos).mpr hu.2, (inv_le_comm₀ hb hu_pos).mp hu.1⟩
    have hyv : v⁻¹ ∈ Icc a b :=
      ⟨(le_inv_comm₀ ha hv_pos).mpr hv.2, (inv_le_comm₀ hb hv_pos).mp hv.1⟩
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
    have ht_eq : 1 - s = t := by linarith
    have harg : (s * u + t * v)⁻¹ = v⁻¹ * u⁻¹ / (s * v⁻¹ + (1 - s) * u⁻¹) := by
      rw [ht_eq]
      field_simp [hu_pos.ne', hv_pos.ne']
    have hle := hf.2.2 hyv hxu hs_mem
    simp only [smul_eq_mul]
    rw [harg, ht_eq]
    rwa [ht_eq] at hle
  · intro hconv
    refine ⟨h0_not_mem, fun x hx y hy t ht ↦ harmonic_comb_mem_Icc_pos ha hx hy ht,
      fun x hx y hy t ht ↦ ?_⟩
    have hx_pos : 0 < x := ha.trans_le hx.1
    have hy_pos : 0 < y := ha.trans_le hy.1
    have hxi : x⁻¹ ∈ Icc b⁻¹ a⁻¹ :=
      ⟨inv_anti₀ hx_pos hx.2, inv_anti₀ ha hx.1⟩
    have hyi : y⁻¹ ∈ Icc b⁻¹ a⁻¹ :=
      ⟨inv_anti₀ hy_pos hy.2, inv_anti₀ ha hy.1⟩
    have hle := hconv.2 hyi hxi ht.1 (sub_nonneg.mpr ht.2) (by ring)
    simp only [smul_eq_mul, inv_inv] at hle
    have harg : (t * y⁻¹ + (1 - t) * x⁻¹)⁻¹ = x * y / (t * x + (1 - t) * y) := by
      field_simp [hx_pos.ne', hy_pos.ne']
    rwa [harg] at hle

/-- **Inversion Duality on Negative Intervals**: for $a \le b < 0$, $f$ is harmonically convex on
$[a, b]$ if and only if $u \mapsto f(u^{-1})$ is convex on $[b^{-1}, a^{-1}]$. -/
theorem harmonicallyConvexOn_iff_convexOn_inv_Icc_neg {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    {f : ℝ → ℝ} :
    HarmonicallyConvexOn (Icc a b) f ↔ ConvexOn ℝ (Icc b⁻¹ a⁻¹) (fun u ↦ f u⁻¹) := by
  have ha : a < 0 := hab.trans_lt hb
  have h0_not_mem : (0 : ℝ) ∉ Icc a b := fun h ↦ (h.2.trans_lt hb).false
  constructor
  · intro hf
    refine ⟨convex_Icc _ _, fun u hu v hv s t hs ht hst ↦ ?_⟩
    have hu_neg : u < 0 := hu.2.trans_lt (inv_lt_zero.mpr ha)
    have hv_neg : v < 0 := hv.2.trans_lt (inv_lt_zero.mpr ha)
    have hxu : u⁻¹ ∈ Icc a b :=
      ⟨by simpa using inv_le_inv_neg hu_neg (inv_lt_zero.mpr ha) hu.2,
        by simpa using inv_le_inv_neg (inv_lt_zero.mpr hb) hu_neg hu.1⟩
    have hyv : v⁻¹ ∈ Icc a b :=
      ⟨by simpa using inv_le_inv_neg hv_neg (inv_lt_zero.mpr ha) hv.2,
        by simpa using inv_le_inv_neg (inv_lt_zero.mpr hb) hv_neg hv.1⟩
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
    have ht_eq : 1 - s = t := by linarith
    have harg : (s * u + t * v)⁻¹ = v⁻¹ * u⁻¹ / (s * v⁻¹ + (1 - s) * u⁻¹) := by
      rw [ht_eq]
      field_simp [hu_neg.ne, hv_neg.ne]
    have hle := hf.2.2 hyv hxu hs_mem
    simp only [smul_eq_mul]
    rw [harg, ht_eq]
    rwa [ht_eq] at hle
  · intro hconv
    refine ⟨h0_not_mem, fun x hx y hy t ht ↦ harmonic_comb_mem_Icc_neg hb hx hy ht,
      fun x hx y hy t ht ↦ ?_⟩
    have hx_neg : x < 0 := hx.2.trans_lt hb
    have hy_neg : y < 0 := hy.2.trans_lt hb
    have hxi : x⁻¹ ∈ Icc b⁻¹ a⁻¹ :=
      ⟨inv_le_inv_neg hx_neg hb hx.2, inv_le_inv_neg ha hx_neg hx.1⟩
    have hyi : y⁻¹ ∈ Icc b⁻¹ a⁻¹ :=
      ⟨inv_le_inv_neg hy_neg hb hy.2, inv_le_inv_neg ha hy_neg hy.1⟩
    have hle := hconv.2 hyi hxi ht.1 (sub_nonneg.mpr ht.2) (by ring)
    simp only [smul_eq_mul, inv_inv] at hle
    have harg : (t * y⁻¹ + (1 - t) * x⁻¹)⁻¹ = x * y / (t * x + (1 - t) * y) := by
      field_simp [hx_neg.ne, hy_neg.ne]
    rwa [harg] at hle

/-- Open-ray harmonic convexity on $(0, \infty)$ is equivalent to convexity of $u \mapsto f(u^{-1})$
on $(0, \infty)$. -/
theorem harmonicallyConvexOn_Ioi_zero_iff_convexOn_inv {f : ℝ → ℝ} :
    HarmonicallyConvexOn (Ioi (0 : ℝ)) f ↔ ConvexOn ℝ (Ioi (0 : ℝ)) (fun u ↦ f u⁻¹) := by
  constructor
  · intro hf
    refine ⟨convex_Ioi 0, fun u hu v hv s t hs ht hst ↦ ?_⟩
    have hxu : u⁻¹ ∈ Ioi (0 : ℝ) := inv_pos.mpr hu
    have hyv : v⁻¹ ∈ Ioi (0 : ℝ) := inv_pos.mpr hv
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
    have ht_eq : 1 - s = t := by linarith
    have harg : (s * u + t * v)⁻¹ = v⁻¹ * u⁻¹ / (s * v⁻¹ + (1 - s) * u⁻¹) := by
      rw [ht_eq]
      field_simp [hu.ne', hv.ne']
    have hle := hf.2.2 hyv hxu hs_mem
    simp only [smul_eq_mul]
    rw [harg, ht_eq]
    rwa [ht_eq] at hle
  · intro hconv
    refine ⟨fun h : (0 : ℝ) ∈ Ioi 0 ↦ lt_irrefl 0 h, fun x hx y hy t ht ↦ ?_,
      fun x hx y hy t ht ↦ ?_⟩
    · have hden := harmonic_comb_pos_of_pos hx hy ht
      exact ⟨hden.ne', div_pos (mul_pos hx hy) hden⟩
    · have hxi : x⁻¹ ∈ Ioi (0 : ℝ) := inv_pos.mpr hx
      have hyi : y⁻¹ ∈ Ioi (0 : ℝ) := inv_pos.mpr hy
      have hle := hconv.2 hyi hxi ht.1 (sub_nonneg.mpr ht.2) (by ring)
      simp only [smul_eq_mul, inv_inv] at hle
      have harg : (t * y⁻¹ + (1 - t) * x⁻¹)⁻¹ = x * y / (t * x + (1 - t) * y) := by
        field_simp [hx.ne', hy.ne']
      rwa [harg] at hle

/-- Monotonicity of `PaperLib.HarmonicallyConvexOn` onto a positive subinterval
$[a, b] \subseteq s$. -/
theorem HarmonicallyConvexOn.mono_Icc_pos {s : Set ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyConvexOn s f) {a b : ℝ} (ha : 0 < a) (hsub : Icc a b ⊆ s) :
    HarmonicallyConvexOn (Icc a b) f :=
  ⟨fun h0 ↦ (ha.trans_le h0.1).false,
    fun _ hx _ hy _ ht ↦ harmonic_comb_mem_Icc_pos ha hx hy ht,
    fun _ hx _ hy _ ht ↦ hf.2.2 (hsub hx) (hsub hy) ht⟩

end InversionDuality

/-! ### 3. Classical Concave and Harmonic Hermite–Hadamard Double Inequalities -/

section HermiteHadamard

/-- Reversed Hermite–Hadamard double inequality for concave functions on $[a, b]$ ($a < b$):
$\frac{f(a) + f(b)}{2} \le \frac{1}{b - a} \int_a^b f(x)\,dx \le f\left(\frac{a + b}{2}\right)$. -/
theorem concaveOn_hermiteHadamard_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    (f a + f b) / 2 ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ f ((a + b) / 2) := by
  have hneg := TauCeti.hermiteHadamard_bounds_of_intervalIntegrable hab hf.neg hfi.neg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- When $0 \notin [a, b]$ ($a \le b$), interval integrability of $f$ on $[a, b]$ implies interval
integrability of $x \mapsto f(x) / x^2$ on $[a, b]$. -/
theorem intervalIntegrable_div_sq_of_zero_notMem {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) (hfi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ f x / x ^ 2) volume a b := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.inv₀ (continuousOn_id.pow 2) fun x hx ↦ pow_ne_zero 2 ?_
    rintro rfl
    exact h0 hx
  simpa only [div_eq_mul_inv, mul_comm (f _)] using hfi.continuousOn_mul hcont

/-- Reciprocal Jacobian formula on intervals avoiding $0$: for $a < b$ with $0 \notin [a, b]$,
$b^{-1} < a^{-1}$ and
$\int_a^b \frac{f(x)}{x^2}\,dx = \int_{b^{-1}}^{a^{-1}} f(u^{-1})\,du$, together with exact
equivalence of `IntervalIntegrable`. -/
theorem integral_div_sq_eq_integral_inv {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h0 : (0 : ℝ) ∉ Icc a b) :
    b⁻¹ < a⁻¹ ∧
      (IntervalIntegrable (fun x : ℝ ↦ f x / x ^ 2) volume a b ↔
        IntervalIntegrable (fun u : ℝ ↦ f u⁻¹) volume b⁻¹ a⁻¹) ∧
      (∫ x in a..b, f x / x ^ 2) = ∫ u in b⁻¹..a⁻¹, f u⁻¹ := by
  have hsign : 0 < a ∨ b < 0 := by
    by_contra! h
    exact h0 ⟨h.1, h.2⟩
  have hba_inv : b⁻¹ < a⁻¹ := by
    rcases hsign with ha | hb
    · exact inv_strictAnti₀ ha hab
    · exact inv_lt_inv_neg (hab.trans hb) hb hab
  have hu_ne : ∀ u ∈ Ioo b⁻¹ a⁻¹, u ≠ 0 := by
    intro u hu rfl
    rcases hsign with ha | hb
    · exact ((inv_pos.mpr (ha.trans hab)).trans hu.1).false
    · exact (hu.2.trans (inv_lt_zero.mpr (hab.trans hb))).false
  have himg : Inv.inv '' Ioo b⁻¹ a⁻¹ = Ioo a b := by
    ext x
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      rcases hsign with ha | hb
      · have hu_pos : 0 < u := (inv_pos.mpr (ha.trans hab)).trans hu1
        exact ⟨(lt_inv_comm₀ ha hu_pos).mpr hu2, (inv_lt_comm₀ (ha.trans hab) hu_pos).mp hu1⟩
      · have hu_neg : u < 0 := hu2.trans (inv_lt_zero.mpr (hab.trans hb))
        exact ⟨by simpa using inv_lt_inv_neg hu_neg (inv_lt_zero.mpr (hab.trans hb)) hu2,
          by simpa using inv_lt_inv_neg (inv_lt_zero.mpr hb) hu_neg hu1⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨x⁻¹, ?_, inv_inv x⟩
      rcases hsign with ha | hb
      · exact ⟨inv_strictAnti₀ (ha.trans hx1) hx2, inv_strictAnti₀ ha hx1⟩
      · exact ⟨inv_lt_inv_neg (hx2.trans hb) hb hx2,
          inv_lt_inv_neg (hab.trans hb) (hx2.trans hb) hx1⟩
  have hder : ∀ u ∈ Ioo b⁻¹ a⁻¹,
      HasDerivWithinAt Inv.inv (-(u ^ 2)⁻¹) (Ioo b⁻¹ a⁻¹) u :=
    fun u hu ↦ (hasDerivAt_inv (hu_ne u hu)).hasDerivWithinAt
  have hinj : InjOn (Inv.inv : ℝ → ℝ) (Ioo b⁻¹ a⁻¹) := inv_injective.injOn
  have hcongr_int : EqOn (fun u : ℝ ↦ |-(u ^ 2)⁻¹| • (f u⁻¹ / u⁻¹ ^ 2))
      (fun u : ℝ ↦ f u⁻¹) (Ioo b⁻¹ a⁻¹) := fun u hu ↦ by
    have hune := hu_ne u hu
    simp only [abs_neg, abs_inv, abs_sq, smul_eq_mul, inv_pow]
    field_simp [hune]
  have hint_iff : IntegrableOn (fun x : ℝ ↦ f x / x ^ 2) (Ioo a b) ↔
      IntegrableOn (fun u : ℝ ↦ f u⁻¹) (Ioo b⁻¹ a⁻¹) := by
    rw [← himg,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj]
    exact integrableOn_congr_fun hcongr_int measurableSet_Ioo
  have hval : (∫ x in Ioo a b, f x / x ^ 2) = ∫ u in Ioo b⁻¹ a⁻¹, f u⁻¹ := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr_int
  refine ⟨hba_inv, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le,
      intervalIntegrable_iff_integrableOn_Ioo_of_le hba_inv.le]
    exact hint_iff
  · rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hba_inv.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact hval

/-- **İşcan's Harmonic Hermite–Hadamard Double Inequality**: for any real interval avoiding $0$
($a < b$ with $0 \notin [a, b]$, covering both $0 < a < b$ and $a < b < 0$), if $f$ is harmonically
convex on $[a, b]$ and integrable on $[a, b]$, then
$$f\left(\frac{2 a b}{a + b}\right) \le \frac{a b}{b - a} \int_a^b \frac{f(x)}{x^2}\,dx
  \le \frac{f(a) + f(b)}{2}.$$ -/
theorem HarmonicallyConvexOn.hermiteHadamard_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HarmonicallyConvexOn (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    f (2 * a * b / (a + b)) ≤ a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ∧
      a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤ (f a + f b) / 2 := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.1
  have hsign : 0 < a ∨ b < 0 := by
    by_contra! h
    exact h0 ⟨h.1, h.2⟩
  have hconv : ConvexOn ℝ (Icc b⁻¹ a⁻¹) (fun u ↦ f u⁻¹) := by
    rcases hsign with ha | hb
    · exact (harmonicallyConvexOn_iff_convexOn_inv_Icc_pos ha hab.le).mp hf
    · exact (harmonicallyConvexOn_iff_convexOn_inv_Icc_neg hab.le hb).mp hf
  obtain ⟨hba_inv, hint_iff, hval⟩ := integral_div_sq_eq_integral_inv (f := f) hab h0
  have hdiv_int := intervalIntegrable_div_sq_of_zero_notMem hab.le h0 hfi
  have hu_int : IntervalIntegrable (fun u : ℝ ↦ f u⁻¹) volume b⁻¹ a⁻¹ :=
    hint_iff.mp hdiv_int
  have hhh := TauCeti.hermiteHadamard_bounds_of_intervalIntegrable hba_inv hconv hu_int
  have ha_ne : a ≠ 0 := by rintro rfl; exact h0 ⟨le_rfl, hab.le⟩
  have hb_ne : b ≠ 0 := by rintro rfl; exact h0 ⟨hab.le, le_rfl⟩
  have hmid : ((b⁻¹ + a⁻¹) / 2)⁻¹ = 2 * a * b / (a + b) := by
    field_simp [ha_ne, hb_ne]
  have hlen : (a⁻¹ - b⁻¹)⁻¹ = a * b / (b - a) := by
    field_simp [ha_ne, hb_ne]
  rw [hmid, hlen, ← hval, inv_inv, inv_inv, add_comm (f b) (f a)] at hhh
  exact hhh

/-- Interval-parameterized form of İşcan's harmonic Hermite–Hadamard double inequality on any
subset $I \subseteq \mathbb{R} \setminus \{0\}$ (`[OrdConnected I]`) and $a, b \in I$ with
$a < b$. -/
theorem HarmonicallyConvexOn.hermiteHadamard_bounds_of_mem {I : Set ℝ} [OrdConnected I]
    {f : ℝ → ℝ} {a b : ℝ} (hf : HarmonicallyConvexOn I f) (ha : a ∈ I) (hb : b ∈ I)
    (hab : a < b) (hfi : IntervalIntegrable f volume a b) :
    f (2 * a * b / (a + b)) ≤ a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ∧
      a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤ (f a + f b) / 2 := by
  have hsub : Icc a b ⊆ I := OrdConnected.out' ha hb
  have h0 : (0 : ℝ) ∉ Icc a b := fun h ↦ hf.1 (hsub h)
  have hsign : 0 < a ∨ b < 0 := by
    by_contra! h
    exact h0 ⟨h.1, h.2⟩
  have hf_sub : HarmonicallyConvexOn (Icc a b) f := by
    refine ⟨h0, fun x hx y hy t ht ↦ ?_, fun x hx y hy t ht ↦ hf.2.2 (hsub hx) (hsub hy) ht⟩
    rcases hsign with hap | hbn
    · exact harmonic_comb_mem_Icc_pos hap hx hy ht
    · exact harmonic_comb_mem_Icc_neg hbn hx hy ht
  exact hf_sub.hermiteHadamard_bounds hab hfi

/-- Reversed harmonic Hermite–Hadamard double inequality for harmonically concave functions. -/
theorem HarmonicallyConcaveOn.hermiteHadamard_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HarmonicallyConcaveOn (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    (f a + f b) / 2 ≤ a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ∧
      a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤ f (2 * a * b / (a + b)) := by
  have hneg := (harmonicallyConcaveOn_iff_neg.mp hf).hermiteHadamard_bounds hab hfi.neg
  have hdiv : (∫ x in a..b, (-f) x / x ^ 2) = -∫ x in a..b, f x / x ^ 2 := by
    simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg]
  rw [hdiv] at hneg
  simp only [Pi.neg_apply] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

end HermiteHadamard

/-! ### 4. Subadditive Fractional Power Inequality and Witnesses -/

section SubadditivePowerAndWitnesses

/-- Strict-order specialization of `Real.abs_rpow_sub_rpow_le` for $0 < \alpha \le 1$ and
$0 \le a < b$: $|a^\alpha - b^\alpha| \le (b - a)^\alpha$. -/
theorem abs_rpow_sub_rpow_le_of_lt {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) :
    |a ^ α - b ^ α| ≤ (b - a) ^ α := by
  have h := Real.abs_rpow_sub_rpow_le ha (ha.trans hab.le) hα0.le hα1
  rwa [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab.le)] at h

/-- Symmetric unit-interval consequence of `Real.abs_rpow_sub_rpow_le`: for $0 < \alpha \le 1$ and
$t \in [0, 1]$, $|(1 - t)^\alpha - t^\alpha| \le |1 - 2 t|^\alpha$. -/
theorem abs_one_sub_rpow_sub_rpow_le {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |(1 - t) ^ α - t ^ α| ≤ |1 - 2 * t| ^ α := by
  simpa only [show (1 - t) - t = 1 - 2 * t by ring] using
    Real.abs_rpow_sub_rpow_le (sub_nonneg.mpr ht.2) ht.1 hα0.le hα1

/-- **Sharpness of $\alpha \le 1$ in `Real.abs_rpow_sub_rpow_le`**: for every $\alpha > 1$,
the points $a = 1, b = 2$ (equivalently $t = 1/3 \in [0, 1]$) satisfy
$|a^\alpha - b^\alpha| > (b - a)^\alpha$ and $|(1 - t)^\alpha - t^\alpha| > |1 - 2 t|^\alpha$. -/
theorem exists_abs_rpow_sub_rpow_gt_of_one_lt {α : ℝ} (hα : 1 < α) :
    (|(1 : ℝ) ^ α - (2 : ℝ) ^ α| > ((2 : ℝ) - 1) ^ α) ∧
      |(1 - (1 / 3 : ℝ)) ^ α - (1 / 3 : ℝ) ^ α| > |1 - 2 * (1 / 3 : ℝ)| ^ α := by
  have h2gt : (2 : ℝ) < (2 : ℝ) ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα
  have h1 : |(1 : ℝ) ^ α - (2 : ℝ) ^ α| > ((2 : ℝ) - 1) ^ α := by
    rw [Real.one_rpow, show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow, abs_sub_comm,
      abs_of_pos (by linarith)]
    linarith
  refine ⟨h1, ?_⟩
  have hdiv : ((2 : ℝ) / 3) ^ α = (2 : ℝ) ^ α * ((1 / 3 : ℝ) ^ α) := by
    rw [show (2 : ℝ) / 3 = 2 * (1 / 3) by ring,
      Real.mul_rpow (by norm_num) (by norm_num)]
  have hpos3 : 0 < ((1 / 3 : ℝ) ^ α) := Real.rpow_pos_of_pos (by norm_num) α
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show |(1 : ℝ) - 2 * (1 / 3)| = 1 / 3 by norm_num, hdiv,
    abs_of_pos (by nlinarith)]
  nlinarith

/-- Non-vacuity positive and negative witnesses for `PaperLib.HarmonicallyConvexOn` on
$(0, \infty)$: $f(x) = x$ is harmonically convex on $(0, \infty)$, whereas $g(x) = -x$ is not
harmonically convex on $(0, \infty)$. -/
theorem exists_harmonicallyConvexOn_and_not_harmonicallyConvexOn :
    (∃ f : ℝ → ℝ, f ≠ 0 ∧ HarmonicallyConvexOn (Ioi (0 : ℝ)) f) ∧
      (∃ g : ℝ → ℝ, ¬ HarmonicallyConvexOn (Ioi (0 : ℝ)) g) := by
  refine ⟨⟨id, ?_, ?_⟩, ⟨fun x ↦ -x, ?_⟩⟩
  · intro h0
    have h1 := congrFun h0 1
    norm_num at h1
  · refine ⟨fun h : (0 : ℝ) ∈ Ioi 0 ↦ lt_irrefl 0 h, fun x hx y hy t ht ↦ ?_,
      fun x hx y hy t ht ↦ ?_⟩
    · have hden := harmonic_comb_pos_of_pos hx hy ht
      exact ⟨hden.ne', div_pos (mul_pos hx hy) hden⟩
    · have hden := harmonic_comb_pos_of_pos hx hy ht
      simp only [id_eq]
      rw [div_le_iff₀ hden]
      have hsq : 0 ≤ t * (1 - t) * (x - y) ^ 2 :=
        mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
      nlinarith
  · intro hg
    have h := hg.harmonicMean_le (show (1 : ℝ) ∈ Ioi 0 by norm_num)
      (show (3 : ℝ) ∈ Ioi 0 by norm_num)
    norm_num at h

end SubadditivePowerAndWitnesses

end PaperLib
