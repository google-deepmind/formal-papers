/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanComposition

import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Hilbert-Matrix Weighted Composition Operators on $A_\alpha^p(\mathbb{D})$

Constructs the family of weighted composition operators
$$
  (T_t f)(z) \coloneqq \omega_t(z)\, f(\phi_t(z)), \qquad
  \omega_t(z) = \frac{1}{1 - (1 - t)z}, \qquad
  \phi_t(z) = \frac{t}{1 - (1 - t)z}
  \qquad (0 < t < 1)
$$
acting as bounded $\mathbb{C}$-linear operators on `Complex.DiskWeightedBergmanSpace p α`
($1 \le p < \infty$, $\alpha > -1$), establishes the biholomorphic disc-image identification
$\phi_t(\mathbb{D}) = D_t \coloneqq B\!\bigl((2 - t)^{-1}, (1 - t)(2 - t)^{-1}\bigr)$ and its
annulus containment $D_t \subseteq \{w \in \mathbb{D} : t(2 - t)^{-1} < |w|\}$, proves the exact
change-of-variables norm formula (Karapetrović 2018, pp. 520--521)
$$
  \|T_t f\|_{A_\alpha^p}^p
  = \frac{t^{\alpha + 2 - p}}{(1 - t)^{\alpha + 2}}
    \int_{D_t} g_t(w)^\alpha\, |f(w)|^p\, |w|^{p - 4}\,\mathrm{d}A(w),
$$
where $g_t(w) = \frac{2\mathrm{Re} w - (2 - t)|w|^2 - t}{(1 - t)|w|^2} > 0$ on $D_t$, and
deduces the radial majorant inequality for $\alpha \ge 0$ over the annulus
$\{w \in \mathbb{D} : t/(2 - t) < |w|\}$.

## Main declarations

* `Complex.DiskWeightedBergmanSpace.hilbertWeight`,
  `Complex.DiskWeightedBergmanSpace.hilbertSymbol`,
  `Complex.DiskWeightedBergmanSpace.hilbertSymbolInv`,
  `Complex.DiskWeightedBergmanSpace.hilbertImageDisk`,
  `Complex.DiskWeightedBergmanSpace.hilbertImageWeight`:
  the multiplier $\omega_t$, Möbius symbol $\phi_t$ with explicit inverse $\phi_t^{-1}$, image
  disc $D_t$, and positive image weight $g_t$.
* `Complex.DiskWeightedBergmanSpace.mapsTo_ball_hilbertSymbol`,
  `Complex.DiskWeightedBergmanSpace.bijOn_hilbertSymbol_hilbertImageDisk`,
  `Complex.DiskWeightedBergmanSpace.hilbertImageDisk_subset_annulus`,
  `Complex.DiskWeightedBergmanSpace.hilbertImageWeight_pos_of_mem`,
  `Complex.DiskWeightedBergmanSpace.one_sub_norm_sq_eq_hilbertImageWeight`,
  `Complex.DiskWeightedBergmanSpace.hilbertImageWeight_le_radial`:
  mapping, biholomorphicity onto $D_t$, annulus inclusion, positivity, exact Jacobian-weight
  relation $1 - |z|^2 = \frac{t}{1 - t} g_t(\phi_t(z))$, and radial upper bound on $g_t$.
* `Complex.DiskWeightedBergmanSpace.hilbertWeightedCompFun`,
  `Complex.DiskWeightedBergmanSpace.hilbertWeightedCompCLM`,
  `Complex.DiskWeightedBergmanSpace.norm_hilbertWeightedCompCLM_le`:
  bounded weighted composition operator $T_t : A_\alpha^p(\mathbb{D}) \to A_\alpha^p(\mathbb{D})$
  with explicit norm bound $t^{-1}\bigl((1 + t)/(1 - t)\bigr)^{(\alpha + 2)/p}$.
* `Complex.DiskWeightedBergmanSpace.norm_rpow_hilbertWeightedCompCLM_eq`,
  `Complex.DiskWeightedBergmanSpace.norm_rpow_hilbertWeightedCompCLM_le_of_nonneg`:
  exact change-of-variables norm formula over $D_t$ and radial majorant bound over the annulus for
  $\alpha \ge 0$.

## References

* Guanlong Bao, Liu Tian, Hasi Wulan, *The norm of the Hilbert matrix operator on Bergman
  spaces*, arXiv:2601.13672 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

namespace DiskWeightedBergmanSpace

/-! ### 1. Weights, Möbius Symbols, and Image Discs -/

section Definitions

/-- Multiplier weight $\omega_t(z) = (1 - (1 - t) z)^{-1}$ appearing in the integral
representation of the Hilbert matrix operator on $A_\alpha^p(\mathbb{D})$. -/
def hilbertWeight (t : ℝ) (z : ℂ) : ℂ :=
  (1 - ((1 - t : ℝ) : ℂ) * z)⁻¹

/-- Definitional expansion of `hilbertWeight`. -/
theorem hilbertWeight_def (t : ℝ) :
    hilbertWeight t = fun z ↦ (1 - ((1 - t : ℝ) : ℂ) * z)⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `hilbertWeight`. -/
@[simp, grind =]
theorem hilbertWeight_apply (t : ℝ) (z : ℂ) :
    hilbertWeight t z = (1 - ((1 - t : ℝ) : ℂ) * z)⁻¹ := by
  rfl

/-- Möbius symbol $\phi_t(z) = t / (1 - (1 - t) z)$ for $t \in (0, 1)$. -/
def hilbertSymbol (t : ℝ) (z : ℂ) : ℂ :=
  (t : ℂ) / (1 - ((1 - t : ℝ) : ℂ) * z)

/-- Definitional expansion of `hilbertSymbol`. -/
theorem hilbertSymbol_def (t : ℝ) :
    hilbertSymbol t = fun z ↦ (t : ℂ) / (1 - ((1 - t : ℝ) : ℂ) * z) := by
  rfl

/-- Pointwise evaluation formula for `hilbertSymbol`. -/
@[simp, grind =]
theorem hilbertSymbol_apply (t : ℝ) (z : ℂ) :
    hilbertSymbol t z = (t : ℂ) / (1 - ((1 - t : ℝ) : ℂ) * z) := by
  rfl

/-- Explicit inverse $\phi_t^{-1}(w) = (w - t) / ((1 - t) w)$ of `hilbertSymbol t`. -/
def hilbertSymbolInv (t : ℝ) (w : ℂ) : ℂ :=
  (w - (t : ℂ)) / (((1 - t : ℝ) : ℂ) * w)

/-- Definitional expansion of `hilbertSymbolInv`. -/
theorem hilbertSymbolInv_def (t : ℝ) :
    hilbertSymbolInv t = fun w ↦ (w - (t : ℂ)) / (((1 - t : ℝ) : ℂ) * w) := by
  rfl

/-- Pointwise evaluation formula for `hilbertSymbolInv`. -/
@[simp, grind =]
theorem hilbertSymbolInv_apply (t : ℝ) (w : ℂ) :
    hilbertSymbolInv t w = (w - (t : ℂ)) / (((1 - t : ℝ) : ℂ) * w) := by
  rfl

/-- Euclidean image disc $D_t = B\bigl((2 - t)^{-1}, (1 - t)(2 - t)^{-1}\bigr)$ of
`Metric.ball (0 : ℂ) 1` under `hilbertSymbol t`. -/
def hilbertImageDisk (t : ℝ) : Set ℂ :=
  Metric.ball ((1 / (2 - t) : ℝ) : ℂ) ((1 - t) / (2 - t))

/-- Definitional expansion of `hilbertImageDisk`. -/
theorem hilbertImageDisk_def (t : ℝ) :
    hilbertImageDisk t = Metric.ball ((1 / (2 - t) : ℝ) : ℂ) ((1 - t) / (2 - t)) := by
  rfl

/-- Membership characterization for `hilbertImageDisk`. -/
@[simp, grind =]
theorem mem_hilbertImageDisk_iff (t : ℝ) (w : ℂ) :
    w ∈ hilbertImageDisk t ↔ ‖w - ((1 / (2 - t) : ℝ) : ℂ)‖ < (1 - t) / (2 - t) := by
  rw [hilbertImageDisk_def, Metric.mem_ball, dist_eq_norm]

/-- Weight function
$g_t(w) = \bigl(2 \mathrm{Re} w - (2 - t) \|w\|^2 - t\bigr) / \bigl((1 - t) \|w\|^2\bigr)$
appearing in the change-of-variables norm formula over `hilbertImageDisk t`. -/
def hilbertImageWeight (t : ℝ) (w : ℂ) : ℝ :=
  (2 * w.re - (2 - t) * ‖w‖ ^ 2 - t) / ((1 - t) * ‖w‖ ^ 2)

/-- Definitional expansion of `hilbertImageWeight`. -/
theorem hilbertImageWeight_def (t : ℝ) :
    hilbertImageWeight t = fun w ↦ (2 * w.re - (2 - t) * ‖w‖ ^ 2 - t) / ((1 - t) * ‖w‖ ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `hilbertImageWeight`. -/
@[simp, grind =]
theorem hilbertImageWeight_apply (t : ℝ) (w : ℂ) :
    hilbertImageWeight t w = (2 * w.re - (2 - t) * ‖w‖ ^ 2 - t) / ((1 - t) * ‖w‖ ^ 2) := by
  rfl

/-- Pointwise integrand `ω_t(z) * f (φ_t(z))` of the Hilbert weighted composition operator. -/
def hilbertWeightedCompFun (t : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  hilbertWeight t z * f (hilbertSymbol t z)

/-- Definitional expansion of `hilbertWeightedCompFun`. -/
theorem hilbertWeightedCompFun_def (t : ℝ) (f : ℂ → ℂ) :
    hilbertWeightedCompFun t f = fun z ↦ hilbertWeight t z * f (hilbertSymbol t z) := by
  rfl

/-- Pointwise evaluation formula for `hilbertWeightedCompFun`. -/
@[simp, grind =]
theorem hilbertWeightedCompFun_apply (t : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    hilbertWeightedCompFun t f z = hilbertWeight t z * f (hilbertSymbol t z) := by
  rfl

end Definitions

/-! ### 2. Analytic, Mapping, and Geometric Properties of $\omega_t$, $\phi_t$, and $D_t$ -/

section Geometry

private lemma one_sub_mul_mem_slitPlane {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ((1 - t : ℝ) : ℂ) * z ∈ slitPlane := by
  refine Or.inl ?_
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hnorm : ‖((1 - t : ℝ) : ℂ) * z‖ < 1 - t := by
    rw [norm_mul, Complex.norm_of_nonneg h1t.le]
    exact mul_lt_of_lt_one_right h1t hz_lt
  have hre : (((1 - t : ℝ) : ℂ) * z).re ≤ ‖((1 - t : ℝ) : ℂ) * z‖ := Complex.re_le_norm _
  simp only [sub_re, one_re]
  linarith [hre.trans_lt hnorm, ht0]

/-- For `t ∈ (0, 1)` and `z ∈ ball (0 : ℂ) 1`, the denominator `1 - (1 - t) z` does not
vanish. -/
theorem one_sub_mul_hilbertSymbol_ne_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ((1 - t : ℝ) : ℂ) * z ≠ 0 :=
  slitPlane_ne_zero (one_sub_mul_mem_slitPlane ht0 ht1 hz)

/-- Lower bound `t ≤ ‖1 - (1 - t) z‖` for `t ∈ (0, 1)` and `z ∈ ball (0 : ℂ) 1`. -/
theorem norm_one_sub_mul_hilbertSymbol_ge {t : ℝ} (ht1 : t < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    t ≤ ‖1 - ((1 - t : ℝ) : ℂ) * z‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  have htri : ‖(1 : ℂ)‖ - ‖((1 - t : ℝ) : ℂ) * z‖ ≤ ‖1 - ((1 - t : ℝ) : ℂ) * z‖ :=
    norm_sub_norm_le _ _
  have hmul : ‖((1 - t : ℝ) : ℂ) * z‖ ≤ 1 - t := by
    rw [norm_mul, Complex.norm_of_nonneg h1t]
    exact mul_le_of_le_one_right h1t hz_lt.le
  simp only [norm_one] at htri
  linarith

/-- Strict lower bound `t < ‖1 - (1 - t) z‖` for `t ∈ (0, 1)` and `z ∈ ball (0 : ℂ) 1`. -/
theorem norm_one_sub_mul_hilbertSymbol_gt {t : ℝ} (ht1 : t < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    t < ‖1 - ((1 - t : ℝ) : ℂ) * z‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have htri : ‖(1 : ℂ)‖ - ‖((1 - t : ℝ) : ℂ) * z‖ ≤ ‖1 - ((1 - t : ℝ) : ℂ) * z‖ :=
    norm_sub_norm_le _ _
  have hmul : ‖((1 - t : ℝ) : ℂ) * z‖ < 1 - t := by
    rw [norm_mul, Complex.norm_of_nonneg h1t.le]
    exact mul_lt_of_lt_one_right h1t hz_lt
  simp only [norm_one] at htri
  linarith

/-- Uniform pointwise bound `‖hilbertWeight t z‖ ≤ t⁻¹` on `ball (0 : ℂ) 1`. -/
theorem norm_hilbertWeight_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖hilbertWeight t z‖ ≤ t⁻¹ := by
  rw [hilbertWeight_apply, norm_inv]
  exact inv_anti₀ ht0 (norm_one_sub_mul_hilbertSymbol_ge ht1 hz)

/-- The Möbius symbol `hilbertSymbol t` maps `ball (0 : ℂ) 1` into itself for `0 < t < 1`. -/
theorem mapsTo_ball_hilbertSymbol {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    MapsTo (hilbertSymbol t) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff, hilbertSymbol_apply, norm_div, Complex.norm_of_nonneg ht0.le]
  have hden := norm_one_sub_mul_hilbertSymbol_gt ht1 hz
  exact (div_lt_one (ht0.trans hden)).mpr hden

/-- Holomorphicity of `hilbertWeight t` on `Metric.ball (0 : ℂ) 1` for `0 < t < 1`. -/
theorem differentiableOn_hilbertWeight {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    DifferentiableOn ℂ (hilbertWeight t) (ball (0 : ℂ) 1) := by
  intro z hz
  have hden : DifferentiableWithinAt ℂ (fun u : ℂ ↦ 1 - ((1 - t : ℝ) : ℂ) * u)
      (ball (0 : ℂ) 1) z :=
    (differentiableWithinAt_const 1).sub
      ((differentiableWithinAt_const _).mul differentiableWithinAt_id)
  exact (hden.inv (one_sub_mul_hilbertSymbol_ne_zero ht0 ht1 hz)).congr
    (fun _ _ ↦ hilbertWeight_apply t _) (hilbertWeight_apply t z)

/-- Holomorphicity of `hilbertSymbol t` on `Metric.ball (0 : ℂ) 1` for `0 < t < 1`. -/
theorem differentiableOn_hilbertSymbol {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    DifferentiableOn ℂ (hilbertSymbol t) (ball (0 : ℂ) 1) := by
  intro z hz
  have hden : DifferentiableWithinAt ℂ (fun u : ℂ ↦ 1 - ((1 - t : ℝ) : ℂ) * u)
      (ball (0 : ℂ) 1) z :=
    (differentiableWithinAt_const 1).sub
      ((differentiableWithinAt_const _).mul differentiableWithinAt_id)
  exact ((differentiableWithinAt_const _).div hden
    (one_sub_mul_hilbertSymbol_ne_zero ht0 ht1 hz)).congr
    (fun _ _ ↦ hilbertSymbol_apply t _) (hilbertSymbol_apply t z)

/-- Complex derivative of `hilbertSymbol t` at `z ∈ ball (0 : ℂ) 1`:
`(hilbertSymbol t)'(z) = t (1 - t) / (1 - (1 - t) z)^2`. -/
theorem hasDerivAt_hilbertSymbol {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (hilbertSymbol t)
      (((t * (1 - t) : ℝ) : ℂ) / (1 - ((1 - t : ℝ) : ℂ) * z) ^ 2) z := by
  have hd : HasDerivAt (fun u : ℂ ↦ 1 - ((1 - t : ℝ) : ℂ) * u) (-((1 - t : ℝ) : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul ((1 - t : ℝ) : ℂ)).const_sub 1
  have hdiv := (hasDerivAt_const z (t : ℂ)).div hd (one_sub_mul_hilbertSymbol_ne_zero ht0 ht1 hz)
  have heq : (0 * (1 - ((1 - t : ℝ) : ℂ) * z) - (t : ℂ) * -((1 - t : ℝ) : ℂ)) /
      (1 - ((1 - t : ℝ) : ℂ) * z) ^ 2 =
      (((t * (1 - t) : ℝ) : ℂ) / (1 - ((1 - t : ℝ) : ℂ) * z) ^ 2) := by
    push_cast; ring
  rw [heq] at hdiv
  exact hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ hilbertSymbol_apply t _)

private lemma hilbertImageDisk_mem_iff_norm_lt {t : ℝ} (ht1 : t < 1) (w : ℂ) :
    w ∈ hilbertImageDisk t ↔ 0 < 2 * w.re - (2 - t) * ‖w‖ ^ 2 - t := by
  have h2t : 0 < 2 - t := by linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [mem_hilbertImageDisk_iff, ← Real.sqrt_sq (div_pos h1t h2t).le]
  rw [show ‖w - ((1 / (2 - t) : ℝ) : ℂ)‖ < √(((1 - t) / (2 - t)) ^ 2) ↔
      ‖w - ((1 / (2 - t) : ℝ) : ℂ)‖ ^ 2 < ((1 - t) / (2 - t)) ^ 2 by
    rw [Real.sqrt_sq (div_pos h1t h2t).le, sq_lt_sq, abs_of_nonneg (norm_nonneg _),
      abs_of_pos (div_pos h1t h2t)]]
  have hid : ‖w - ((1 / (2 - t) : ℝ) : ℂ)‖ ^ 2 - ((1 - t) / (2 - t)) ^ 2 =
      -(2 * w.re - (2 - t) * ‖w‖ ^ 2 - t) / (2 - t) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    field_simp [h2t.ne']
    ring
  constructor
  · intro hlt
    have hneg : -(2 * w.re - (2 - t) * ‖w‖ ^ 2 - t) / (2 - t) < 0 := by
      rw [← hid]; linarith
    have hmul := mul_lt_mul_of_pos_right hneg h2t
    rw [div_mul_cancel₀ _ h2t.ne', zero_mul, neg_lt_zero] at hmul
    exact hmul
  · intro hpos
    have hneg : -(2 * w.re - (2 - t) * ‖w‖ ^ 2 - t) / (2 - t) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) h2t
    rw [← hid] at hneg
    linarith

/-- For `t < 1`, `hilbertImageDisk t` is contained in the annulus
`{w ∈ ball (0 : ℂ) 1 | t / (2 - t) < ‖w‖}`. -/
theorem hilbertImageDisk_subset_annulus {t : ℝ} (ht1 : t < 1) :
    hilbertImageDisk t ⊆ {w ∈ ball (0 : ℂ) 1 | t / (2 - t) < ‖w‖} := by
  intro w hw
  rw [mem_hilbertImageDisk_iff] at hw
  have h2t : 0 < 2 - t := by linarith
  have hcent : ‖((1 / (2 - t) : ℝ) : ℂ)‖ = 1 / (2 - t) :=
    Complex.norm_of_nonneg (div_nonneg zero_le_one h2t.le)
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - ((1 / (2 - t) : ℝ) : ℂ)) + ((1 / (2 - t) : ℝ) : ℂ)‖ := by ring_nf
      _ ≤ ‖w - ((1 / (2 - t) : ℝ) : ℂ)‖ + ‖((1 / (2 - t) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ < (1 - t) / (2 - t) + 1 / (2 - t) := by rw [hcent]; linarith
      _ = 1 := by field_simp [h2t.ne']; ring
  · have htri : ‖((1 / (2 - t) : ℝ) : ℂ)‖ - ‖w - ((1 / (2 - t) : ℝ) : ℂ)‖ ≤ ‖w‖ := by
      have h := norm_sub_norm_le ((1 / (2 - t) : ℝ) : ℂ) (((1 / (2 - t) : ℝ) : ℂ) - w)
      rw [sub_sub_cancel, norm_sub_rev] at h
      exact h
    rw [hcent] at htri
    calc t / (2 - t) = 1 / (2 - t) - (1 - t) / (2 - t) := by field_simp [h2t.ne']; ring
      _ < 1 / (2 - t) - ‖w - ((1 / (2 - t) : ℝ) : ℂ)‖ := by linarith
      _ ≤ ‖w‖ := htri

/-- For `t < 1`, `hilbertImageDisk t` is contained in the open unit disc `ball (0 : ℂ) 1`. -/
theorem hilbertImageDisk_subset_ball {t : ℝ} (ht1 : t < 1) :
    hilbertImageDisk t ⊆ ball (0 : ℂ) 1 :=
  fun _ hw ↦ (hilbertImageDisk_subset_annulus ht1 hw).1

/-- Every point `w ∈ hilbertImageDisk t` is nonzero (`0 < ‖w‖`) and satisfies
`0 < hilbertImageWeight t w`. -/
theorem hilbertImageWeight_pos_of_mem {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {w : ℂ} (hw : w ∈ hilbertImageDisk t) :
    0 < hilbertImageWeight t w := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h2t : 0 < 2 - t := by linarith
  have hw_ann := hilbertImageDisk_subset_annulus ht1 hw
  have hw_pos : 0 < ‖w‖ := lt_trans (div_pos ht0 h2t) hw_ann.2
  have hnum : 0 < 2 * w.re - (2 - t) * ‖w‖ ^ 2 - t :=
    (hilbertImageDisk_mem_iff_norm_lt ht1 w).mp hw
  rw [hilbertImageWeight_apply]
  exact div_pos hnum (mul_pos h1t (sq_pos_of_pos hw_pos))

/-- Left inverse identity `hilbertSymbolInv t (hilbertSymbol t z) = z` on `ball (0 : ℂ) 1`. -/
theorem leftInvOn_hilbertSymbolInv {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    LeftInvOn (hilbertSymbolInv t) (hilbertSymbol t) (ball (0 : ℂ) 1) := fun z hz ↦ by
  have hd : 1 - ((1 - t : ℝ) : ℂ) * z ≠ 0 := one_sub_mul_hilbertSymbol_ne_zero ht0 ht1 hz
  have h1t : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht1).ne'
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  rw [hilbertSymbolInv_apply, hilbertSymbol_apply]
  field_simp [hd, h1t, ht_c]
  ring

/-- Right inverse identity `hilbertSymbol t (hilbertSymbolInv t w) = w` on `hilbertImageDisk t`. -/
theorem rightInvOn_hilbertSymbolInv {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    RightInvOn (hilbertSymbolInv t) (hilbertSymbol t) (hilbertImageDisk t) := fun w hw ↦ by
  have h2t : 0 < 2 - t := by linarith
  have hw_ne : w ≠ 0 :=
    norm_pos_iff.mp (lt_trans (div_pos ht0 h2t) (hilbertImageDisk_subset_annulus ht1 hw).2)
  have h1t : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht1).ne'
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have heq : 1 - ((1 - t : ℝ) : ℂ) * ((w - (t : ℂ)) / (((1 - t : ℝ) : ℂ) * w)) = (t : ℂ) / w := by
    field_simp [h1t, hw_ne]
    ring
  have hden : 1 - ((1 - t : ℝ) : ℂ) * hilbertSymbolInv t w ≠ 0 := by
    rw [hilbertSymbolInv_apply, heq]
    exact div_ne_zero ht_c hw_ne
  rw [hilbertSymbol_apply, hilbertSymbolInv_apply, heq]
  field_simp [ht_c, hw_ne]

/-- Exact identity relating `1 - ‖z‖ ^ 2` to `hilbertImageWeight t (hilbertSymbol t z)` on
`ball (0 : ℂ) 1`: `1 - ‖z‖ ^ 2 = (t / (1 - t)) * hilbertImageWeight t (hilbertSymbol t z)`. -/
theorem one_sub_norm_sq_eq_hilbertImageWeight {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖z‖ ^ 2 = (t / (1 - t)) * hilbertImageWeight t (hilbertSymbol t z) := by
  have hden_ne : 1 - ((1 - t : ℝ) : ℂ) * z ≠ 0 :=
    one_sub_mul_hilbertSymbol_ne_zero ht0 ht1 hz
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hw_ne : hilbertSymbol t z ≠ 0 := by
    rw [hilbertSymbol_apply]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') hden_ne
  have hzw : z = (hilbertSymbol t z - (t : ℂ)) / (((1 - t : ℝ) : ℂ) * hilbertSymbol t z) := by
    rw [← hilbertSymbolInv_apply, leftInvOn_hilbertSymbolInv ht0 ht1 hz]
  have hwnorm_sq : 0 < ‖hilbertSymbol t z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  conv_lhs => rw [hzw]
  rw [norm_div, div_pow, norm_mul, Complex.norm_of_nonneg h1t.le, mul_pow,
    one_sub_div (mul_pos (sq_pos_of_pos h1t) hwnorm_sq).ne']
  have hnum_eq : (1 - t) ^ 2 * ‖hilbertSymbol t z‖ ^ 2 - ‖hilbertSymbol t z - (t : ℂ)‖ ^ 2 =
      t * (2 * (hilbertSymbol t z).re - (2 - t) * ‖hilbertSymbol t z‖ ^ 2 - t) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    ring
  rw [hnum_eq, hilbertImageWeight_apply]
  field_simp [h1t.ne', hwnorm_sq.ne']

/-- Exact biholomorphic equivalence `BijOn (hilbertSymbol t) (ball (0 : ℂ) 1) (hilbertImageDisk t)`
with explicit inverse `hilbertSymbolInv t`. -/
theorem bijOn_hilbertSymbol_hilbertImageDisk {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    BijOn (hilbertSymbol t) (ball (0 : ℂ) 1) (hilbertImageDisk t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h2t : 0 < 2 - t := by linarith
  have hmaps : MapsTo (hilbertSymbol t) (ball (0 : ℂ) 1) (hilbertImageDisk t) := by
    intro z hz
    rw [hilbertImageDisk_mem_iff_norm_lt ht1]
    have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    rw [one_sub_norm_sq_eq_hilbertImageWeight ht0 ht1 hz, hilbertImageWeight_apply] at hz1
    have hden_ne : 1 - ((1 - t : ℝ) : ℂ) * z ≠ 0 :=
      one_sub_mul_hilbertSymbol_ne_zero ht0 ht1 hz
    have hw_ne : hilbertSymbol t z ≠ 0 := by
      rw [hilbertSymbol_apply]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') hden_ne
    have hw_sq_pos : 0 < ‖hilbertSymbol t z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hmul := mul_pos hz1 (div_pos (mul_pos h1t hw_sq_pos) (div_pos ht0 h1t))
    have heq : t / (1 - t) * ((2 * (hilbertSymbol t z).re - (2 - t) * ‖hilbertSymbol t z‖ ^ 2 - t) /
        ((1 - t) * ‖hilbertSymbol t z‖ ^ 2)) * ((1 - t) * ‖hilbertSymbol t z‖ ^ 2 / (t / (1 - t))) =
        2 * (hilbertSymbol t z).re - (2 - t) * ‖hilbertSymbol t z‖ ^ 2 - t := by
      field_simp [ht0.ne', h1t.ne', hw_sq_pos.ne']
    rwa [heq] at hmul
  refine ⟨hmaps, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    rw [← leftInvOn_hilbertSymbolInv ht0 ht1 hz₁, ← leftInvOn_hilbertSymbolInv ht0 ht1 hz₂, hEq]
  · intro w hw
    have hw_ann := hilbertImageDisk_subset_annulus ht1 hw
    have hw_pos : 0 < ‖w‖ := lt_trans (div_pos ht0 h2t) hw_ann.2
    let z : ℂ := hilbertSymbolInv t w
    have hz_mem : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have hz_sq : 1 - ‖z‖ ^ 2 = (t / (1 - t)) * hilbertImageWeight t w := by
        dsimp only [z]
        rw [hilbertSymbolInv_apply, norm_div, div_pow, norm_mul,
          Complex.norm_of_nonneg h1t.le, mul_pow,
          one_sub_div (mul_pos (sq_pos_of_pos h1t) (sq_pos_of_pos hw_pos)).ne']
        have hnum_eq : (1 - t) ^ 2 * ‖w‖ ^ 2 - ‖w - (t : ℂ)‖ ^ 2 =
            t * (2 * w.re - (2 - t) * ‖w‖ ^ 2 - t) := by
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im, sub_zero]
          ring
        rw [hnum_eq, hilbertImageWeight_apply]
        field_simp [h1t.ne', (sq_pos_of_pos hw_pos).ne']
      have hw_gt := hilbertImageWeight_pos_of_mem ht0 ht1 hw
      have hz1_pos : 0 < 1 - ‖z‖ ^ 2 := by
        rw [hz_sq]; exact mul_pos (div_pos ht0 h1t) hw_gt
      have hsq_lt : ‖z‖ ^ 2 < 1 := by linarith
      nlinarith [norm_nonneg z]
    exact ⟨z, hz_mem, rightInvOn_hilbertSymbolInv ht0 ht1 hw⟩

/-- For `t < 1`, positivity of the radial majorant `1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)` on the
annulus `t / (2 - t) < r < 1`. -/
theorem radial_hilbertMajorant_pos {t r : ℝ} (ht1 : t < 1)
    (hr_lo : t / (2 - t) < r) (hr_hi : r < 1) :
    0 < 1 - r ^ 2 - (1 - r) ^ 2 / (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h2t : 0 < 2 - t := by linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr_hi
  have hfac : 1 - r ^ 2 - (1 - r) ^ 2 / (1 - t) =
      (1 - r) * ((2 - t) * r - t) / (1 - t) := by
    field_simp [h1t.ne']; ring
  have hr_mul : t < (2 - t) * r := by
    have h := (div_lt_iff₀ h2t).mp hr_lo
    linarith
  rw [hfac]
  exact div_pos (mul_pos h1r (sub_pos.mpr hr_mul)) h1t

/-- Pointwise radial upper bound for `hilbertImageWeight t w` on `hilbertImageDisk t`:
`hilbertImageWeight t w ≤ ‖w‖ ^ (-2 : ℝ) * (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t))`. -/
theorem hilbertImageWeight_le_radial {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {w : ℂ} (hw : w ∈ hilbertImageDisk t) :
    hilbertImageWeight t w ≤
      ‖w‖ ^ (-2 : ℝ) * (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h2t : 0 < 2 - t := by linarith
  have hw_pos : 0 < ‖w‖ :=
    lt_trans (div_pos ht0 h2t) (hilbertImageDisk_subset_annulus ht1 hw).2
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
  have hre_le : w.re ≤ ‖w‖ := Complex.re_le_norm w
  have hid : (2 * ‖w‖ - (2 - t) * ‖w‖ ^ 2 - t) / ((1 - t) * ‖w‖ ^ 2) =
      ‖w‖ ^ (-2 : ℝ) * (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) := by
    rw [show ‖w‖ ^ (-2 : ℝ) = (‖w‖ ^ 2)⁻¹ by
      rw [Real.rpow_neg hw_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    field_simp [h1t.ne', hw_sq_pos.ne']
    ring
  rw [← hid, hilbertImageWeight_apply]
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos h1t hw_sq_pos).le

end Geometry

/-! ### 3. Bounded Weighted Composition Operators $T_t$ on $A_\alpha^p(\mathbb{D})$ -/

section Operator

variable (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]

omit [Fact (1 ≤ p)] [Fact (-1 < α)] in
/-- Holomorphicity of `hilbertWeightedCompFun t f` on `Metric.ball (0 : ℂ) 1` when `f` is
holomorphic on `Metric.ball (0 : ℂ) 1` and `0 < t < 1`. -/
theorem differentiableOn_hilbertWeightedCompFun {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (hilbertWeightedCompFun t f) (ball (0 : ℂ) 1) := by
  have heq : hilbertWeightedCompFun t f =
      fun z ↦ hilbertWeight t z * f (hilbertSymbol t z) := hilbertWeightedCompFun_def t f
  rw [heq]
  exact (differentiableOn_hilbertWeight ht0 ht1).mul
    (hf.comp (differentiableOn_hilbertSymbol ht0 ht1) (mapsTo_ball_hilbertSymbol ht0 ht1))

/-- `L^p(weightedDiskAreaMeasure α)` membership of `hilbertWeightedCompFun t f` for
`f : DiskWeightedBergmanSpace p α` and `0 < t < 1`. -/
theorem memLp_hilbertWeightedCompFun {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (f : DiskWeightedBergmanSpace p α) :
    MemLp (hilbertWeightedCompFun t f) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hcomp : MemLp (fun z ↦ f (hilbertSymbol t z)) (ENNReal.ofReal p)
      (weightedDiskAreaMeasure α) :=
    memLp_comp p α f (differentiableOn_hilbertSymbol ht0 ht1) (mapsTo_ball_hilbertSymbol ht0 ht1)
  have hmeas : AEStronglyMeasurable (hilbertWeightedCompFun t f) (weightedDiskAreaMeasure α) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (differentiableOn_hilbertWeightedCompFun ht0 ht1 f.differentiableOn).continuousOn
  refine hcomp.of_le_mul (c := t⁻¹) hmeas ?_
  filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
  rw [hilbertWeightedCompFun_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_hilbertWeight_le ht0 ht1 hz) (norm_nonneg _)

/-- Bounded Hilbert weighted composition operator `(T_t f)(z) = ω_t(z) f(φ_t(z))` on
`DiskWeightedBergmanSpace p α` for `t ∈ (0, 1)`. -/
def hilbertWeightedCompCLM {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn p α (hilbertWeightedCompFun t f)
        (differentiableOn_hilbertWeightedCompFun ht0 ht1 f.differentiableOn)
        (memLp_hilbertWeightedCompFun p α ht0 ht1 f)
      map_add' := fun f g ↦ ext fun z hz ↦ by simp [hz, mul_add]
      map_smul' := fun c f ↦ ext fun z hz ↦ by simp [hz]; ring }
    (t⁻¹ * ((1 + t) / (1 - t)) ^ ((α + 2) / p))
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let g_op := compOp p α (differentiableOn_hilbertSymbol ht0 ht1)
        (mapsTo_ball_hilbertSymbol ht0 ht1) f
      let T_elt : DiskWeightedBergmanSpace p α :=
        mkOfDifferentiableOn p α (hilbertWeightedCompFun t f)
          (differentiableOn_hilbertWeightedCompFun ht0 ht1 f.differentiableOn)
          (memLp_hilbertWeightedCompFun p α ht0 ht1 f)
      have heLp_le : eLpNorm (T_elt : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ≤
          ENNReal.ofReal t⁻¹ *
            eLpNorm (g_op : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
        have hpt : ∀ᵐ z ∂weightedDiskAreaMeasure α,
            ‖T_elt z‖ ≤ ‖(t⁻¹ : ℝ) • g_op z‖ := by
          filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
          rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz, hilbertWeightedCompFun_apply,
            compOp_apply_of_mem p α _ _ f hz, norm_mul, norm_smul, Real.norm_of_nonneg
            (inv_pos.mpr ht0).le]
          exact mul_le_mul_of_nonneg_right (norm_hilbertWeight_le ht0 ht1 hz) (norm_nonneg _)
        calc eLpNorm (T_elt : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α)
            ≤ eLpNorm (fun z ↦ (t⁻¹ : ℝ) • g_op z) (ENNReal.ofReal p)
                (weightedDiskAreaMeasure α) :=
              eLpNorm_mono_ae T_elt.memLp.aestronglyMeasurable hpt
          _ = ENNReal.ofReal t⁻¹ *
                eLpNorm (g_op : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
              rw [show (fun z ↦ (t⁻¹ : ℝ) • g_op z) = t⁻¹ • (g_op : ℂ → ℂ) from rfl,
                eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.mpr ht0).le]
      have hT_le : ‖T_elt‖ ≤ t⁻¹ * ‖g_op‖ := by
        rw [norm_eq_eLpNorm, norm_eq_eLpNorm]
        have htop : ENNReal.ofReal t⁻¹ *
            eLpNorm (g_op : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top g_op.memLp.eLpNorm_ne_top
        calc (eLpNorm (T_elt : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α)).toReal
            ≤ (ENNReal.ofReal t⁻¹ *
                eLpNorm (g_op : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α)).toReal :=
              ENNReal.toReal_mono htop heLp_le
          _ = t⁻¹ *
                (eLpNorm (g_op : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α)).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr ht0).le]
      have hg_bound : ‖g_op‖ ≤ ((1 + t) / (1 - t)) ^ ((α + 2) / p) * ‖f‖ := by
        have hcomp := (compOp p α (differentiableOn_hilbertSymbol ht0 ht1)
          (mapsTo_ball_hilbertSymbol ht0 ht1)).le_opNorm f
        have hnorm_comp := norm_compOp_le p α (differentiableOn_hilbertSymbol ht0 ht1)
          (mapsTo_ball_hilbertSymbol ht0 ht1)
        have h0 : hilbertSymbol t 0 = (t : ℂ) := by simp [hilbertSymbol_apply]
        rw [h0, Complex.norm_of_nonneg ht0.le] at hnorm_comp
        exact hcomp.trans (mul_le_mul_of_nonneg_right hnorm_comp (norm_nonneg f))
      calc ‖T_elt‖ ≤ t⁻¹ * ‖g_op‖ := hT_le
        _ ≤ t⁻¹ * (((1 + t) / (1 - t)) ^ ((α + 2) / p) * ‖f‖) :=
            mul_le_mul_of_nonneg_left hg_bound (inv_pos.mpr ht0).le
        _ = t⁻¹ * ((1 + t) / (1 - t)) ^ ((α + 2) / p) * ‖f‖ := by ring)

/-- Definitional expansion of `hilbertWeightedCompCLM`. -/
theorem hilbertWeightedCompCLM_def {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (f : DiskWeightedBergmanSpace p α) :
    hilbertWeightedCompCLM p α ht0 ht1 f =
      mkOfDifferentiableOn p α (hilbertWeightedCompFun t f)
        (differentiableOn_hilbertWeightedCompFun ht0 ht1 f.differentiableOn)
        (memLp_hilbertWeightedCompFun p α ht0 ht1 f) := by
  rfl

/-- Evaluation of `hilbertWeightedCompCLM` at points inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem hilbertWeightedCompCLM_apply_of_mem {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hilbertWeightedCompCLM p α ht0 ht1 f z = hilbertWeight t z * f (hilbertSymbol t z) := by
  rw [hilbertWeightedCompCLM_def, mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
    hilbertWeightedCompFun_apply]

/-- Outside `Metric.ball (0 : ℂ) 1`, `hilbertWeightedCompCLM` vanishes. -/
@[grind =]
theorem hilbertWeightedCompCLM_apply_of_notMem {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hilbertWeightedCompCLM p α ht0 ht1 f z = 0 := by
  rw [hilbertWeightedCompCLM_def, mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz]

/-- Operator-norm bound
`‖hilbertWeightedCompCLM p α ht0 ht1‖ ≤ t⁻¹ * ((1 + t) / (1 - t)) ^ ((α + 2) / p)`. -/
theorem norm_hilbertWeightedCompCLM_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖hilbertWeightedCompCLM p α ht0 ht1‖ ≤ t⁻¹ * ((1 + t) / (1 - t)) ^ ((α + 2) / p) :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (inv_pos.mpr ht0).le
    (Real.rpow_nonneg (div_nonneg (by linarith) (sub_pos.mpr ht1).le) _)) _

end Operator

/-! ### 4. Exact Change-of-Variables Norm Formula and Radial Annulus Majorant -/

section ChangeOfVariables

variable {p α : ℝ} [Fact (1 ≤ p)]

private lemma hilbert_change_of_variables_pointwise {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    [Fact (-1 < α)] (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖hilbertWeightedCompCLM p α ht0 ht1 f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α =
      (t ^ (α + 2 - p) / (1 - t) ^ (α + 2)) *
        (‖deriv (hilbertSymbol t) z‖ ^ 2 *
          (hilbertImageWeight t (hilbertSymbol t z) ^ α *
            ‖f (hilbertSymbol t z)‖ ^ p * ‖hilbertSymbol t z‖ ^ (p - 4))) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hden_ne : 1 - ((1 - t : ℝ) : ℂ) * z ≠ 0 :=
    one_sub_mul_hilbertSymbol_ne_zero ht0 ht1 hz
  have hden_pos : 0 < ‖1 - ((1 - t : ℝ) : ℂ) * z‖ := norm_pos_iff.mpr hden_ne
  have hbij := bijOn_hilbertSymbol_hilbertImageDisk ht0 ht1
  have hφ_mem : hilbertSymbol t z ∈ hilbertImageDisk t := hbij.mapsTo hz
  have hgw_pos : 0 < hilbertImageWeight t (hilbertSymbol t z) :=
    hilbertImageWeight_pos_of_mem ht0 ht1 hφ_mem
  have hderiv_norm : ‖deriv (hilbertSymbol t) z‖ ^ 2 =
      t ^ (2 : ℝ) * (1 - t) ^ (2 : ℝ) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-4 : ℝ) := by
    rw [(hasDerivAt_hilbertSymbol ht0 ht1 hz).deriv, norm_div, norm_pow,
      Complex.norm_of_nonneg (mul_pos ht0 h1t).le, div_pow, mul_pow,
      show (‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ 2) ^ 2 =
        ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (4 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le]
        norm_num,
      div_eq_mul_inv, ← Real.rpow_neg hden_pos.le,
      show (t : ℝ) ^ 2 = t ^ (2 : ℝ) by norm_cast,
      show (1 - t : ℝ) ^ 2 = (1 - t) ^ (2 : ℝ) by norm_cast]
  have hφ_rpow : ‖hilbertSymbol t z‖ ^ (p - 4) =
      t ^ (p - 4) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (4 - p) := by
    rw [hilbertSymbol_apply, norm_div, Complex.norm_of_nonneg ht0.le,
      Real.div_rpow ht0.le hden_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hden_pos.le, show -(p - 4) = 4 - p by ring]
  have hT_eq : ‖hilbertWeightedCompCLM p α ht0 ht1 f z‖ ^ p =
      ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-p) * ‖f (hilbertSymbol t z)‖ ^ p := by
    rw [hilbertWeightedCompCLM_apply_of_mem p α ht0 ht1 f hz, hilbertWeight_apply, norm_mul,
      norm_inv, Real.mul_rpow (inv_nonneg.mpr hden_pos.le) (norm_nonneg _),
      ← Real.rpow_neg_one, ← Real.rpow_mul hden_pos.le, neg_one_mul]
  have h1z_eq : (1 - ‖z‖ ^ 2) ^ α =
      t ^ α * (1 - t) ^ (-α) * hilbertImageWeight t (hilbertSymbol t z) ^ α := by
    rw [one_sub_norm_sq_eq_hilbertImageWeight ht0 ht1 hz,
      Real.mul_rpow (div_pos ht0 h1t).le hgw_pos.le,
      Real.div_rpow ht0.le h1t.le, div_eq_mul_inv, Real.rpow_neg h1t.le]
  have hconst : (t ^ (α + 2 - p) / (1 - t) ^ (α + 2)) *
      ((t ^ (2 : ℝ) * (1 - t) ^ (2 : ℝ) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-4 : ℝ)) *
        (t ^ (p - 4) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (4 - p))) =
      ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-p) * (t ^ α * (1 - t) ^ (-α)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg h1t.le]
    have ht_pow : t ^ (α + 2 - p) * t ^ (2 : ℝ) * t ^ (p - 4) = t ^ α := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
    have h1t_pow : (1 - t) ^ (-(α + 2)) * (1 - t) ^ (2 : ℝ) = (1 - t) ^ (-α) := by
      rw [← Real.rpow_add h1t]; congr 1; ring
    have hd_pow : ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-4 : ℝ) *
        ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (4 - p) = ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-p) := by
      rw [← Real.rpow_add hden_pos]; congr 1; ring
    calc t ^ (α + 2 - p) * (1 - t) ^ (-(α + 2)) *
          ((t ^ (2 : ℝ) * (1 - t) ^ (2 : ℝ) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-4 : ℝ)) *
            (t ^ (p - 4) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (4 - p)))
        = (t ^ (α + 2 - p) * t ^ (2 : ℝ) * t ^ (p - 4)) *
            ((1 - t) ^ (-(α + 2)) * (1 - t) ^ (2 : ℝ)) *
            (‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-4 : ℝ) *
              ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (4 - p)) := by ring
      _ = t ^ α * (1 - t) ^ (-α) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-p) := by
            rw [ht_pow, h1t_pow, hd_pow]
      _ = ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-p) * (t ^ α * (1 - t) ^ (-α)) := by ring
  rw [hT_eq, h1z_eq, hderiv_norm, hφ_rpow]
  calc (‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-p) * ‖f (hilbertSymbol t z)‖ ^ p) *
        (t ^ α * (1 - t) ^ (-α) * hilbertImageWeight t (hilbertSymbol t z) ^ α)
      = (‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-p) * (t ^ α * (1 - t) ^ (-α))) *
          (hilbertImageWeight t (hilbertSymbol t z) ^ α * ‖f (hilbertSymbol t z)‖ ^ p) := by ring
    _ = ((t ^ (α + 2 - p) / (1 - t) ^ (α + 2)) *
          ((t ^ (2 : ℝ) * (1 - t) ^ (2 : ℝ) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-4 : ℝ)) *
            (t ^ (p - 4) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (4 - p)))) *
          (hilbertImageWeight t (hilbertSymbol t z) ^ α * ‖f (hilbertSymbol t z)‖ ^ p) := by
          rw [hconst]
    _ = (t ^ (α + 2 - p) / (1 - t) ^ (α + 2)) *
          (t ^ (2 : ℝ) * (1 - t) ^ (2 : ℝ) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (-4 : ℝ) *
            (hilbertImageWeight t (hilbertSymbol t z) ^ α * ‖f (hilbertSymbol t z)‖ ^ p *
              (t ^ (p - 4) * ‖1 - ((1 - t : ℝ) : ℂ) * z‖ ^ (4 - p)))) := by ring

private lemma integrableOn_diskAreaMeasure_iff_of_subset {s : Set ℂ}
    (hs : MeasurableSet s) (hs_ball : s ⊆ ball (0 : ℂ) 1) {g : ℂ → ℝ} :
    IntegrableOn g s diskAreaMeasure ↔ IntegrableOn g s volume := by
  have hres : diskAreaMeasure.restrict s =
      ENNReal.ofReal Real.pi⁻¹ • volume.restrict s := by
    rw [diskAreaMeasure_def, Measure.restrict_smul, Measure.restrict_restrict hs,
      inter_eq_left.mpr hs_ball]
  rw [IntegrableOn, IntegrableOn, hres, integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne' ENNReal.ofReal_ne_top]

/-- Integrability of `w ↦ hilbertImageWeight t w ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4)` on
`hilbertImageDisk t` with respect to `Complex.diskAreaMeasure`. -/
theorem integrableOn_hilbertImageDisk_norm_rpow [Fact (-1 < α)] {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn
      (fun w ↦ hilbertImageWeight t w ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4))
      (hilbertImageDisk t) diskAreaMeasure := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hc_pos : 0 < t ^ (α + 2 - p) / (1 - t) ^ (α + 2) :=
    div_pos (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos h1t _)
  have hT_int : Integrable (fun z ↦ ‖hilbertWeightedCompCLM p α ht0 ht1 f z‖ ^ p *
      (1 - ‖z‖ ^ 2) ^ α) diskAreaMeasure :=
    (integrable_weightedDiskAreaMeasure_iff.mp
      (hilbertWeightedCompCLM p α ht0 ht1 f).integrable_norm_rpow).congr
      (ae_mem_ball_diskAreaMeasure.mono fun z _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hT_ball : IntegrableOn (fun z ↦ ‖hilbertWeightedCompCLM p α ht0 ht1 f z‖ ^ p *
      (1 - ‖z‖ ^ 2) ^ α) (ball (0 : ℂ) 1) volume :=
    integrable_diskAreaMeasure_iff.mp hT_int
  let G : ℂ → ℝ := fun w ↦ hilbertImageWeight t w ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4)
  have hpull : IntegrableOn (fun z ↦ ‖deriv (hilbertSymbol t) z‖ ^ 2 • G (hilbertSymbol t z))
      (ball (0 : ℂ) 1) volume := by
    have hsmul : IntegrableOn
        (fun z ↦ (t ^ (α + 2 - p) / (1 - t) ^ (α + 2))⁻¹ *
          (‖hilbertWeightedCompCLM p α ht0 ht1 f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α))
        (ball (0 : ℂ) 1) volume := hT_ball.const_mul _
    refine hsmul.congr_fun (fun z hz ↦ ?_) isOpen_ball.measurableSet
    dsimp only
    rw [hilbert_change_of_variables_pointwise ht0 ht1 f hz, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hbij := bijOn_hilbertSymbol_hilbertImageDisk ht0 ht1
  have hφ_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (hilbertSymbol t) z :=
    fun z hz ↦ (differentiableOn_hilbertSymbol ht0 ht1).differentiableAt (isOpen_ball.mem_nhds hz)
  have hD_meas : MeasurableSet (hilbertImageDisk t) := by
    rw [hilbertImageDisk_def]; exact isOpen_ball.measurableSet
  have himg : IntegrableOn G (hilbertImageDisk t) volume := by
    rw [← hbij.image_eq, TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      hφ_at isOpen_ball.measurableSet hbij.injOn]
    exact hpull
  exact (integrableOn_diskAreaMeasure_iff_of_subset hD_meas
    (hilbertImageDisk_subset_ball ht1)).mpr himg

/-- Exact change-of-variables formula for `‖hilbertWeightedCompCLM p α ht0 ht1 f‖ ^ p`
(Karapetrović 2018, pp. 520--521):
`‖T_t f‖ ^ p` equals `(t ^ (α + 2 - p) / (1 - t) ^ (α + 2))` times the `diskAreaMeasure` integral
of `hilbertImageWeight t w ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4)` over `hilbertImageDisk t`. -/
theorem norm_rpow_hilbertWeightedCompCLM_eq [Fact (-1 < α)] {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (f : DiskWeightedBergmanSpace p α) :
    ‖hilbertWeightedCompCLM p α ht0 ht1 f‖ ^ p =
      (t ^ (α + 2 - p) / (1 - t) ^ (α + 2)) *
        ∫ w in hilbertImageDisk t,
          hilbertImageWeight t w ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4) ∂diskAreaMeasure := by
  let G : ℂ → ℝ := fun w ↦ hilbertImageWeight t w ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4)
  have hbij := bijOn_hilbertSymbol_hilbertImageDisk ht0 ht1
  have hφ_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (hilbertSymbol t) z :=
    fun z hz ↦ (differentiableOn_hilbertSymbol ht0 ht1).differentiableAt (isOpen_ball.mem_nhds hz)
  have hD_meas : MeasurableSet (hilbertImageDisk t) := by
    rw [hilbertImageDisk_def]; exact isOpen_ball.measurableSet
  have hsub_eq : hilbertImageDisk t ∩ ball (0 : ℂ) 1 = hilbertImageDisk t :=
    inter_eq_left.mpr (hilbertImageDisk_subset_ball ht1)
  have hdisk_rhs : ∫ w in hilbertImageDisk t, G w ∂diskAreaMeasure =
      Real.pi⁻¹ * ∫ w in hilbertImageDisk t, G w := by
    rw [Complex.setIntegral_diskAreaMeasure_eq hD_meas G, hsub_eq, smul_eq_mul]
  have heq_img : ∫ w in hilbertImageDisk t, G w =
      ∫ z in ball (0 : ℂ) 1, ‖deriv (hilbertSymbol t) z‖ ^ 2 • G (hilbertSymbol t z) := by
    rw [← hbij.image_eq]
    exact TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hφ_at
      isOpen_ball.measurableSet hbij.injOn G
  have hpull_eq :
      ∫ z in ball (0 : ℂ) 1, ‖hilbertWeightedCompCLM p α ht0 ht1 f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α =
        (t ^ (α + 2 - p) / (1 - t) ^ (α + 2)) *
          ∫ z in ball (0 : ℂ) 1, ‖deriv (hilbertSymbol t) z‖ ^ 2 • G (hilbertSymbol t z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    dsimp only [G]
    rw [smul_eq_mul, hilbert_change_of_variables_pointwise ht0 ht1 f hz]
  rw [norm_rpow_eq_setIntegral_ball, hdisk_rhs, heq_img, hpull_eq]
  ring

/-- Integrability of the radial annulus majorant on `{w ∈ ball (0 : ℂ) 1 | t / (2 - t) < ‖w‖}`
for `0 ≤ α` and `f : DiskWeightedBergmanSpace p α`. -/
theorem integrableOn_hilbertAnnulus_norm_rpow (hα0 : 0 ≤ α) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn
      (fun w ↦ (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α * ‖f w‖ ^ p *
        ‖w‖ ^ (p - 4 - 2 * α))
      {w ∈ ball (0 : ℂ) 1 | t / (2 - t) < ‖w‖} diskAreaMeasure := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h2t : 0 < 2 - t := by linarith
  let A : Set ℂ := {w ∈ ball (0 : ℂ) 1 | t / (2 - t) < ‖w‖}
  have hA_open : IsOpen A := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have hA_sub : A ⊆ ball (0 : ℂ) 1 := fun _ hw ↦ hw.1
  let G : ℂ → ℝ := fun w ↦
    (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4 - 2 * α)
  have hG_cont : ContinuousOn G A := by
    have hrad_cont : ContinuousOn
        (fun w : ℂ ↦ 1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) A :=
      ((continuous_const.sub (continuous_norm.pow 2)).sub
        (((continuous_const.sub continuous_norm).pow 2).div_const (1 - t))).continuousOn
    have hrad_rpow : ContinuousOn
        (fun w : ℂ ↦ (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α) A :=
      hrad_cont.rpow_const fun w hw ↦ Or.inl
        (radial_hilbertMajorant_pos ht1 hw.2 (mem_ball_zero_iff.mp hw.1)).ne'
    have hfp_cont : ContinuousOn (fun w : ℂ ↦ ‖f w‖ ^ p) A := by
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
      exact (f.continuousOn.mono hA_sub).norm.rpow_const fun _ _ ↦ Or.inr hp0.le
    have hw_rpow : ContinuousOn (fun w : ℂ ↦ ‖w‖ ^ (p - 4 - 2 * α)) A :=
      continuous_norm.continuousOn.rpow_const fun w hw ↦
        Or.inl (lt_trans (div_pos ht0 h2t) hw.2).ne'
    exact (hrad_rpow.mul hfp_cont).mul hw_rpow
  have hG_meas : AEStronglyMeasurable G (diskAreaMeasure.restrict A) := by
    have hres : diskAreaMeasure.restrict A = ENNReal.ofReal Real.pi⁻¹ • volume.restrict A := by
      rw [diskAreaMeasure_def, Measure.restrict_smul, Measure.restrict_restrict hA_meas,
        inter_eq_left.mpr hA_sub]
    rw [hres]
    exact (hG_cont.aestronglyMeasurable hA_meas).smul_measure _
  let C : ℝ := max 1 ((t / (2 - t)) ^ (p - 4 - 2 * α))
  have hf_int : Integrable (fun w ↦ C * (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α)) diskAreaMeasure := by
    have hf0 : Integrable (fun w ↦ ‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) diskAreaMeasure :=
      (integrable_weightedDiskAreaMeasure_iff.mp f.integrable_norm_rpow).congr
        (ae_mem_ball_diskAreaMeasure.mono fun w _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
    exact hf0.const_mul C
  refine (hf_int.integrableOn (s := A)).mono' hG_meas ?_
  filter_upwards [ae_restrict_mem hA_meas] with w hw
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  have hrad_pos : 0 < 1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t) :=
    radial_hilbertMajorant_pos ht1 hw.2 hw_lt
  have hrad_le : (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α ≤ (1 - ‖w‖ ^ 2) ^ α :=
    Real.rpow_le_rpow hrad_pos.le
      (by linarith [div_nonneg (sq_nonneg (1 - ‖w‖)) h1t.le]) hα0
  have hpow_le : ‖w‖ ^ (p - 4 - 2 * α) ≤ C := by
    rcases le_or_gt (p - 4 - 2 * α) 0 with hexp | hexp
    · exact (Real.rpow_le_rpow_of_nonpos (div_pos ht0 h2t) hw.2.le hexp).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_one (norm_nonneg w) hw_lt.le hexp.le).trans (le_max_left _ _)
  have hG_nn : 0 ≤ G w := mul_nonneg (mul_nonneg (Real.rpow_nonneg hrad_pos.le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.norm_of_nonneg hG_nn]
  calc G w ≤ (1 - ‖w‖ ^ 2) ^ α * ‖f w‖ ^ p * C := by
        dsimp only [G]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hrad_le (Real.rpow_nonneg (norm_nonneg _) _))
          hpow_le (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg w]) _)
            (Real.rpow_nonneg (norm_nonneg _) _))
    _ = C * (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) := by ring

/-- Radial annulus upper bound for `‖hilbertWeightedCompCLM p α ht0 ht1 f‖ ^ p` when `0 ≤ α`
(Karapetrović 2018 / Bao--Tian--Wulan):
`‖T_t f‖ ^ p` is bounded above by `(t ^ (α + 2 - p) / (1 - t) ^ (α + 2))` times the
`diskAreaMeasure` integral of
`(1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4 - 2 * α)` over the
annulus `{w ∈ ball (0 : ℂ) 1 | t / (2 - t) < ‖w‖}`. -/
theorem norm_rpow_hilbertWeightedCompCLM_le_of_nonneg [Fact (-1 < α)] (hα0 : 0 ≤ α) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (f : DiskWeightedBergmanSpace p α) :
    ‖hilbertWeightedCompCLM p α ht0 ht1 f‖ ^ p ≤
      (t ^ (α + 2 - p) / (1 - t) ^ (α + 2)) *
        ∫ w in {w ∈ ball (0 : ℂ) 1 | t / (2 - t) < ‖w‖},
          (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α * ‖f w‖ ^ p *
            ‖w‖ ^ (p - 4 - 2 * α) ∂diskAreaMeasure := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h2t : 0 < 2 - t := by linarith
  have hc_nn : 0 ≤ t ^ (α + 2 - p) / (1 - t) ^ (α + 2) :=
    div_nonneg (Real.rpow_pos_of_pos ht0 (α + 2 - p)).le (Real.rpow_pos_of_pos h1t (α + 2)).le
  let A : Set ℂ := {w ∈ ball (0 : ℂ) 1 | t / (2 - t) < ‖w‖}
  let G₁ : ℂ → ℝ := fun w ↦ hilbertImageWeight t w ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4)
  let G₂ : ℂ → ℝ := fun w ↦
    (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4 - 2 * α)
  have hsub : hilbertImageDisk t ⊆ A := hilbertImageDisk_subset_annulus ht1
  have hG₁_int : IntegrableOn G₁ (hilbertImageDisk t) diskAreaMeasure :=
    integrableOn_hilbertImageDisk_norm_rpow ht0 ht1 f
  have hG₂_int : IntegrableOn G₂ A diskAreaMeasure :=
    integrableOn_hilbertAnnulus_norm_rpow hα0 ht0 ht1 f
  have hpt : ∀ w ∈ hilbertImageDisk t, G₁ w ≤ G₂ w := fun w hw ↦ by
    have hw_ann := hsub hw
    have hw_pos : 0 < ‖w‖ := lt_trans (div_pos ht0 h2t) hw_ann.2
    have hrad_pos : 0 < 1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t) :=
      radial_hilbertMajorant_pos ht1 hw_ann.2 (mem_ball_zero_iff.mp hw_ann.1)
    have hgt_pos : 0 < hilbertImageWeight t w := hilbertImageWeight_pos_of_mem ht0 ht1 hw
    have hgt_rpow : hilbertImageWeight t w ^ α ≤
        ‖w‖ ^ (-2 * α) * (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α := by
      have h1 := Real.rpow_le_rpow hgt_pos.le (hilbertImageWeight_le_radial ht0 ht1 hw) hα0
      rwa [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg w) _) hrad_pos.le,
        ← Real.rpow_mul (norm_nonneg w)] at h1
    have hmul := mul_le_mul_of_nonneg_right hgt_rpow
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg (f w)) p)
        (Real.rpow_nonneg (norm_nonneg w) (p - 4)))
    have hw_combine : ‖w‖ ^ (-2 * α) * (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α *
        (‖f w‖ ^ p * ‖w‖ ^ (p - 4)) = G₂ w := by
      have hexp : ‖w‖ ^ (-2 * α) * ‖w‖ ^ (p - 4) = ‖w‖ ^ (p - 4 - 2 * α) := by
        rw [← Real.rpow_add hw_pos]; congr 1; ring
      dsimp only [G₂]
      calc ‖w‖ ^ (-2 * α) * (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α *
            (‖f w‖ ^ p * ‖w‖ ^ (p - 4))
          = (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α * ‖f w‖ ^ p *
              (‖w‖ ^ (-2 * α) * ‖w‖ ^ (p - 4)) := by ring
        _ = (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α * ‖f w‖ ^ p *
              ‖w‖ ^ (p - 4 - 2 * α) := by rw [hexp]
    dsimp only [G₁]
    linarith [hmul, hw_combine]
  have hD_meas : MeasurableSet (hilbertImageDisk t) := by
    rw [hilbertImageDisk_def]; exact isOpen_ball.measurableSet
  have hint_le_disk : ∫ w in hilbertImageDisk t, G₁ w ∂diskAreaMeasure ≤
      ∫ w in hilbertImageDisk t, G₂ w ∂diskAreaMeasure :=
    setIntegral_mono_on hG₁_int (hG₂_int.mono_set hsub) hD_meas hpt
  have hA_meas : MeasurableSet A :=
    (isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)).measurableSet
  have hG₂_nn : ∀ᵐ w ∂diskAreaMeasure.restrict A, 0 ≤ G₂ w := by
    filter_upwards [ae_restrict_mem hA_meas] with w hw
    have hrad_pos : 0 < 1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t) :=
      radial_hilbertMajorant_pos ht1 hw.2 (mem_ball_zero_iff.mp hw.1)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hrad_pos.le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_le_ann : ∫ w in hilbertImageDisk t, G₂ w ∂diskAreaMeasure ≤
      ∫ w in A, G₂ w ∂diskAreaMeasure :=
    setIntegral_mono_set hG₂_int hG₂_nn (Eventually.of_forall hsub)
  rw [norm_rpow_hilbertWeightedCompCLM_eq ht0 ht1 f]
  exact mul_le_mul_of_nonneg_left (hint_le_disk.trans hint_le_ann) hc_nn

end ChangeOfVariables

end DiskWeightedBergmanSpace

end Complex
