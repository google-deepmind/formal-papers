module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Joukowsky Map and Open Bernstein Ellipses

This module defines the complex Joukowsky map $J(z) = (z + z^{-1}) / 2$ and the open Bernstein
ellipse $\mathcal{E}_\rho = J(\{z \in \mathbb{C} : \rho^{-1} < \|z\| < \rho\})$ with semi-axes
$a_\rho = (\rho + \rho^{-1}) / 2$ and $b_\rho = (\rho - \rho^{-1}) / 2$. We prove complex
differentiability of $J$ away from the origin, characterize its two-sheeted fibers, establish the
Cartesian equation $((\mathrm{Re}\,w) / a_\rho)^2 + ((\mathrm{Im}\,w) / b_\rho)^2 < 1$ of
$\mathcal{E}_\rho$ for $\rho > 1$, identify the image of the unit circle with $[-1, 1] \subset
\mathbb{C}$, show that $J$ restricts to a bijection from the outer annulus $\{1 < \|z\| < \rho\}$
onto $\mathcal{E}_\rho \setminus [-1, 1]$, and prove the Joukowsky-Chebyshev Laurent identity
$T_k(J(z)) = (z^k + z^{-k}) / 2$ for all $z \neq 0$ and $k \in \mathbb{Z}$.

## Main declarations

* `Complex.joukowsky`: the Joukowsky map $z \mapsto (z + z^{-1}) / 2$ on $\mathbb{C}$.
* `Complex.differentiableAt_joukowsky`, `Complex.differentiableOn_joukowsky`: complex
  differentiability of `Complex.joukowsky` away from $0$.
* `Complex.joukowsky_eq_joukowsky_iff`: fiber characterization $J(z) = J(w) \leftrightarrow
  z = w \lor z w = 1$ for $z, w \neq 0$.
* `Complex.bernsteinSemiMajor`, `Complex.bernsteinSemiMinor`: the semi-axes
  $(\rho + \rho^{-1}) / 2$ and $(\rho - \rho^{-1}) / 2$ of the Bernstein ellipse.
* `Complex.bernsteinEllipse`: the open Bernstein ellipse $\mathcal{E}_\rho$.
* `Complex.mem_bernsteinEllipse_iff`, `Complex.isOpen_bernsteinEllipse`,
  `Complex.zero_mem_bernsteinEllipse`, `Complex.ofReal_bernsteinSemiMajor_notMem_bernsteinEllipse`:
  the Cartesian ellipse inequality, openness of $\mathcal{E}_\rho$, and positive/negative
  membership witnesses for $\rho > 1$.
* `Complex.image_joukowsky_sphere_one`, `Complex.ofReal_Icc_subset_bernsteinEllipse`: unit-circle
  surjection onto $[-1, 1]$ and inclusion $[-1, 1] \subseteq \mathcal{E}_\rho$.
* `Complex.bijOn_joukowsky_annulus`: bijectivity of `Complex.joukowsky` from
  $\{1 < \|z\| < \rho\}$ onto $\mathcal{E}_\rho \setminus [-1, 1]$.
* `Complex.eval_chebyshevT_joukowsky`: the Joukowsky-Chebyshev identity
  $T_k(J(z)) = (z^k + z^{-k}) / 2$ for $z \neq 0$ and $k \in \mathbb{Z}$.

## References

* Tolga Birkandan, *Solutions of a charged scalar field in five-dimensional helicoid solution
  with electromagnetic field*, arXiv:2204.10627 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

/-! ### The Joukowsky map -/

/-- The Joukowsky map $z \mapsto (z + z^{-1}) / 2$ on the complex plane. -/
noncomputable def joukowsky (z : ℂ) : ℂ := (z + z⁻¹) / 2

/-- Explicit formula for `Complex.joukowsky`. -/
theorem joukowsky_def (z : ℂ) : joukowsky z = (z + z⁻¹) / 2 := by rfl

/-- The totalized Joukowsky map evaluates to $0$ at $0$ (using $0^{-1} = 0$). -/
@[simp, grind =]
theorem joukowsky_zero : joukowsky 0 = 0 := by
  simp [joukowsky]

/-- Inversion symmetry $J(z^{-1}) = J(z)$ of the Joukowsky map. -/
@[simp, grind =]
theorem joukowsky_inv (z : ℂ) : joukowsky z⁻¹ = joukowsky z := by
  simp [joukowsky, add_comm]

/-- Oddness $J(-z) = -J(z)$ of the Joukowsky map. -/
@[simp, grind =]
theorem joukowsky_neg (z : ℂ) : joukowsky (-z) = -joukowsky z := by
  rw [joukowsky, joukowsky, inv_neg]
  ring

/-- The Joukowsky map fixes $1$: $J(1) = 1$. -/
@[simp, grind =]
theorem joukowsky_one : joukowsky 1 = 1 := by
  norm_num [joukowsky]

/-- The Joukowsky map fixes $-1$: $J(-1) = -1$. -/
@[grind =]
theorem joukowsky_neg_one : joukowsky (-1) = -1 := by
  simp

/-- The Joukowsky map commutes with complex conjugation: $J(\bar{z}) = \overline{J(z)}$. -/
@[simp, grind =]
theorem joukowsky_conj (z : ℂ) : joukowsky (starRingEnd ℂ z) = starRingEnd ℂ (joukowsky z) := by
  rw [joukowsky, joukowsky, map_div₀, map_add, map_inv₀, map_ofNat]

/-- On the unit circle $z = e^{i\theta}$ ($\theta \in \mathbb{R}$), the Joukowsky map evaluates to
$\cos \theta$. -/
@[simp, grind =]
theorem joukowsky_exp_ofReal_mul_I (θ : ℝ) :
    joukowsky (Complex.exp (θ * Complex.I)) = (Real.cos θ : ℂ) := by
  rw [joukowsky, ← Complex.exp_neg, ← neg_mul, Complex.ofReal_cos, Complex.cos]

/-- The Joukowsky map is complex differentiable at every nonzero point. -/
theorem differentiableAt_joukowsky {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ joukowsky z :=
  (differentiableAt_id.add (differentiableAt_inv hz)).div_const 2

/-- The Joukowsky map is complex differentiable on any subset of $\mathbb{C}$ avoiding $0$. -/
theorem differentiableOn_joukowsky {s : Set ℂ} (hs : (0 : ℂ) ∉ s) :
    DifferentiableOn ℂ joukowsky s :=
  fun _ hz ↦ (differentiableAt_joukowsky fun h0 ↦ hs (h0 ▸ hz)).differentiableWithinAt

/-- Two nonzero complex numbers have the same Joukowsky image if and only if they are equal or
multiplicative inverses of one another. -/
theorem joukowsky_eq_joukowsky_iff {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    joukowsky z = joukowsky w ↔ z = w ∨ z * w = 1 := by
  have hdiff : joukowsky z - joukowsky w = (z - w) * (z * w - 1) / (2 * z * w) := by
    rw [joukowsky_def, joukowsky_def]
    field_simp
    ring
  have h2zw : 2 * z * w ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hz) hw
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_iff_left h2zw

/-! ### Bernstein semi-axes -/

/-- The semi-major axis $(\rho + \rho^{-1}) / 2$ of the Bernstein ellipse of parameter $\rho$. -/
noncomputable def bernsteinSemiMajor (ρ : ℝ) : ℝ := (ρ + ρ⁻¹) / 2

/-- Explicit formula for `Complex.bernsteinSemiMajor`. -/
theorem bernsteinSemiMajor_def (ρ : ℝ) : bernsteinSemiMajor ρ = (ρ + ρ⁻¹) / 2 := by rfl

/-- The totalized semi-major axis evaluates to $0$ at $\rho = 0$. -/
@[simp, grind =]
theorem bernsteinSemiMajor_zero : bernsteinSemiMajor 0 = 0 := by
  simp [bernsteinSemiMajor]

/-- At $\rho = 1$, the Bernstein semi-major axis equals $1$. -/
@[simp, grind =]
theorem bernsteinSemiMajor_one : bernsteinSemiMajor 1 = 1 := by
  norm_num [bernsteinSemiMajor]

/-- Inversion symmetry $a_{\rho^{-1}} = a_\rho$ of the Bernstein semi-major axis. -/
@[simp, grind =]
theorem bernsteinSemiMajor_inv (ρ : ℝ) : bernsteinSemiMajor ρ⁻¹ = bernsteinSemiMajor ρ := by
  simp [bernsteinSemiMajor, add_comm]

/-- Oddness $a_{-\rho} = -a_\rho$ of the Bernstein semi-major axis. -/
@[simp, grind =]
theorem bernsteinSemiMajor_neg (ρ : ℝ) : bernsteinSemiMajor (-ρ) = -bernsteinSemiMajor ρ := by
  rw [bernsteinSemiMajor, bernsteinSemiMajor, inv_neg]
  ring

/-- For $\rho > 0$, the Bernstein semi-major axis $(\rho + \rho^{-1}) / 2$ is strictly positive. -/
theorem bernsteinSemiMajor_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < bernsteinSemiMajor ρ := by
  rw [bernsteinSemiMajor_def]
  positivity

/-- For $\rho > 1$, the Bernstein semi-major axis $(\rho + \rho^{-1}) / 2$ strictly exceeds $1$. -/
theorem one_lt_bernsteinSemiMajor {ρ : ℝ} (hρ : 1 < ρ) : 1 < bernsteinSemiMajor ρ := by
  have h0 : 0 < ρ := zero_lt_one.trans hρ
  have hsub : bernsteinSemiMajor ρ - 1 = (ρ - 1) ^ 2 / (2 * ρ) := by
    rw [bernsteinSemiMajor_def]
    field_simp
    ring
  have hpos : 0 < (ρ - 1) ^ 2 / (2 * ρ) :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hρ)) (mul_pos two_pos h0)
  linarith

/-- The semi-minor axis $(\rho - \rho^{-1}) / 2$ of the Bernstein ellipse of parameter $\rho$. -/
noncomputable def bernsteinSemiMinor (ρ : ℝ) : ℝ := (ρ - ρ⁻¹) / 2

/-- Explicit formula for `Complex.bernsteinSemiMinor`. -/
theorem bernsteinSemiMinor_def (ρ : ℝ) : bernsteinSemiMinor ρ = (ρ - ρ⁻¹) / 2 := by rfl

/-- The totalized semi-minor axis evaluates to $0$ at $\rho = 0$. -/
@[simp, grind =]
theorem bernsteinSemiMinor_zero : bernsteinSemiMinor 0 = 0 := by
  simp [bernsteinSemiMinor]

/-- At $\rho = 1$, the Bernstein semi-minor axis degenerates to $0$. -/
@[simp, grind =]
theorem bernsteinSemiMinor_one : bernsteinSemiMinor 1 = 0 := by
  norm_num [bernsteinSemiMinor]

/-- Inversion antisymmetry $b_{\rho^{-1}} = -b_\rho$ of the Bernstein semi-minor axis. -/
@[simp, grind =]
theorem bernsteinSemiMinor_inv (ρ : ℝ) : bernsteinSemiMinor ρ⁻¹ = -bernsteinSemiMinor ρ := by
  rw [bernsteinSemiMinor, bernsteinSemiMinor, inv_inv]
  ring

/-- Oddness $b_{-\rho} = -b_\rho$ of the Bernstein semi-minor axis. -/
@[simp, grind =]
theorem bernsteinSemiMinor_neg (ρ : ℝ) : bernsteinSemiMinor (-ρ) = -bernsteinSemiMinor ρ := by
  rw [bernsteinSemiMinor, bernsteinSemiMinor, inv_neg]
  ring

/-- For $\rho > 1$, the Bernstein semi-minor axis $(\rho - \rho^{-1}) / 2$ is strictly positive. -/
theorem bernsteinSemiMinor_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < bernsteinSemiMinor ρ := by
  rw [bernsteinSemiMinor_def]
  have hinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  linarith

/-- Confocal semi-axis identity $a_\rho^2 - b_\rho^2 = 1$ for every $\rho \neq 0$. -/
theorem bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq {ρ : ℝ} (hρ : ρ ≠ 0) :
    bernsteinSemiMajor ρ ^ 2 - bernsteinSemiMinor ρ ^ 2 = 1 :=
  calc
    bernsteinSemiMajor ρ ^ 2 - bernsteinSemiMinor ρ ^ 2
      = ρ * ρ⁻¹ := by rw [bernsteinSemiMajor_def, bernsteinSemiMinor_def]; ring
    _ = 1 := mul_inv_cancel₀ hρ

private lemma bernsteinSemiMajor_lt_of_annulus {ρ r : ℝ} (hρ : 1 < ρ) (h₁ : ρ⁻¹ < r)
    (h₂ : r < ρ) : bernsteinSemiMajor r < bernsteinSemiMajor ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hr0 : 0 < r := (inv_pos.mpr hρ0).trans h₁
  have hmul : 1 < r * ρ := (inv_lt_iff_one_lt_mul₀ hρ0).mp h₁
  have hdiff : bernsteinSemiMajor ρ - bernsteinSemiMajor r =
      (ρ - r) * (r * ρ - 1) / (2 * ρ * r) := by
    rw [bernsteinSemiMajor_def, bernsteinSemiMajor_def]
    field_simp
    ring
  have hpos : 0 < (ρ - r) * (r * ρ - 1) / (2 * ρ * r) :=
    div_pos (mul_pos (sub_pos.mpr h₂) (sub_pos.mpr hmul)) (mul_pos (mul_pos two_pos hρ0) hr0)
  linarith

private lemma bernsteinSemiMajor_le_bernsteinSemiMajor {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    bernsteinSemiMajor x ≤ bernsteinSemiMajor y := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hmul : 1 ≤ x * y := by nlinarith
  have hdiff : bernsteinSemiMajor y - bernsteinSemiMajor x =
      (y - x) * (x * y - 1) / (2 * x * y) := by
    rw [bernsteinSemiMajor_def, bernsteinSemiMajor_def]
    field_simp
    ring
  have hnn : 0 ≤ (y - x) * (x * y - 1) / (2 * x * y) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hmul))
      (mul_pos (mul_pos two_pos hx0) hy0).le
  linarith

private lemma bernsteinSemiMinor_le_bernsteinSemiMinor {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    bernsteinSemiMinor x ≤ bernsteinSemiMinor y := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hdiff : bernsteinSemiMinor y - bernsteinSemiMinor x =
      (y - x) * (x * y + 1) / (2 * x * y) := by
    rw [bernsteinSemiMinor_def, bernsteinSemiMinor_def]
    field_simp
    ring
  have hnn : 0 ≤ (y - x) * (x * y + 1) / (2 * x * y) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (by positivity))
      (mul_pos (mul_pos two_pos hx) hy0).le
  linarith

private lemma joukowsky_re_eq {z : ℂ} (hz : z ≠ 0) :
    (joukowsky z).re = bernsteinSemiMajor ‖z‖ * (z.re / ‖z‖) := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [joukowsky_def, bernsteinSemiMajor_def]
  simp only [div_ofNat_re, add_re, inv_re, normSq_eq_norm_sq]
  field_simp

private lemma joukowsky_im_eq {z : ℂ} (hz : z ≠ 0) :
    (joukowsky z).im = bernsteinSemiMinor ‖z‖ * (z.im / ‖z‖) := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [joukowsky_def, bernsteinSemiMinor_def]
  simp only [div_ofNat_im, add_im, inv_im, normSq_eq_norm_sq]
  field_simp
  ring

private lemma sq_re_div_norm_add_sq_im_div_norm {z : ℂ} (hz : z ≠ 0) :
    (z.re / ‖z‖) ^ 2 + (z.im / ‖z‖) ^ 2 = 1 := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  rw [div_pow, div_pow, ← add_div, hnsq, div_self (pow_ne_zero 2 hr)]

private lemma exists_outer_annulus_joukowsky_eq {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ}
    (hw_seg : w ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1)
    (hw_ell : (w.re / bernsteinSemiMajor ρ) ^ 2 + (w.im / bernsteinSemiMinor ρ) ^ 2 < 1) :
    ∃ z : ℂ, (1 < ‖z‖ ∧ ‖z‖ < ρ) ∧ joukowsky z = w := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have ha_pos : 0 < bernsteinSemiMajor ρ := bernsteinSemiMajor_pos hρ0
  have hb_pos : 0 < bernsteinSemiMinor ρ := bernsteinSemiMinor_pos hρ
  let x : ℝ := w.re
  let y : ℝ := w.im
  let d₁ : ℝ := Real.sqrt ((x + 1) ^ 2 + y ^ 2)
  let d₂ : ℝ := Real.sqrt ((x - 1) ^ 2 + y ^ 2)
  have hd₁_nn : 0 ≤ d₁ := Real.sqrt_nonneg _
  have hd₂_nn : 0 ≤ d₂ := Real.sqrt_nonneg _
  have hd₁_sq : d₁ ^ 2 = (x + 1) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hd₂_sq : d₂ ^ 2 = (x - 1) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hd_gt : 2 < d₁ + d₂ := by
    have h1 : x + 1 ≤ d₁ := by nlinarith [sq_nonneg y]
    have h2 : 1 - x ≤ d₂ := by nlinarith [sq_nonneg y]
    by_contra! hle
    have eq1 : d₁ = x + 1 := by linarith
    have eq2 : d₂ = 1 - x := by linarith
    have hy0 : y = 0 := by nlinarith
    apply hw_seg
    refine ⟨x, ⟨by linarith, by linarith⟩, ?_⟩
    exact Complex.ext rfl hy0.symm
  let a : ℝ := (d₁ + d₂) / 2
  have ha1 : 1 < a := by change 1 < (d₁ + d₂) / 2; linarith
  have ha0 : 0 < a := zero_lt_one.trans ha1
  let b : ℝ := Real.sqrt (a ^ 2 - 1)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
  have hb_sq : b ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hx_eq : 4 * x = d₁ ^ 2 - d₂ ^ 2 := by linarith
  have hxy_eq : 2 * (x ^ 2 + y ^ 2 + 1) = d₁ ^ 2 + d₂ ^ 2 := by linarith
  have hab_poly : b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2 := by
    have ha_def : 2 * a = d₁ + d₂ := by ring
    linear_combination (x ^ 2 - a ^ 2) * hb_sq + a ^ 2 / 2 * hxy_eq -
      (x + (d₁ ^ 2 - d₂ ^ 2) / 4) / 4 * hx_eq -
      (2 * a + d₁ + d₂) * (2 * a ^ 2 - d₁ ^ 2 - d₂ ^ 2 + (d₁ - d₂) ^ 2 / 2) / 16 * ha_def
  have hab_one : (x / a) ^ 2 + (y / b) ^ 2 = 1 := by
    have ha_ne : a ≠ 0 := ha0.ne'
    have hb_ne : b ≠ 0 := hb0.ne'
    field_simp
    linarith
  let r : ℝ := a + b
  have hr1 : 1 < r := by change 1 < a + b; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hrinv : r⁻¹ = a - b := by
    refine inv_eq_of_mul_eq_one_right ?_
    change (a + b) * (a - b) = 1
    nlinarith
  have har : bernsteinSemiMajor r = a := by
    rw [bernsteinSemiMajor_def, hrinv]
    change (a + b + (a - b)) / 2 = a
    ring
  have hbr : bernsteinSemiMinor r = b := by
    rw [bernsteinSemiMinor_def, hrinv]
    change (a + b - (a - b)) / 2 = b
    ring
  have hr_lt : r < ρ := by
    by_contra! hρr
    have ha_le : bernsteinSemiMajor ρ ≤ a :=
      har ▸ bernsteinSemiMajor_le_bernsteinSemiMajor hρ.le hρr
    have hb_le : bernsteinSemiMinor ρ ≤ b :=
      hbr ▸ bernsteinSemiMinor_le_bernsteinSemiMinor hρ0 hρr
    have hxa : x ^ 2 / a ^ 2 ≤ x ^ 2 / bernsteinSemiMajor ρ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg x) (sq_pos_of_pos ha_pos)
        (pow_le_pow_left₀ ha_pos.le ha_le 2)
    have hyb : y ^ 2 / b ^ 2 ≤ y ^ 2 / bernsteinSemiMinor ρ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg y) (sq_pos_of_pos hb_pos)
        (pow_le_pow_left₀ hb_pos.le hb_le 2)
    have hab_div : x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1 := by
      simpa only [div_pow] using hab_one
    have hw_div : x ^ 2 / bernsteinSemiMajor ρ ^ 2 + y ^ 2 / bernsteinSemiMinor ρ ^ 2 < 1 := by
      simpa only [div_pow] using hw_ell
    linarith
  let z : ℂ := ⟨r * (x / a), r * (y / b)⟩
  have hnsq_z : normSq z = r ^ 2 := by
    rw [normSq_apply]
    calc
      r * (x / a) * (r * (x / a)) + r * (y / b) * (r * (y / b))
        = r ^ 2 * ((x / a) ^ 2 + (y / b) ^ 2) := by ring
      _ = r ^ 2 := by rw [hab_one, mul_one]
  have hnorm_z : ‖z‖ = r := by
    rw [norm_def, hnsq_z, Real.sqrt_sq hr0.le]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hnorm_z ▸ hr0.ne')
  refine ⟨z, ⟨hnorm_z.symm ▸ hr1, hnorm_z.symm ▸ hr_lt⟩, ?_⟩
  apply Complex.ext
  · rw [joukowsky_re_eq hz0, hnorm_z, har]
    change a * (r * (x / a) / r) = x
    have hr_ne : r ≠ 0 := hr0.ne'
    have ha_ne : a ≠ 0 := ha0.ne'
    field_simp
  · rw [joukowsky_im_eq hz0, hnorm_z, hbr]
    change b * (r * (y / b) / r) = y
    have hr_ne : r ≠ 0 := hr0.ne'
    have hb_ne : b ≠ 0 := hb0.ne'
    field_simp

/-! ### Open Bernstein ellipses and conformal mapping geometry -/

/-- The open Bernstein ellipse $\mathcal{E}_\rho$, defined as the image under `Complex.joukowsky`
of the open concentric annulus $\{z \in \mathbb{C} : \rho^{-1} < \|z\| < \rho\}$. -/
noncomputable def bernsteinEllipse (ρ : ℝ) : Set ℂ :=
  joukowsky '' {z : ℂ | ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ}

/-- Explicit set-image formula for `Complex.bernsteinEllipse`. -/
theorem bernsteinEllipse_def (ρ : ℝ) :
    bernsteinEllipse ρ = joukowsky '' {z : ℂ | ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ} := by rfl

/-- Every point in the open annulus $\{\rho^{-1} < \|z\| < \rho\}$ maps into
`Complex.bernsteinEllipse ρ` under `Complex.joukowsky`. -/
theorem joukowsky_mem_bernsteinEllipse {ρ : ℝ} {z : ℂ} (h₁ : ρ⁻¹ < ‖z‖) (h₂ : ‖z‖ < ρ) :
    joukowsky z ∈ bernsteinEllipse ρ :=
  ⟨z, ⟨h₁, h₂⟩, rfl⟩

/-- For $\rho \le 1$, the open annulus $\{\rho^{-1} < \|z\| < \rho\}$ is empty and hence so is
`Complex.bernsteinEllipse ρ`. -/
theorem bernsteinEllipse_eq_empty_of_le_one {ρ : ℝ} (hρ : ρ ≤ 1) : bernsteinEllipse ρ = ∅ := by
  rw [bernsteinEllipse_def, Set.image_eq_empty]
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨h₁, h₂⟩
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · linarith [norm_nonneg z]
  · have hinv : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ0).mpr hρ
    linarith

/-- The Joukowsky map sends the complex unit circle $\{z \in \mathbb{C} : \|z\| = 1\}$ onto the
real interval $[-1, 1] \subset \mathbb{C}$. -/
theorem image_joukowsky_sphere_one :
    joukowsky '' Metric.sphere (0 : ℂ) 1 = Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have hnsq : normSq z = 1 := by rw [normSq_eq_norm_sq, hz, one_pow]
    refine ⟨z.re, abs_le.mp (hz ▸ abs_re_le_norm z), ?_⟩
    apply Complex.ext <;> simp [joukowsky_def, inv_re, inv_im, hnsq]
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have hy_sq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
    have hnsq : normSq (⟨x, Real.sqrt (1 - x ^ 2)⟩ : ℂ) = 1 := by
      rw [normSq_apply]
      nlinarith
    have hnorm : ‖(⟨x, Real.sqrt (1 - x ^ 2)⟩ : ℂ)‖ = 1 := by
      rw [norm_def, hnsq, Real.sqrt_one]
    refine ⟨⟨x, Real.sqrt (1 - x ^ 2)⟩, mem_sphere_zero_iff_norm.mpr hnorm, ?_⟩
    apply Complex.ext <;> simp [joukowsky_def, inv_re, inv_im, hnsq]

/-- For $\rho > 1$, the real segment $[-1, 1] \subset \mathbb{C}$ is contained in the open
Bernstein ellipse `Complex.bernsteinEllipse ρ`. -/
theorem ofReal_Icc_subset_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    Complex.ofReal '' Set.Icc (-1 : ℝ) 1 ⊆ bernsteinEllipse ρ := by
  rw [← image_joukowsky_sphere_one, bernsteinEllipse_def]
  refine Set.image_mono fun z hz ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hz
  exact ⟨hz.symm ▸ inv_lt_one_of_one_lt₀ hρ, hz.symm ▸ hρ⟩

/-- Cartesian characterization of the open Bernstein ellipse $\mathcal{E}_\rho$ for $\rho > 1$:
$w \in \mathcal{E}_\rho$ if and only if
$((\mathrm{Re}\,w) / a_\rho)^2 + ((\mathrm{Im}\,w) / b_\rho)^2 < 1$. -/
theorem mem_bernsteinEllipse_iff {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ} :
    w ∈ bernsteinEllipse ρ ↔
      (w.re / bernsteinSemiMajor ρ) ^ 2 + (w.im / bernsteinSemiMinor ρ) ^ 2 < 1 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have ha_pos : 0 < bernsteinSemiMajor ρ := bernsteinSemiMajor_pos hρ0
  have hb_pos : 0 < bernsteinSemiMinor ρ := bernsteinSemiMinor_pos hρ
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hr0 : 0 < ‖z‖ := (inv_pos.mpr hρ0).trans hz1
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hr0.ne'
    have har_pos : 0 < bernsteinSemiMajor ‖z‖ := bernsteinSemiMajor_pos hr0
    have har_lt : bernsteinSemiMajor ‖z‖ < bernsteinSemiMajor ρ :=
      bernsteinSemiMajor_lt_of_annulus hρ hz1 hz2
    have ha_sq : bernsteinSemiMajor ‖z‖ ^ 2 < bernsteinSemiMajor ρ ^ 2 :=
      pow_lt_pow_left₀ har_lt har_pos.le two_ne_zero
    have hconf_ρ := bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq hρ0.ne'
    have hconf_r := bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq hr0.ne'
    have hcs := sq_re_div_norm_add_sq_im_div_norm hz0
    rw [joukowsky_re_eq hz0, joukowsky_im_eq hz0, div_pow, div_pow,
      div_add_div _ _ (pow_ne_zero 2 ha_pos.ne') (pow_ne_zero 2 hb_pos.ne'),
      div_lt_one (mul_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos hb_pos)), mul_pow, mul_pow]
    have hgap_eq :
        bernsteinSemiMajor ρ ^ 2 * bernsteinSemiMinor ρ ^ 2 -
          (bernsteinSemiMajor ‖z‖ ^ 2 * (z.re / ‖z‖) ^ 2 * bernsteinSemiMinor ρ ^ 2 +
            bernsteinSemiMajor ρ ^ 2 * (bernsteinSemiMinor ‖z‖ ^ 2 * (z.im / ‖z‖) ^ 2)) =
          (bernsteinSemiMajor ρ ^ 2 - bernsteinSemiMajor ‖z‖ ^ 2) *
            (bernsteinSemiMinor ρ ^ 2 + (z.im / ‖z‖) ^ 2) := by
      linear_combination
        -(bernsteinSemiMajor ‖z‖ ^ 2 * bernsteinSemiMinor ρ ^ 2) * hcs -
          (z.im / ‖z‖) ^ 2 * bernsteinSemiMajor ‖z‖ ^ 2 * hconf_ρ +
          (z.im / ‖z‖) ^ 2 * bernsteinSemiMajor ρ ^ 2 * hconf_r
    have hgap_pos : 0 < (bernsteinSemiMajor ρ ^ 2 - bernsteinSemiMajor ‖z‖ ^ 2) *
        (bernsteinSemiMinor ρ ^ 2 + (z.im / ‖z‖) ^ 2) :=
      mul_pos (sub_pos.mpr ha_sq) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb_pos) (sq_nonneg _))
    linarith
  · intro hw_ell
    by_cases hw_seg : w ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1
    · exact ofReal_Icc_subset_bernsteinEllipse hρ hw_seg
    · obtain ⟨z, ⟨hz1, hz2⟩, hzw⟩ := exists_outer_annulus_joukowsky_eq hρ hw_seg hw_ell
      exact ⟨z, ⟨(inv_lt_one_of_one_lt₀ hρ).trans hz1, hz2⟩, hzw⟩

/-- For $\rho > 1$, the open Bernstein ellipse `Complex.bernsteinEllipse ρ` is an open subset of
$\mathbb{C}$. -/
theorem isOpen_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) : IsOpen (bernsteinEllipse ρ) := by
  have hEq : bernsteinEllipse ρ =
      {w : ℂ | (w.re / bernsteinSemiMajor ρ) ^ 2 + (w.im / bernsteinSemiMinor ρ) ^ 2 < 1} :=
    Set.ext fun _ ↦ mem_bernsteinEllipse_iff hρ
  rw [hEq]
  exact isOpen_lt (by fun_prop) continuous_const

/-- For $\rho > 1$, the origin belongs to `Complex.bernsteinEllipse ρ`. -/
theorem zero_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) : (0 : ℂ) ∈ bernsteinEllipse ρ := by
  rw [mem_bernsteinEllipse_iff hρ]
  norm_num

/-- For $\rho > 1$, the major-axis vertex $a_\rho$ lies on the boundary of
`Complex.bernsteinEllipse ρ` and therefore does not belong to the open ellipse. -/
theorem ofReal_bernsteinSemiMajor_notMem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    (bernsteinSemiMajor ρ : ℂ) ∉ bernsteinEllipse ρ := by
  rw [mem_bernsteinEllipse_iff hρ]
  have ha : bernsteinSemiMajor ρ ≠ 0 := (bernsteinSemiMajor_pos (zero_lt_one.trans hρ)).ne'
  simp [div_self ha]

/-- For $\rho > 1$, the Joukowsky map restricts to a bijection from the outer open annulus
$\{z \in \mathbb{C} : 1 < \|z\| < \rho\}$ onto the slit Bernstein ellipse
$\mathcal{E}_\rho \setminus [-1, 1]$. -/
theorem bijOn_joukowsky_annulus {ρ : ℝ} (hρ : 1 < ρ) :
    Set.BijOn joukowsky {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < ρ}
      (bernsteinEllipse ρ \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)) := by
  refine ⟨fun z ⟨hz1, hz2⟩ ↦ ⟨?_, ?_⟩, fun z₁ ⟨hz₁, _⟩ z₂ ⟨hz₂, _⟩ heq ↦ ?_,
    fun w ⟨hwE, hwS⟩ ↦ ?_⟩
  · exact ⟨z, ⟨(inv_lt_one_of_one_lt₀ hρ).trans hz1, hz2⟩, rfl⟩
  · rw [← image_joukowsky_sphere_one]
    rintro ⟨u, hu, hzu⟩
    rw [mem_sphere_zero_iff_norm] at hu
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hz1).ne'
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
    rcases (joukowsky_eq_joukowsky_iff hz0 hu0).mp hzu.symm with rfl | hmul
    · linarith
    · have h1 : ‖z‖ = 1 := by simpa [hu] using congr_arg Norm.norm hmul
      linarith
  · have hz₁0 : z₁ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hz₁).ne'
    have hz₂0 : z₂ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hz₂).ne'
    rcases (joukowsky_eq_joukowsky_iff hz₁0 hz₂0).mp heq with h | hmul
    · exact h
    · have h1 : ‖z₁‖ * ‖z₂‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      nlinarith
  · rcases hwE with ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hρ0 : 0 < ρ := zero_lt_one.trans hρ
    have hz_pos : 0 < ‖z‖ := (inv_pos.mpr hρ0).trans hz1
    rcases lt_trichotomy 1 ‖z‖ with hlt | heq | hgt
    · exact ⟨z, ⟨hlt, hz2⟩, rfl⟩
    · exfalso
      apply hwS
      rw [← image_joukowsky_sphere_one]
      exact ⟨z, mem_sphere_zero_iff_norm.mpr heq.symm, rfl⟩
    · refine ⟨z⁻¹, ⟨?_, ?_⟩, joukowsky_inv z⟩
      · rw [norm_inv]
        exact (one_lt_inv₀ hz_pos).mpr hgt
      · rw [norm_inv]
        exact (inv_lt_comm₀ hρ0 hz_pos).mp hz1

/-! ### Joukowsky-Chebyshev identity -/

/-- Evaluating the $k$-th Chebyshev polynomial of the first kind $T_k$ ($k \in \mathbb{Z}$) at
`Complex.joukowsky z` for $z \neq 0$ yields $(z^k + z^{-k}) / 2$. -/
theorem eval_chebyshevT_joukowsky {z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    (Polynomial.Chebyshev.T ℂ k).eval (joukowsky z) = (z ^ k + z ^ (-k)) / 2 := by
  induction k using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp [joukowsky_def]
  | add_two n ih1 ih2 =>
    rw [Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      ih1, ih2]
    rw [joukowsky_def]
    have h1 : z ^ ((n : ℤ) + 1) = z ^ (n : ℤ) * z := by
      rw [zpow_add₀ hz, zpow_one]
    have h2 : z ^ ((n : ℤ) + 2) = z ^ (n : ℤ) * z ^ 2 := by
      rw [zpow_add₀ hz]
      norm_cast
    have h3 : z ^ (-((n : ℤ) + 1)) = (z ^ (n : ℤ))⁻¹ * z⁻¹ := by
      rw [neg_add, zpow_add₀ hz, zpow_neg, zpow_neg, zpow_one]
    have h4 : z ^ (-((n : ℤ) + 2)) = (z ^ (n : ℤ))⁻¹ * (z⁻¹) ^ 2 := by
      rw [neg_add, zpow_add₀ hz, zpow_neg, zpow_neg]
      norm_cast
      rw [inv_pow]
    have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    rw [h1, h2, h3, h4, zpow_neg]
    linear_combination (z ^ (n : ℤ) + (z ^ (n : ℤ))⁻¹) / 2 * hz1
  | neg n ih =>
    rw [Polynomial.Chebyshev.T_neg, ih, neg_neg, add_comm]

end Complex
