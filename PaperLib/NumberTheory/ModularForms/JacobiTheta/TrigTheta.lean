module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta

import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import PaperLib.Analysis.QCalculus.QGauss

/-!
# Trigonometric Odd Jacobi Theta Function: Series, Products, and Periodicity

This module develops the trigonometric-argument odd Jacobi theta function $\theta_1(z \mid \tau)$
on $\mathbb{C} \times \mathbb{H}$, its infinite $q$-Pochhammer product representations, and its
exact bridge to `UpperHalfPlane.jacobiOddTheta` together with entireness, quasi-periodicity,
zero locus, and simple-zero derivative formula at $z = 0$.

## Main declarations

- `jacobiTheta₁`, `jacobiTheta₁_def`, `jacobiTheta₁_zero`, `jacobiTheta₁_neg`: the
  trigonometric-argument odd Jacobi theta function $\theta_1(z \mid \tau)$, with its vanishing at
  $z = 0$ and oddness in $z$.
- `summable_norm_jacobiTheta₁_term`, `summable_jacobiTheta₁_term`,
  `jacobiTheta₁_eq_two_mul_tsum_sq`, `tsum_int_sin_eq_two_mul_tsum_nat`: absolute summability,
  square-exponent series form, and bilateral sine series equivalence for $\mathrm{Im}\,\tau > 0$.
- `jacobiTheta₁_eq_mul_qPochhammerInf_exp`, `jacobiTheta₁_eq_two_sin_mul_qPochhammerInf`,
  `tsum_nat_sin_eq_sin_mul_qPochhammerInf`: Jacobi triple product factorizations in terms of
  `TauCeti.qPochhammerInf`.
- `jacobiTheta₁_eq_neg_jacobiOddTheta`, `differentiable_jacobiTheta₁_fst`,
  `jacobiTheta₁_add_pi`, `jacobiTheta₁_add_pi_mul_tau`, `jacobiTheta₁_eq_zero_iff`,
  `jacobiTheta₁_ne_zero_of_im_mem_Ioo`: bridge to `UpperHalfPlane.jacobiOddTheta`, entireness,
  quasi-periodicity, exact zero locus, and open-strip nonvanishing.
- `deriv_jacobiTheta₁_zero`, `deriv_jacobiTheta₁_zero_ne_zero`: exact product evaluation and
  nonvanishing of $\theta_1'(0 \mid \tau)$.

## References

* Shruthi C. Bhat, B. R. Srivatsa Kumar, *On Ramanujan's Continued Fractions of Orders Five,
  Ten, and Twenty and Associated Lambert Series Identities*, arXiv:2601.10752 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped Real UpperHalfPlane

/-! ### Definition and Series Identities -/

/-- The trigonometric-argument odd Jacobi theta function $\theta_1(z \mid \tau)$, defined for
$z, \tau \in \mathbb{C}$ by
$2 e^{\pi i \tau / 4} \sum_{n = 0}^\infty (-1)^n e^{2\pi i \tau n(n+1)/2} \sin((2n+1)z)$. -/
def jacobiTheta₁ (z τ : ℂ) : ℂ :=
  2 * cexp (2 * π * I * τ / 8) *
    ∑' n : ℕ, (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
      Complex.sin ((2 * n + 1 : ℂ) * z)

/-- Defining series expansion of `jacobiTheta₁`. -/
theorem jacobiTheta₁_def (z τ : ℂ) :
    jacobiTheta₁ z τ =
      2 * cexp (2 * π * I * τ / 8) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
          Complex.sin ((2 * n + 1 : ℂ) * z) :=
  rfl

/-- At $z = 0$, the trigonometric-argument odd Jacobi theta function vanishes:
$\theta_1(0 \mid \tau) = 0$. -/
@[simp, grind =]
theorem jacobiTheta₁_zero (τ : ℂ) : jacobiTheta₁ 0 τ = 0 := by
  simp [jacobiTheta₁_def]

/-- Oddness of the trigonometric-argument odd Jacobi theta function:
$\theta_1(-z \mid \tau) = -\theta_1(z \mid \tau)$. -/
@[simp, grind =]
theorem jacobiTheta₁_neg (z τ : ℂ) : jacobiTheta₁ (-z) τ = -jacobiTheta₁ z τ := by
  rw [jacobiTheta₁_def, jacobiTheta₁_def, ← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [mul_neg, Complex.sin_neg]
  ring

private lemma norm_exp_two_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩

private lemma norm_exp_two_pi_I_mul_eq (τ : ℂ) :
    ‖cexp (2 * π * I * τ)‖ = Real.exp (-2 * π * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_assoc, Complex.I_im, Complex.I_re]

private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin]
  have hnorm : ‖(cexp (-w * I) - cexp (w * I)) * I / 2‖ =
      ‖cexp (-w * I) - cexp (w * I)‖ / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  rw [hnorm]
  have h1 : ‖cexp (-w * I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have h2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hle : ‖cexp (-w * I) - cexp (w * I)‖ ≤ Real.exp w.im + Real.exp (-w.im) := by
    calc ‖cexp (-w * I) - cexp (w * I)‖
        ≤ ‖cexp (-w * I)‖ + ‖cexp (w * I)‖ := norm_sub_le _ _
      _ = Real.exp w.im + Real.exp (-w.im) := by rw [h1, h2]
  have hboth : Real.exp w.im + Real.exp (-w.im) ≤ 2 * Real.exp |w.im| := by
    have h1' : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
    have h2' : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
    linarith
  linarith

private lemma nat_tri_ge_sq_div_two (n : ℕ) : (n : ℝ) ^ 2 / 2 ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) := by
  have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
  have hmul : (2 : ℝ) * ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' heven
  nlinarith

private lemma summable_norm_jacobiTheta₁_exp_bound {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℕ ↦
      Real.exp (-π * τ.im * (n : ℝ) ^ 2 + (2 * (n : ℝ) + 1) * |z.im|) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * |z.im| + 1) / (π * τ.im))
  have h0 : Summable fun n : ℕ ↦ Real.exp (-(n : ℝ) + |z.im|) := by
    have hs := (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1 : ℝ) < 0)).mul_right
      (Real.exp |z.im|)
    refine hs.congr fun n ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  refine (summable_nat_add_iff N).mp (h0.comp_injective (add_left_injective N)
    |>.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ Real.exp_le_exp.mpr ?_)
  have hπτ : 0 < π * τ.im := mul_pos Real.pi_pos hτ
  have hN1 : 2 * |z.im| + 1 ≤ π * τ.im * ((n + N : ℕ) : ℝ) := by
    have hnN : ((N : ℝ)) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n
    have hgt : 2 * |z.im| + 1 < π * τ.im * (N : ℝ) := (div_lt_iff₀' hπτ).mp hN
    nlinarith
  have hquad : (2 * |z.im| + 1) * ((n + N : ℕ) : ℝ) ≤ π * τ.im * ((n + N : ℕ) : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ ((n + N : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hfin : -π * τ.im * ((n + N : ℕ) : ℝ) ^ 2 + (2 * ((n + N : ℕ) : ℝ) + 1) * |z.im| ≤
      -((n + N : ℕ) : ℝ) + |z.im| := by linarith
  simpa [Nat.cast_add] using hfin

/-- Absolute summability of the defining sine series of `jacobiTheta₁ z τ` for `0 < τ.im`. -/
theorem summable_norm_jacobiTheta₁_term {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
        Complex.sin ((2 * n + 1 : ℂ) * z)‖ := by
  refine (summable_norm_jacobiTheta₁_exp_bound hτ z).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    norm_exp_two_pi_I_mul_eq]
  have hq : Real.exp (-2 * π * τ.im) ^ (n * (n + 1) / 2) =
      Real.exp (-2 * π * τ.im * ((n * (n + 1) / 2 : ℕ) : ℝ)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hsin : ‖Complex.sin ((2 * n + 1 : ℂ) * z)‖ ≤ Real.exp ((2 * (n : ℝ) + 1) * |z.im|) := by
    refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    have him : (((2 * (n : ℂ) + 1) * z).im) = (2 * (n : ℝ) + 1) * z.im := by
      have hre : (2 * (n : ℂ) + 1 : ℂ) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hre, Complex.im_ofReal_mul]
    rw [him, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)]
  have htri : -2 * π * τ.im * ((n * (n + 1) / 2 : ℕ) : ℝ) ≤ -π * τ.im * (n : ℝ) ^ 2 := by
    have hle := nat_tri_ge_sq_div_two n
    have hπτ : 0 ≤ π * τ.im := (mul_pos Real.pi_pos hτ).le
    nlinarith
  rw [hq]
  refine (mul_le_mul_of_nonneg_left hsin (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Summability of the defining sine series of `jacobiTheta₁ z τ` for `0 < τ.im`. -/
theorem summable_jacobiTheta₁_term {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
        Complex.sin ((2 * n + 1 : ℂ) * z) :=
  (summable_norm_jacobiTheta₁_term hτ z).of_norm

private lemma two_pi_I_tau_div_eight_add_tri (τ : ℂ) (n : ℕ) :
    cexp (2 * π * I * τ / 8) * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) =
      cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) := by
  have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
  have hmul : (2 : ℂ) * ((n * (n + 1) / 2 : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' heven
  rw [← exp_natCast_mul, ← Complex.exp_add]
  congr 1
  have hmul' : ((n * (n + 1) / 2 : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) / 2 := by
    rw [← hmul]
    ring
  rw [hmul']
  ring

/-- Square-exponent sine series representation of $\theta_1(z \mid \tau)$ for `0 < τ.im`:
$\theta_1(z \mid \tau) =
  2 \sum_{n = 0}^\infty (-1)^n e^{2\pi i (2n + 1)^2 \tau / 8} \sin((2n + 1) z)$. -/
theorem jacobiTheta₁_eq_two_mul_tsum_sq {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ =
      2 * ∑' n : ℕ,
        (-1 : ℂ) ^ n * cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
          Complex.sin ((2 * n + 1 : ℂ) * z) := by
  rw [jacobiTheta₁_def, mul_assoc, ← (summable_jacobiTheta₁_term hτ z).tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  calc cexp (2 * π * I * τ / 8) *
        ((-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
          Complex.sin ((2 * n + 1 : ℂ) * z))
      = (-1 : ℂ) ^ n * (cexp (2 * π * I * τ / 8) *
          cexp (2 * π * I * τ) ^ (n * (n + 1) / 2)) * Complex.sin ((2 * n + 1 : ℂ) * z) := by
          ring
    _ = (-1 : ℂ) ^ n * cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
          Complex.sin ((2 * n + 1 : ℂ) * z) := by
          rw [two_pi_I_tau_div_eight_add_tri]

private lemma int_tri_neg_add_one (n : ℕ) :
    (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) = (((n * (n + 1) : ℕ) : ℤ)) := by
    push_cast; ring
  rw [h1, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]

private lemma jacobiTheta₁_int_term_neg_add_one (z τ : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ (-((n : ℤ) + 1)) * cexp (2 * π * I * τ) ^ ((-((n : ℤ) + 1)) *
        (-((n : ℤ) + 1) + 1) / 2) * Complex.sin ((2 * (-((n : ℤ) + 1) : ℤ) + 1 : ℂ) * z) =
      (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
        Complex.sin ((2 * n + 1 : ℂ) * z) := by
  rw [int_tri_neg_add_one, zpow_natCast]
  have hsign : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = -((-1 : ℂ) ^ n) := by
    rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      ← inv_pow, inv_neg, inv_one, pow_succ]
    ring
  have hsin : Complex.sin ((2 * (-((n : ℤ) + 1) : ℤ) + 1 : ℂ) * z) =
      -Complex.sin ((2 * n + 1 : ℂ) * z) := by
    have harg : (2 * (-((n : ℤ) + 1) : ℤ) + 1 : ℂ) * z = -((2 * (n : ℂ) + 1) * z) := by
      push_cast
      ring
    rw [harg, Complex.sin_neg]
  rw [hsign, hsin]
  ring

/-- Bilateral sine series representation over `ℤ` equals twice the `ℕ`-indexed defining series
for `0 < τ.im` (pairing `n ≥ 0` with `-n - 1 < 0`). -/
theorem tsum_int_sin_eq_two_mul_tsum_nat {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
        Complex.sin ((2 * n + 1 : ℂ) * z)) =
      2 * ∑' n : ℕ, (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
        Complex.sin ((2 * n + 1 : ℂ) * z) := by
  let f : ℤ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
      Complex.sin ((2 * n + 1 : ℂ) * z)
  have hf_nat : Summable (fun n : ℕ ↦ f n) := by
    refine (summable_jacobiTheta₁_term hτ z).congr fun n ↦ ?_
    have hzpow : cexp (2 * π * I * τ) ^ ((n : ℤ) * ((n : ℤ) + 1) / 2) =
        cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) := by
      have h : (n : ℤ) * ((n : ℤ) + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
        have h' : (n : ℤ) * ((n : ℤ) + 1) = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; ring
        rw [h', show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]
      rw [h, zpow_natCast]
    simp [f, hzpow]
  have hf_neg : Summable (fun n : ℕ ↦ f (-(n + 1))) := by
    refine (summable_jacobiTheta₁_term hτ z).congr fun n ↦ ?_
    simpa [f] using (jacobiTheta₁_int_term_neg_add_one z τ n).symm
  have hf_int : Summable f := Summable.of_nat_of_neg_add_one hf_nat hf_neg
  change (∑' n : ℤ, f n) = _
  rw [← hf_int.hasSum.nat_add_neg_add_one.tsum_eq, two_mul,
    ← (summable_jacobiTheta₁_term hτ z).tsum_add (summable_jacobiTheta₁_term hτ z)]
  refine tsum_congr fun n ↦ ?_
  dsimp [f]
  have hneg : f (-((n : ℤ) + 1)) = (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
      Complex.sin ((2 * n + 1 : ℂ) * z) := jacobiTheta₁_int_term_neg_add_one z τ n
  have hpos : f (n : ℤ) = (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
      Complex.sin ((2 * n + 1 : ℂ) * z) := by
    have h : (n : ℤ) * ((n : ℤ) + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
      have h' : (n : ℤ) * ((n : ℤ) + 1) = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [h', show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]
    simp only [f, h, zpow_natCast, Int.cast_natCast]
  simpa only [Nat.cast_add, Nat.cast_one] using congrArg₂ (· + ·) hpos hneg

/-! ### Jacobi Triple Product Representations -/

private lemma int_tri_succ_nat (n : ℕ) :
    (((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (((n : ℤ) + 1) * ((n : ℤ) + 1 - 1)) = ((n * (n + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [h1, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]

private lemma int_tri_neg_nat (n : ℕ) :
    ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (-(n : ℤ)) * (-(n : ℤ) - 1) = ((n * (n + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [h1, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]

private lemma jtp_sin_pair_term (q : ℂ) (z : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ ((n : ℤ) + 1) * q ^ (((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) / 2) *
        cexp (2 * I * z) ^ ((n : ℤ) + 1) +
      (-1 : ℂ) ^ (-(n : ℤ)) * q ^ ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2) *
        cexp (2 * I * z) ^ (-(n : ℤ)) =
      -2 * I * cexp (I * z) * ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) *
        Complex.sin ((2 * n + 1 : ℂ) * z)) := by
  rw [int_tri_succ_nat, int_tri_neg_nat, zpow_natCast]
  have hs1 : (-1 : ℂ) ^ ((n : ℤ) + 1) = -((-1 : ℂ) ^ n) := by
    rw [zpow_add₀ (by norm_num), zpow_one, zpow_natCast]; ring
  have hs2 : (-1 : ℂ) ^ (-(n : ℤ)) = (-1 : ℂ) ^ n := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hs1, hs2]
  have hexp_lhs :
      -((-1 : ℂ) ^ n) * q ^ (n * (n + 1) / 2) * cexp (2 * I * z) ^ ((n : ℤ) + 1) +
        (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * cexp (2 * I * z) ^ (-(n : ℤ)) =
      (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) *
        (cexp (2 * I * z) ^ (-(n : ℤ)) - cexp (2 * I * z) ^ ((n : ℤ) + 1)) := by ring
  have hsin : -2 * I * cexp (I * z) * Complex.sin ((2 * n + 1 : ℂ) * z) =
      cexp (2 * I * z) ^ (-(n : ℤ)) - cexp (2 * I * z) ^ ((n : ℤ) + 1) := by
    rw [Complex.sin, zpow_neg, zpow_natCast, ← exp_natCast_mul, ← Complex.exp_neg,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      ← exp_natCast_mul]
    have ha1 : -(↑n * (2 * I * z)) = I * z + -((2 * (n : ℂ) + 1) * z) * I := by ring
    have ha2 : ↑(n + 1) * (2 * I * z) = I * z + (2 * (n : ℂ) + 1) * z * I := by
      push_cast; ring
    rw [ha1, ha2, Complex.exp_add, Complex.exp_add]
    have hI : I * I = -1 := Complex.I_mul_I
    calc -2 * I * cexp (I * z) * ((cexp (-((2 * (n : ℂ) + 1) * z) * I) -
            cexp ((2 * (n : ℂ) + 1) * z * I)) * I / 2)
        = -(I * I) * (cexp (I * z) * cexp (-((2 * (n : ℂ) + 1) * z) * I) -
            cexp (I * z) * cexp ((2 * (n : ℂ) + 1) * z * I)) := by ring
      _ = cexp (I * z) * cexp (-((2 * (n : ℂ) + 1) * z) * I) -
            cexp (I * z) * cexp ((2 * (n : ℂ) + 1) * z * I) := by
            rw [hI, neg_neg, one_mul]
  rw [hexp_lhs, ← hsin]
  ring

private lemma summable_jtp_shift {q w : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    Summable fun k : ℤ ↦ (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * w ^ k :=
  (QCalculus.summable_norm_jacobi_triple_product hq hw).of_norm

private lemma tsum_int_shift_one_nat_add_neg (f : ℤ → ℂ) (hf : Summable f) :
    ∑' k : ℤ, f k = ∑' n : ℕ, (f ((n : ℤ) + 1) + f (-(n : ℤ))) := by
  have hf' : Summable fun k : ℤ ↦ f (k + 1) := (Equiv.addRight (1 : ℤ)).summable_iff.mpr hf
  have h1 : ∑' k : ℤ, f k = ∑' k : ℤ, f (k + 1) :=
    ((Equiv.addRight (1 : ℤ)).tsum_eq f).symm
  rw [h1, ← hf'.hasSum.nat_add_neg_add_one.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hneg : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
  have hnat : ((n : ℕ) : ℤ) + 1 = (n : ℤ) + 1 := rfl
  rw [hneg, hnat]

/-- Jacobi triple product representation of $\theta_1(z \mid \tau)$ (`0 < τ.im`) using the
infinite $q$-Pochhammer factors `(q; q)_\infty`, `(e^{2iz}; q)_\infty`, and
`(q e^{-2iz}; q)_\infty`:
$\theta_1(z \mid \tau) =
  i q^{1/8} e^{-iz} (q; q)_\infty (e^{2iz}; q)_\infty (q e^{-2iz}; q)_\infty$. -/
theorem jacobiTheta₁_eq_mul_qPochhammerInf_exp {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ =
      I * cexp (2 * π * I * τ / 8) * cexp (-I * z) *
        TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) *
        TauCeti.qPochhammerInf (cexp (2 * I * z)) (cexp (2 * π * I * τ)) *
        TauCeti.qPochhammerInf (cexp (2 * π * I * τ) * cexp (-2 * I * z))
          (cexp (2 * π * I * τ)) := by
  set q : ℂ := cexp (2 * π * I * τ)
  set w : ℂ := cexp (2 * I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_mul_lt_one hτ
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hq_div_w : q / w = q * cexp (-2 * I * z) := by
    simp only [w, div_eq_mul_inv, ← Complex.exp_neg, neg_mul]
  have hjtp := QCalculus.tsum_jacobi_triple_product hq hw
  rw [hq_div_w] at hjtp
  have hs_jtp : Summable fun k : ℤ ↦ (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * w ^ k :=
    summable_jtp_shift hq hw
  have hsplit := tsum_int_shift_one_nat_add_neg
    (fun k : ℤ ↦ (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * w ^ k) hs_jtp
  have hpair : (fun n : ℕ ↦
      ((-1 : ℂ) ^ ((n : ℤ) + 1) * q ^ (((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) / 2) *
          w ^ ((n : ℤ) + 1) +
        (-1 : ℂ) ^ (-(n : ℤ)) * q ^ ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2) * w ^ (-(n : ℤ)))) =
      fun n : ℕ ↦ -2 * I * cexp (I * z) *
        ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * Complex.sin ((2 * n + 1 : ℂ) * z)) :=
    funext fun n ↦ jtp_sin_pair_term q z n
  rw [hpair, (summable_jacobiTheta₁_term hτ z).tsum_mul_left] at hsplit
  have hprod :
      -2 * I * cexp (I * z) *
          ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * Complex.sin ((2 * n + 1 : ℂ) * z) =
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf w q *
          TauCeti.qPochhammerInf (q * cexp (-2 * I * z)) q := by
    rw [← hsplit, hjtp]
  have hmult := congrArg (fun u : ℂ ↦ I * cexp (2 * π * I * τ / 8) * cexp (-I * z) * u) hprod
  have hleft :
      I * cexp (2 * π * I * τ / 8) * cexp (-I * z) *
        (-2 * I * cexp (I * z) *
          ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * Complex.sin ((2 * n + 1 : ℂ) * z)) =
        jacobiTheta₁ z τ := by
    rw [jacobiTheta₁_def]
    have hI2 : -(I * I) = 1 := by rw [Complex.I_mul_I, neg_neg]
    have hexp : cexp (-I * z) * cexp (I * z) = 1 := by
      rw [← Complex.exp_add, show -I * z + I * z = 0 by ring, Complex.exp_zero]
    calc I * cexp (2 * π * I * τ / 8) * cexp (-I * z) *
          (-2 * I * cexp (I * z) *
            ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * Complex.sin ((2 * n + 1 : ℂ) * z))
        = (-(I * I)) * (cexp (-I * z) * cexp (I * z)) * (2 * cexp (2 * π * I * τ / 8) *
            ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * Complex.sin ((2 * n + 1 : ℂ) * z)) :=
            by ring
      _ = 2 * cexp (2 * π * I * τ / 8) *
            ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * Complex.sin ((2 * n + 1 : ℂ) * z) :=
            by rw [hI2, hexp, one_mul, one_mul]
  rw [hleft] at hmult
  rw [hmult]
  ring

private lemma one_sub_exp_two_I_mul (z : ℂ) :
    1 - cexp (2 * I * z) = -2 * I * cexp (I * z) * Complex.sin z := by
  rw [Complex.sin]
  have h1 : cexp (I * z) * cexp (-z * I) = 1 := by
    rw [← Complex.exp_add, show I * z + -z * I = 0 by ring, Complex.exp_zero]
  have h2 : cexp (I * z) * cexp (z * I) = cexp (2 * I * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hI : I * I = -1 := Complex.I_mul_I
  calc 1 - cexp (2 * I * z)
      = cexp (I * z) * cexp (-z * I) - cexp (I * z) * cexp (z * I) := by rw [h1, h2]
    _ = -(I * I) * (cexp (I * z) * cexp (-z * I) - cexp (I * z) * cexp (z * I)) := by
          rw [hI, neg_neg, one_mul]
    _ = -2 * I * cexp (I * z) * ((cexp (-z * I) - cexp (z * I)) * I / 2) := by ring

/-- Factorized Jacobi triple product formula for $\theta_1(z \mid \tau)$ (`0 < τ.im`):
$\theta_1(z \mid \tau) = 2 e^{\pi i \tau / 4} \sin z \, (q; q)_\infty (q e^{2iz}; q)_\infty
  (q e^{-2iz}; q)_\infty$. -/
theorem jacobiTheta₁_eq_two_sin_mul_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ =
      2 * cexp (2 * π * I * τ / 8) * Complex.sin z *
        TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) *
        TauCeti.qPochhammerInf (cexp (2 * π * I * τ) * cexp (2 * I * z))
          (cexp (2 * π * I * τ)) *
        TauCeti.qPochhammerInf (cexp (2 * π * I * τ) * cexp (-2 * I * z))
          (cexp (2 * π * I * τ)) := by
  set q : ℂ := cexp (2 * π * I * τ)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_mul_lt_one hτ
  rw [jacobiTheta₁_eq_mul_qPochhammerInf_exp hτ z,
    TauCeti.qPochhammerInf_eq_mul_shift hq (cexp (2 * I * z)),
    mul_comm (cexp (2 * I * z)) q, one_sub_exp_two_I_mul z]
  have hI : I * I = -1 := Complex.I_mul_I
  have hexp : cexp (-I * z) * cexp (I * z) = 1 := by
    rw [← Complex.exp_add, show -I * z + I * z = 0 by ring, Complex.exp_zero]
  calc I * cexp (2 * π * I * τ / 8) * cexp (-I * z) * TauCeti.qPochhammerInf q q *
        ((-2 * I * cexp (I * z) * Complex.sin z) *
          TauCeti.qPochhammerInf (q * cexp (2 * I * z)) q) *
        TauCeti.qPochhammerInf (q * cexp (-2 * I * z)) q
      = (-(I * I)) * (cexp (-I * z) * cexp (I * z)) * (2 * cexp (2 * π * I * τ / 8) *
          Complex.sin z * TauCeti.qPochhammerInf q q *
          TauCeti.qPochhammerInf (q * cexp (2 * I * z)) q *
          TauCeti.qPochhammerInf (q * cexp (-2 * I * z)) q) := by ring
    _ = 2 * cexp (2 * π * I * τ / 8) * Complex.sin z * TauCeti.qPochhammerInf q q *
          TauCeti.qPochhammerInf (q * cexp (2 * I * z)) q *
          TauCeti.qPochhammerInf (q * cexp (-2 * I * z)) q := by
          rw [hI, neg_neg, hexp, mul_one, one_mul]

/-- Product-to-sum sine identity for `0 < τ.im`:
$2 \sum_{n = 0}^\infty (-1)^n q^{n(n+1)/2} \sin((2n+1)z) =
  2 \sin z \, (q; q)_\infty (q e^{2iz}; q)_\infty (q e^{-2iz}; q)_\infty$. -/
theorem tsum_nat_sin_eq_sin_mul_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    2 * (∑' n : ℕ, (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
        Complex.sin ((2 * n + 1 : ℂ) * z)) =
      2 * Complex.sin z *
        TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) *
        TauCeti.qPochhammerInf (cexp (2 * π * I * τ) * cexp (2 * I * z))
          (cexp (2 * π * I * τ)) *
        TauCeti.qPochhammerInf (cexp (2 * π * I * τ) * cexp (-2 * I * z))
          (cexp (2 * π * I * τ)) := by
  have h := jacobiTheta₁_eq_two_sin_mul_qPochhammerInf hτ z
  rw [jacobiTheta₁_def] at h
  have hexp : cexp (2 * π * I * τ / 8) ≠ 0 := Complex.exp_ne_zero _
  have h1 : cexp (2 * π * I * τ / 8) *
        (2 * ∑' n : ℕ, (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
          Complex.sin ((2 * n + 1 : ℂ) * z)) =
      cexp (2 * π * I * τ / 8) *
        (2 * Complex.sin z *
          TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) *
          TauCeti.qPochhammerInf (cexp (2 * π * I * τ) * cexp (2 * I * z))
            (cexp (2 * π * I * τ)) *
          TauCeti.qPochhammerInf (cexp (2 * π * I * τ) * cexp (-2 * I * z))
            (cexp (2 * π * I * τ))) := by
    calc cexp (2 * π * I * τ / 8) *
          (2 * ∑' n : ℕ, (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
            Complex.sin ((2 * n + 1 : ℂ) * z))
        = 2 * cexp (2 * π * I * τ / 8) *
            ∑' n : ℕ, (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
              Complex.sin ((2 * n + 1 : ℂ) * z) := by ring
      _ = 2 * cexp (2 * π * I * τ / 8) * Complex.sin z *
            TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) *
            TauCeti.qPochhammerInf (cexp (2 * π * I * τ) * cexp (2 * I * z))
              (cexp (2 * π * I * τ)) *
            TauCeti.qPochhammerInf (cexp (2 * π * I * τ) * cexp (-2 * I * z))
              (cexp (2 * π * I * τ)) := h
      _ = _ := by ring
  exact mul_left_cancel₀ hexp h1

/-! ### Bridge to `UpperHalfPlane.jacobiOddTheta` and Analytic Properties -/

private lemma hasSum_jacobiOddTheta_pair {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun n : ℕ ↦
      cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) +
      cexp (π * I * ((-((n : ℤ) + 1) : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((-((n : ℤ) + 1) : ℂ) + 1 / 2) * (z + 1 / 2)))
      ((⟨τ, hτ⟩ : ℍ).jacobiOddTheta z) := by
  simpa only [UpperHalfPlane.coe_mk, Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one]
    using (UpperHalfPlane.hasSum_jacobiOddTheta ⟨τ, hτ⟩ z).nat_add_neg_add_one

private lemma jacobiOddTheta_pair_term (τ z : ℂ) (n : ℕ) :
    cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) +
      cexp (π * I * ((-((n : ℤ) + 1) : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((-((n : ℤ) + 1) : ℂ) + 1 / 2) * (z + 1 / 2)) =
      -(2 * (-1 : ℂ) ^ n * cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
        Complex.sin ((2 * n + 1 : ℂ) * (π * z))) := by
  have hhalf_sq : ((-((n : ℤ) + 1) : ℂ) + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 := by
    push_cast; ring
  have hpi_n : cexp (2 * π * I * ((n : ℂ) + 1 / 2) * (1 / 2 : ℂ)) = (-1 : ℂ) ^ n * I := by
    have hadd : 2 * π * I * ((n : ℂ) + 1 / 2) * (1 / 2 : ℂ) =
        (n : ℂ) * (π * I) + (π / 2 : ℂ) * I := by ring
    rw [hadd, Complex.exp_add, exp_natCast_mul, Complex.exp_pi_mul_I,
      Complex.exp_pi_div_two_mul_I]
  have hpi_neg : cexp (2 * π * I * ((-((n : ℤ) + 1) : ℂ) + 1 / 2) * (1 / 2 : ℂ)) =
      -((-1 : ℂ) ^ n * I) := by
    have hadd : 2 * π * I * ((-((n : ℤ) + 1) : ℂ) + 1 / 2) * (1 / 2 : ℂ) =
        -(2 * π * I * ((n : ℂ) + 1 / 2) * (1 / 2 : ℂ)) := by push_cast; ring
    rw [hadd, Complex.exp_neg, hpi_n, mul_inv_rev, Complex.inv_I, ← inv_pow, inv_neg, inv_one]
    ring
  have h1 :
      cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) =
        cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) * ((-1 : ℂ) ^ n * I) *
          cexp (2 * π * I * ((n : ℂ) + 1 / 2) * z) := by
    rw [← hpi_n, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h2 :
      cexp (π * I * ((-((n : ℤ) + 1) : ℂ) + 1 / 2) ^ 2 * τ +
          2 * π * I * ((-((n : ℤ) + 1) : ℂ) + 1 / 2) * (z + 1 / 2)) =
        cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) * (-((-1 : ℂ) ^ n * I)) *
          cexp (-(2 * π * I * ((n : ℂ) + 1 / 2) * z)) := by
    rw [hhalf_sq, ← hpi_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, h2, Complex.sin]
  have ha1 : -((2 * (n : ℂ) + 1) * (π * z)) * I = -(2 * π * I * ((n : ℂ) + 1 / 2) * z) := by
    ring
  have ha2 : (2 * (n : ℂ) + 1) * (π * z) * I = 2 * π * I * ((n : ℂ) + 1 / 2) * z := by
    ring
  rw [ha1, ha2]
  have hI : I * I = -1 := Complex.I_mul_I
  calc cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) * ((-1 : ℂ) ^ n * I) *
          cexp (2 * π * I * ((n : ℂ) + 1 / 2) * z) +
        cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) * (-((-1 : ℂ) ^ n * I)) *
          cexp (-(2 * π * I * ((n : ℂ) + 1 / 2) * z))
      = (-1 : ℂ) ^ n * cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
          ((cexp (2 * π * I * ((n : ℂ) + 1 / 2) * z) -
            cexp (-(2 * π * I * ((n : ℂ) + 1 / 2) * z))) * I) := by ring
    _ = (-1 : ℂ) ^ n * cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
          ((cexp (-(2 * π * I * ((n : ℂ) + 1 / 2) * z)) -
            cexp (2 * π * I * ((n : ℂ) + 1 / 2) * z)) * (I * I) * I) := by
          rw [hI]; ring
    _ = -(2 * (-1 : ℂ) ^ n * cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
          ((cexp (-(2 * π * I * ((n : ℂ) + 1 / 2) * z)) -
            cexp (2 * π * I * ((n : ℂ) + 1 / 2) * z)) * I / 2)) := by
          rw [hI]; ring

/-- Exact bridge between `jacobiTheta₁` and `UpperHalfPlane.jacobiOddTheta`:
$\theta_1(z \mid \tau) = -\vartheta(\tau, z / \pi)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem jacobiTheta₁_eq_neg_jacobiOddTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ = -(⟨τ, hτ⟩ : ℍ).jacobiOddTheta (z / π) := by
  have hsum := hasSum_jacobiOddTheta_pair hτ (z / π)
  have heq : (⟨τ, hτ⟩ : ℍ).jacobiOddTheta (z / π) =
      -(2 * ∑' n : ℕ, (-1 : ℂ) ^ n * cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
        Complex.sin ((2 * n + 1 : ℂ) * z)) := by
    have hterm : (fun n : ℕ ↦
        (-1 : ℂ) ^ n * cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
          Complex.sin ((2 * n + 1 : ℂ) * z)) =
        fun n : ℕ ↦ cexp (2 * π * I * τ / 8) *
          ((-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) *
            Complex.sin ((2 * n + 1 : ℂ) * z)) := funext fun n ↦ by
      rw [← two_pi_I_tau_div_eight_add_tri]
      ring
    have hs : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * cexp (2 * π * I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
        Complex.sin ((2 * n + 1 : ℂ) * z) := by
      rw [hterm]
      exact (summable_jacobiTheta₁_term hτ z).mul_left _
    rw [← hsum.tsum_eq, ← hs.tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    have h := jacobiOddTheta_pair_term τ (z / π) n
    rw [mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)] at h
    rw [h]
    ring
  rw [heq, neg_neg]
  exact jacobiTheta₁_eq_two_mul_tsum_sq hτ z

/-- For $\mathrm{Im}\,\tau > 0$, $z \mapsto \theta_1(z \mid \tau)$ is entire on $\mathbb{C}$. -/
theorem differentiable_jacobiTheta₁_fst {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ jacobiTheta₁ z τ) := by
  have hfun : (fun z ↦ jacobiTheta₁ z τ) = fun z ↦ -(⟨τ, hτ⟩ : ℍ).jacobiOddTheta (z / π) :=
    funext (jacobiTheta₁_eq_neg_jacobiOddTheta hτ)
  rw [hfun]
  exact ((UpperHalfPlane.differentiable_jacobiOddTheta ⟨τ, hτ⟩).comp
    (differentiable_id.div_const (π : ℂ))).neg

/-- Anti-periodicity under $\pi$: $\theta_1(z + \pi \mid \tau) = -\theta_1(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem jacobiTheta₁_add_pi {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ (z + π) τ = -jacobiTheta₁ z τ := by
  rw [jacobiTheta₁_eq_neg_jacobiOddTheta hτ, jacobiTheta₁_eq_neg_jacobiOddTheta hτ]
  have hpi : (z + π) / π = z / π + 1 := by
    rw [add_div, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rw [hpi, UpperHalfPlane.jacobiOddTheta_add_one]

/-- Quasi-periodicity under $\pi \tau$:
$\theta_1(z + \pi\tau \mid \tau) = -e^{-\pi i \tau - 2 i z}\,\theta_1(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem jacobiTheta₁_add_pi_mul_tau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ (z + π * τ) τ = -cexp (-π * I * τ - 2 * I * z) * jacobiTheta₁ z τ := by
  rw [jacobiTheta₁_eq_neg_jacobiOddTheta hτ, jacobiTheta₁_eq_neg_jacobiOddTheta hτ]
  have hpi : (z + π * τ) / π = z / π + τ := by
    rw [add_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rw [hpi, UpperHalfPlane.jacobiOddTheta_add_tau]
  have harg : -π * I * τ - 2 * π * I * (z / π) = -π * I * τ - 2 * I * z := by
    have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi0]
  rw [harg]
  ring

/-- Exact zero locus of `jacobiTheta₁` for $\mathrm{Im}\,\tau > 0$:
$\theta_1(z \mid \tau) = 0 \iff z / \pi \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta₁_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ = 0 ↔ z / π ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [jacobiTheta₁_eq_neg_jacobiOddTheta hτ, neg_eq_zero,
    UpperHalfPlane.jacobiOddTheta_eq_zero_iff]

/-- Nonvanishing on the punctured strip $0 < |\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$:
if $0 < \mathrm{Im}\,\tau$ and $0 < |\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$, then
$\theta_1(z \mid \tau) \neq 0$. -/
theorem jacobiTheta₁_ne_zero_of_im_mem_Ioo {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz₀ : 0 < |z.im|) (hzτ : |z.im| < π * τ.im) : jacobiTheta₁ z τ ≠ 0 := by
  rw [ne_eq, jacobiTheta₁_eq_zero_iff hτ]
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  have him : (z / π).im = (m : ℝ) * τ.im := by
    have h1 := congrArg Complex.im hmn
    have h1' : (m : ℝ) * τ.im = (z / π).im := by
      simpa [UpperHalfPlane.coe_im] using h1
    exact h1'.symm
  have him_eq : z.im = (m : ℝ) * (π * τ.im) := by
    have hdiv : (z / π).im = z.im / π := Complex.div_ofReal_im z π
    rw [hdiv] at him
    have hpi0 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    calc z.im = (z.im / π) * π := (div_mul_cancel₀ z.im hpi0).symm
      _ = ((m : ℝ) * τ.im) * π := by rw [him]
      _ = (m : ℝ) * (π * τ.im) := by ring
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [Int.cast_zero, zero_mul] at him_eq
    rw [him_eq, abs_zero] at hz₀
    exact lt_irrefl 0 hz₀
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hge : π * τ.im ≤ |z.im| := by
      rw [him_eq, abs_mul, abs_of_pos (mul_pos Real.pi_pos hτ)]
      exact le_mul_of_one_le_left (mul_pos Real.pi_pos hτ).le hm1
    exact not_lt_of_ge hge hzτ

/-- Exact product formula for the derivative of $\theta_1(z \mid \tau)$ at $z = 0$
($\mathrm{Im}\,\tau > 0$):
$\theta_1'(0 \mid \tau) = 2 e^{\pi i \tau / 4} (q; q)_\infty^3$ where $q = e^{2\pi i \tau}$. -/
theorem deriv_jacobiTheta₁_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ jacobiTheta₁ z τ) 0 =
      2 * cexp (2 * π * I * τ / 8) *
        TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) ^ 3 := by
  set q : ℂ := cexp (2 * π * I * τ)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_mul_lt_one hτ
  let P : ℂ → ℂ := fun z ↦
    2 * cexp (2 * π * I * τ / 8) * TauCeti.qPochhammerInf q q *
      TauCeti.qPochhammerInf (q * cexp (2 * I * z)) q *
      TauCeti.qPochhammerInf (q * cexp (-2 * I * z)) q
  have hP_diff : DifferentiableAt ℂ P 0 := by
    have h1 : DifferentiableAt ℂ (fun z ↦ TauCeti.qPochhammerInf (q * cexp (2 * I * z)) q) 0 :=
      (TauCeti.differentiable_qPochhammerInf_left hq _).comp 0 (by fun_prop)
    have h2 : DifferentiableAt ℂ (fun z ↦ TauCeti.qPochhammerInf (q * cexp (-2 * I * z)) q) 0 :=
      (TauCeti.differentiable_qPochhammerInf_left hq _).comp 0 (by fun_prop)
    exact ((differentiableAt_const _).mul h1).mul h2
  have hsin : HasDerivAt Complex.sin 1 0 := by
    simpa using Complex.hasDerivAt_sin 0
  have hmul : HasDerivAt (fun z ↦ Complex.sin z * P z) (1 * P 0 + Complex.sin 0 * deriv P 0) 0 :=
    hsin.mul hP_diff.hasDerivAt
  rw [Complex.sin_zero, zero_mul, add_zero, one_mul] at hmul
  have hcongr : (fun z ↦ jacobiTheta₁ z τ) = fun z ↦ Complex.sin z * P z := by
    ext z
    rw [jacobiTheta₁_eq_two_sin_mul_qPochhammerInf hτ z]
    dsimp [P]
    ring
  rw [hcongr, hmul.deriv]
  simp only [P, mul_zero, Complex.exp_zero, mul_one]
  ring

/-- Nonvanishing of $\theta_1'(0 \mid \tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem deriv_jacobiTheta₁_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ jacobiTheta₁ z τ) 0 ≠ 0 := by
  rw [deriv_jacobiTheta₁_zero hτ]
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_mul_lt_one hτ
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
    (pow_ne_zero 3 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))

end
