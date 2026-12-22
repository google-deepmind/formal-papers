module

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma

import PaperLib.Analysis.Meromorphic.WeierstrassFactorization
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Canonical Weierstrass Product and Exponential Eisenstein Expansion of $\sigma_L$

This module extends `PaperLib.Analysis.SpecialFunctions.WeierstrassSigma` with the two classical
infinite representations of the Weierstrass $\sigma$-function $\sigma_L(z)$ of an arbitrary complex
period pair $L = (\omega_1, \omega_2)$ spanning $\Lambda_L = \mathbb{Z}\omega_1 +
\mathbb{Z}\omega_2 \subset \mathbb{C}$:

1. **Positive complex half-plane (`Complex.IsPosHalfPlane`)**: defines the strict half-plane
   $\mathbb{C}^+ = \{w \in \mathbb{C} : \mathrm{Im}(w) > 0 \lor (\mathrm{Im}(w) = 0 \land
   \mathrm{Re}(w) > 0)\}$, establishing the exact antipodal partition $\mathbb{C} \setminus \{0\} =
   \mathbb{C}^+ \sqcup (-\mathbb{C}^+)$, scaling invariance under $\mathbb{R}_{>0}$, and injectivity
   of $w \mapsto w^2$ on $\mathbb{C}^+$.
2. **Exponential Eisenstein series expansion and sharp convergence radius**: proves that on every
   open disk $\lvert z \rvert < r$ avoiding nonzero lattice points, the Eisenstein series
   $\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}$ converges absolutely and represents
   $\sigma_L(z) = z \exp\bigl(-\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}\bigr)$ (and
   $z / \sigma_L(z) = \exp(\cdots)$ for $z \neq 0$), whereas the series diverges whenever
   $\lvert z \rvert > \lvert l \rvert$ for any nonzero $l \in \Lambda_L$.
3. **Canonical Weierstrass infinite products**: proves both the locally uniformly convergent
   positive half-lattice quadratic product
   $\sigma_L(z) = z \prod_{l \in \Lambda_L^+} (1 - z^2 / l^2)\exp(z^2 / l^2)$ and the full-lattice
   genus-$2$ canonical product
   $\sigma_L(z) = z \prod_{l \in \Lambda_L \setminus \{0\}} (1 - z / l)\exp(z / l + z^2 / (2 l^2))$.
4. **Coprime-ray double-product factorizations on $\mathbb{H}$**: for $\tau \in \mathbb{H}$,
   decomposes $\Lambda_\tau^+$ along primitive coprime rays to factor $\sigma_{\Lambda_\tau}(z)$ and
   $z / \sigma_{\Lambda_\tau}(z)$ as iterated products over $k \in \mathbb{N}$ ($k + 1 \ge 1$) and
   either primitive positive pairs $(m, n) \in \mathbb{Z}^2$ with $\gcd(m, n) = 1$ or the
   inverse-square ray set $\{((m\tau + n)^2)^{-1} : \gcd(m, n) = 1\}$, together with concrete
   witnesses on the lemniscatic Gaussian lattice.

## Main declarations

* `Complex.IsPosHalfPlane`, `Complex.isPosHalfPlane_def`, `Complex.isPosHalfPlane_iff`,
  `Complex.not_isPosHalfPlane_zero`, `Complex.IsPosHalfPlane.ne_zero`,
  `Complex.isPosHalfPlane_ofReal_iff`, `Complex.isPosHalfPlane_natCast_iff`,
  `Complex.isPosHalfPlane_intCast_iff`, `Complex.isPosHalfPlane_I`,
  `Complex.isPosHalfPlane_coe_upperHalfPlane`, `Complex.IsPosHalfPlane.not_neg`,
  `Complex.isPosHalfPlane_or_neg`, `Complex.isPosHalfPlane_neg_iff`,
  `Complex.isPosHalfPlane_pos_mul`, `Complex.isPosHalfPlane_mul_pos`,
  `Complex.eq_of_sq_eq_of_isPosHalfPlane`: the positive complex half-plane and its partition and
  injectivity laws.
* `PeriodPair.summable_norm_G_div_mul_pow`, `PeriodPair.summable_G_div_mul_pow`,
  `PeriodPair.hasDerivAt_tsum_G_div_mul_pow`,
  `PeriodPair.dslope_weierstrassSigma_zero_eq_exp_neg_tsum`,
  `PeriodPair.weierstrassSigma_eq_mul_exp_neg_tsum`,
  `PeriodPair.div_weierstrassSigma_eq_exp_tsum`,
  `PeriodPair.not_summable_G_div_mul_pow_of_norm_gt`: exponential Eisenstein expansion of
  $\sigma_L$ around $0$ and sharpness of its disk of convergence.
* `PeriodPair.summable_norm_weierstrassFactor_posHalf`,
  `PeriodPair.multipliable_weierstrassSigma_posHalf`,
  `PeriodPair.hasProdLocallyUniformlyOn_weierstrassSigma_posHalf`,
  `PeriodPair.hasProd_weierstrassSigma_posHalf`,
  `PeriodPair.weierstrassSigma_eq_mul_tprod_posHalf`,
  `PeriodPair.summable_norm_weierstrassPrimaryFactor_lattice`,
  `PeriodPair.multipliable_weierstrassSigma_lattice`,
  `PeriodPair.hasProd_weierstrassSigma_lattice`,
  `PeriodPair.weierstrassSigma_eq_mul_tprod_lattice`: half-lattice quadratic and full-lattice
  genus-$2$ canonical Weierstrass products of $\sigma_L$.
* `UpperHalfPlane.weierstrassSigma_eq_mul_tprod_pnat_coprime`,
  `UpperHalfPlane.multipliable_weierstrassSigma_inv_sq_coprime_inner`,
  `UpperHalfPlane.multipliable_weierstrassSigma_inv_sq_coprime_outer`,
  `UpperHalfPlane.weierstrassSigma_eq_mul_tprod_inv_sq_coprime`,
  `UpperHalfPlane.weierstrassSigma_eq_mul_tprod_inv_sq_coprime_comm`,
  `UpperHalfPlane.div_weierstrassSigma_eq_tprod_inv_sq_coprime`,
  `UpperHalfPlane.div_weierstrassSigma_eq_tprod_inv_mul_exp_neg_coprime`: coprime-ray double
  products for $\sigma_{\Lambda_\tau}$ and $z / \sigma_{\Lambda_\tau}$ on $\mathbb{H}$.
* `PeriodPair.one_le_norm_lemniscatic_lattice_of_ne_zero`,
  `PeriodPair.weierstrassSigma_lemniscatic_eq_mul_exp_neg_tsum`,
  `PeriodPair.not_summable_lemniscatic_G_div_mul_pow_two`: concrete sharp-radius witnesses on
  `PeriodPair.lemniscatic`.

## References

* Tewodros Amdeberhan, Michael Griffin, Ken Ono, *Some topological genera and Jacobi forms*,
  arXiv:2502.02432 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Metric PeriodPair Set Topology
open scoped Real UpperHalfPlane

namespace Complex

/-! ### The Positive Complex Half-Plane -/

/-- A complex number $w$ lies in the **positive half-plane** $\mathbb{C}^+$ if either
$\mathrm{Im}(w) > 0$, or $\mathrm{Im}(w) = 0$ and $\mathrm{Re}(w) > 0$. This partitions
$\mathbb{C} \setminus \{0\}$ into antipodal halves $\mathbb{C}^+$ and $-\mathbb{C}^+$. -/
def IsPosHalfPlane (w : ℂ) : Prop :=
  0 < w.im ∨ (w.im = 0 ∧ 0 < w.re)

/-- Defining formula for `Complex.IsPosHalfPlane`. -/
theorem isPosHalfPlane_def (w : ℂ) :
    w.IsPosHalfPlane = (0 < w.im ∨ (w.im = 0 ∧ 0 < w.re)) :=
  (rfl)

/-- Unfolding equivalence for `Complex.IsPosHalfPlane`. -/
theorem isPosHalfPlane_iff (w : ℂ) :
    w.IsPosHalfPlane ↔ 0 < w.im ∨ (w.im = 0 ∧ 0 < w.re) :=
  Iff.rfl

/-- Zero does not lie in the positive complex half-plane. -/
@[simp]
theorem not_isPosHalfPlane_zero : ¬ (0 : ℂ).IsPosHalfPlane := by
  simp [isPosHalfPlane_iff]

/-- Every element of the positive complex half-plane is nonzero. -/
theorem IsPosHalfPlane.ne_zero {w : ℂ} (hw : w.IsPosHalfPlane) : w ≠ 0 := by
  rintro rfl
  exact not_isPosHalfPlane_zero hw

/-- A real scalar coerced to $\mathbb{C}$ lies in $\mathbb{C}^+$ if and only if it is positive. -/
@[simp, grind =]
theorem isPosHalfPlane_ofReal_iff (r : ℝ) : (r : ℂ).IsPosHalfPlane ↔ 0 < r := by
  simp [isPosHalfPlane_iff]

/-- A natural number coerced to $\mathbb{C}$ lies in $\mathbb{C}^+$ if and only if it is positive.
-/
@[simp, grind =]
theorem isPosHalfPlane_natCast_iff (n : ℕ) : (n : ℂ).IsPosHalfPlane ↔ 0 < n := by
  simp [isPosHalfPlane_iff]

/-- An integer coerced to $\mathbb{C}$ lies in $\mathbb{C}^+$ if and only if it is positive. -/
@[simp, grind =]
theorem isPosHalfPlane_intCast_iff (m : ℤ) : (m : ℂ).IsPosHalfPlane ↔ 0 < m := by
  simp [isPosHalfPlane_iff]

/-- The imaginary unit $i$ lies in the positive complex half-plane. -/
@[simp]
theorem isPosHalfPlane_I : Complex.I.IsPosHalfPlane :=
  Or.inl (by simp)

/-- Every point $\tau \in \mathbb{H}$ coerced to $\mathbb{C}$ lies in $\mathbb{C}^+$. -/
@[simp]
theorem isPosHalfPlane_coe_upperHalfPlane (τ : ℍ) : (τ : ℂ).IsPosHalfPlane :=
  Or.inl τ.im_pos

/-- If $w \in \mathbb{C}^+$, then $-w \notin \mathbb{C}^+$. -/
theorem IsPosHalfPlane.not_neg {w : ℂ} (hw : w.IsPosHalfPlane) : ¬ (-w).IsPosHalfPlane := by
  rw [isPosHalfPlane_iff] at hw ⊢
  simp only [neg_im, neg_re]
  rcases hw with him | ⟨him, hre⟩ <;> intro hneg <;> rcases hneg with h1 | ⟨h1, h2⟩ <;> linarith

/-- Every nonzero complex number $w$ satisfies either $w \in \mathbb{C}^+$ or $-w \in \mathbb{C}^+$.
-/
theorem isPosHalfPlane_or_neg {w : ℂ} (hw : w ≠ 0) :
    w.IsPosHalfPlane ∨ (-w).IsPosHalfPlane := by
  rcases lt_trichotomy 0 w.im with him | him | him
  · exact Or.inl (Or.inl him)
  · have hre_ne : w.re ≠ 0 := fun hre ↦ hw (Complex.ext hre him.symm)
    rcases lt_or_gt_of_ne hre_ne with hre | hre
    · exact Or.inr (Or.inr ⟨by simp [← him], by simp [hre]⟩)
    · exact Or.inl (Or.inr ⟨him.symm, hre⟩)
  · exact Or.inr (Or.inl (by simp [him]))

/-- For $w \neq 0$, $-w$ lies in $\mathbb{C}^+$ if and only if $w$ does not. -/
@[simp, grind =]
theorem isPosHalfPlane_neg_iff {w : ℂ} (hw : w ≠ 0) :
    (-w).IsPosHalfPlane ↔ ¬ w.IsPosHalfPlane :=
  ⟨fun h hw' ↦ hw'.not_neg h, fun hnot ↦ (isPosHalfPlane_or_neg hw).resolve_left hnot⟩

/-- Left multiplication by a positive real scalar preserves `Complex.IsPosHalfPlane`. -/
@[simp, grind =]
theorem isPosHalfPlane_pos_mul {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r : ℂ) * w).IsPosHalfPlane ↔ w.IsPosHalfPlane := by
  simp only [isPosHalfPlane_iff, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_re,
    sub_zero, mul_pos_iff_of_pos_left hr, mul_eq_zero, hr.ne', false_or]

/-- Right multiplication by a positive real scalar preserves `Complex.IsPosHalfPlane`. -/
@[simp, grind =]
theorem isPosHalfPlane_mul_pos {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (w * (r : ℂ)).IsPosHalfPlane ↔ w.IsPosHalfPlane := by
  rw [mul_comm, isPosHalfPlane_pos_mul hr]

/-- Squaring is injective on the positive complex half-plane $\mathbb{C}^+$. -/
theorem eq_of_sq_eq_of_isPosHalfPlane {u v : ℂ} (hu : u.IsPosHalfPlane) (hv : v.IsPosHalfPlane)
    (hsq : u ^ 2 = v ^ 2) : u = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · rfl
  · exact False.elim (hv.not_neg hu)

end Complex

namespace PeriodPair

/-! ### Exponential Eisenstein Series Expansion of $\sigma_L$ Around $0$ -/

private lemma summable_norm_G_mul_pow_on_ball (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < r) :
    Summable (fun n : ℕ ↦ ‖L.G (2 * n + 4)‖ * ρ ^ (2 * n + 3)) := by
  set ρ₂ : ℝ := (ρ + r) / 2
  have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂]; linarith
  have hρ_lt : ρ < ρ₂ := by dsimp [ρ₂]; linarith
  have hρ₂_lt : ρ₂ < r := by dsimp [ρ₂]; linarith
  have hsum₂ : Summable (fun n : ℕ ↦ -(L.G (2 * n + 4) * (ρ₂ : ℂ) ^ (2 * n + 3))) :=
    (L.hasSum_weierstrassZeta_sub_inv hr0 hr
      (z := (ρ₂ : ℂ)) (by simp [abs_of_pos hρ₂_pos, hρ₂_lt])).summable
  have htend := hsum₂.norm.tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in atTop, ‖L.G (2 * n + 4)‖ * ρ₂ ^ (2 * n + 3) ≤ 1 := by
    filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hnorm : ‖-(L.G (2 * n + 4) * (ρ₂ : ℂ) ^ (2 * n + 3))‖ =
        ‖L.G (2 * n + 4)‖ * ρ₂ ^ (2 * n + 3) := by
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ₂_pos.le]
    exact (hnorm ▸ hn).le
  have hq_nonneg : 0 ≤ ρ / ρ₂ := div_nonneg hρ0 hρ₂_pos.le
  have hq_lt : ρ / ρ₂ < 1 := (div_lt_one hρ₂_pos).mpr hρ_lt
  refine (summable_geometric_of_lt_one hq_nonneg hq_lt).of_norm_bounded_eventually_nat ?_
  filter_upwards [hev] with n hn
  have hnonneg : 0 ≤ ‖L.G (2 * n + 4)‖ * ρ ^ (2 * n + 3) :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 _)
  rw [Real.norm_of_nonneg hnonneg]
  have hpow_le : (ρ / ρ₂) ^ (2 * n + 3) ≤ (ρ / ρ₂) ^ n :=
    pow_le_pow_of_le_one hq_nonneg hq_lt.le (by omega)
  have hpow_eq : ρ ^ (2 * n + 3) = ρ₂ ^ (2 * n + 3) * (ρ / ρ₂) ^ (2 * n + 3) := by
    rw [div_pow ρ ρ₂, mul_div_cancel₀ _ (pow_ne_zero _ hρ₂_pos.ne')]
  calc ‖L.G (2 * n + 4)‖ * ρ ^ (2 * n + 3)
      = (‖L.G (2 * n + 4)‖ * ρ₂ ^ (2 * n + 3)) * (ρ / ρ₂) ^ (2 * n + 3) := by
          rw [hpow_eq]; ring
    _ ≤ 1 * (ρ / ρ₂) ^ n := mul_le_mul hn hpow_le (pow_nonneg hq_nonneg _) zero_le_one
    _ = (ρ / ρ₂) ^ n := one_mul _

/-- On any open disk $\lvert z \rvert < r$ avoiding nonzero lattice points of $L$, the Eisenstein
series $\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}$ converges absolutely. -/
theorem summable_norm_G_div_mul_pow (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    Summable (fun n : ℕ ↦ ‖L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)‖) := by
  have hu := L.summable_norm_G_mul_pow_on_ball hr0 hr (norm_nonneg z) hz
  refine (hu.mul_right ‖z‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hden : (1 : ℝ) ≤ (2 * n + 4 : ℝ) := by norm_cast; omega
  have hcast : ‖(2 * (n : ℂ) + 4 : ℂ)‖ = (2 * n + 4 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_mul] using (Complex.norm_natCast (2 * n + 4))
  rw [norm_mul, norm_div, hcast, norm_pow, pow_succ ‖z‖ (2 * n + 3), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) hden)
      (pow_nonneg (norm_nonneg z) _))
    (norm_nonneg z)

/-- On any open disk $\lvert z \rvert < r$ avoiding nonzero lattice points of $L$, the series
$\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}$ is summable in $\mathbb{C}$. -/
theorem summable_G_div_mul_pow (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    Summable (fun n : ℕ ↦ L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)) :=
  (L.summable_norm_G_div_mul_pow hr0 hr hz).of_norm

private lemma hasDerivAt_G_div_mul_pow_term (L : PeriodPair) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun y : ℂ ↦ L.G (2 * n + 4) / (2 * n + 4 : ℂ) * y ^ (2 * n + 4))
      (L.G (2 * n + 4) * w ^ (2 * n + 3)) w := by
  have hne : (2 * (n : ℂ) + 4 : ℂ) ≠ 0 := by norm_cast
  convert ((hasDerivAt_pow (2 * n + 4) w).const_mul (L.G (2 * n + 4) / (2 * n + 4 : ℂ))) using 1
  have hcast : ((2 * n + 4 : ℕ) : ℂ) = 2 * (n : ℂ) + 4 := by push_cast; rfl
  rw [show 2 * n + 4 - 1 = 2 * n + 3 by omega, hcast]
  field_simp [hne]

private lemma hasDerivAt_tsum_of_summable_bound (L : PeriodPair) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hu : Summable (fun n : ℕ ↦ ‖L.G (2 * n + 4)‖ * ρ ^ (2 * n + 3))) {z : ℂ} (hz : ‖z‖ < ρ) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * w ^ (2 * n + 4))
      (∑' n : ℕ, L.G (2 * n + 4) * z ^ (2 * n + 3)) z := by
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) ρ) hu isOpen_ball
    (convex_ball (0 : ℂ) ρ).isPreconnected
    (fun n y _ ↦ L.hasDerivAt_G_div_mul_pow_term n y)
    (fun n y hy ↦ ?_) (mem_ball_self hρ0) ?_ (by simpa using hz)
  · have hy_le : ‖y‖ ≤ ρ := (mem_ball_zero_iff.mp hy).le
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy_le _) (norm_nonneg _)
  · simp [zero_pow (by omega : 2 * _ + 4 ≠ 0)]

/-- Termwise complex derivative of the Eisenstein power series on $\lvert z \rvert < r$:
$\frac{d}{dz} \sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4} =
\sum_{n=0}^\infty G_{2n+4}(L)\,z^{2n+3}$. -/
theorem hasDerivAt_tsum_G_div_mul_pow (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * w ^ (2 * n + 4))
      (∑' n : ℕ, L.G (2 * n + 4) * z ^ (2 * n + 3)) z := by
  set ρ : ℝ := (‖z‖ + r) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg z]
  have hzρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
  have hρr : ρ < r := by dsimp [ρ]; linarith
  exact L.hasDerivAt_tsum_of_summable_bound hρ0
    (L.summable_norm_G_mul_pow_on_ball hr0 hr hρ0.le hρr) hzρ

private lemma deriv_dslope_weierstrassSigma_zero (L : PeriodPair) :
    deriv (dslope L.weierstrassSigma 0) 0 = 0 := by
  let s : ℂ → ℂ := dslope L.weierstrassSigma 0
  have hs_diff : DifferentiableAt ℂ s 0 :=
    ((L.analyticAt_weierstrassSigma 0).dslope 0).differentiableAt
  have heven : ∀ w : ℂ, s (-w) = s w := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · have hnw : -w ≠ 0 := neg_ne_zero.mpr hw
      simp only [s, dslope_of_ne _ hnw, dslope_of_ne _ hw, slope_def_field,
        L.weierstrassSigma_zero, sub_zero, L.weierstrassSigma_neg, neg_div_neg_eq]
  have hd1 : HasDerivAt (fun w ↦ s (-w)) (-deriv s 0) 0 := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      hs_diff.hasDerivAt.comp_of_eq (0 : ℂ) (hasDerivAt_neg (0 : ℂ)) neg_zero.symm
  have hd2 : HasDerivAt (fun w ↦ s (-w)) (deriv s 0) 0 :=
    hs_diff.hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall heven)
  exact CharZero.eq_neg_self_iff.mp (hd2.unique hd1)

/-- On any open disk $\lvert z \rvert < r$ avoiding nonzero lattice points of $L$, the
desingularized quotient $\mathrm{dslope}(\sigma_L, 0)(z) = \sigma_L(z) / z$ equals
$\exp\bigl(-\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}\bigr)$. -/
theorem dslope_weierstrassSigma_zero_eq_exp_neg_tsum (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    dslope L.weierstrassSigma 0 z =
      cexp (-∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)) := by
  let s : ℂ → ℂ := dslope L.weierstrassSigma 0
  let g : ℂ → ℂ := fun w ↦ ∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * w ^ (2 * n + 4)
  let q : ℂ → ℂ := fun w ↦ s w * cexp (g w)
  have hs_diff : Differentiable ℂ s := fun w ↦
    ((L.analyticAt_weierstrassSigma w).dslope 0).differentiableAt
  have hs0 : s 0 = 1 := by dsimp [s]; rw [dslope_same, L.deriv_weierstrassSigma_zero]
  have hfac : ∀ w : ℂ, L.weierstrassSigma w = w * s w := fun w ↦ by
    simpa [s, L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 w).symm
  have hq_deriv : ∀ w ∈ Metric.ball (0 : ℂ) r, HasDerivAt q 0 w := fun w hw ↦ by
    have hw_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw
    have hg_w : HasDerivAt g (∑' n : ℕ, L.G (2 * n + 4) * w ^ (2 * n + 3)) w :=
      L.hasDerivAt_tsum_G_div_mul_pow hr0 hr hw_lt
    have hprod : HasDerivAt q
        (deriv s w * cexp (g w) +
          s w * (cexp (g w) * ∑' n : ℕ, L.G (2 * n + 4) * w ^ (2 * n + 3)))
        w := (hs_diff w).hasDerivAt.mul hg_w.cexp
    refine hprod.congr_deriv ?_
    by_cases hw0 : w = 0
    · subst hw0
      have hds0 : deriv s 0 = 0 := L.deriv_dslope_weierstrassSigma_zero
      have htsum0 : (∑' n : ℕ, L.G (2 * n + 4) * (0 : ℂ) ^ (2 * n + 3)) = 0 := by
        simp [zero_pow (by omega : 2 * _ + 3 ≠ 0)]
      rw [hds0, htsum0, zero_mul, mul_zero, mul_zero, add_zero]
    · have hnotMem : w ∉ L.lattice := fun hmem ↦
        not_lt_of_ge (hr ⟨w, hmem⟩ hw0) hw_lt
      have hσ_ne : L.weierstrassSigma w ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff w).mp hnotMem
      have hsw_ne : s w ≠ 0 := fun h0 ↦ hσ_ne (by rw [hfac w, h0, mul_zero])
      have hd_fac : deriv L.weierstrassSigma w = s w + w * deriv s w := by
        have hd : HasDerivAt (fun y ↦ y * s y) (1 * s w + w * deriv s w) w :=
          (hasDerivAt_id w).mul (hs_diff w).hasDerivAt
        rw [one_mul] at hd
        exact (L.differentiable_weierstrassSigma w).hasDerivAt.unique
          (hd.congr_of_eventuallyEq (Eventually.of_forall hfac))
      have hlog : deriv s w / s w = L.weierstrassZeta w - 1 / w := by
        have hdiv := L.hasDerivAt_weierstrassSigma_div hnotMem
        rw [hd_fac, hfac w] at hdiv
        have hsplit : (s w + w * deriv s w) / (w * s w) = 1 / w + deriv s w / s w := by
          field_simp [hw0, hsw_ne]
        linear_combination hdiv - hsplit
      have hζ : L.weierstrassZeta w - 1 / w = -∑' n : ℕ, L.G (2 * n + 4) * w ^ (2 * n + 3) := by
        rw [← (L.hasSum_weierstrassZeta_sub_inv hr0 hr hw_lt).tsum_eq, tsum_neg]
      have hds : deriv s w = -s w * ∑' n : ℕ, L.G (2 * n + 4) * w ^ (2 * n + 3) := by
        rw [hζ] at hlog
        exact (div_eq_iff hsw_ne).mp hlog |>.trans (by ring)
      rw [hds]
      ring
  have hq_const : q z = q 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun w hw ↦ (hq_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hq_deriv w hw).deriv) (mem_ball_zero_iff.mpr hz) (mem_ball_self hr0)
  have hg0 : g 0 = 0 := by simp [g, zero_pow (by omega : 2 * _ + 4 ≠ 0)]
  have hq0 : q 0 = 1 := by simp [q, hs0, hg0]
  have hmul : s z * cexp (g z) = 1 := hq_const.trans hq0
  calc s z = s z * cexp (g z) * cexp (-g z) := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = cexp (-g z) := by rw [hmul, one_mul]

/-- **Exponential Eisenstein series expansion of $\sigma_L$**: on any open disk
$\lvert z \rvert < r$ avoiding nonzero lattice points of $L$,
$\sigma_L(z) = z \exp\bigl(-\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}\bigr)$. -/
theorem weierstrassSigma_eq_mul_exp_neg_tsum (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    L.weierstrassSigma z =
      z * cexp (-∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)) := by
  have hfac : L.weierstrassSigma z = z * dslope L.weierstrassSigma 0 z := by
    simpa [L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 z).symm
  rw [hfac, L.dslope_weierstrassSigma_zero_eq_exp_neg_tsum hr0 hr hz]

/-- **Reciprocal exponential Eisenstein expansion of $z / \sigma_L(z)$**: for
$0 < \lvert z \rvert < r$ with $r \le \inf_{l \in \Lambda_L \setminus \{0\}} \lvert l \rvert$,
$z / \sigma_L(z) = \exp\bigl(\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}\bigr)$. -/
theorem div_weierstrassSigma_eq_exp_tsum (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) (hz0 : z ≠ 0) :
    z / L.weierstrassSigma z =
      cexp (∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)) := by
  rw [L.weierstrassSigma_eq_mul_exp_neg_tsum hr0 hr hz, Complex.exp_neg]
  field_simp [hz0, Complex.exp_ne_zero _]

/-- **Sharpness of the convergence radius**: for any nonzero lattice element $l \in \Lambda_L$ and
any $z \in \mathbb{C}$ with $\lvert l \rvert < \lvert z \rvert$, the Eisenstein series
$\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}$ is not summable. -/
theorem not_summable_G_div_mul_pow_of_norm_gt (L : PeriodPair) {l : L.lattice}
    (hl : (l : ℂ) ≠ 0) {z : ℂ} (hz : ‖(l : ℂ)‖ < ‖z‖) :
    ¬ Summable (fun n : ℕ ↦ L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)) := by
  intro hs
  have hl_pos : 0 < ‖(l : ℂ)‖ := norm_pos_iff.mpr hl
  set R : ℝ := ‖z‖
  set ρ : ℝ := (‖(l : ℂ)‖ + R) / 2
  set ρ₁ : ℝ := (ρ + R) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hl_lt_ρ : ‖(l : ℂ)‖ < ρ := by dsimp [ρ]; linarith
  have hρ_lt_ρ₁ : ρ < ρ₁ := by dsimp [ρ₁, ρ]; linarith
  have hρ₁_pos : 0 < ρ₁ := lt_trans hρ_pos hρ_lt_ρ₁
  have hρ₁_lt_R : ρ₁ < R := by dsimp [ρ₁, ρ]; linarith
  have hR_pos : 0 < R := lt_trans hρ₁_pos hρ₁_lt_R
  set δ : ℝ := R / ρ₁ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_div hρ₁_pos).mpr hρ₁_lt_R)
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖L.G (2 * n + 4)‖ / (2 * n + 4 : ℝ) * R ^ (2 * n + 4) ≤ 1 := by
    filter_upwards [hs.norm.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hcast : ‖(2 * (n : ℂ) + 4 : ℂ)‖ = (2 * n + 4 : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_mul] using (Complex.norm_natCast (2 * n + 4))
    have hnorm : ‖L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)‖ =
        ‖L.G (2 * n + 4)‖ / (2 * n + 4 : ℝ) * R ^ (2 * n + 4) := by
      rw [norm_mul, norm_div, hcast, norm_pow]
    exact (hnorm ▸ hn).le
  have hu : Summable (fun n : ℕ ↦ ‖L.G (2 * n + 4)‖ * ρ ^ (2 * n + 3)) := by
    have hq_nonneg : 0 ≤ ρ / ρ₁ := div_nonneg hρ_pos.le hρ₁_pos.le
    have hq_lt : ρ / ρ₁ < 1 := (div_lt_one hρ₁_pos).mpr hρ_lt_ρ₁
    refine ((summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left
      (δ * ρ₁)⁻¹).of_norm_bounded_eventually_nat ?_
    filter_upwards [hev] with n hn
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ_pos.le _))]
    have hbern : (2 * n + 4 : ℝ) * δ ≤ (R / ρ₁) ^ (2 * n + 4) := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (2 * n + 4)
      have h2 : 1 + δ = R / ρ₁ := by dsimp [δ]; ring
      rw [h2] at h1
      push_cast at h1
      linarith
    have hmul_le : ‖L.G (2 * n + 4)‖ * δ * ρ₁ ^ (2 * n + 4) ≤ 1 := by
      have hden_pos : (0 : ℝ) < (2 * n + 4 : ℝ) := by positivity
      have hb : (2 * n + 4 : ℝ) * δ * (ρ₁ / R) ^ (2 * n + 4) ≤ 1 := by
        rw [div_pow, ← mul_div_assoc, div_le_one (pow_pos hR_pos _)]
        calc (2 * n + 4 : ℝ) * δ * ρ₁ ^ (2 * n + 4)
            ≤ (R / ρ₁) ^ (2 * n + 4) * ρ₁ ^ (2 * n + 4) :=
              mul_le_mul_of_nonneg_right hbern (pow_nonneg hρ₁_pos.le _)
          _ = R ^ (2 * n + 4) := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hρ₁_pos.ne')]
      have hprod := mul_le_mul hn hb (by positivity) zero_le_one
      have hid : (‖L.G (2 * n + 4)‖ / (2 * n + 4 : ℝ) * R ^ (2 * n + 4)) *
          ((2 * n + 4 : ℝ) * δ * (ρ₁ / R) ^ (2 * n + 4)) =
          ‖L.G (2 * n + 4)‖ * δ * ρ₁ ^ (2 * n + 4) := by
        rw [div_pow]
        field_simp [hden_pos.ne', (pow_pos hR_pos (2 * n + 4)).ne']
      rwa [hid, mul_one] at hprod
    have hpow_le : (ρ / ρ₁) ^ (2 * n + 3) ≤ (ρ / ρ₁) ^ n :=
      pow_le_pow_of_le_one hq_nonneg hq_lt.le (by omega)
    have hcoeff : ‖L.G (2 * n + 4)‖ * ρ₁ ^ (2 * n + 3) ≤ (δ * ρ₁)⁻¹ := by
      rw [← one_div, le_div_iff₀' (mul_pos hδ_pos hρ₁_pos)]
      calc δ * ρ₁ * (‖L.G (2 * n + 4)‖ * ρ₁ ^ (2 * n + 3))
          = ‖L.G (2 * n + 4)‖ * δ * ρ₁ ^ (2 * n + 4) := by rw [pow_succ ρ₁ (2 * n + 3)]; ring
        _ ≤ 1 := hmul_le
    have hpow_eq : ρ ^ (2 * n + 3) = ρ₁ ^ (2 * n + 3) * (ρ / ρ₁) ^ (2 * n + 3) := by
      rw [div_pow ρ ρ₁, mul_div_cancel₀ _ (pow_ne_zero _ hρ₁_pos.ne')]
    calc ‖L.G (2 * n + 4)‖ * ρ ^ (2 * n + 3)
        = (‖L.G (2 * n + 4)‖ * ρ₁ ^ (2 * n + 3)) * (ρ / ρ₁) ^ (2 * n + 3) := by
            rw [hpow_eq]; ring
      _ ≤ (δ * ρ₁)⁻¹ * (ρ / ρ₁) ^ n :=
          mul_le_mul hcoeff hpow_le (pow_nonneg hq_nonneg _) (by positivity)
  let g : ℂ → ℂ := fun w ↦ ∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * w ^ (2 * n + 4)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 ρ) := fun w hw ↦
    (L.hasDerivAt_tsum_of_summable_bound hρ_pos hu (mem_ball_zero_iff.mp hw)).differentiableAt
      |>.differentiableWithinAt
  let F : ℂ → ℂ := fun w ↦ w * cexp (-g w)
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 ρ) :=
    ((differentiableOn_id.mul hg_diff.neg.cexp).analyticOnNhd isOpen_ball)
  have hσ_an : AnalyticOnNhd ℂ L.weierstrassSigma (Metric.ball 0 ρ) :=
    fun w _ ↦ L.analyticAt_weierstrassSigma w
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := L.exists_pos_norm_le_of_ne_zero
  have hev_eq : L.weierstrassSigma =ᶠ[𝓝 (0 : ℂ)] F := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)] with w hw
    exact L.weierstrassSigma_eq_mul_exp_neg_tsum hr₀_pos hr₀ (mem_ball_zero_iff.mp hw)
  have heqOn := hσ_an.eqOn_of_preconnected_of_eventuallyEq hF_an
    (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ_pos) hev_eq
  have hl_mem : (l : ℂ) ∈ Metric.ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr hl_lt_ρ
  have hval := heqOn hl_mem
  rw [L.weierstrassSigma_coe l] at hval
  exact mul_ne_zero hl (Complex.exp_ne_zero _) hval.symm

/-! ### Canonical Weierstrass Infinite Products of $\sigma_L$ -/

private def latticeDecompEquiv (L : PeriodPair) :
    Unit ⊕ ({l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)} ⊕
      {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)}) ≃ L.lattice := by
  classical
  refine
    { toFun := fun x ↦ match x with
        | .inl () => 0
        | .inr (.inl l) => l.val
        | .inr (.inr l) => -l.val
      invFun := fun w ↦
        if hw0 : (w : ℂ) = 0 then .inl ()
        else if hw : Complex.IsPosHalfPlane (w : ℂ) then .inr (.inl ⟨w, hw⟩)
        else .inr (.inr ⟨-w, (Complex.isPosHalfPlane_neg_iff hw0).mpr hw⟩)
      left_inv := fun x ↦ ?_
      right_inv := fun w ↦ ?_ }
  · rcases x with ⟨⟩ | (l | l)
    · simp
    · simp [l.property.ne_zero, l.property]
    · simp [l.property.ne_zero, l.property.not_neg]
  · by_cases hw0 : (w : ℂ) = 0
    · simp only [hw0, ↓reduceDIte]
      exact Subtype.ext hw0.symm
    · by_cases hw : Complex.IsPosHalfPlane (w : ℂ)
      · simp [hw0, hw]
      · simp [hw0, hw]

private lemma eventually_cofinite_le_norm_lattice (L : PeriodPair) (C : ℝ) :
    ∀ᶠ l : L.lattice in cofinite, C ≤ ‖(l : ℂ)‖ := by
  let B : ℝ := max C 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hsum : Summable (fun l : L.lattice ↦ ‖(l : ℂ)‖ ^ (-3 : ℝ)) := by
    simpa using ZLattice.summable_norm_rpow L.lattice (-3 : ℝ) (by simp; norm_num)
  have h0_fin : ∀ᶠ l : L.lattice in cofinite, l ≠ 0 := by simp [eventually_cofinite]
  filter_upwards [hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds
    (Real.rpow_pos_of_pos hB_pos (-3 : ℝ))), h0_fin] with l hlt hne
  have hl0 : (l : ℂ) ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hl_pos : 0 < ‖(l : ℂ)‖ := norm_pos_iff.mpr hl0
  have hB_le : B ≤ ‖(l : ℂ)‖ := by
    by_contra! hlt'
    exact not_le_of_gt hlt (Real.rpow_le_rpow_of_nonpos hl_pos hlt'.le (by norm_num))
  exact (le_max_left C 1).trans hB_le

private lemma norm_quadFactor_sub_one_le {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R)
    (hw : R ≤ ‖w‖) (hw0 : w ≠ 0) :
    ‖(1 - z ^ 2 / w ^ 2) * cexp (z ^ 2 / w ^ 2) - 1‖ ≤ 3 * R ^ 4 * ‖w‖ ^ (-4 : ℝ) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hu : ‖z ^ 2 / w ^ 2‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_pow, div_le_one (pow_pos hw_pos 2)]
    exact pow_le_pow_left₀ (norm_nonneg z) (hz.trans hw) 2
  have h1 : ‖(1 - z ^ 2 / w ^ 2) * cexp (z ^ 2 / w ^ 2) - 1‖ ≤ ‖z ^ 2 / w ^ 2‖ ^ 2 := by
    simpa [Complex.weierstrassFactor_one_left] using
      Complex.norm_weierstrassFactor_sub_one_le 1 hu
  refine h1.trans ?_
  rw [norm_div, norm_pow, norm_pow, div_pow, ← pow_mul, ← pow_mul]
  have hrpow : (‖w‖ ^ 4)⁻¹ = ‖w‖ ^ (-4 : ℝ) := by
    rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
  calc ‖z‖ ^ 4 / ‖w‖ ^ 4
      ≤ R ^ 4 / ‖w‖ ^ 4 := by gcongr
    _ ≤ 3 * (R ^ 4 / ‖w‖ ^ 4) := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = 3 * R ^ 4 * (‖w‖ ^ 4)⁻¹ := by ring
    _ = 3 * R ^ 4 * ‖w‖ ^ (-4 : ℝ) := by rw [hrpow]

/-- Summability of the quadratic primary-factor remainders over the positive half-lattice
$\Lambda_L^+ = \{l \in \Lambda_L : l \in \mathbb{C}^+\}$ for every $z \in \mathbb{C}$. -/
theorem summable_norm_weierstrassFactor_posHalf (L : PeriodPair) (z : ℂ) :
    Summable (fun l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)} ↦
      ‖(1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2) - 1‖) := by
  have hu_lat : Summable (fun l : L.lattice ↦ 3 * ‖z‖ ^ 4 * ‖(l : ℂ)‖ ^ (-4 : ℝ)) := by
    simpa using (ZLattice.summable_norm_rpow L.lattice (-4 : ℝ) (by simp; norm_num)).mul_left
      (3 * ‖z‖ ^ 4)
  have hu : Summable (fun l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)} ↦
      3 * ‖z‖ ^ 4 * ‖(l : ℂ)‖ ^ (-4 : ℝ)) :=
    hu_lat.comp_injective Subtype.coe_injective
  have hev : ∀ᶠ l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)} in cofinite,
      ‖z‖ ≤ ‖(l : ℂ)‖ :=
    Subtype.coe_injective.tendsto_cofinite.eventually (L.eventually_cofinite_le_norm_lattice ‖z‖)
  refine hu.of_norm_bounded_eventually ?_
  filter_upwards [hev] with l hl
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_quadFactor_sub_one_le le_rfl hl l.property.ne_zero

/-- Unconditional multipliability of the positive half-lattice quadratic Weierstrass product at
every $z \in \mathbb{C}$. -/
theorem multipliable_weierstrassSigma_posHalf (L : PeriodPair) (z : ℂ) :
    Multipliable (fun l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)} ↦
      (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2)) := by
  simpa using multipliable_one_add_of_summable (L.summable_norm_weierstrassFactor_posHalf z)

private lemma hasProdLocallyUniformlyOn_posHalf_tprod (L : PeriodPair) :
    HasProdLocallyUniformlyOn
      (fun (l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)}) (z : ℂ) ↦
        (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2))
      (fun z ↦ ∏' l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)},
        (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2))
      Set.univ := by
  let S := {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)}
  let F : S → ℂ → ℂ := fun l z ↦ (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2)
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hKR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦ by
    have hd : dist z 0 ≤ R₀ := mem_closedBall.mp (hR₀ hz)
    rw [dist_zero_right] at hd
    exact hd.trans (le_max_left R₀ 0)
  have hu : Summable (fun l : S ↦ 3 * R ^ 4 * ‖(l : ℂ)‖ ^ (-4 : ℝ)) := by
    have hu_lat : Summable (fun l : L.lattice ↦ 3 * R ^ 4 * ‖(l : ℂ)‖ ^ (-4 : ℝ)) := by
      simpa using (ZLattice.summable_norm_rpow L.lattice (-4 : ℝ) (by simp; norm_num)).mul_left
        (3 * R ^ 4)
    exact hu_lat.comp_injective Subtype.coe_injective
  have hev : ∀ᶠ l : S in cofinite, ∀ z ∈ K, ‖F l z - 1‖ ≤ 3 * R ^ 4 * ‖(l : ℂ)‖ ^ (-4 : ℝ) :=
    (Subtype.coe_injective.tendsto_cofinite.eventually
      (L.eventually_cofinite_le_norm_lattice R)).mono fun l hl z hz ↦
        norm_quadFactor_sub_one_le (hKR z hz) hl l.property.ne_zero
  have hcts : ∀ l : S, ContinuousOn (fun z ↦ F l z - 1) K := fun l ↦ by
    dsimp [F]
    fun_prop
  have hp := Summable.hasProdUniformlyOn_one_add hK hu hev hcts
  have h1 : (fun (l : S) z ↦ 1 + (F l z - 1)) = F := by ext l z; simp
  have h2 : (fun z ↦ ∏' l : S, (1 + (F l z - 1))) = fun z ↦ ∏' l : S, F l z := by
    ext z; simp
  rwa [h1, h2] at hp

private lemma logDeriv_quadFactor_eq_zeta_pair {z w : ℂ} (hw0 : w ≠ 0) (hsub : z ≠ w)
    (hadd : z ≠ -w) :
    logDeriv (fun y : ℂ ↦ (1 - y ^ 2 / w ^ 2) * cexp (y ^ 2 / w ^ 2)) z =
      (1 / (z - w) + 1 / w + z / w ^ 2) + (1 / (z - -w) + 1 / -w + z / (-w) ^ 2) := by
  have hcomp : HasDerivAt (fun y : ℂ ↦ (1 - y ^ 2 / w ^ 2) * cexp (y ^ 2 / w ^ 2))
      (-(z ^ 2 / w ^ 2) * cexp (z ^ 2 / w ^ 2) * (2 * z / w ^ 2)) z := by
    have hinner : HasDerivAt (fun y : ℂ ↦ y ^ 2 / w ^ 2) (2 * z / w ^ 2) z := by
      simpa using (hasDerivAt_pow 2 z).div_const (w ^ 2)
    convert ((hasDerivAt_const z (1 : ℂ)).sub hinner).mul hinner.cexp using 1
    dsimp only [Pi.sub_apply]; ring
  rw [logDeriv_apply, hcomp.deriv]
  have hzw1 : z - w ≠ 0 := sub_ne_zero.mpr hsub
  have hzw2 : z + w ≠ 0 := fun h0 ↦ hadd (eq_neg_of_add_eq_zero_left h0)
  have hfac : 1 - z ^ 2 / w ^ 2 = -((z - w) * (z + w)) / w ^ 2 := by
    field_simp [hw0]
    ring
  have hexp : cexp (z ^ 2 / w ^ 2) ≠ 0 := Complex.exp_ne_zero _
  rw [hfac, sub_neg_eq_add]
  field_simp [hw0, hzw1, hzw2, hexp]
  ring

private lemma tprod_posHalf_eq_dslope_weierstrassSigma (L : PeriodPair) (z : ℂ) :
    (∏' l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)},
      (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2)) =
        dslope L.weierstrassSigma 0 z := by
  let S := {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)}
  let F : S → ℂ → ℂ := fun l w ↦ (1 - w ^ 2 / (l : ℂ) ^ 2) * cexp (w ^ 2 / (l : ℂ) ^ 2)
  let Q : ℂ → ℂ := fun w ↦ ∏' l : S, F l w
  have hF_diff : ∀ l : S, Differentiable ℂ (F l) := fun l ↦ by dsimp [F]; fun_prop
  have hQ_loc := L.hasProdLocallyUniformlyOn_posHalf_tprod
  have hQ_diff : Differentiable ℂ Q :=
    differentiableOn_univ.mp <| hQ_loc.differentiableOn
      (Eventually.of_forall fun _ ↦
        (Differentiable.fun_finsetProd fun l _ ↦ hF_diff l).differentiableOn) isOpen_univ
  have hQ0 : Q 0 = 1 := by dsimp only [Q, F]; simp [sq]
  let P : ℂ → ℂ := fun w ↦ w * Q w
  have hP_diff : Differentiable ℂ P := differentiable_id.mul hQ_diff
  have hP_deriv0 : HasDerivAt P 1 0 := by
    have hd0 : HasDerivAt P (1 * Q 0 + 0 * deriv Q 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul (hQ_diff 0).hasDerivAt
    exact hd0.congr_deriv (by rw [hQ0]; ring)
  let U : Set ℂ := (L.lattice : Set ℂ)ᶜ
  have hU_open : IsOpen U := L.isClosed_lattice.isOpen_compl
  have hU_conn : IsConnected U :=
    Set.Countable.isConnected_compl_of_one_lt_rank (by simp) L.countable_lattice
  have hP_ode : ∀ w ∈ U, HasDerivAt P (L.weierstrassZeta w * P w) w := fun w hw ↦ by
    have hw_not : w ∉ L.lattice := hw
    have hw0 : w ≠ 0 := fun h0 ↦ hw_not (h0 ▸ L.lattice.zero_mem)
    have hFl_ne : ∀ l : S, F l w ≠ 0 := fun l h0 ↦ by
      dsimp [F] at h0
      rcases mul_eq_zero.mp h0 with hlin | hexp
      · have hsq : w ^ 2 = (l : ℂ) ^ 2 :=
          (div_eq_one_iff_eq (pow_ne_zero 2 l.property.ne_zero)).mp (sub_eq_zero.mp hlin).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · exact hw_not l.val.property
        · exact hw_not (L.lattice.neg_mem l.val.property)
      · exact Complex.exp_ne_zero _ hexp
    have hQw_ne : Q w ≠ 0 := by
      simpa [Q, F] using tprod_one_add_ne_zero_of_summable
        (fun l ↦ by simpa [F] using hFl_ne l) (L.summable_norm_weierstrassFactor_posHalf w)
    let ζTerm : ℂ → ℂ := fun u ↦ 1 / (w - u) + 1 / u + w / u ^ 2
    have hζ_sum : Summable (fun l : L.lattice ↦ ζTerm (l : ℂ)) :=
      (L.hasSum_weierstrassZeta w).summable
    have hsum_pos : Summable (fun l : S ↦ ζTerm (l : ℂ)) :=
      hζ_sum.comp_injective Subtype.coe_injective
    have hinj_neg : Function.Injective (fun l : S ↦ -l.val) := fun a b hab ↦
      Subtype.ext (neg_inj.mp hab)
    have hsum_neg : Summable (fun l : S ↦ ζTerm (-(l : ℂ))) :=
      (hζ_sum.comp_injective hinj_neg).congr fun _ ↦ rfl
    have hlog_eq : ∀ l : S, logDeriv (F l) w = ζTerm (l : ℂ) + ζTerm (-(l : ℂ)) := fun l ↦
      logDeriv_quadFactor_eq_zeta_pair l.property.ne_zero
        (fun h ↦ hw_not (h ▸ l.val.property)) (fun h ↦ hw_not
            (h ▸ L.lattice.neg_mem l.val.property))
    have hlog_sum : Summable (fun l : S ↦ logDeriv (F l) w) :=
      (hsum_pos.add hsum_neg).congr fun l ↦ (hlog_eq l).symm
    have hQ_unif : MultipliableLocallyUniformlyOn F U :=
      ⟨Q, hQ_loc.mono (subset_univ U)⟩
    have hlogDeriv_Q : logDeriv Q w = ∑' l : S, logDeriv (F l) w :=
      logDeriv_tprod_eq_tsum hU_open hw hFl_ne (fun l ↦ (hF_diff l).differentiableOn)
        hlog_sum hQ_unif hQw_ne
    have hζ_decomp : L.weierstrassZeta w = 1 / w + logDeriv Q w := by
      let G : Unit ⊕ (S ⊕ S) → ℂ := fun x ↦ ζTerm (L.latticeDecompEquiv x : ℂ)
      have htsum : L.weierstrassZeta w = ∑' x, G x := by
        rw [← (L.hasSum_weierstrassZeta w).tsum_eq]
        exact (L.latticeDecompEquiv.tsum_eq (fun l : L.lattice ↦ ζTerm (l : ℂ))).symm
      have hG_inl : Summable (G ∘ Sum.inl) := Summable.of_finite
      have hG_pos : Summable ((G ∘ Sum.inr) ∘ Sum.inl) := hsum_pos.congr fun _ ↦ rfl
      have hG_neg : Summable ((G ∘ Sum.inr) ∘ Sum.inr) := hsum_neg.congr fun _ ↦ rfl
      have hG_inr : Summable (G ∘ Sum.inr) := Summable.sum _ hG_pos hG_neg
      have hsplit : (∑' i : S ⊕ S, G (.inr i)) =
          (∑' l : S, G (.inr (.inl l))) + (∑' l : S, G (.inr (.inr l))) :=
        hG_pos.tsum_sum hG_neg
      rw [htsum, hG_inl.tsum_sum hG_inr, hsplit]
      have h0 : (∑' u : Unit, G (.inl u)) = 1 / w := by
        dsimp only [G, ζTerm]
        have hz0 : (L.latticeDecompEquiv (.inl ()) : ℂ) = 0 := rfl
        simp [hz0]
      have hpair : (∑' l : S, G (.inr (.inl l))) + (∑' l : S, G (.inr (.inr l))) =
          ∑' l : S, logDeriv (F l) w := by
        have hadd : (∑' l : S, G (.inr (.inl l))) + (∑' l : S, G (.inr (.inr l))) =
            ∑' l : S, (G (.inr (.inl l)) + G (.inr (.inr l))) := (hG_pos.tsum_add hG_neg).symm
        rw [hadd]
        exact tsum_congr fun l ↦ (hlog_eq l).symm
      rw [h0, hpair, hlogDeriv_Q]
    have hdP : HasDerivAt P (1 * Q w + w * deriv Q w) w :=
      (hasDerivAt_id w).mul (hQ_diff w).hasDerivAt
    refine hdP.congr_deriv ?_
    rw [hζ_decomp, logDeriv_apply]
    dsimp [P]
    field_simp [hw0, hQw_ne]
  let q : ℂ → ℂ := fun w ↦ P w / L.weierstrassSigma w
  have hq_deriv : ∀ w ∈ U, HasDerivAt q 0 w := fun w hw ↦ by
    have hσ : L.weierstrassSigma w ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff w).mp hw
    convert (hP_ode w hw).div (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hw) hσ using 1
    field_simp [hσ]
    ring
  obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty
  set c : ℂ := q z₀
  have hq_const : ∀ w ∈ U, q w = c := fun w hw ↦
    hU_open.is_const_of_deriv_eq_zero hU_conn.isPreconnected
      (fun y hy ↦ (hq_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hq_deriv y hy).deriv) hw hz₀
  have hoff : ∀ w ∈ U, P w = c * L.weierstrassSigma w := fun w hw ↦ by
    have hσ : L.weierstrassSigma w ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff w).mp hw
    exact (div_eq_iff hσ).mp (hq_const w hw)
  have hall : ∀ w : ℂ, P w = c * L.weierstrassSigma w := fun w ↦
    congrFun (hP_diff.continuous.ext_on (L.countable_lattice.dense_compl ℂ)
      (continuous_const.mul L.continuous_weierstrassSigma) hoff) w
  have hc1 : c = 1 := by
    have h1 : HasDerivAt (fun w ↦ c * L.weierstrassSigma w) (c * 1) 0 :=
      L.hasDerivAt_weierstrassSigma_zero.const_mul c
    have h2 : HasDerivAt (fun w ↦ c * L.weierstrassSigma w) 1 0 :=
      hP_deriv0.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (hall w).symm)
    simpa only [mul_one] using h1.unique h2
  change Q z = dslope L.weierstrassSigma 0 z
  by_cases hz : z = 0
  · subst hz
    rw [hQ0, dslope_same, L.deriv_weierstrassSigma_zero]
  · have hPz : z * Q z = z * dslope L.weierstrassSigma 0 z := by
      have h1 := hall z
      rw [hc1, one_mul] at h1
      have hfac : L.weierstrassSigma z = z * dslope L.weierstrassSigma 0 z := by
        simpa [L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 z).symm
      exact h1.trans hfac
    exact mul_left_cancel₀ hz hPz

/-- Locally uniform convergence on $\mathbb{C}$ of the positive half-lattice quadratic Weierstrass
product to $\mathrm{dslope}(\sigma_L, 0)(z) = \sigma_L(z) / z$. -/
theorem hasProdLocallyUniformlyOn_weierstrassSigma_posHalf (L : PeriodPair) :
    HasProdLocallyUniformlyOn
      (fun (l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)}) (z : ℂ) ↦
        (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2))
      (dslope L.weierstrassSigma 0)
      Set.univ := by
  have heq : (fun z ↦ ∏' l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)},
      (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2)) = dslope L.weierstrassSigma 0 :=
    funext L.tprod_posHalf_eq_dslope_weierstrassSigma
  exact heq ▸ L.hasProdLocallyUniformlyOn_posHalf_tprod

/-- `HasProd` representation of $\mathrm{dslope}(\sigma_L, 0)(z)$ over the positive half-lattice
$\Lambda_L^+$. -/
theorem hasProd_weierstrassSigma_posHalf (L : PeriodPair) (z : ℂ) :
    HasProd (fun l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)} ↦
      (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2))
      (dslope L.weierstrassSigma 0 z) := by
  rw [← L.tprod_posHalf_eq_dslope_weierstrassSigma z]
  exact (L.multipliable_weierstrassSigma_posHalf z).hasProd

/-- **Positive half-lattice canonical Weierstrass product of $\sigma_L$**: for every period pair
$L$ and every $z \in \mathbb{C}$,
$\sigma_L(z) = z \prod_{l \in \Lambda_L^+} (1 - z^2 / l^2)\exp(z^2 / l^2)$. -/
theorem weierstrassSigma_eq_mul_tprod_posHalf (L : PeriodPair) (z : ℂ) :
    L.weierstrassSigma z =
      z * ∏' l : {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)},
        (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2) := by
  have hfac : L.weierstrassSigma z = z * dslope L.weierstrassSigma 0 z := by
    simpa [L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 z).symm
  rw [hfac, L.tprod_posHalf_eq_dslope_weierstrassSigma z]

private lemma primaryFactor_two_eq (z w : ℂ) :
    Complex.weierstrassPrimaryFactor 2 (z / w) =
      (1 - z / w) * cexp (z / w + z ^ 2 / (2 * w ^ 2)) := by
  rw [Complex.weierstrassPrimaryFactor_def]
  congr 2
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  push_cast
  rw [div_pow, div_div]
  ring

/-- Summability of the genus-$2$ Weierstrass primary-factor remainders over the full lattice
$\Lambda_L$ for every $z \in \mathbb{C}$. -/
theorem summable_norm_weierstrassPrimaryFactor_lattice (L : PeriodPair) (z : ℂ) :
    Summable (fun l : L.lattice ↦
      ‖(if (l : ℂ) = 0 then (1 : ℂ)
        else (1 - z / (l : ℂ)) * cexp (z / (l : ℂ) + z ^ 2 / (2 * (l : ℂ) ^ 2))) - 1‖) := by
  have hu : Summable (fun l : L.lattice ↦ 4 * ‖z‖ ^ 3 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) := by
    simpa using (ZLattice.summable_norm_rpow L.lattice (-3 : ℝ) (by simp; norm_num)).mul_left
      (4 * ‖z‖ ^ 3)
  have h0_fin : ∀ᶠ l : L.lattice in cofinite, l ≠ 0 := by simp [eventually_cofinite]
  refine hu.of_norm_bounded_eventually ?_
  filter_upwards [L.eventually_cofinite_le_norm_lattice (2 * ‖z‖), h0_fin] with l hl hne
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hl0 : (l : ℂ) ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hl_pos : 0 < ‖(l : ℂ)‖ := norm_pos_iff.mpr hl0
  simp only [hl0, ↓reduceIte, ← primaryFactor_two_eq]
  have hz_half : ‖z / (l : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ hl_pos]
    linarith
  have hbound := Complex.norm_weierstrassPrimaryFactor_sub_one_le 2 hz_half
  have hrpow : (‖(l : ℂ)‖ ^ 3)⁻¹ = ‖(l : ℂ)‖ ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
  refine hbound.trans ?_
  rw [norm_div, div_pow, div_eq_mul_inv, ← mul_assoc, hrpow]

/-- Unconditional multipliability of the full-lattice genus-$2$ canonical Weierstrass product for
every $z \in \mathbb{C}$. -/
theorem multipliable_weierstrassSigma_lattice (L : PeriodPair) (z : ℂ) :
    Multipliable (fun l : L.lattice ↦
      if (l : ℂ) = 0 then (1 : ℂ)
      else (1 - z / (l : ℂ)) * cexp (z / (l : ℂ) + z ^ 2 / (2 * (l : ℂ) ^ 2))) := by
  simpa using multipliable_one_add_of_summable (L.summable_norm_weierstrassPrimaryFactor_lattice z)

/-- `HasProd` representation of $\mathrm{dslope}(\sigma_L, 0)(z)$ via the full-lattice genus-$2$
canonical Weierstrass product. -/
theorem hasProd_weierstrassSigma_lattice (L : PeriodPair) (z : ℂ) :
    HasProd (fun l : L.lattice ↦
      if (l : ℂ) = 0 then (1 : ℂ)
      else (1 - z / (l : ℂ)) * cexp (z / (l : ℂ) + z ^ 2 / (2 * (l : ℂ) ^ 2)))
      (dslope L.weierstrassSigma 0 z) := by
  let S := {l : L.lattice // Complex.IsPosHalfPlane (l : ℂ)}
  let g : L.lattice → ℂ := fun l ↦
    if (l : ℂ) = 0 then 1 else (1 - z / (l : ℂ)) * cexp (z / (l : ℂ) + z ^ 2 / (2 * (l : ℂ) ^ 2))
  have hg_mul : Multipliable g := L.multipliable_weierstrassSigma_lattice z
  suffices h : (∏' l : L.lattice, g l) = dslope L.weierstrassSigma 0 z by
    exact h ▸ hg_mul.hasProd
  have hsum_lat := L.summable_norm_weierstrassPrimaryFactor_lattice z
  let H : Unit ⊕ (S ⊕ S) → ℂ := g ∘ L.latticeDecompEquiv
  have hH_inl : Multipliable (H ∘ Sum.inl) := Multipliable.of_finite
  have hm_pos : Multipliable ((H ∘ Sum.inr) ∘ Sum.inl) := by
    have hs : Summable (fun l : S ↦ ‖g l.val - 1‖) :=
      hsum_lat.comp_injective Subtype.coe_injective
    exact (multipliable_one_add_of_summable hs).congr fun l ↦ add_sub_cancel 1 (g l.val)
  have hinj_neg : Function.Injective (fun l : S ↦ -l.val) := fun a b hab ↦
    Subtype.ext (neg_inj.mp hab)
  have hm_neg : Multipliable ((H ∘ Sum.inr) ∘ Sum.inr) := by
    have hs : Summable (fun l : S ↦ ‖g (-l.val) - 1‖) :=
      (hsum_lat.comp_injective hinj_neg).congr fun _ ↦ rfl
    exact (multipliable_one_add_of_summable hs).congr fun l ↦ add_sub_cancel 1 (g (-l.val))
  have hH_inr : Multipliable (H ∘ Sum.inr) := Multipliable.sum _ hm_pos hm_neg
  have hsplit : (∏' i : S ⊕ S, H (.inr i)) =
      (∏' l : S, H (.inr (.inl l))) * (∏' l : S, H (.inr (.inr l))) :=
    hm_pos.tprod_sum hm_neg
  rw [← L.latticeDecompEquiv.tprod_eq g]
  change (∏' x, H x) = dslope L.weierstrassSigma 0 z
  rw [hH_inl.tprod_sum hH_inr, hsplit]
  have h0 : (∏' u : Unit, H (.inl u)) = 1 := by
    dsimp only [H, g, Function.comp_apply]
    have hz0 : (L.latticeDecompEquiv (.inl ()) : ℂ) = 0 := rfl
    simp [hz0]
  have hprod_mul : (∏' l : S, H (.inr (.inl l))) * (∏' l : S, H (.inr (.inr l))) =
      ∏' l : S, (H (.inr (.inl l)) * H (.inr (.inr l))) :=
    (hm_pos.hasProd.mul hm_neg.hasProd).tprod_eq.symm
  rw [h0, one_mul, hprod_mul, ← L.tprod_posHalf_eq_dslope_weierstrassSigma z]
  refine tprod_congr fun l ↦ ?_
  have hl0 : (l.val : ℂ) ≠ 0 := l.property.ne_zero
  have hinl : L.latticeDecompEquiv (.inr (.inl l)) = l.val := rfl
  have hinr : L.latticeDecompEquiv (.inr (.inr l)) = -l.val := rfl
  simp only [H, Function.comp_apply, hinl, hinr, g, Submodule.coe_neg, neg_eq_zero, hl0,
    ↓reduceIte]
  calc (1 - z / (l : ℂ)) * cexp (z / (l : ℂ) + z ^ 2 / (2 * (l : ℂ) ^ 2)) *
        ((1 - z / -(l : ℂ)) * cexp (z / -(l : ℂ) + z ^ 2 / (2 * (-(l : ℂ)) ^ 2)))
      = ((1 - z / (l : ℂ)) * (1 - z / -(l : ℂ))) *
          (cexp (z / (l : ℂ) + z ^ 2 / (2 * (l : ℂ) ^ 2)) *
            cexp (z / -(l : ℂ) + z ^ 2 / (2 * (-(l : ℂ)) ^ 2))) := by ring
    _ = (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2) := by
        rw [← Complex.exp_add]
        congr 1
        · field_simp [hl0]; ring
        · congr 1; field_simp [hl0]; ring

/-- **Full-lattice genus-$2$ canonical Weierstrass product of $\sigma_L$**: for every period pair
$L$ and every $z \in \mathbb{C}$,
$\sigma_L(z) = z \prod_{l \in \Lambda_L \setminus \{0\}}
  (1 - z / l)\exp\bigl(z / l + z^2 / (2 l^2)\bigr)$. -/
theorem weierstrassSigma_eq_mul_tprod_lattice (L : PeriodPair) (z : ℂ) :
    L.weierstrassSigma z =
      z * ∏' l : L.lattice,
        if (l : ℂ) = 0 then (1 : ℂ)
        else (1 - z / (l : ℂ)) * cexp (z / (l : ℂ) + z ^ 2 / (2 * (l : ℂ) ^ 2)) := by
  have hfac : L.weierstrassSigma z = z * dslope L.weierstrassSigma 0 z := by
    simpa [L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 z).symm
  rw [hfac, (L.hasProd_weierstrassSigma_lattice z).tprod_eq]

end PeriodPair

namespace UpperHalfPlane

/-! ### Coprime-Ray Double-Product Factorizations on `ℍ` -/

private def coprimePosHalfEquiv (τ : ℍ) :
    ℕ × {p : ℤ × ℤ // p.1.gcd p.2 = 1 ∧ Complex.IsPosHalfPlane ((p.1 : ℂ) * (τ : ℂ) + p.2)} ≃
      {l : τ.periodPair.lattice // Complex.IsPosHalfPlane (l : ℂ)} where
  toFun q :=
    let d : ℤ := (q.1 : ℤ) + 1
    ⟨τ.periodPair.latticeEquivProd.symm (d * q.2.val.1, d * q.2.val.2), by
      have hcoe : (τ.periodPair.latticeEquivProd.symm (d * q.2.val.1, d * q.2.val.2) : ℂ) =
          (((q.1 : ℝ) + 1 : ℝ) : ℂ) * ((q.2.val.1 : ℂ) * (τ : ℂ) + q.2.val.2) := by
        rw [τ.periodPair.latticeEquiv_symm_apply]
        simp only [d, periodPair_ω₁, periodPair_ω₂, mul_one]
        push_cast
        ring
      rw [hcoe, Complex.isPosHalfPlane_pos_mul (by positivity)]
      exact q.2.property.2⟩
  invFun l :=
    let ab := τ.periodPair.latticeEquivProd l.val
    let g : ℕ := ab.1.gcd ab.2
    have hl_eq : (ab.1 : ℂ) * (τ : ℂ) + ab.2 = (l.val : ℂ) := by
      simpa [ab] using τ.periodPair.latticeEquiv_symm_apply ab |>.symm.trans
        (congrArg Subtype.val (τ.periodPair.latticeEquivProd.symm_apply_apply l.val))
    have hg_ne : g ≠ 0 := by
      intro hg0
      obtain ⟨ha0, hb0⟩ := Int.gcd_eq_zero_iff.mp hg0
      apply l.property.ne_zero
      rw [← hl_eq, ha0, hb0]
      simp
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
    have hmul_a : (g : ℤ) * (ab.1 / (g : ℤ)) = ab.1 :=
      Int.mul_ediv_cancel' (Int.gcd_dvd_left ab.1 ab.2)
    have hmul_b : (g : ℤ) * (ab.2 / (g : ℤ)) = ab.2 :=
      Int.mul_ediv_cancel' (Int.gcd_dvd_right ab.1 ab.2)
    ⟨g - 1, ⟨(ab.1 / (g : ℤ), ab.2 / (g : ℤ)), by
      have hgcd : ((g : ℤ) * (ab.1 / (g : ℤ))).gcd ((g : ℤ) * (ab.2 / (g : ℤ))) = g := by
        rw [hmul_a, hmul_b]
      rw [Int.gcd_mul_left, Int.natAbs_natCast] at hgcd
      exact Nat.eq_of_mul_eq_mul_left hg_pos (hgcd.trans (mul_one g).symm), by
      have hscale : (((g : ℝ) : ℂ) *
          (((ab.1 / (g : ℤ) : ℤ) : ℂ) * (τ : ℂ) + ((ab.2 / (g : ℤ) : ℤ) : ℂ))) = (l.val : ℂ) := by
        calc (((g : ℝ) : ℂ) *
              (((ab.1 / (g : ℤ) : ℤ) : ℂ) * (τ : ℂ) + ((ab.2 / (g : ℤ) : ℤ) : ℂ)))
            = (((g : ℤ) * (ab.1 / (g : ℤ)) : ℤ) : ℂ) * (τ : ℂ) +
                (((g : ℤ) * (ab.2 / (g : ℤ)) : ℤ) : ℂ) := by push_cast; ring
          _ = (l.val : ℂ) := by rw [hmul_a, hmul_b, hl_eq]
      exact (Complex.isPosHalfPlane_pos_mul (Nat.cast_pos.mpr hg_pos) _).mp (hscale ▸ l.property)⟩⟩
  left_inv q := by
    rcases q with ⟨k, ⟨⟨m, n⟩, hcop, hpos⟩⟩
    have hd : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hgcd : (((k : ℤ) + 1) * m).gcd (((k : ℤ) + 1) * n) = k + 1 := by
      rw [hd, Int.gcd_mul_left, Int.natAbs_natCast, hcop, mul_one]
    ext
    · dsimp only
      rw [LinearEquiv.apply_symm_apply, hgcd]
      omega
    · dsimp only
      rw [LinearEquiv.apply_symm_apply, hgcd, hd]
      exact Int.mul_ediv_cancel_left m (by positivity)
    · dsimp only
      rw [LinearEquiv.apply_symm_apply, hgcd, hd]
      exact Int.mul_ediv_cancel_left n (by positivity)
  right_inv l := by
    ext1
    apply τ.periodPair.latticeEquivProd.injective
    rw [LinearEquiv.apply_symm_apply]
    set ab := τ.periodPair.latticeEquivProd l.val
    set g : ℕ := ab.1.gcd ab.2
    have hl_eq : (ab.1 : ℂ) * (τ : ℂ) + ab.2 = (l.val : ℂ) := by
      simpa [ab] using τ.periodPair.latticeEquiv_symm_apply ab |>.symm.trans
        (congrArg Subtype.val (τ.periodPair.latticeEquivProd.symm_apply_apply l.val))
    have hg_ne : g ≠ 0 := by
      intro hg0
      obtain ⟨ha0, hb0⟩ := Int.gcd_eq_zero_iff.mp hg0
      apply l.property.ne_zero
      rw [← hl_eq, ha0, hb0]
      simp
    have hg_sub : ((g - 1 : ℕ) : ℤ) + 1 = (g : ℤ) := by omega
    ext
    · dsimp only
      rw [hg_sub]
      exact Int.mul_ediv_cancel' (Int.gcd_dvd_left ab.1 ab.2)
    · dsimp only
      rw [hg_sub]
      exact Int.mul_ediv_cancel' (Int.gcd_dvd_right ab.1 ab.2)

private lemma coe_coprimePosHalfEquiv (τ : ℍ) (k : ℕ)
    (p : {p : ℤ × ℤ // p.1.gcd p.2 = 1 ∧ Complex.IsPosHalfPlane ((p.1 : ℂ) * (τ : ℂ) + p.2)}) :
    ((coprimePosHalfEquiv τ (k, p)).val : ℂ) =
      ((k : ℂ) + 1) * ((p.val.1 : ℂ) * (τ : ℂ) + p.val.2) := by
  dsimp [coprimePosHalfEquiv]
  rw [τ.periodPair.latticeEquiv_symm_apply]
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one]
  push_cast
  ring

private lemma mul_coe_add_ne_zero_of_gcd_eq_one (τ : ℍ) {m n : ℤ} (hcop : m.gcd n = 1) :
    (m : ℂ) * (τ : ℂ) + n ≠ 0 := by
  intro h0
  have hlat : τ.periodPair.latticeEquivProd.symm (m, n) = 0 := by
    ext
    simpa [τ.periodPair.latticeEquiv_symm_apply] using h0
  have hmn : (m, n) = (0, 0) :=
    τ.periodPair.latticeEquivProd.symm.injective (hlat.trans (map_zero _).symm)
  rw [Prod.mk.injEq] at hmn
  rw [hmn.1, hmn.2] at hcop
  norm_num at hcop

private noncomputable def invSqCoprimeEquiv (τ : ℍ) :
    {p : ℤ × ℤ // p.1.gcd p.2 = 1 ∧ Complex.IsPosHalfPlane ((p.1 : ℂ) * (τ : ℂ) + p.2)} ≃
      {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹} :=
  Equiv.ofBijective
    (fun p ↦ ⟨(((p.val.1 : ℂ) * (τ : ℂ) + p.val.2) ^ 2)⁻¹, p.val.1, p.val.2, p.property.1, rfl⟩)
    ⟨fun p₁ p₂ heq ↦ by
      have hval : (((p₁.val.1 : ℂ) * (τ : ℂ) + p₁.val.2) ^ 2)⁻¹ =
          (((p₂.val.1 : ℂ) * (τ : ℂ) + p₂.val.2) ^ 2)⁻¹ := congrArg Subtype.val heq
      have hsq : ((p₁.val.1 : ℂ) * (τ : ℂ) + p₁.val.2) ^ 2 =
          ((p₂.val.1 : ℂ) * (τ : ℂ) + p₂.val.2) ^ 2 := inv_inj.mp hval
      have hlin : (p₁.val.1 : ℂ) * (τ : ℂ) + p₁.val.2 = (p₂.val.1 : ℂ) * (τ : ℂ) + p₂.val.2 :=
        Complex.eq_of_sq_eq_of_isPosHalfPlane p₁.property.2 p₂.property.2 hsq
      have hlat : τ.periodPair.latticeEquivProd.symm p₁.val =
          τ.periodPair.latticeEquivProd.symm p₂.val := by
        ext
        simpa [τ.periodPair.latticeEquiv_symm_apply] using hlin
      exact Subtype.ext (τ.periodPair.latticeEquivProd.symm.injective hlat),
    fun ⟨x, m, n, hcop, hx⟩ ↦ by
      subst hx
      rcases Complex.isPosHalfPlane_or_neg (mul_coe_add_ne_zero_of_gcd_eq_one τ hcop) with
        hpos | hneg
      · exact ⟨⟨(m, n), hcop, hpos⟩, rfl⟩
      · refine ⟨⟨(-m, -n), by simpa using hcop, ?_⟩, ?_⟩
        · convert hneg using 1
          push_cast
          ring
        · ext
          dsimp only
          congr 1
          push_cast
          ring⟩

private lemma coe_invSqCoprimeEquiv (τ : ℍ)
    (p : {p : ℤ × ℤ // p.1.gcd p.2 = 1 ∧ Complex.IsPosHalfPlane ((p.1 : ℂ) * (τ : ℂ) + p.2)}) :
    (invSqCoprimeEquiv τ p : ℂ) = (((p.val.1 : ℂ) * (τ : ℂ) + p.val.2) ^ 2)⁻¹ :=
  (rfl)

/-- **Coprime-ray canonical Weierstrass product on $\mathbb{H}$**: for every $\tau \in \mathbb{H}$
and $z \in \mathbb{C}$, $\sigma_{\Lambda_\tau}(z)$ factors over $k \in \mathbb{N}$ ($k + 1 \ge 1$)
and primitive positive half-lattice pairs $(m, n) \in \mathbb{Z}^2$ ($\gcd(m, n) = 1$,
$m\tau + n \in \mathbb{C}^+$). -/
theorem weierstrassSigma_eq_mul_tprod_pnat_coprime (τ : ℍ) (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      z * ∏' k : ℕ,
        ∏' p : {p : ℤ × ℤ // p.1.gcd p.2 = 1 ∧
            Complex.IsPosHalfPlane ((p.1 : ℂ) * (τ : ℂ) + p.2)},
          (1 - z ^ 2 / (((k : ℂ) + 1) ^ 2 * ((p.val.1 : ℂ) * (τ : ℂ) + p.val.2) ^ 2)) *
            cexp (z ^ 2 / (((k : ℂ) + 1) ^ 2 * ((p.val.1 : ℂ) * (τ : ℂ) + p.val.2) ^ 2)) := by
  let P := {p : ℤ × ℤ // p.1.gcd p.2 = 1 ∧ Complex.IsPosHalfPlane ((p.1 : ℂ) * (τ : ℂ) + p.2)}
  let g : ℕ → P → ℂ := fun k p ↦
    (1 - z ^ 2 / (((k : ℂ) + 1) ^ 2 * ((p.val.1 : ℂ) * (τ : ℂ) + p.val.2) ^ 2)) *
      cexp (z ^ 2 / (((k : ℂ) + 1) ^ 2 * ((p.val.1 : ℂ) * (τ : ℂ) + p.val.2) ^ 2))
  have hpull : ∀ q : ℕ × P,
      (1 - z ^ 2 / (coprimePosHalfEquiv τ q : ℂ) ^ 2) *
        cexp (z ^ 2 / (coprimePosHalfEquiv τ q : ℂ) ^ 2) = g q.1 q.2 := fun ⟨k, p⟩ ↦ by
    rw [coe_coprimePosHalfEquiv, mul_pow]
  have hsum_norm : Summable (fun q : ℕ × P ↦ ‖g q.1 q.2 - 1‖) := by
    have hs := (coprimePosHalfEquiv τ).summable_iff.mpr
      (τ.periodPair.summable_norm_weierstrassFactor_posHalf z)
    exact hs.congr fun q ↦ by simp [hpull q]
  have hm_uncurry : Multipliable (Function.uncurry g) :=
    (multipliable_one_add_of_summable hsum_norm).congr fun ⟨k, p⟩ ↦ by
      simp [Function.uncurry, g]
  have hm_inner : ∀ k : ℕ, Multipliable (g k) := fun k ↦
    (multipliable_one_add_of_summable (hsum_norm.prod_factor k)).congr fun p ↦ by simp [g]
  rw [τ.periodPair.weierstrassSigma_eq_mul_tprod_posHalf z,
    ← (coprimePosHalfEquiv τ).tprod_eq]
  congr 1
  calc (∏' q : ℕ × P,
        (1 - z ^ 2 / (coprimePosHalfEquiv τ q : ℂ) ^ 2) *
          cexp (z ^ 2 / (coprimePosHalfEquiv τ q : ℂ) ^ 2))
      = ∏' q : ℕ × P, Function.uncurry g q := tprod_congr hpull
    _ = ∏' (k : ℕ) (p : P), g k p := hm_uncurry.tprod_prod_uncurry hm_inner

private lemma summable_norm_inv_sq_coprime_uncurry (τ : ℍ) (z : ℂ) :
    Summable (fun q : ℕ × {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧
        x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹} ↦
      ‖(1 - z ^ 2 * (q.2 : ℂ) / ((q.1 : ℂ) + 1) ^ 2) *
        cexp (z ^ 2 * (q.2 : ℂ) / ((q.1 : ℂ) + 1) ^ 2) - 1‖) := by
  let e := (Equiv.prodCongr (Equiv.refl ℕ) (invSqCoprimeEquiv τ).symm).trans (coprimePosHalfEquiv τ)
  have hs := e.summable_iff.mpr (τ.periodPair.summable_norm_weierstrassFactor_posHalf z)
  refine hs.congr fun ⟨k, x⟩ ↦ ?_
  set p := (invSqCoprimeEquiv τ).symm x
  have hx : (x : ℂ) = (((p.val.1 : ℂ) * (τ : ℂ) + p.val.2) ^ 2)⁻¹ := by
    have h1 := (invSqCoprimeEquiv τ).apply_symm_apply x
    exact congrArg Subtype.val h1.symm
  have he : (e (k, x) : ℂ) = ((k : ℂ) + 1) * ((p.val.1 : ℂ) * (τ : ℂ) + p.val.2) :=
    coe_coprimePosHalfEquiv τ k p
  have harg : z ^ 2 / (e (k, x) : ℂ) ^ 2 = z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2 := by
    rw [he, hx, mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  simp [harg]

/-- Unconditional multipliability of the inner coprime-ray product over
$X_\tau(0) = \{((m\tau + n)^2)^{-1} : \gcd(m, n) = 1\}$ for every $k \in \mathbb{N}$ and
$z \in \mathbb{C}$. -/
theorem multipliable_weierstrassSigma_inv_sq_coprime_inner (τ : ℍ) (z : ℂ) (k : ℕ) :
    Multipliable (fun x : {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧
        x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹} ↦
      (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2) *
        cexp (z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)) :=
  (multipliable_one_add_of_summable
    ((summable_norm_inv_sq_coprime_uncurry τ z).prod_factor k)).congr fun _ ↦ by simp

/-- Unconditional multipliability of the outer product over $k \in \mathbb{N}$ of the coprime-ray
products over $X_\tau(0) = \{((m\tau + n)^2)^{-1} : \gcd(m, n) = 1\}$. -/
theorem multipliable_weierstrassSigma_inv_sq_coprime_outer (τ : ℍ) (z : ℂ) :
    Multipliable (fun k : ℕ ↦
      ∏' x : {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹},
        (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2) *
          cexp (z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)) := by
  have hm_uncurry : Multipliable (fun q : ℕ × {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧
        x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹} ↦
      (1 - z ^ 2 * (q.2 : ℂ) / ((q.1 : ℂ) + 1) ^ 2) *
        cexp (z ^ 2 * (q.2 : ℂ) / ((q.1 : ℂ) + 1) ^ 2)) :=
    (multipliable_one_add_of_summable (summable_norm_inv_sq_coprime_uncurry τ z)).congr
      fun _ ↦ by simp
  exact (hm_uncurry.hasProd.prod_fiberwise fun k ↦
    (multipliable_weierstrassSigma_inv_sq_coprime_inner τ z k).hasProd).multipliable

/-- **Inverse-square coprime-ray Weierstrass product on $\mathbb{H}$**: for every
$\tau \in \mathbb{H}$ and $z \in \mathbb{C}$,
$\sigma_{\Lambda_\tau}(z) = z \prod_{k=0}^\infty \prod_{x \in X_\tau(0)}
  \bigl(1 - z^2 x / (k + 1)^2\bigr)\exp\bigl(z^2 x / (k + 1)^2\bigr)$, where
$X_\tau(0) = \{((m\tau + n)^2)^{-1} : \gcd(m, n) = 1\}$. -/
theorem weierstrassSigma_eq_mul_tprod_inv_sq_coprime (τ : ℍ) (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      z * ∏' k : ℕ,
        ∏' x : {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹},
          (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2) *
            cexp (z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2) := by
  rw [weierstrassSigma_eq_mul_tprod_pnat_coprime τ z]
  congr 1
  refine tprod_congr fun k ↦ ?_
  rw [← (invSqCoprimeEquiv τ).tprod_eq]
  refine tprod_congr fun p ↦ ?_
  have harg : z ^ 2 * (invSqCoprimeEquiv τ p : ℂ) / ((k : ℂ) + 1) ^ 2 =
      z ^ 2 / (((k : ℂ) + 1) ^ 2 * ((p.val.1 : ℂ) * (τ : ℂ) + p.val.2) ^ 2) := by
    rw [coe_invSqCoprimeEquiv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [harg]

/-- **Commuted inverse-square coprime-ray Weierstrass product on $\mathbb{H}$**: for every
$\tau \in \mathbb{H}$ and $z \in \mathbb{C}$, the products over $k \in \mathbb{N}$ and
$x \in X_\tau(0)$ commute unconditionally. -/
theorem weierstrassSigma_eq_mul_tprod_inv_sq_coprime_comm (τ : ℍ) (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      z * ∏' x : {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹},
        ∏' k : ℕ,
          (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2) *
            cexp (z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2) := by
  let X := {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹}
  let g : ℕ → X → ℂ := fun k x ↦
    (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2) * cexp (z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)
  have hsum := summable_norm_inv_sq_coprime_uncurry τ z
  have hm_uncurry : Multipliable (Function.uncurry g) :=
    (multipliable_one_add_of_summable hsum).congr fun ⟨k, x⟩ ↦ by simp [Function.uncurry, g]
  have hm_k : ∀ k : ℕ, Multipliable (g k) :=
    multipliable_weierstrassSigma_inv_sq_coprime_inner τ z
  have hm_x : ∀ x : X, Multipliable (fun k : ℕ ↦ g k x) := fun x ↦
    (multipliable_one_add_of_summable (hsum.prod_symm.prod_factor x)).congr fun k ↦ by simp [g]
  rw [weierstrassSigma_eq_mul_tprod_inv_sq_coprime τ z,
    ← hm_uncurry.tprod_comm' hm_k hm_x]

/-- **Reciprocal coprime-ray infinite product of $z / \sigma_{\Lambda_\tau}(z)$**: away from the
lattice $\Lambda_\tau = \mathbb{Z}\tau + \mathbb{Z}$,
$z / \sigma_{\Lambda_\tau}(z) = \prod_{k=0}^\infty \prod_{x \in X_\tau(0)}
  \bigl((1 - z^2 x / (k + 1)^2)\exp(z^2 x / (k + 1)^2)\bigr)^{-1}$. -/
theorem div_weierstrassSigma_eq_tprod_inv_sq_coprime (τ : ℍ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice) :
    z / τ.periodPair.weierstrassSigma z =
      ∏' k : ℕ,
        ∏' x : {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹},
          ((1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2) *
            cexp (z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2))⁻¹ := by
  let X := {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹}
  let g : ℕ → X → ℂ := fun k x ↦
    (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2) * cexp (z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)
  have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ τ.periodPair.lattice.zero_mem)
  have hσ_ne : τ.periodPair.weierstrassSigma z ≠ 0 :=
    mt (τ.periodPair.weierstrassSigma_eq_zero_iff z).mp hz
  have hsig := weierstrassSigma_eq_mul_tprod_inv_sq_coprime τ z
  change τ.periodPair.weierstrassSigma z = z * ∏' k : ℕ, ∏' x : X, g k x at hsig
  have houter_ne : (∏' k : ℕ, ∏' x : X, g k x) ≠ 0 := fun h0 ↦
    hσ_ne (by rw [hsig, h0, mul_zero])
  have hinner_ne : ∀ k : ℕ, (∏' x : X, g k x) ≠ 0 := fun k ↦ by
    have hfac_ne : ∀ x : X, g k x ≠ 0 := fun ⟨x, m, n, hcop, hx⟩ h0 ↦ by
      subst hx
      dsimp [g] at h0
      rcases mul_eq_zero.mp h0 with hlin | hexp
      · have hk_ne : ((k : ℂ) + 1) ≠ 0 := by norm_cast
        have hmn_ne : (m : ℂ) * (τ : ℂ) + n ≠ 0 := mul_coe_add_ne_zero_of_gcd_eq_one τ hcop
        have h1 : z ^ 2 * (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹ / ((k : ℂ) + 1) ^ 2 = 1 :=
          (sub_eq_zero.mp hlin).symm
        have hsq : z ^ 2 = (((k : ℂ) + 1) * ((m : ℂ) * (τ : ℂ) + n)) ^ 2 := by
          field_simp [hk_ne, hmn_ne] at h1 ⊢
          exact h1
        have hmem_base : ((k : ℂ) + 1) * ((m : ℂ) * (τ : ℂ) + n) ∈ τ.periodPair.lattice := by
          have heq : ((k : ℂ) + 1) * ((m : ℂ) * (τ : ℂ) + n) =
              ((((k : ℤ) + 1) * m : ℤ) : ℂ) * (τ : ℂ) + ((((k : ℤ) + 1) * n : ℤ) : ℂ) := by
            push_cast; ring
          rw [heq]
          exact τ.intCast_mul_add_intCast_mem_lattice_periodPair _ _
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · exact hz hmem_base
        · exact hz (τ.periodPair.lattice.neg_mem hmem_base)
      · exact Complex.exp_ne_zero _ hexp
    have hsum_k := (summable_norm_inv_sq_coprime_uncurry τ z).prod_factor k
    simpa [g] using tprod_one_add_ne_zero_of_summable
      (fun x ↦ by simpa [g] using hfac_ne x) hsum_k
  have hm_outer := multipliable_weierstrassSigma_inv_sq_coprime_outer τ z
  have hquot : z / τ.periodPair.weierstrassSigma z = (∏' k : ℕ, ∏' x : X, g k x)⁻¹ := by
    rw [hsig]
    field_simp [hz0, houter_ne]
  rw [hquot, ← hm_outer.tprod_inv₀ houter_ne]
  refine tprod_congr fun k ↦ ?_
  exact ((multipliable_weierstrassSigma_inv_sq_coprime_inner τ z k).tprod_inv₀ (hinner_ne k)).symm

/-- **Expanded reciprocal coprime-ray product of $z / \sigma_{\Lambda_\tau}(z)$**: away from
$\Lambda_\tau = \mathbb{Z}\tau + \mathbb{Z}$,
$z / \sigma_{\Lambda_\tau}(z) = \prod_{k=0}^\infty \prod_{x \in X_\tau(0)}
  \bigl(1 - z^2 x / (k + 1)^2\bigr)^{-1} \exp\bigl(-z^2 x / (k + 1)^2\bigr)$. -/
theorem div_weierstrassSigma_eq_tprod_inv_mul_exp_neg_coprime (τ : ℍ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice) :
    z / τ.periodPair.weierstrassSigma z =
      ∏' k : ℕ,
        ∏' x : {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹},
          (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)⁻¹ *
            cexp (-(z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)) := by
  rw [div_weierstrassSigma_eq_tprod_inv_sq_coprime τ hz]
  refine tprod_congr fun k ↦ tprod_congr fun x ↦ ?_
  rw [mul_inv, Complex.exp_neg]

end UpperHalfPlane

namespace PeriodPair

/-! ### Concrete Sharp-Radius Witnesses on `PeriodPair.lemniscatic` -/

/-- Every nonzero Gaussian integer in the lemniscatic lattice $\mathbb{Z} + \mathbb{Z}i$ has
Euclidean norm at least $1$. -/
theorem one_le_norm_lemniscatic_lattice_of_ne_zero (l : PeriodPair.lemniscatic.lattice)
    (hl : (l : ℂ) ≠ 0) : (1 : ℝ) ≤ ‖(l : ℂ)‖ := by
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp l.property
  rw [lemniscatic_ω₁, lemniscatic_ω₂, mul_one] at hmn
  have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra! hboth
    apply hl
    rw [← hmn, hboth.1, hboth.2]
    simp
  have hsq_int : (1 : ℤ) ≤ m ^ 2 + n ^ 2 := by
    rcases hmn_ne with hm | hn
    · have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
      have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
      omega
    · have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn
      have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
      omega
  have hsq_real : (1 : ℝ) ≤ ‖(l : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← hmn]
    have hnsq : Complex.normSq ((m : ℂ) + (n : ℂ) * Complex.I) =
        ((m ^ 2 + n ^ 2 : ℤ) : ℝ) := by
      simp [Complex.normSq_apply]
      ring
    rw [hnsq]
    exact_mod_cast hsq_int
  nlinarith [norm_nonneg (l : ℂ)]

/-- Concrete witness: on the unit disk $\lvert z \rvert < 1$, the lemniscatic $\sigma$-function
equals $z \exp\bigl(-\sum_{n=0}^\infty \frac{G_{2n+4}(L_{\mathrm{lem}})}{2n+4}\,z^{2n+4}\bigr)$. -/
theorem weierstrassSigma_lemniscatic_eq_mul_exp_neg_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    PeriodPair.lemniscatic.weierstrassSigma z =
      z * cexp (-∑' n : ℕ,
        PeriodPair.lemniscatic.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)) :=
  PeriodPair.lemniscatic.weierstrassSigma_eq_mul_exp_neg_tsum zero_lt_one
    one_le_norm_lemniscatic_lattice_of_ne_zero hz

/-- Concrete sharpness witness: at $z = 2$ (outside the unit disk containing $1 \in \mathbb{Z}[i]$),
the lemniscatic Eisenstein series $\sum_{n=0}^\infty \frac{G_{2n+4}(L_{\mathrm{lem}})}{2n+4}\,
2^{2n+4}$ diverges. -/
theorem not_summable_lemniscatic_G_div_mul_pow_two :
    ¬ Summable (fun n : ℕ ↦
      PeriodPair.lemniscatic.G (2 * n + 4) / (2 * n + 4 : ℂ) * (2 : ℂ) ^ (2 * n + 4)) := by
  refine PeriodPair.lemniscatic.not_summable_G_div_mul_pow_of_norm_gt
    (l := ⟨1, by simpa using PeriodPair.lemniscatic.ω₁_mem_lattice⟩) one_ne_zero ?_
  norm_num

end PeriodPair

end
