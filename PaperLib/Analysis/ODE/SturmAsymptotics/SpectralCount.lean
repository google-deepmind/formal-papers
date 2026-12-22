module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Complex Trigonometric Strip Bounds, Rectangle Rouché Counting, and Spectral Enumeration

This module establishes the complex-analytic counting infrastructure underlying Sturm–Liouville
high-frequency eigenvalue asymptotics:

1. **Strip and square-boundary lower bounds for complex sine and cosine**:
   exact formulas for `‖Complex.sin z‖ ^ 2` and `‖Complex.cos z‖ ^ 2`, vertical-line evaluations
   at half-integer and integer multiples of `π`, horizontal-line hyperbolic lower bounds, uniform
   exponential lower bounds `(1 / 4) * Real.exp |z.im|` on square boundaries
   `frontier (Complex.Rectangle (-R - R * I) (R + R * I))`, and Jordan-type off-lattice strip
   bounds away from `n * π` and `(n + 1 / 2) * π`.
2. **Rectangle Rouché zero counting**:
   a rectangle specialization `Complex.rouche_add_rectangle` of
   `TauCeti.rouche_add_nullHomologous`, together with exact multiplicity-counted zero sums for
   `Complex.sin`, `k ↦ k * Complex.sin k`, `Complex.cos`, and `k ↦ k * Complex.cos k` on
   centered open squares `Ioo (-R) R ×ℂ Ioo (-R) R`.
3. **Evenness transfer, Schwarz-reflection realness, and Northcott spectral enumeration**:
   analytic order transfer under `k ↦ k ^ 2`, doubling of zero counts across origin-symmetric
   sets and open balls (with an open-square-to-ball bridge), simplicity and realness of a unique
   zero in a real-centered open disc under conjugation symmetry `Δ (star z) = star (Δ z)`, and
   the modulus-ordered Northcott zero sequence `Complex.modulusOrderedZeroSeq` with exact
   annular index identification.

## Main declarations

* `Complex.norm_sq_sin`, `Complex.norm_sq_cos`: squared-modulus formulas for `Complex.sin` and
  `Complex.cos`.
* `Complex.norm_sin_eq_cosh_of_abs_re_eq`, `Complex.half_exp_abs_im_le_norm_sin_of_abs_re_eq`,
  `Complex.norm_cos_eq_cosh_of_abs_re_eq`, `Complex.half_exp_abs_im_le_norm_cos_of_abs_re_eq`:
  exact values and exponential lower bounds on vertical lines.
* `Complex.sinh_le_norm_sin_of_abs_im_eq`, `Complex.sinh_le_norm_cos_of_abs_im_eq`,
  `Complex.quarter_exp_le_norm_sin_frontier_rect`, `Complex.quarter_exp_le_norm_cos_frontier_rect`:
  horizontal-line and square-boundary lower bounds.
* `Complex.mul_div_pi_le_norm_sin`, `Complex.sinh_one_le_norm_sin`,
  `Complex.exists_pos_mul_exp_le_norm_sin_of_dist`, `Complex.mul_div_pi_le_norm_cos`,
  `Complex.sinh_one_le_norm_cos`, `Complex.exists_pos_mul_exp_le_norm_cos_of_dist`:
  off-lattice strip lower bounds for `Complex.sin` and `Complex.cos`.
* `Complex.rouche_add_rectangle`: additive Rouché theorem on open rectangles.
* `Complex.finsum_analyticOrderNatAt_sin_rect`, `Complex.finsum_analyticOrderNatAt_mul_sin_rect`,
  `Complex.finsum_analyticOrderNatAt_cos_rect`, `Complex.finsum_analyticOrderNatAt_mul_cos_rect`:
  exact zero counts of the trigonometric comparison models on centered squares.
* `Complex.analyticOrderNatAt_comp_sq_of_ne_zero`, `Complex.analyticOrderNatAt_comp_sq_zero`,
  `Complex.analyticOrderNatAt_comp_sq`: vanishing order under `k ↦ Δ (k ^ 2)`.
* `Complex.finsum_analyticOrderNatAt_comp_sq_of_symm`,
  `Complex.finsum_analyticOrderNatAt_comp_sq_ball`,
  `Complex.finsum_analyticOrderNatAt_square_eq_ball`,
  `Complex.finsum_analyticOrderNatAt_comp_sq_square_eq_two_mul_ball`:
  zero-count doubling and square-to-ball transfer.
* `Complex.eq_ofReal_and_analyticOrderNatAt_eq_one_of_conj`: Schwarz-reflection realness and
  simplicity from total multiplicity `1` on a real-centered open disc.
* `Complex.exists_modulusOrderedZeroSeq`, `Complex.modulusOrderedZeroSeq`,
  `Complex.modulusOrderedZeroSeq_def`, `Complex.modulusOrderedZeroSeq_spec`,
  `Complex.modulusOrderedZeroSeq_eq_of_ball_count`: Northcott modulus-ordered enumeration of
  zeros with exact multiplicities and annular index identification.

## References

* A. Sinan Ozkan, İbrahim Adalar, *Inverse nodal problems for Sturm-Liouville equation with
  nonlocal boundary conditions*, arXiv:2202.03336 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter Metric Set Topology
open scoped Interval Real

namespace Complex

/-! ### Strip and square-boundary lower bounds for complex sine and cosine -/

section TrigStripBounds

/-- Exact squared modulus of `Complex.sin z`:
`‖sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2`. -/
theorem norm_sq_sin (z : ℂ) :
    ‖sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, sin_eq, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
  have hexpr : (Real.sin z.re : ℂ) * (Real.cosh z.im : ℂ) +
      (Real.cos z.re : ℂ) * (Real.sinh z.im : ℂ) * I =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by push_cast; ring
  rw [hexpr, normSq_add_mul_I]
  nlinarith [Real.cosh_sq z.im, Real.sin_sq_add_cos_sq z.re]

/-- Exact squared modulus of `Complex.cos z`:
`‖cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2`. -/
theorem norm_sq_cos (z : ℂ) :
    ‖cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, cos_eq, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
  have hexpr : (Real.cos z.re : ℂ) * (Real.cosh z.im : ℂ) -
      (Real.sin z.re : ℂ) * (Real.sinh z.im : ℂ) * I =
      ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((-(Real.sin z.re * Real.sinh z.im) : ℝ) : ℂ) * I := by push_cast; ring
  rw [hexpr, normSq_add_mul_I]
  nlinarith [Real.cosh_sq z.im, Real.sin_sq_add_cos_sq z.re]

private lemma half_exp_abs_le_cosh (y : ℝ) : (1 / 2 : ℝ) * Real.exp |y| ≤ Real.cosh y := by
  rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|y|)]

private lemma quarter_exp_le_sinh_of_one_le {R : ℝ} (hR : 1 ≤ R) :
    (1 / 4 : ℝ) * Real.exp R ≤ Real.sinh R := by
  rw [Real.sinh_eq]
  have hexp : 2 ≤ Real.exp R :=
    (le_trans (by norm_num) Real.exp_one_gt_two.le).trans (Real.exp_le_exp.mpr hR)
  have hprod : Real.exp (-R) * Real.exp R = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos R]

private lemma sinh_abs_im_le_norm_sin (z : ℂ) : Real.sinh |z.im| ≤ ‖sin z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_sin, ← Real.abs_sinh, sq_abs]; linarith [sq_nonneg (Real.sin z.re)]

private lemma sinh_abs_im_le_norm_cos (z : ℂ) : Real.sinh |z.im| ≤ ‖cos z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_cos, ← Real.abs_sinh, sq_abs]; linarith [sq_nonneg (Real.cos z.re)]

private lemma abs_le_sinh_abs (y : ℝ) : |y| ≤ Real.sinh |y| := by
  have h := Real.sinh_sub_id_strictMono.monotone (abs_nonneg y)
  simp only [Real.sinh_zero, sub_zero] at h; linarith

/-- On vertical lines `|z.re| = (N + 1 / 2) * π` (`N : ℕ`), `‖sin z‖ = Real.cosh z.im`. -/
theorem norm_sin_eq_cosh_of_abs_re_eq {z : ℂ} {N : ℕ}
    (hre : |z.re| = ((N : ℝ) + 1 / 2) * π) : ‖sin z‖ = Real.cosh z.im := by
  have hsq_half : Real.sin (((N : ℝ) + 1 / 2) * π) ^ 2 = 1 := by
    rw [show ((N : ℝ) + 1 / 2) * π = π / 2 + (N : ℕ) * π by ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, ← pow_mul, mul_comm N 2, pow_mul]
    norm_num
  have hsin_sq : Real.sin z.re ^ 2 = 1 := by
    rcases abs_eq (by positivity : 0 ≤ ((N : ℝ) + 1 / 2) * π) |>.mp hre with h | h
    · rw [h, hsq_half]
    · rw [h, Real.sin_neg, neg_sq, hsq_half]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp
    (by rw [norm_sq_sin, hsin_sq, Real.cosh_sq, add_comm])

/-- On vertical lines `|z.re| = (N + 1 / 2) * π` (`N : ℕ`),
`(1 / 2 : ℝ) * Real.exp |z.im| ≤ ‖sin z‖`. -/
theorem half_exp_abs_im_le_norm_sin_of_abs_re_eq {z : ℂ} {N : ℕ}
    (hre : |z.re| = ((N : ℝ) + 1 / 2) * π) : (1 / 2 : ℝ) * Real.exp |z.im| ≤ ‖sin z‖ :=
  (half_exp_abs_le_cosh z.im).trans (norm_sin_eq_cosh_of_abs_re_eq hre).ge

/-- On vertical lines `|z.re| = N * π` (`N : ℕ`), `‖cos z‖ = Real.cosh z.im`. -/
theorem norm_cos_eq_cosh_of_abs_re_eq {z : ℂ} {N : ℕ}
    (hre : |z.re| = (N : ℝ) * π) : ‖cos z‖ = Real.cosh z.im := by
  have hsqN : Real.cos ((N : ℝ) * π) ^ 2 = 1 := by
    have hpi : |Real.cos ((N : ℝ) * π)| = 1 := by simpa using Real.abs_cos_int_mul_pi (N : ℤ)
    rw [← sq_abs, hpi, one_pow]
  have hcos_sq : Real.cos z.re ^ 2 = 1 := by
    rcases abs_eq (by positivity : 0 ≤ (N : ℝ) * π) |>.mp hre with h | h
    · rw [h, hsqN]
    · rw [h, Real.cos_neg, hsqN]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp
    (by rw [norm_sq_cos, hcos_sq, Real.cosh_sq, add_comm])

/-- On vertical lines `|z.re| = N * π` (`N : ℕ`), `(1 / 2 : ℝ) * Real.exp |z.im| ≤ ‖cos z‖`. -/
theorem half_exp_abs_im_le_norm_cos_of_abs_re_eq {z : ℂ} {N : ℕ}
    (hre : |z.re| = (N : ℝ) * π) : (1 / 2 : ℝ) * Real.exp |z.im| ≤ ‖cos z‖ :=
  (half_exp_abs_le_cosh z.im).trans (norm_cos_eq_cosh_of_abs_re_eq hre).ge

/-- On horizontal lines `|z.im| = R`, `Real.sinh R ≤ ‖sin z‖`. -/
theorem sinh_le_norm_sin_of_abs_im_eq {z : ℂ} {R : ℝ} (him : |z.im| = R) :
    Real.sinh R ≤ ‖sin z‖ :=
  him ▸ sinh_abs_im_le_norm_sin z

/-- On horizontal lines `|z.im| = R`, `Real.sinh R ≤ ‖cos z‖`. -/
theorem sinh_le_norm_cos_of_abs_im_eq {z : ℂ} {R : ℝ} (him : |z.im| = R) :
    Real.sinh R ≤ ‖cos z‖ :=
  him ▸ sinh_abs_im_le_norm_cos z

private lemma abs_re_or_abs_im_of_mem_frontier_square {R : ℝ} (hR : 0 ≤ R) {z : ℂ}
    (hz : z ∈ frontier (Rectangle (-R - R * I) (R + R * I))) :
    |z.re| = R ∨ |z.im| = R := by
  rw [frontier_rectangle] at hz
  simp only [sub_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, sub_zero, add_re, add_zero, sub_im, neg_im, neg_zero, mul_im, add_im,
    zero_add, mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
  · right; rw [him, zero_sub, abs_neg, abs_of_nonneg hR]
  · right; rw [him, abs_of_nonneg hR]
  · left; rw [hre, abs_neg, abs_of_nonneg hR]
  · left; rw [hre, abs_of_nonneg hR]

/-- On the square boundary `frontier (Rectangle (-R - R * I) (R + R * I))` with
`R = (N + 1 / 2) * π` (`N : ℕ`), `(1 / 4 : ℝ) * Real.exp |z.im| ≤ ‖sin z‖`. -/
theorem quarter_exp_le_norm_sin_frontier_rect {N : ℕ} {R : ℝ}
    (hR : R = ((N : ℝ) + 1 / 2) * π) {z : ℂ}
    (hz : z ∈ frontier (Rectangle (-R - R * I) (R + R * I))) :
    (1 / 4 : ℝ) * Real.exp |z.im| ≤ ‖sin z‖ := by
  have hR1 : 1 ≤ R := by
    rw [hR]; nlinarith [Real.two_le_pi, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rcases abs_re_or_abs_im_of_mem_frontier_square (by linarith) hz with hre | him
  · linarith [half_exp_abs_im_le_norm_sin_of_abs_re_eq (hR ▸ hre), Real.exp_pos |z.im|]
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him.le) (by positivity)).trans
      ((quarter_exp_le_sinh_of_one_le hR1).trans (sinh_le_norm_sin_of_abs_im_eq him))

/-- On the square boundary `frontier (Rectangle (-R - R * I) (R + R * I))` with
`R = N * π` (`1 ≤ N`), `(1 / 4 : ℝ) * Real.exp |z.im| ≤ ‖cos z‖`. -/
theorem quarter_exp_le_norm_cos_frontier_rect {N : ℕ} (hN : 1 ≤ N) {R : ℝ}
    (hR : R = (N : ℝ) * π) {z : ℂ}
    (hz : z ∈ frontier (Rectangle (-R - R * I) (R + R * I))) :
    (1 / 4 : ℝ) * Real.exp |z.im| ≤ ‖cos z‖ := by
  have hR1 : 1 ≤ R := by
    rw [hR]; nlinarith [Real.two_le_pi, (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
  rcases abs_re_or_abs_im_of_mem_frontier_square (by linarith) hz with hre | him
  · linarith [half_exp_abs_im_le_norm_cos_of_abs_re_eq (hR ▸ hre), Real.exp_pos |z.im|]
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him.le) (by positivity)).trans
      ((quarter_exp_le_sinh_of_one_le hR1).trans (sinh_le_norm_cos_of_abs_im_eq him))

private lemma trig_strip_sq_core {δ y ε trigVal normVal : ℝ}
    (hε : 0 ≤ ε) (hδ : |δ| ≤ π / 2)
    (htrig : Real.sin δ ^ 2 ≤ trigVal ^ 2) (hdist : ε ≤ √(δ ^ 2 + y ^ 2))
    (hnorm : normVal ^ 2 = trigVal ^ 2 + Real.sinh y ^ 2) (hnorm_nonneg : 0 ≤ normVal) :
    (2 / π) * ε ≤ normVal := by
  have hpi : 0 < π := Real.pi_pos
  have hjor := Real.mul_abs_le_abs_sin hδ
  rw [← abs_of_pos (by positivity : 0 < 2 / π), ← abs_mul] at hjor
  have hsin_sq : ((2 / π) * δ) ^ 2 ≤ trigVal ^ 2 :=
    (sq_le_sq.mpr (by simpa [abs_mul, abs_of_pos (by positivity : 0 < 2 / π)] using hjor)).trans
      htrig
  have hsinh_sq : ((2 / π) * y) ^ 2 ≤ Real.sinh y ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / π), Real.abs_sinh]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((div_le_one hpi).mpr Real.two_le_pi)).trans (abs_le_sinh_abs y)
  have hε_sq : ε ^ 2 ≤ δ ^ 2 + y ^ 2 := by
    have hsq := pow_le_pow_left₀ hε hdist 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hcomb : ((2 / π) * ε) ^ 2 ≤ normVal ^ 2 := by
    rw [hnorm]
    have hmul : (2 / π) ^ 2 * ε ^ 2 ≤ ((2 / π) * δ) ^ 2 + ((2 / π) * y) ^ 2 := by
      nlinarith [sq_nonneg (2 / π)]
    linarith
  exact le_of_sq_le_sq hcomb hnorm_nonneg

private lemma norm_sub_ofReal_eq_sqrt {z : ℂ} {c : ℝ} :
    ‖z - (c : ℂ)‖ = √((z.re - c) ^ 2 + z.im ^ 2) := by
  rw [norm_def, normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, ← sq]

/-- Off-lattice strip lower bound for `Complex.sin`: if `‖z - n * π‖ ≥ ε ≥ 0` for all `n : ℤ`,
then `(2 / π) * ε ≤ ‖sin z‖`. -/
theorem mul_div_pi_le_norm_sin {z : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ∀ n : ℤ, ε ≤ ‖z - (n : ℂ) * π‖) : (2 / π) * ε ≤ ‖sin z‖ := by
  let n : ℤ := ⌊z.re / π + 1 / 2⌋
  let δ : ℝ := z.re - (n : ℝ) * π
  have hpi : 0 < π := Real.pi_pos
  have hlo : (n : ℝ) ≤ z.re / π + 1 / 2 := Int.floor_le _
  have hhi : z.re / π + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hδ : |δ| ≤ π / 2 := by
    have hhalf : |z.re / π - n| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show δ = (z.re / π - n) * π by dsimp [δ]; field_simp [hpi.ne'], abs_mul, abs_of_pos hpi]
    linarith [mul_le_mul_of_nonneg_right hhalf hpi.le]
  have htrig : Real.sin δ ^ 2 ≤ Real.sin z.re ^ 2 := by
    rw [show z.re = δ + (n : ℝ) * π by dsimp [δ]; ring, Real.sin_add_int_mul_pi, mul_pow,
      ← sq_abs ((-1 : ℝ) ^ n)]
    simp
  have hd : ε ≤ √(δ ^ 2 + z.im ^ 2) := by
    have h := hdist n; rwa [← ofReal_intCast, ← ofReal_mul, norm_sub_ofReal_eq_sqrt] at h
  exact trig_strip_sq_core hε hδ htrig hd (norm_sq_sin z) (norm_nonneg _)

/-- When `1 ≤ |z.im|`, `Real.sinh 1 ≤ ‖sin z‖`. -/
theorem sinh_one_le_norm_sin {z : ℂ} (him : 1 ≤ |z.im|) : Real.sinh 1 ≤ ‖sin z‖ :=
  (Real.sinh_le_sinh.mpr him).trans (sinh_abs_im_le_norm_sin z)

private lemma exists_pos_mul_exp_of_dist_core {f : ℂ → ℂ} {g : ℤ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hstrip : ∀ z : ℂ, (∀ n : ℤ, ε ≤ ‖z - g n‖) → (2 / π) * ε ≤ ‖f z‖)
    (hsinh : ∀ z : ℂ, Real.sinh |z.im| ≤ ‖f z‖) :
    ∃ c > 0, ∀ z : ℂ, (∀ n : ℤ, ε ≤ ‖z - g n‖) → c * Real.exp |z.im| ≤ ‖f z‖ := by
  refine ⟨min ((2 / π) * ε / Real.exp 1) (1 / 4), lt_min (by positivity) (by norm_num), ?_⟩
  intro z hdist
  rcases le_total |z.im| 1 with him | him
  · calc
      min ((2 / π) * ε / Real.exp 1) (1 / 4) * Real.exp |z.im|
          ≤ ((2 / π) * ε / Real.exp 1) * Real.exp |z.im| :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
      _ ≤ ((2 / π) * ε / Real.exp 1) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him) (by positivity)
      _ = (2 / π) * ε := by field_simp [(Real.exp_pos 1).ne']
      _ ≤ ‖f z‖ := hstrip z hdist
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans
      ((quarter_exp_le_sinh_of_one_le him).trans (hsinh z))

/-- Uniform exponential lower bound for `Complex.sin` off the lattice `ℤ * π`: for any `ε > 0`,
there exists `c > 0` such that `c * Real.exp |z.im| ≤ ‖sin z‖` whenever `ε ≤ ‖z - n * π‖` for
all `n : ℤ`. -/
theorem exists_pos_mul_exp_le_norm_sin_of_dist {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ z : ℂ, (∀ n : ℤ, ε ≤ ‖z - (n : ℂ) * π‖) →
      c * Real.exp |z.im| ≤ ‖sin z‖ :=
  exists_pos_mul_exp_of_dist_core hε (fun _ h ↦ mul_div_pi_le_norm_sin hε.le h)
    sinh_abs_im_le_norm_sin

/-- Off-lattice strip lower bound for `Complex.cos`: if `‖z - (n + 1 / 2) * π‖ ≥ ε ≥ 0` for all
`n : ℤ`, then `(2 / π) * ε ≤ ‖cos z‖`. -/
theorem mul_div_pi_le_norm_cos {z : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ∀ n : ℤ, ε ≤ ‖z - ((n : ℂ) + 1 / 2) * π‖) : (2 / π) * ε ≤ ‖cos z‖ := by
  let n : ℤ := ⌊z.re / π⌋
  let δ : ℝ := z.re - ((n : ℝ) + 1 / 2) * π
  have hpi : 0 < π := Real.pi_pos
  have hlo : (n : ℝ) ≤ z.re / π := Int.floor_le _
  have hhi : z.re / π < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hδ : |δ| ≤ π / 2 := by
    have hhalf : |z.re / π - ((n : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show δ = (z.re / π - ((n : ℝ) + 1 / 2)) * π by dsimp [δ]; field_simp [hpi.ne'],
      abs_mul, abs_of_pos hpi]
    linarith [mul_le_mul_of_nonneg_right hhalf hpi.le]
  have htrig : Real.sin δ ^ 2 ≤ Real.cos z.re ^ 2 := by
    rw [show z.re = δ + (n : ℝ) * π + π / 2 by dsimp [δ]; ring,
      Real.cos_add_pi_div_two, Real.sin_add_int_mul_pi, neg_sq, mul_pow, ← sq_abs ((-1 : ℝ) ^ n)]
    simp
  have hd : ε ≤ √(δ ^ 2 + z.im ^ 2) := by
    have hc : (((n : ℂ) + 1 / 2) * π) = ((((n : ℝ) + 1 / 2) * π : ℝ) : ℂ) := by
      push_cast; ring
    have h := hdist n; rwa [hc, norm_sub_ofReal_eq_sqrt] at h
  exact trig_strip_sq_core hε hδ htrig hd (norm_sq_cos z) (norm_nonneg _)

/-- When `1 ≤ |z.im|`, `Real.sinh 1 ≤ ‖cos z‖`. -/
theorem sinh_one_le_norm_cos {z : ℂ} (him : 1 ≤ |z.im|) : Real.sinh 1 ≤ ‖cos z‖ :=
  (Real.sinh_le_sinh.mpr him).trans (sinh_abs_im_le_norm_cos z)

/-- Uniform exponential lower bound for `Complex.cos` off the half-integer lattice
`(ℤ + 1 / 2) * π`: for any `ε > 0`, there exists `c > 0` such that
`c * Real.exp |z.im| ≤ ‖cos z‖` whenever `ε ≤ ‖z - (n + 1 / 2) * π‖` for all `n : ℤ`. -/
theorem exists_pos_mul_exp_le_norm_cos_of_dist {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ z : ℂ, (∀ n : ℤ, ε ≤ ‖z - ((n : ℂ) + 1 / 2) * π‖) →
      c * Real.exp |z.im| ≤ ‖cos z‖ :=
  exists_pos_mul_exp_of_dist_core hε (fun _ h ↦ mul_div_pi_le_norm_cos hε.le h)
    sinh_abs_im_le_norm_cos

end TrigStripBounds

/-! ### Rectangle Rouché counting and trigonometric model zero counts -/

section RectangleRouche

private lemma abs_mem_uIcc_le_max {x a b : ℝ} (hx : x ∈ [[a, b]]) : |x| ≤ max |a| |b| := by
  rw [mem_uIcc] at hx
  rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> exact abs_le.mpr
    ⟨by linarith [neg_abs_le a, neg_abs_le b, le_max_left |a| |b|, le_max_right |a| |b|],
     by linarith [le_abs_self a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|]⟩

private lemma rectangle_subset_ball (a b : ℂ) :
    Rectangle a b ⊆ ball (0 : ℂ) (max |a.re| |b.re| + max |a.im| |b.im| + 1) :=
  fun z hz ↦ mem_ball_zero_iff.mpr <| (norm_le_abs_re_add_abs_im z).trans_lt <|
    by linarith [abs_mem_uIcc_le_max hz.1, abs_mem_uIcc_le_max hz.2]

/-- **Additive Rouché theorem on an open rectangle**: if `f` and `g` are entire and
`‖g z‖ < ‖f z‖` on `frontier (Rectangle a b)` with `a.re < b.re` and `a.im < b.im`, then `f` and
`f + g` have the same multiplicity-counted zero sum on `Ioo a.re b.re ×ℂ Ioo a.im b.im`. -/
theorem rouche_add_rectangle {f g : ℂ → ℂ} {a b : ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hare : a.re < b.re) (haim : a.im < b.im)
    (hs : ∀ z ∈ frontier (Rectangle a b), ‖g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ Ioo a.re b.re ×ℂ Ioo a.im b.im, analyticOrderNatAt f z) =
      ∑ᶠ z ∈ Ioo a.re b.re ×ℂ Ioo a.im b.im, analyticOrderNatAt (fun w ↦ f w + g w) z := by
  classical
  let R : ℝ := max |a.re| |b.re| + max |a.im| |b.im| + 1
  have hrect_sub : Rectangle a b ⊆ ball (0 : ℂ) R := rectangle_subset_ball a b
  have ha_fr : a ∈ frontier (Rectangle a b) := by
    have h0 := rectBoundary_mem_frontier (z := a) (w := b) 0
    rwa [rectBoundary_zero] at h0
  have ha_ball : a ∈ closedBall (0 : ℂ) R := by
    refine ball_subset_closedBall (hrect_sub ?_)
    have h0 := rectBoundary_mem_rectangle (z := a) (w := b) 0
    rwa [rectBoundary_zero] at h0
  have hfa_ne : f a ≠ 0 := fun h0 ↦
    (norm_nonneg (g a)).not_gt (by simpa [h0] using hs a ha_fr)
  have hfga_ne : f a + g a ≠ 0 := fun h0 ↦ by
    have hlt := hs a ha_fr
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg] at hlt
    exact lt_irrefl _ hlt
  have hf_fin := (hf.mono (subset_univ _)).finite_setOf_mem_and_eq_zero_of_isCompact
    (convex_closedBall 0 R).isPreconnected ha_ball hfa_ne (isCompact_closedBall 0 R) subset_rfl
  have hfg_fin := ((hf.add hg).mono (subset_univ _)).finite_setOf_mem_and_eq_zero_of_isCompact
    (convex_closedBall 0 R).isPreconnected ha_ball hfga_ne (isCompact_closedBall 0 R) subset_rfl
  let S : Finset ℂ := hf_fin.toFinset ∪ hfg_fin.toFinset
  have hfS : ∀ z ∈ ball (0 : ℂ) R, f z = 0 → z ∈ S := fun z hz h0 ↦
    Finset.mem_union_left _ (hf_fin.mem_toFinset.mpr ⟨ball_subset_closedBall hz, h0⟩)
  have hfgS : ∀ z ∈ ball (0 : ℂ) R, f z + g z = 0 → z ∈ S := fun z hz h0 ↦
    Finset.mem_union_right _ (hfg_fin.mem_toFinset.mpr ⟨ball_subset_closedBall hz, h0⟩)
  have hrouche := TauCeti.rouche_add_nullHomologous isOpen_ball (hf.mono (subset_univ _))
    (hg.mono (subset_univ _)) hfS hfgS
    (isPiecewiseC1On_rectBoundary a b).absolutelyContinuousOnInterval
    (fun t _ ↦ hrect_sub (rectBoundary_mem_rectangle t)) (by simp)
    (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    (fun t _ ↦ hs _ (rectBoundary_mem_frontier t))
  let S₀ : Finset ℂ := S.filter (fun z ↦ z ∈ Ioo a.re b.re ×ℂ Ioo a.im b.im)
  have hS_not_fr : ∀ z ∈ S, z ∉ frontier (Rectangle a b) := fun z hz hfr ↦ by
    have hlt := hs z hfr
    simp only [S, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
    rcases hz with ⟨_, hf0⟩ | ⟨_, hfg0⟩
    · rw [hf0, norm_zero] at hlt; exact (norm_nonneg (g z)).not_gt hlt
    · rw [eq_neg_of_add_eq_zero_right hfg0, norm_neg] at hlt; exact lt_irrefl _ hlt
  have hcollapse : ∀ (φ : ℂ → ℕ),
      (∑ z ∈ S, TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 z * (φ z : ℂ)) =
        ((∑ z ∈ S₀, φ z : ℕ) : ℂ) := fun φ ↦ by
    rw [Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    by_cases hmem : z ∈ Ioo a.re b.re ×ℂ Ioo a.im b.im
    · rw [ite_eq_left hmem, TauCeti.Contour.windingNumber_rectBoundary_eq_one hmem, one_mul]
    · have hnot : z ∉ Rectangle a b := fun hrect ↦
        hmem (mem_Ioo_reProdIm_of_mem_rectangle hare.le haim.le hrect (hS_not_fr z hz))
      rw [ite_eq_right hmem, TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnot, zero_mul]
  rw [hcollapse (analyticOrderNatAt f),
    hcollapse (analyticOrderNatAt (fun w ↦ f w + g w))] at hrouche
  have hsum_eq : ∑ z ∈ S₀, analyticOrderNatAt f z =
      ∑ z ∈ S₀, analyticOrderNatAt (fun w ↦ f w + g w) z := by exact_mod_cast hrouche
  have hsub_rect : Ioo a.re b.re ×ℂ Ioo a.im b.im ⊆ Rectangle a b :=
    fun _ ⟨hzre, hzim⟩ ↦ ⟨Ioo_subset_Icc_self.trans Icc_subset_uIcc hzre,
      Ioo_subset_Icc_self.trans Icc_subset_uIcc hzim⟩
  have hmem_eq : ∀ {h : ℂ → ℂ}, (∀ z ∈ ball (0 : ℂ) R, h z = 0 → z ∈ S) →
      (∑ᶠ z ∈ Ioo a.re b.re ×ℂ Ioo a.im b.im, analyticOrderNatAt h z) =
        ∑ z ∈ S₀, analyticOrderNatAt h z := fun {h} hhS ↦
    finsum_mem_eq_sum_of_subset _
      (fun z ⟨hz, hsup⟩ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hhS z (hrect_sub (hsub_rect hz))
          (apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hsup)), hz⟩))
      fun _ hz ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  rw [hmem_eq hfS, hmem_eq hfgS, hsum_eq]

private lemma analyticOrderAt_ne_top_of_ne_zero {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    {a : ℂ} (ha : f a ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ :=
  hf.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial
    (by rw [(hf a trivial).analyticOrderAt_eq_zero.mpr ha]; exact ENat.zero_ne_top)

private lemma analyticOrderNatAt_id_eq (z : ℂ) :
    analyticOrderNatAt (fun k : ℂ ↦ k) z = if z = 0 then 1 else 0 := by
  split_ifs with hz
  · subst hz
    rw [analyticOrderNatAt, show (fun k : ℂ ↦ k) = id from rfl, analyticOrderAt_id]
    rfl
  · rw [analyticOrderNatAt, show (fun k : ℂ ↦ k) = id from rfl,
      (analyticAt_id (𝕜 := ℂ)).analyticOrderAt_eq_zero.mpr hz, ENat.toNat_zero]

private lemma analyticOrderNatAt_sin_int_mul_pi (n : ℤ) :
    analyticOrderNatAt sin ((n : ℂ) * π) = 1 := by
  have hzero : sin ((n : ℂ) * π) = 0 := by
    rw [← ofReal_intCast, ← ofReal_mul, ← ofReal_sin, Real.sin_int_mul_pi, ofReal_zero]
  have hderiv : deriv sin ((n : ℂ) * π) ≠ 0 := by
    rw [deriv_sin, ← ofReal_intCast, ← ofReal_mul, ← ofReal_cos, Real.cos_int_mul_pi]
    norm_cast; exact zpow_ne_zero n (by norm_num)
  have hord := analyticAt_sin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hderiv
  rw [analyticOrderNatAt, hord]; rfl

private lemma analyticOrderNatAt_cos_half_int_mul_pi (n : ℤ) :
    analyticOrderNatAt cos (((n : ℂ) + 1 / 2) * π) = 1 := by
  have hzero : cos (((n : ℂ) + 1 / 2) * π) = 0 :=
    cos_eq_zero_iff.mpr ⟨n, by ring⟩
  have hderiv : deriv cos (((n : ℂ) + 1 / 2) * π) ≠ 0 := by
    rw [deriv_cos]
    have hc : (((n : ℂ) + 1 / 2) * π) = ((((n : ℝ) + 1 / 2) * π : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, ← ofReal_sin, show ((n : ℝ) + 1 / 2) * π = π / 2 + (n : ℝ) * π by ring,
      Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
    norm_cast; exact neg_ne_zero.mpr (zpow_ne_zero n (by norm_num))
  have hord := analyticAt_cos.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hderiv
  rw [analyticOrderNatAt, hord]; rfl

private lemma intCast_mul_pi_re (n : ℤ) : ((n : ℂ) * π).re = (n : ℝ) * π := by
  rw [← ofReal_intCast, ← ofReal_mul, ofReal_re]

private lemma intCast_mul_pi_im (n : ℤ) : ((n : ℂ) * π).im = 0 := by
  rw [← ofReal_intCast, ← ofReal_mul, ofReal_im]

private lemma half_int_mul_pi_re (n : ℤ) :
    (((n : ℂ) + 1 / 2) * π).re = ((n : ℝ) + 1 / 2) * π := by
  have hc : (((n : ℂ) + 1 / 2) * π) = ((((n : ℝ) + 1 / 2) * π : ℝ) : ℂ) := by push_cast; ring
  rw [hc, ofReal_re]

private lemma half_int_mul_pi_im (n : ℤ) : (((n : ℂ) + 1 / 2) * π).im = 0 := by
  have hc : (((n : ℂ) + 1 / 2) * π) = ((((n : ℝ) + 1 / 2) * π : ℝ) : ℂ) := by push_cast; ring
  rw [hc, ofReal_im]

/-- Multiplicity-counted zero sum of `Complex.sin` on the open centered square
`Ioo (-R) R ×ℂ Ioo (-R) R` for `R = (N + 1 / 2) * π` (`N : ℕ`): equals `2 * N + 1`. -/
theorem finsum_analyticOrderNatAt_sin_rect {N : ℕ} {R : ℝ}
    (hR : R = ((N : ℝ) + 1 / 2) * π) :
    (∑ᶠ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, analyticOrderNatAt sin k) = 2 * N + 1 := by
  classical
  have hR_pos : 0 < R := by rw [hR]; positivity
  let f : ℤ → ℂ := fun n ↦ (n : ℂ) * π
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hre := congrArg re hab
    rw [intCast_mul_pi_re, intCast_mul_pi_re] at hre
    exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero hre)
  have himage_sub : (s.image f : Set ℂ) ⊆ Ioo (-R) R ×ℂ Ioo (-R) R := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk)
    rw [Finset.mem_Icc] at hn
    have hn_lo : -(N : ℝ) ≤ n := by exact_mod_cast hn.1
    have hn_hi : (n : ℝ) ≤ N := by exact_mod_cast hn.2
    exact ⟨⟨by rw [intCast_mul_pi_re, hR]; nlinarith [Real.pi_pos],
      by rw [intCast_mul_pi_re, hR]; nlinarith [Real.pi_pos]⟩,
      by rw [intCast_mul_pi_im]; exact neg_lt_zero.mpr hR_pos,
      by rw [intCast_mul_pi_im]; exact hR_pos⟩
  have hsup_sub :
      (Ioo (-R) R ×ℂ Ioo (-R) R ∩ Function.support (analyticOrderNatAt sin)) ⊆
        (s.image f : Set ℂ) := by
    intro k ⟨hk_rect, hk_sup⟩
    obtain ⟨n, rfl⟩ := sin_eq_zero_iff.mp
      (apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hk_sup))
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ?_, rfl⟩)
    have hre : ((n : ℂ) * π).re ∈ Ioo (-R) R := hk_rect.1
    rw [intCast_mul_pi_re, hR] at hre
    have hlo : -((N : ℝ) + 1 / 2) < n := by nlinarith [Real.pi_pos, hre.1]
    have hhi : (n : ℝ) < (N : ℝ) + 1 / 2 := by nlinarith [Real.pi_pos, hre.2]
    have hloZ : -(N : ℤ) - 1 < n := by exact_mod_cast (by linarith : -(N : ℝ) - 1 < n)
    have hhiZ : n < (N : ℤ) + 1 := by exact_mod_cast (by linarith : (n : ℝ) < N + 1)
    omega
  rw [finsum_mem_eq_sum_of_subset _ hsup_sub himage_sub,
    Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
  have hcard : s.card = 2 * N + 1 := by simp only [s, Int.card_Icc]; omega
  calc ∑ n ∈ s, analyticOrderNatAt sin (f n) = ∑ _n ∈ s, 1 :=
        Finset.sum_congr rfl fun n _ ↦ analyticOrderNatAt_sin_int_mul_pi n
    _ = 2 * N + 1 := by simpa using hcard

private lemma finsum_analyticOrderNatAt_mul_id_rect {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g univ)
    {a : ℂ} (ha : g a ≠ 0) {R : ℝ} (hR : 0 < R) :
    (∑ᶠ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, analyticOrderNatAt (fun w ↦ w * g w) k) =
      1 + ∑ᶠ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, analyticOrderNatAt g k := by
  classical
  have hadd : ∀ k : ℂ, analyticOrderNatAt (fun w ↦ w * g w) k =
      analyticOrderNatAt (fun w : ℂ ↦ w) k + analyticOrderNatAt g k := fun k ↦
    analyticOrderNatAt_mul analyticAt_id (hg k trivial)
      (analyticOrderAt_ne_top_of_ne_zero analyticOnNhd_id one_ne_zero k)
      (analyticOrderAt_ne_top_of_ne_zero hg ha k)
  have hid_fin : (Ioo (-R) R ×ℂ Ioo (-R) R ∩
      Function.support (analyticOrderNatAt (fun w : ℂ ↦ w))).Finite :=
    (Set.finite_singleton (0 : ℂ)).subset fun k ⟨_, hk⟩ ↦ by
      rw [Function.mem_support, ne_eq, analyticOrderNatAt_id_eq] at hk
      by_contra hne
      exact hk (ite_eq_right (by simpa using hne))
  have hg_fin : (Ioo (-R) R ×ℂ Ioo (-R) R ∩ Function.support (analyticOrderNatAt g)).Finite := by
    refine ((hg.mono (subset_univ _)).finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ trivial ha (isCompact_closedBall 0 (R + R))
      (subset_univ _)).subset fun k ⟨hk_rect, hk_sup⟩ ↦ ?_
    have hre : |k.re| ≤ R := abs_le.mpr ⟨hk_rect.1.1.le, hk_rect.1.2.le⟩
    have him : |k.im| ≤ R := abs_le.mpr ⟨hk_rect.2.1.le, hk_rect.2.2.le⟩
    exact ⟨mem_closedBall_zero_iff.mpr ((norm_le_abs_re_add_abs_im k).trans (by linarith)),
      apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hk_sup)⟩
  have hcongr : (∑ᶠ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, analyticOrderNatAt (fun w ↦ w * g w) k) =
      ∑ᶠ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R,
        (analyticOrderNatAt (fun w : ℂ ↦ w) k + analyticOrderNatAt g k) :=
    finsum_mem_congr rfl fun k _ ↦ hadd k
  have hid_sum : (∑ᶠ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, analyticOrderNatAt (fun w : ℂ ↦ w) k) = 1 := by
    have h0 : (0 : ℂ) ∈ Ioo (-R) R ×ℂ Ioo (-R) R := by simp [mem_reProdIm, hR]
    have hfin : (∑ᶠ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, analyticOrderNatAt (fun w : ℂ ↦ w) k) =
        ∑ k ∈ ({0} : Finset ℂ), analyticOrderNatAt (fun w : ℂ ↦ w) k :=
      finsum_mem_eq_sum_of_subset _
        (fun k ⟨_, hk⟩ ↦ by
          rw [Function.mem_support, ne_eq, analyticOrderNatAt_id_eq] at hk
          by_contra hne
          exact hk (ite_eq_right (by simpa using hne)))
        (by simpa using h0)
    rw [hfin]
    simp [analyticOrderNatAt_id_eq]
  rw [hcongr, finsum_mem_add_distrib' hid_fin hg_fin, hid_sum]

/-- Multiplicity-counted zero sum of `k ↦ k * Complex.sin k` on the open centered square
`Ioo (-R) R ×ℂ Ioo (-R) R` for `R = (N + 1 / 2) * π` (`N : ℕ`): equals `2 * N + 2`. -/
theorem finsum_analyticOrderNatAt_mul_sin_rect {N : ℕ} {R : ℝ}
    (hR : R = ((N : ℝ) + 1 / 2) * π) :
    (∑ᶠ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, analyticOrderNatAt (fun w ↦ w * sin w) k) =
      2 * N + 2 := by
  have hR_pos : 0 < R := by rw [hR]; positivity
  have hsin_pi2 : sin ((π / 2 : ℝ) : ℂ) ≠ 0 := by rw [← ofReal_sin, Real.sin_pi_div_two]; simp
  rw [finsum_analyticOrderNatAt_mul_id_rect analyticOnNhd_sin hsin_pi2 hR_pos,
    finsum_analyticOrderNatAt_sin_rect hR]
  omega

/-- Multiplicity-counted zero sum of `Complex.cos` on the open centered square
`Ioo (-R) R ×ℂ Ioo (-R) R` for `R = N * π` (`N : ℕ`): equals `2 * N`. -/
theorem finsum_analyticOrderNatAt_cos_rect {N : ℕ} {R : ℝ}
    (hR : R = (N : ℝ) * π) :
    (∑ᶠ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, analyticOrderNatAt cos k) = 2 * N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hR0 : R = 0 := by simp [hR]
    rw [hR0, neg_zero, Ioo_self, show (∅ : Set ℝ) ×ℂ (∅ : Set ℝ) = ∅ by ext; simp [mem_reProdIm],
      finsum_mem_empty]
    rfl
  have hR_pos : 0 < R := by rw [hR]; positivity
  let g : ℤ → ℂ := fun n ↦ ((n : ℂ) + 1 / 2) * π
  let s : Finset ℤ := Finset.Ico (-(N : ℤ)) N
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hre := congrArg re hab
    rw [half_int_mul_pi_re, half_int_mul_pi_re] at hre
    exact_mod_cast (by linarith [mul_right_cancel₀ Real.pi_ne_zero hre] : (a : ℝ) = b)
  have himage_sub : (s.image g : Set ℂ) ⊆ Ioo (-R) R ×ℂ Ioo (-R) R := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk)
    rw [Finset.mem_Ico] at hn
    have hn_lo : -(N : ℝ) ≤ n := by exact_mod_cast hn.1
    have hn_hi : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn.2
    exact ⟨⟨by rw [half_int_mul_pi_re, hR]; nlinarith [Real.pi_pos],
      by rw [half_int_mul_pi_re, hR]; nlinarith [Real.pi_pos]⟩,
      by rw [half_int_mul_pi_im]; exact neg_lt_zero.mpr hR_pos,
      by rw [half_int_mul_pi_im]; exact hR_pos⟩
  have hsup_sub :
      (Ioo (-R) R ×ℂ Ioo (-R) R ∩ Function.support (analyticOrderNatAt cos)) ⊆
        (s.image g : Set ℂ) := by
    intro k ⟨hk_rect, hk_sup⟩
    obtain ⟨n, rfl⟩ := cos_eq_zero_iff.mp
      (apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hk_sup))
    have hrew : (2 * (n : ℂ) + 1) * π / 2 = g n := by dsimp [g]; ring
    rw [hrew]
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_Ico.mpr ?_, rfl⟩)
    have hre : (g n).re ∈ Ioo (-R) R := by rw [← hrew]; exact hk_rect.1
    rw [show (g n).re = ((n : ℝ) + 1 / 2) * π from half_int_mul_pi_re n, hR] at hre
    have hlo : -(N : ℝ) < (n : ℝ) + 1 / 2 := by nlinarith [Real.pi_pos, hre.1]
    have hhi : (n : ℝ) + 1 / 2 < N := by nlinarith [Real.pi_pos, hre.2]
    have hloZ : -(N : ℤ) - 1 < n := by exact_mod_cast (by linarith : -(N : ℝ) - 1 < n)
    have hhiZ : n < (N : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < N)
    omega
  rw [finsum_mem_eq_sum_of_subset _ hsup_sub himage_sub,
    Finset.sum_image (fun a _ b _ h ↦ hg_inj h)]
  have hcard : s.card = 2 * N := by simp only [s, Int.card_Ico]; omega
  calc ∑ n ∈ s, analyticOrderNatAt cos (g n) = ∑ _n ∈ s, 1 :=
        Finset.sum_congr rfl fun n _ ↦ analyticOrderNatAt_cos_half_int_mul_pi n
    _ = 2 * N := by simpa using hcard

/-- Multiplicity-counted zero sum of `k ↦ k * Complex.cos k` on the open centered square
`Ioo (-R) R ×ℂ Ioo (-R) R` for `R = N * π` (`1 ≤ N`): equals `2 * N + 1`. -/
theorem finsum_analyticOrderNatAt_mul_cos_rect {N : ℕ} (hN : 1 ≤ N) {R : ℝ}
    (hR : R = (N : ℝ) * π) :
    (∑ᶠ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, analyticOrderNatAt (fun w ↦ w * cos w) k) =
      2 * N + 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR_pos : 0 < R := by rw [hR]; exact mul_pos (by linarith) Real.pi_pos
  rw [finsum_analyticOrderNatAt_mul_id_rect analyticOnNhd_cos (by simp : cos (0 : ℂ) ≠ 0) hR_pos,
    finsum_analyticOrderNatAt_cos_rect hR]
  omega

end RectangleRouche

/-! ### Evenness transfer, Schwarz-reflection realness, and Northcott spectral enumeration -/

section EvenTransferAndSchwarz

/-- At a nonzero point `k ≠ 0`, `w ↦ Δ (w ^ 2)` has the same natural analytic order as `Δ` at
`k ^ 2`. -/
theorem analyticOrderNatAt_comp_sq_of_ne_zero {Δ : ℂ → ℂ} {k : ℂ} (hk : k ≠ 0) :
    analyticOrderNatAt (fun w ↦ Δ (w ^ 2)) k = analyticOrderNatAt Δ (k ^ 2) := by
  have hd : deriv (fun w : ℂ ↦ w ^ 2) k ≠ 0 := by
    have hhas : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * k) k := by
      simpa using (hasDerivAt_id k).fun_pow 2
    rw [hhas.deriv]; exact mul_ne_zero two_ne_zero hk
  have hord := analyticOrderAt_comp_of_deriv_ne_zero (f := Δ) (g := fun w : ℂ ↦ w ^ 2)
    (analyticAt_id.pow 2) hd
  simpa [analyticOrderNatAt, Function.comp_def] using congrArg ENat.toNat hord

/-- At the origin `k = 0`, an analytic function `Δ` composed with `w ↦ w ^ 2` has natural analytic
order `2 * analyticOrderNatAt Δ 0`. -/
theorem analyticOrderNatAt_comp_sq_zero {Δ : ℂ → ℂ} (hΔ : AnalyticAt ℂ Δ 0) :
    analyticOrderNatAt (fun w ↦ Δ (w ^ 2)) 0 = 2 * analyticOrderNatAt Δ 0 := by
  have hord := TauCeti.analyticOrderAt_comp_pow_zero hΔ (by norm_num : 0 < 2)
  cases h : analyticOrderAt Δ 0 with
  | top => simp [analyticOrderNatAt, hord, h]
  | coe m => simp [analyticOrderNatAt, hord, h, mul_comm]

/-- Combined vanishing-order formula for `w ↦ Δ (w ^ 2)` when `Δ` is analytic at `k ^ 2`. -/
theorem analyticOrderNatAt_comp_sq {Δ : ℂ → ℂ} {k : ℂ} (hΔ : AnalyticAt ℂ Δ (k ^ 2)) :
    analyticOrderNatAt (fun w ↦ Δ (w ^ 2)) k =
      if k = 0 then 2 * analyticOrderNatAt Δ 0 else analyticOrderNatAt Δ (k ^ 2) := by
  split_ifs with hk
  · subst hk; rw [zero_pow two_ne_zero] at hΔ; exact analyticOrderNatAt_comp_sq_zero hΔ
  · exact analyticOrderNatAt_comp_sq_of_ne_zero hk

private lemma exists_sq_eq (w : ℂ) : ∃ k : ℂ, k ^ 2 = w :=
  ⟨w ^ ((2 : ℕ)⁻¹ : ℂ), Complex.cpow_nat_inv_pow w two_ne_zero⟩

/-- Evenness zero-count doubling on any origin-symmetric set `W`: for an entire function `Δ`, the
zero count of `w ↦ Δ (w ^ 2)` over `W` equals twice the zero count of `Δ` over
`(fun k ↦ k ^ 2) '' W`. -/
theorem finsum_analyticOrderNatAt_comp_sq_of_symm {Δ : ℂ → ℂ}
    (hΔ : AnalyticOnNhd ℂ Δ univ) {W : Set ℂ} (hW : ∀ k ∈ W, -k ∈ W) :
    (∑ᶠ k ∈ W, analyticOrderNatAt (fun w ↦ Δ (w ^ 2)) k) =
      2 * ∑ᶠ w ∈ (fun k : ℂ ↦ k ^ 2) '' W, analyticOrderNatAt Δ w := by
  classical
  by_cases hzero : ∀ z : ℂ, Δ z = 0
  · have hF0 : ∀ k : ℂ, analyticOrderNatAt (fun w ↦ Δ (w ^ 2)) k = 0 := fun k ↦ by
      simp [analyticOrderNatAt, analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ ↦ hzero _)]
    have hΔ0 : ∀ w : ℂ, analyticOrderNatAt Δ w = 0 := fun w ↦ by
      simp [analyticOrderNatAt, analyticOrderAt_eq_top.mpr (Eventually.of_forall hzero)]
    rw [finsum_mem_of_eqOn_zero (s := W) fun k _ ↦ hF0 k,
      finsum_mem_of_eqOn_zero (s := (fun k : ℂ ↦ k ^ 2) '' W) fun w _ ↦ hΔ0 w, mul_zero]
  push Not at hzero
  obtain ⟨z₀, hz₀⟩ := hzero
  have hΔ_fin : ∀ z : ℂ, analyticOrderAt Δ z ≠ ⊤ := analyticOrderAt_ne_top_of_ne_zero hΔ hz₀
  have hΔ_ord : ∀ w : ℂ, analyticOrderNatAt Δ w ≠ 0 ↔ Δ w = 0 := fun w ↦ by
    simp [analyticOrderNatAt, ENat.toNat_eq_zero, hΔ_fin w, (hΔ w trivial).analyticOrderAt_eq_zero]
  have hF_ord : ∀ k : ℂ, analyticOrderNatAt (fun w ↦ Δ (w ^ 2)) k ≠ 0 ↔ Δ (k ^ 2) = 0 := fun k ↦ by
    rw [analyticOrderNatAt_comp_sq (hΔ (k ^ 2) trivial)]
    split_ifs with hk
    · subst hk; simp [hΔ_ord 0]
    · exact hΔ_ord (k ^ 2)
  let SW : Set ℂ := W ∩ Function.support (analyticOrderNatAt (fun w ↦ Δ (w ^ 2)))
  let T : Set ℂ := ((fun k : ℂ ↦ k ^ 2) '' W) ∩ Function.support (analyticOrderNatAt Δ)
  have hfin_iff : SW.Finite ↔ T.Finite := by
    refine ⟨fun hSW ↦ (hSW.image (fun k ↦ k ^ 2)).subset ?_, fun hT ↦ ?_⟩
    · rintro w ⟨⟨k, hkW, rfl⟩, hwsup⟩
      exact ⟨k, ⟨hkW, (hF_ord k).mpr ((hΔ_ord _).mp (Function.mem_support.mp hwsup))⟩, rfl⟩
    · refine (hT.biUnion (t := fun w ↦ {k : ℂ | k ^ 2 = w}) fun w _ ↦ ?_).subset
        fun k ⟨hkW, hksup⟩ ↦ ?_
      · obtain ⟨k₀, hk₀⟩ := exists_sq_eq w
        refine ((Set.finite_singleton k₀).union (Set.finite_singleton (-k₀))).subset fun k hk ↦ ?_
        rw [Set.mem_union, Set.mem_singleton_iff, Set.mem_singleton_iff]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hk, hk₀] : k ^ 2 = k₀ ^ 2)
      · exact Set.mem_iUnion₂.mpr ⟨k ^ 2, ⟨⟨k, hkW, rfl⟩,
          (hΔ_ord _).mpr ((hF_ord k).mp (Function.mem_support.mp hksup))⟩, rfl⟩
  by_cases hTfin : T.Finite
  · have hSWfin : SW.Finite := hfin_iff.mpr hTfin
    let Sfin : Finset ℂ := hSWfin.toFinset
    let Tfin : Finset ℂ := hTfin.toFinset
    have hF_sum : (∑ᶠ k ∈ W, analyticOrderNatAt (fun w ↦ Δ (w ^ 2)) k) =
        ∑ k ∈ Sfin, analyticOrderNatAt (fun w ↦ Δ (w ^ 2)) k :=
      finsum_mem_eq_sum_of_subset _ (fun k hk ↦ hSWfin.mem_toFinset.mpr hk)
        fun k hk ↦ (hSWfin.mem_toFinset.mp (Finset.mem_coe.mp hk)).1
    have hΔ_sum : (∑ᶠ w ∈ (fun k : ℂ ↦ k ^ 2) '' W, analyticOrderNatAt Δ w) =
        ∑ w ∈ Tfin, analyticOrderNatAt Δ w :=
      finsum_mem_eq_sum_of_subset _ (fun w hw ↦ hTfin.mem_toFinset.mpr hw)
        fun w hw ↦ (hTfin.mem_toFinset.mp (Finset.mem_coe.mp hw)).1
    have hmaps : ∀ k ∈ Sfin, k ^ 2 ∈ Tfin := fun k hk ↦ by
      obtain ⟨hkW, hksup⟩ := hSWfin.mem_toFinset.mp hk
      exact hTfin.mem_toFinset.mpr
        ⟨⟨k, hkW, rfl⟩, (hΔ_ord _).mpr ((hF_ord k).mp (Function.mem_support.mp hksup))⟩
    rw [hF_sum, hΔ_sum, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    obtain ⟨⟨k₀, hk₀W, rfl⟩, hw_sup⟩ := hTfin.mem_toFinset.mp hw
    dsimp only at hw_sup ⊢
    have hw_zero : Δ (k₀ ^ 2) = 0 := (hΔ_ord (k₀ ^ 2)).mp (Function.mem_support.mp hw_sup)
    rcases eq_or_ne k₀ 0 with rfl | hk₀_ne
    · have hfib : Sfin.filter (fun k ↦ k ^ 2 = (0 : ℂ) ^ 2) = {0} := by
        refine Finset.ext fun k ↦ ?_
        rw [Finset.mem_filter, Finset.mem_singleton, hSWfin.mem_toFinset]
        refine ⟨fun ⟨_, h⟩ ↦ by simpa using h, ?_⟩
        rintro rfl
        exact ⟨⟨hk₀W, Function.mem_support.mpr ((hF_ord 0).mpr (by simpa using hw_zero))⟩, rfl⟩
      rw [hfib, Finset.sum_singleton, zero_pow two_ne_zero,
        analyticOrderNatAt_comp_sq_zero (hΔ 0 trivial)]
    · have hneg_ne : -k₀ ≠ k₀ := fun h ↦ hk₀_ne (add_self_eq_zero.mp (by linear_combination -h))
      have hfib : Sfin.filter (fun k ↦ k ^ 2 = k₀ ^ 2) = {k₀, -k₀} := by
        refine Finset.ext fun k ↦ ?_
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hSWfin.mem_toFinset]
        refine ⟨fun ⟨_, hsq⟩ ↦ sq_eq_sq_iff_eq_or_eq_neg.mp hsq, ?_⟩
        rintro (hk_eq | hkneg)
        · rw [hk_eq]
          exact ⟨⟨hk₀W, Function.mem_support.mpr ((hF_ord k₀).mpr hw_zero)⟩, rfl⟩
        · rw [hkneg]
          exact ⟨⟨hW k₀ hk₀W, Function.mem_support.mpr
            ((hF_ord (-k₀)).mpr (by simpa using hw_zero))⟩, by ring⟩
      rw [hfib, Finset.sum_pair hneg_ne.symm, analyticOrderNatAt_comp_sq_of_ne_zero hk₀_ne,
        analyticOrderNatAt_comp_sq_of_ne_zero (neg_ne_zero.mpr hk₀_ne), neg_sq, two_mul]
  · rw [finsum_mem_eq_zero_of_infinite (fun h ↦ hTfin (hfin_iff.mp h)),
      finsum_mem_eq_zero_of_infinite hTfin, mul_zero]

private lemma image_sq_ball {r : ℝ} (hr : 0 ≤ r) :
    (fun k : ℂ ↦ k ^ 2) '' ball (0 : ℂ) r = ball (0 : ℂ) (r ^ 2) := by
  ext w
  simp only [mem_image, mem_ball_zero_iff]
  refine ⟨fun ⟨k, hk, hkw⟩ ↦ hkw ▸ by
    rw [norm_pow]; exact pow_lt_pow_left₀ hk (norm_nonneg _) two_ne_zero, fun hw ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_sq_eq w
  exact ⟨k, lt_of_pow_lt_pow_left₀ 2 hr (by simpa [← hk, norm_pow] using hw), hk⟩

/-- Zero-count doubling on open discs: for an entire function `Δ` and `0 ≤ r`, the zero count of
`w ↦ Δ (w ^ 2)` on `Metric.ball 0 r` equals twice the zero count of `Δ` on
`Metric.ball 0 (r ^ 2)`. -/
theorem finsum_analyticOrderNatAt_comp_sq_ball {Δ : ℂ → ℂ}
    (hΔ : AnalyticOnNhd ℂ Δ univ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ᶠ k ∈ ball (0 : ℂ) r, analyticOrderNatAt (fun w ↦ Δ (w ^ 2)) k) =
      2 * ∑ᶠ w ∈ ball (0 : ℂ) (r ^ 2), analyticOrderNatAt Δ w := by
  rw [finsum_analyticOrderNatAt_comp_sq_of_symm hΔ fun k hk ↦ by simpa [mem_ball_zero_iff] using hk,
    image_sq_ball hr]

/-- If every zero of `f` in the open centered square `Ioo (-r) r ×ℂ Ioo (-r) r` lies in
`Metric.ball 0 r`, then the multiplicity-counted zero sums of `f` over the square and over the open
disc coincide. -/
theorem finsum_analyticOrderNatAt_square_eq_ball {f : ℂ → ℂ} {r : ℝ}
    (hsub : ∀ k ∈ Ioo (-r) r ×ℂ Ioo (-r) r, f k = 0 → k ∈ ball (0 : ℂ) r) :
    (∑ᶠ k ∈ Ioo (-r) r ×ℂ Ioo (-r) r, analyticOrderNatAt f k) =
      ∑ᶠ k ∈ ball (0 : ℂ) r, analyticOrderNatAt f k := by
  have heq : (Ioo (-r) r ×ℂ Ioo (-r) r) ∩ Function.support (analyticOrderNatAt f) =
      ball (0 : ℂ) r ∩ Function.support (analyticOrderNatAt f) := by
    ext k
    simp only [mem_inter_iff, Function.mem_support, ne_eq, and_congr_left_iff]
    intro hsup
    refine ⟨fun hk ↦ hsub k hk (apply_eq_zero_of_analyticOrderNatAt_ne_zero hsup), fun hk ↦ ?_⟩
    rw [mem_ball_zero_iff] at hk
    exact ⟨abs_lt.mp ((abs_re_le_norm k).trans_lt hk),
      abs_lt.mp ((abs_im_le_norm k).trans_lt hk)⟩
  rw [← finsum_mem_inter_support, heq, finsum_mem_inter_support]

/-- Combined square-to-ball zero-count transfer for `w ↦ Δ (w ^ 2)`: if `Δ` is entire, `0 ≤ r`,
and all zeros of `w ↦ Δ (w ^ 2)` in `Ioo (-r) r ×ℂ Ioo (-r) r` lie in `Metric.ball 0 r`, then the
zero count of `w ↦ Δ (w ^ 2)` in `Ioo (-r) r ×ℂ Ioo (-r) r` equals twice the zero count of `Δ`
in `Metric.ball 0 (r ^ 2)`. -/
theorem finsum_analyticOrderNatAt_comp_sq_square_eq_two_mul_ball {Δ : ℂ → ℂ}
    (hΔ : AnalyticOnNhd ℂ Δ univ) {r : ℝ} (hr : 0 ≤ r)
    (hsub : ∀ k ∈ Ioo (-r) r ×ℂ Ioo (-r) r, Δ (k ^ 2) = 0 → k ∈ ball (0 : ℂ) r) :
    (∑ᶠ k ∈ Ioo (-r) r ×ℂ Ioo (-r) r, analyticOrderNatAt (fun w ↦ Δ (w ^ 2)) k) =
      2 * ∑ᶠ w ∈ ball (0 : ℂ) (r ^ 2), analyticOrderNatAt Δ w := by
  rw [finsum_analyticOrderNatAt_square_eq_ball hsub, finsum_analyticOrderNatAt_comp_sq_ball hΔ hr]

/-- **Schwarz-reflection realness and simplicity**: if `Δ` is entire, conjugation-equivariant
(`Δ (star z) = star (Δ z)`), and has total multiplicity zero count `1` on an open disc centered at
`c : ℝ` of radius `ε > 0`, then `Δ` has a unique zero `w₀` in `Metric.ball (c : ℂ) ε`, and `w₀`
is real (`w₀.im = 0`) and simple (`analyticOrderNatAt Δ w₀ = 1` and `deriv Δ w₀ ≠ 0`). -/
theorem eq_ofReal_and_analyticOrderNatAt_eq_one_of_conj {Δ : ℂ → ℂ}
    (hΔ : AnalyticOnNhd ℂ Δ univ) (hconj : ∀ z : ℂ, Δ (star z) = star (Δ z))
    (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hcount : (∑ᶠ w ∈ ball (c : ℂ) ε, analyticOrderNatAt Δ w) = 1) :
    ∃ w₀ ∈ ball (c : ℂ) ε,
      Δ w₀ = 0 ∧ (∀ w ∈ ball (c : ℂ) ε, Δ w = 0 → w = w₀) ∧
        w₀.im = 0 ∧ analyticOrderNatAt Δ w₀ = 1 ∧ deriv Δ w₀ ≠ 0 := by
  classical
  have hex : ∃ w₀ ∈ ball (c : ℂ) ε, analyticOrderNatAt Δ w₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have h0 := finsum_mem_of_eqOn_zero (s := ball (c : ℂ) ε) hnone
    rw [hcount] at h0; exact one_ne_zero h0
  obtain ⟨w₀, hw₀_mem, hw₀_ord⟩ := hex
  have hw₀_zero : Δ w₀ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hw₀_ord
  have hw₀_ne_top : analyticOrderAt Δ w₀ ≠ ⊤ := fun htop ↦ by
    simp [analyticOrderNatAt, htop] at hw₀_ord
  have hfin_top : ∀ z : ℂ, analyticOrderAt Δ z ≠ ⊤ := fun z ↦
    hΔ.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial hw₀_ne_top
  have hne_ball : ∃ a ∈ closedBall (c : ℂ) ε, Δ a ≠ 0 := by
    by_cases hc : Δ (c : ℂ) ≠ 0
    · exact ⟨c, mem_closedBall_self hε.le, hc⟩
    · have hnot : ¬ ∀ᶠ z in 𝓝 w₀, Δ z = 0 := analyticOrderAt_eq_top.not.mp hw₀_ne_top
      rw [Filter.not_eventually] at hnot
      obtain ⟨a, ha_ne, ha_mem⟩ := (hnot.and_eventually (isOpen_ball.mem_nhds hw₀_mem)).exists
      exact ⟨a, ball_subset_closedBall ha_mem, ha_ne⟩
  obtain ⟨a, ha_cb, ha_ne⟩ := hne_ball
  obtain ⟨S, hS_iff, hS_sum⟩ :=
    (hΔ.mono (subset_univ _)).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_cb ha_ne
  rw [hcount] at hS_sum
  have hw₀S : w₀ ∈ S := (hS_iff w₀).mpr ⟨hw₀_mem, hw₀_zero⟩
  have hpos_S : ∀ z ∈ S, 1 ≤ analyticOrderNatAt Δ z := fun z hz ↦ by
    have hnat0 : analyticOrderNatAt Δ z ≠ 0 := by
      simp only [analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero]
      push Not
      exact ⟨(hΔ z trivial).analyticOrderAt_ne_zero.mpr ((hS_iff z).mp hz).2, hfin_top z⟩
    exact Nat.pos_of_ne_zero hnat0
  have hcard_le : S.card ≤ 1 := by
    calc S.card = ∑ _z ∈ S, 1 := by simp
      _ ≤ ∑ z ∈ S, analyticOrderNatAt Δ z := Finset.sum_le_sum hpos_S
      _ = 1 := hS_sum.symm
  have hS_single : S = {w₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hw₀S, fun z hz ↦ by
    by_contra hne
    have hsub : ({w₀, z} : Finset ℂ) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨hw₀S, Finset.singleton_subset_iff.mpr hz⟩
    have := ((Finset.card_pair (Ne.symm hne)).symm.trans_le
      (Finset.card_le_card hsub)).trans hcard_le
    omega⟩
  have huniq : ∀ w ∈ ball (c : ℂ) ε, Δ w = 0 → w = w₀ := fun w hw_mem hw0 ↦ by
    have hwS : w ∈ S := (hS_iff w).mpr ⟨hw_mem, hw0⟩
    rw [hS_single, Finset.mem_singleton] at hwS; exact hwS
  have hw₀_ord_one : analyticOrderNatAt Δ w₀ = 1 := by
    rw [hS_single, Finset.sum_singleton] at hS_sum; exact hS_sum.symm
  have hconj_eq : star w₀ = w₀ := huniq (star w₀)
    (TauCeti.conj_mem_ball_of_im_eq_zero (by simp) hw₀_mem)
    (by rw [hconj, hw₀_zero, star_zero])
  have hw₀_im : w₀.im = 0 := Complex.conj_eq_iff_im.mp hconj_eq
  have hord_one : analyticOrderAt Δ w₀ = 1 := by
    rw [← Nat.cast_analyticOrderNatAt (hfin_top w₀), hw₀_ord_one, Nat.cast_one]
  have hderiv : deriv Δ w₀ ≠ 0 :=
    (hΔ w₀ trivial).analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.mp
      (by simpa [hw₀_zero] using hord_one)
  exact ⟨w₀, hw₀_mem, hw₀_zero, huniq, hw₀_im, hw₀_ord_one, hderiv⟩

end EvenTransferAndSchwarz

/-! ### Northcott modulus-ordered enumeration of zeros -/

section NorthcottEnumeration

private noncomputable def normLexKey (p : ℂ × ℕ) : ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℕ :=
  toLex (‖p.1‖, toLex (p.1.re, toLex (p.1.im, p.2)))

private lemma normLexKey_injective : Function.Injective normLexKey := by
  intro p q hpq
  simp only [normLexKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hpq
  exact Prod.ext (Complex.ext hpq.2.1 hpq.2.2.1) hpq.2.2.2

private noncomputable def leKey (p q : ℂ × ℕ) : Prop := normLexKey p ≤ normLexKey q

private noncomputable def ltKey (p q : ℂ × ℕ) : Prop := normLexKey p < normLexKey q

private noncomputable instance : DecidableRel leKey := fun _ _ ↦ Classical.propDecidable _

private instance : IsTrans (ℂ × ℕ) leKey := ⟨fun _ _ _ ↦ le_trans⟩

private instance : Std.Antisymm leKey :=
  ⟨fun _ _ hab hba ↦ normLexKey_injective (le_antisymm hab hba)⟩

private instance : Std.Total leKey := ⟨fun a b ↦ le_total (normLexKey a) (normLexKey b)⟩

private lemma norm_le_of_leKey {p q : ℂ × ℕ} (h : leKey p q) : ‖p.1‖ ≤ ‖q.1‖ := by
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [Prod.Lex.lt_iff] at hlt
    rcases hlt with h1 | ⟨h1, _⟩ <;> exact h1.le
  · exact (congrArg (fun x : ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℕ ↦ (ofLex x).1) heq).le

private lemma list_take_eq_of_pairwise_lt :
    ∀ (l₁ l₂ : List (ℂ × ℕ)),
      l₁.Pairwise ltKey → l₂.Pairwise ltKey →
      (∀ x ∈ l₁, x ∈ l₂) →
      (∀ x ∈ l₁, ∀ y ∈ l₂, ltKey y x → y ∈ l₁) →
      l₂.take l₁.length = l₁
  | [], _, _, _, _, _ => by simp
  | b :: _, [], _, _, hsub, _ => False.elim (by simpa using hsub b List.mem_cons_self)
  | b :: t₁, a :: t₂, hl₁, hl₂, hsub, hdown => by
    have ha_l₁ : a ∈ b :: t₁ := by
      by_contra ha_not
      have hb_t₂ : b ∈ t₂ :=
        (List.mem_cons.mp (hsub b List.mem_cons_self)).resolve_left
          fun h ↦ ha_not (h ▸ List.mem_cons_self)
      exact ha_not (hdown b List.mem_cons_self a List.mem_cons_self
        ((List.pairwise_cons.mp hl₂).1 b hb_t₂))
    have hab : a = b := by
      rcases List.mem_cons.mp ha_l₁ with rfl | ha_t₁
      · rfl
      · exfalso
        have hba : ltKey b a := (List.pairwise_cons.mp hl₁).1 a ha_t₁
        have hb_t₂ : b ∈ t₂ :=
          (List.mem_cons.mp (hsub b List.mem_cons_self)).resolve_left
            fun h ↦ lt_irrefl _ (h ▸ hba)
        exact lt_asymm ((List.pairwise_cons.mp hl₂).1 b hb_t₂) hba
    subst hab
    have hl₁' := (List.pairwise_cons.mp hl₁).2
    have hl₂' := (List.pairwise_cons.mp hl₂).2
    have ha_not_t₁ : a ∉ t₁ := fun ha ↦ lt_irrefl _ ((List.pairwise_cons.mp hl₁).1 a ha)
    have ha_not_t₂ : a ∉ t₂ := fun ha ↦ lt_irrefl _ ((List.pairwise_cons.mp hl₂).1 a ha)
    simp only [List.length_cons, List.take_succ_cons]
    refine congrArg (a :: ·) (list_take_eq_of_pairwise_lt t₁ t₂ hl₁' hl₂'
      (fun x hx ↦ (List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx))).resolve_left
        fun h ↦ ha_not_t₁ (h ▸ hx))
      fun x hx y hy hyx ↦ (List.mem_cons.mp (hdown x (List.mem_cons_of_mem a hx) y
        (List.mem_cons_of_mem a hy) hyx)).resolve_left fun h ↦ ha_not_t₂ (h ▸ hy))

private lemma pairwise_ltKey_sort (S : Finset (ℂ × ℕ)) : (S.sort leKey).Pairwise ltKey := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hle := (List.pairwise_iff_getElem.mp (Finset.pairwise_sort S leKey)) i j hi hj hij
  have hne : (S.sort leKey)[i] ≠ (S.sort leKey)[j] := fun heq ↦
    hij.ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp
      (Finset.sort_nodup S leKey)) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
  exact lt_of_le_of_ne hle fun heq ↦ hne (normLexKey_injective heq)

private noncomputable def zeroPairsFin (Δ : ℂ → ℂ) (s : Set ℂ) : Finset (ℂ × ℕ) :=
  @dite _ ({p : ℂ × ℕ | p.1 ∈ s ∧ p.2 < analyticOrderNatAt Δ p.1}.Finite)
    (Classical.propDecidable _) (fun h ↦ h.toFinset) (fun _ ↦ ∅)

private noncomputable def zeroPairsList (Δ : ℂ → ℂ) (s : Set ℂ) : List (ℂ × ℕ) :=
  (zeroPairsFin Δ s).sort leKey

private lemma mem_zeroPairsFin_iff {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    {z₀ : ℂ} (hz₀ : Δ z₀ ≠ 0) {s : Set ℂ} {R : ℝ} (hsR : s ⊆ closedBall (0 : ℂ) R)
    (p : ℂ × ℕ) :
    p ∈ zeroPairsFin Δ s ↔ p.1 ∈ s ∧ p.2 < analyticOrderNatAt Δ p.1 := by
  have hfin : {p : ℂ × ℕ | p.1 ∈ s ∧ p.2 < analyticOrderNatAt Δ p.1}.Finite := by
    have hcb : {z ∈ closedBall (0 : ℂ) R | Δ z = 0}.Finite :=
      (hΔ.mono (subset_univ _)).finite_setOf_mem_and_eq_zero_of_isCompact
        isPreconnected_univ trivial hz₀ (isCompact_closedBall 0 R) (subset_univ _)
    have hcb_s : {z ∈ s | Δ z = 0}.Finite := hcb.subset fun z hz ↦ ⟨hsR hz.1, hz.2⟩
    refine (hcb_s.biUnion
      (t := fun z ↦ (fun j ↦ (z, j)) '' {j : ℕ | j < analyticOrderNatAt Δ z}) fun z _ ↦
      (Set.finite_lt_nat _).image _).subset fun q ⟨hqs, hqj⟩ ↦ ?_
    exact Set.mem_iUnion₂.mpr ⟨q.1, ⟨hqs, apply_eq_zero_of_analyticOrderNatAt_ne_zero
      (Nat.ne_zero_of_lt hqj)⟩, q.2, hqj, Prod.ext rfl rfl⟩
  rw [zeroPairsFin, dite_eq_left hfin, Set.Finite.mem_toFinset, mem_ofPred_eq]

private lemma mem_zeroPairsList_iff {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    {z₀ : ℂ} (hz₀ : Δ z₀ ≠ 0) {s : Set ℂ} {R : ℝ} (hsR : s ⊆ closedBall (0 : ℂ) R)
    (p : ℂ × ℕ) :
    p ∈ zeroPairsList Δ s ↔ p.1 ∈ s ∧ p.2 < analyticOrderNatAt Δ p.1 := by
  rw [zeroPairsList, Finset.mem_sort, mem_zeroPairsFin_iff hΔ hz₀ hsR]

private lemma length_zeroPairsList_ball {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    {z₀ : ℂ} (hz₀ : Δ z₀ ≠ 0) (R : ℝ) :
    (zeroPairsList Δ (ball (0 : ℂ) R)).length =
      ∑ᶠ w ∈ ball (0 : ℂ) R, analyticOrderNatAt Δ w := by
  classical
  have hfin_top := analyticOrderAt_ne_top_of_ne_zero hΔ hz₀
  have hm_ne_zero : ∀ z : ℂ, analyticOrderNatAt Δ z ≠ 0 ↔ Δ z = 0 := fun z ↦ by
    simp [analyticOrderNatAt, ENat.toNat_eq_zero, hfin_top z,
      (hΔ z trivial).analyticOrderAt_eq_zero]
  have hz_fin : {z ∈ ball (0 : ℂ) R | Δ z = 0}.Finite :=
    ((hΔ.mono (subset_univ _)).finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ trivial hz₀ (isCompact_closedBall 0 R) (subset_univ _)).subset
      fun z ⟨hzb, hz0⟩ ↦ ⟨ball_subset_closedBall hzb, hz0⟩
  let Zfin : Finset ℂ := hz_fin.toFinset
  have hmaps : ∀ p ∈ zeroPairsFin Δ (ball (0 : ℂ) R), p.1 ∈ Zfin := fun p hp ↦ by
    rw [mem_zeroPairsFin_iff hΔ hz₀ ball_subset_closedBall] at hp
    exact hz_fin.mem_toFinset.mpr ⟨hp.1, (hm_ne_zero p.1).mp (Nat.ne_zero_of_lt hp.2)⟩
  have hcard : (zeroPairsFin Δ (ball (0 : ℂ) R)).card = ∑ w ∈ Zfin, analyticOrderNatAt Δ w := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [hz_fin.mem_toFinset] at hw
    have hfib : (zeroPairsFin Δ (ball (0 : ℂ) R)).filter (fun p ↦ p.1 = w) =
        (Finset.range (analyticOrderNatAt Δ w)).image (fun j ↦ (w, j)) := by
      ext ⟨u, j⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range,
        mem_zeroPairsFin_iff hΔ hz₀ ball_subset_closedBall]
      exact ⟨fun ⟨⟨_, hj⟩, hu⟩ ↦ ⟨j, hu ▸ hj, by simp [hu]⟩,
        fun ⟨j', hj', hp⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact ⟨⟨hw.1, hj'⟩, rfl⟩⟩
    rw [hfib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_range]
  have hsum : (∑ᶠ w ∈ ball (0 : ℂ) R, analyticOrderNatAt Δ w) =
      ∑ w ∈ Zfin, analyticOrderNatAt Δ w :=
    finsum_mem_eq_sum_of_subset _
      (fun w ⟨hwb, hsup⟩ ↦ hz_fin.mem_toFinset.mpr ⟨hwb, (hm_ne_zero w).mp hsup⟩)
      fun w hw ↦ (hz_fin.mem_toFinset.mp (Finset.mem_coe.mp hw)).1
  rw [zeroPairsList, Finset.length_sort, hcard, hsum]

private lemma take_zeroPairsList_of_downward {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    {z₀ : ℂ} (hz₀ : Δ z₀ ≠ 0) {s : Set ℂ} {R : ℝ} (hsR : s ⊆ closedBall (0 : ℂ) R)
    (hdown : ∀ x ∈ s, ∀ y : ℂ, ‖y‖ ≤ ‖x‖ → y ∈ s) :
    (zeroPairsList Δ (closedBall 0 R)).take (zeroPairsList Δ s).length = zeroPairsList Δ s :=
  list_take_eq_of_pairwise_lt _ _ (pairwise_ltKey_sort _) (pairwise_ltKey_sort _)
    (fun p hp ↦ (mem_zeroPairsList_iff hΔ hz₀ subset_rfl p).mpr <|
      let h := (mem_zeroPairsList_iff hΔ hz₀ hsR p).mp hp; ⟨hsR h.1, h.2⟩)
    fun p hp q hq hlt ↦ (mem_zeroPairsList_iff hΔ hz₀ hsR q).mpr <|
      let hp' := (mem_zeroPairsList_iff hΔ hz₀ hsR p).mp hp
      let hq' := (mem_zeroPairsList_iff hΔ hz₀ subset_rfl q).mp hq
      ⟨hdown p.1 hp'.1 q.1 (norm_le_of_leKey (le_of_lt hlt)), hq'.2⟩

private lemma getElem_eq_of_take_eq {l₁ l₂ : List (ℂ × ℕ)} {i : ℕ}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) (htk : l₂.take l₁.length = l₁) :
    l₁[i]'hi₁ = l₂[i]'hi₂ := by
  have := congrArg (fun l : List (ℂ × ℕ) ↦ l[i]?) htk
  rw [List.getElem?_take_of_lt hi₁, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂] at this
  exact Option.some_inj.mp this.symm

private lemma lt_length_of_take_eq {l₁ l₂ : List (ℂ × ℕ)} {n : ℕ}
    (hn : n < l₁.length) (htk : l₂.take l₁.length = l₁) : n < l₂.length := by
  have hlen := congrArg List.length htk
  simp only [List.length_take] at hlen; omega

private lemma exists_lt_length_zeroPairsList {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    {z₀ : ℂ} (hz₀ : Δ z₀ ≠ 0) (hinf : {z | Δ z = 0}.Infinite) (n : ℕ) :
    ∃ k : ℕ, n < (zeroPairsList Δ (closedBall 0 (k : ℝ))).length := by
  classical
  have hfin_top := analyticOrderAt_ne_top_of_ne_zero hΔ hz₀
  obtain ⟨T, hTsub, hTcard⟩ := hinf.exists_subset_card_eq (n + 1)
  obtain ⟨R, hTR⟩ : ∃ R : ℝ, (T : Set ℂ) ⊆ closedBall (0 : ℂ) R := by
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · exact ⟨0, by simp⟩
    · exact ⟨T.sup' hTne norm, fun w hw ↦ mem_closedBall_zero_iff.mpr (Finset.le_sup' norm hw)⟩
  refine ⟨⌈max R 0⌉₊, ?_⟩
  have hRk : R ≤ (⌈max R 0⌉₊ : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
  have hsub_fin : T.image (fun w ↦ (w, (0 : ℕ))) ⊆
      zeroPairsFin Δ (closedBall 0 (⌈max R 0⌉₊ : ℝ)) := fun p hp ↦ by
    obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp hp
    have hpos : 0 < analyticOrderNatAt Δ w := by
      rw [Nat.pos_iff_ne_zero]
      simpa [analyticOrderNatAt, ENat.toNat_eq_zero, hfin_top w,
        (hΔ w trivial).analyticOrderAt_eq_zero] using show Δ w = 0 from hTsub hwT
    exact (mem_zeroPairsFin_iff hΔ hz₀ subset_rfl _).mpr
      ⟨closedBall_subset_closedBall hRk (hTR hwT), hpos⟩
  have hcard_le : n + 1 ≤ (zeroPairsList Δ (closedBall 0 (⌈max R 0⌉₊ : ℝ))).length := by
    rw [zeroPairsList, Finset.length_sort, ← hTcard,
      ← Finset.card_image_of_injective (f := fun w : ℂ ↦ (w, (0 : ℕ))) T
        fun _ _ h ↦ (Prod.mk.inj h).1]
    exact Finset.card_le_card hsub_fin
  omega

/-- **Existence of the Northcott modulus-ordered zero sequence**: every non-identically-zero
entire function `Δ` with infinitely many zeros admits a sequence `μ : ℕ → ℂ` enumerating all
zeros of `Δ` with exact multiplicity in nondecreasing modulus order, such that for every `R : ℝ`,
`n < ∑ᶠ w ∈ Metric.ball 0 R, analyticOrderNatAt Δ w ↔ μ n ∈ Metric.ball 0 R`. -/
theorem exists_modulusOrderedZeroSeq {Δ : ℂ → ℂ}
    (hΔ : AnalyticOnNhd ℂ Δ univ) (hne : ∃ z, Δ z ≠ 0) (hinf : {z | Δ z = 0}.Infinite) :
    ∃ μ : ℕ → ℂ,
      Monotone (fun n ↦ ‖μ n‖) ∧
      (∀ n : ℕ, Δ (μ n) = 0) ∧
      Set.range μ = {w : ℂ | Δ w = 0} ∧
      (∀ w : ℂ, {n : ℕ | μ n = w}.Finite ∧
        Set.ncard {n : ℕ | μ n = w} = analyticOrderNatAt Δ w) ∧
      (∀ R : ℝ, ∀ n : ℕ,
        n < ∑ᶠ w ∈ ball (0 : ℂ) R, analyticOrderNatAt Δ w ↔ μ n ∈ ball (0 : ℂ) R) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  have hfin_top := analyticOrderAt_ne_top_of_ne_zero hΔ hz₀
  have hm_ne_zero : ∀ z : ℂ, analyticOrderNatAt Δ z ≠ 0 ↔ Δ z = 0 := fun z ↦ by
    simp [analyticOrderNatAt, ENat.toNat_eq_zero, hfin_top z,
      (hΔ z trivial).analyticOrderAt_eq_zero]
  have htake_cb : ∀ {R₁ R₂ : ℝ}, R₁ ≤ R₂ →
      (zeroPairsList Δ (closedBall 0 R₂)).take (zeroPairsList Δ (closedBall 0 R₁)).length =
        zeroPairsList Δ (closedBall 0 R₁) := fun {R₁ R₂} hle ↦
    take_zeroPairsList_of_downward hΔ hz₀ (closedBall_subset_closedBall hle)
      fun x hx y hyx ↦ mem_closedBall_zero_iff.mpr (hyx.trans (mem_closedBall_zero_iff.mp hx))
  have htake_ball : ∀ {R₁ R₂ : ℝ}, R₁ ≤ R₂ →
      (zeroPairsList Δ (closedBall 0 R₂)).take (zeroPairsList Δ (ball 0 R₁)).length =
        zeroPairsList Δ (ball 0 R₁) := fun {R₁ R₂} hle ↦
    take_zeroPairsList_of_downward hΔ hz₀
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hle))
      fun x hx y hyx ↦ mem_ball_zero_iff.mpr (hyx.trans_lt (mem_ball_zero_iff.mp hx))
  have hex_k := exists_lt_length_zeroPairsList hΔ hz₀ hinf
  let k_of (n : ℕ) : ℕ := Classical.choose (hex_k n)
  let P (n : ℕ) : ℂ × ℕ :=
    (zeroPairsList Δ (closedBall 0 (k_of n : ℝ)))[n]'(Classical.choose_spec (hex_k n))
  have hP_cb : ∀ (n : ℕ) (R : ℝ) (hn : n < (zeroPairsList Δ (closedBall 0 R)).length),
      P n = (zeroPairsList Δ (closedBall 0 R))[n]'hn := fun n R hn ↦ by
    let M : ℝ := max (k_of n : ℝ) R
    have hnM := lt_length_of_take_eq (Classical.choose_spec (hex_k n))
      (htake_cb (le_max_left (k_of n : ℝ) R))
    exact (getElem_eq_of_take_eq (Classical.choose_spec (hex_k n)) hnM
      (htake_cb (le_max_left _ _))).trans
      (getElem_eq_of_take_eq hn hnM (htake_cb (le_max_right _ _))).symm
  have hP_ball : ∀ (n : ℕ) (R : ℝ) (hn : n < (zeroPairsList Δ (ball 0 R)).length),
      P n = (zeroPairsList Δ (ball 0 R))[n]'hn := fun n R hn ↦ by
    let M : ℝ := max (k_of n : ℝ) R
    have hnM := lt_length_of_take_eq (Classical.choose_spec (hex_k n))
      (htake_cb (le_max_left (k_of n : ℝ) R))
    exact (hP_cb n M hnM).trans (getElem_eq_of_take_eq hn hnM
      (htake_ball (le_max_right _ _))).symm
  let μ : ℕ → ℂ := fun n ↦ (P n).1
  have hP_mem : ∀ n : ℕ, P n ∈ zeroPairsList Δ (closedBall 0 (k_of n : ℝ)) := fun n ↦
    List.getElem_mem _
  have hμ_zero : ∀ n : ℕ, Δ (μ n) = 0 := fun n ↦ by
    have h := (mem_zeroPairsList_iff hΔ hz₀ subset_rfl (P n)).mp (hP_mem n)
    exact (hm_ne_zero (P n).1).mp (Nat.ne_zero_of_lt h.2)
  have hμ_mono : Monotone (fun n ↦ ‖μ n‖) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    let M : ℝ := max (k_of a : ℝ) (k_of b : ℝ)
    have ha_len := lt_length_of_take_eq (Classical.choose_spec (hex_k a))
      (htake_cb (le_max_left (k_of a : ℝ) (k_of b : ℝ)))
    have hb_len := lt_length_of_take_eq (Classical.choose_spec (hex_k b))
      (htake_cb (le_max_right (k_of a : ℝ) (k_of b : ℝ)))
    dsimp only [μ]
    rw [hP_cb a M ha_len, hP_cb b M hb_len]
    exact norm_le_of_leKey ((List.pairwise_iff_getElem.mp
      (Finset.pairwise_sort (zeroPairsFin Δ (closedBall 0 M)) leKey)) a b ha_len hb_len hlt)
  have hball_iff : ∀ R : ℝ, ∀ n : ℕ,
      n < ∑ᶠ w ∈ ball (0 : ℂ) R, analyticOrderNatAt Δ w ↔ μ n ∈ ball (0 : ℂ) R := by
    intro R n
    rw [← length_zeroPairsList_ball hΔ hz₀ R]
    refine ⟨fun hn ↦ ?_, fun hmem ↦ ?_⟩
    · change (P n).1 ∈ ball (0 : ℂ) R
      rw [hP_ball n R hn]
      exact ((mem_zeroPairsList_iff hΔ hz₀ ball_subset_closedBall _).mp
        (List.getElem_mem _)).1
    · by_contra hge; push Not at hge
      let M : ℝ := max (k_of n : ℝ) R
      have hnM := lt_length_of_take_eq (Classical.choose_spec (hex_k n))
        (htake_cb (le_max_left (k_of n : ℝ) R))
      have hP_in_ball : P n ∈ zeroPairsList Δ (ball 0 R) :=
        (mem_zeroPairsList_iff hΔ hz₀ ball_subset_closedBall (P n)).mpr
          ⟨hmem, ((mem_zeroPairsList_iff hΔ hz₀ subset_rfl (P n)).mp (hP_mem n)).2⟩
      obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hP_in_ball
      have hi_lt_n : i < n := lt_of_lt_of_le hi_len hge
      have hiM : i < (zeroPairsList Δ (closedBall 0 M)).length := lt_trans hi_lt_n hnM
      have hPi_eq : (zeroPairsList Δ (closedBall 0 M))[i]'hiM =
          (zeroPairsList Δ (closedBall 0 M))[n]'hnM := by
        rw [← hP_cb i M hiM, ← hP_cb n M hnM, hP_ball i R hi_len, hi_eq]
      have hin := (List.nodup_iff_injective_getElem.mp
        (Finset.sort_nodup (zeroPairsFin Δ (closedBall 0 M)) leKey))
        (a₁ := ⟨i, hiM⟩) (a₂ := ⟨n, hnM⟩) hPi_eq
      exact hi_lt_n.ne (congrArg Fin.val hin)
  have hmult : ∀ w : ℂ, {n : ℕ | μ n = w}.Finite ∧
      Set.ncard {n : ℕ | μ n = w} = analyticOrderNatAt Δ w := by
    intro w
    let R : ℝ := ‖w‖ + 1
    have hw_ball : w ∈ ball (0 : ℂ) R := by simp [R]
    have hfin_w : {n : ℕ | μ n = w}.Finite :=
      (Finset.range (zeroPairsList Δ (ball 0 R)).length).finite_toSet.subset fun n hn ↦ by
        rw [Finset.mem_coe, Finset.mem_range, length_zeroPairsList_ball hΔ hz₀ R,
          hball_iff R n, hn]; exact hw_ball
    refine ⟨hfin_w, ?_⟩
    have hbij : ∃ f : {n : ℕ // μ n = w} → Fin (analyticOrderNatAt Δ w), Function.Bijective f := by
      refine ⟨fun ⟨n, hn⟩ ↦ ⟨(P n).2, ?_⟩, ?_, ?_⟩
      · have h := (mem_zeroPairsList_iff hΔ hz₀ subset_rfl (P n)).mp (hP_mem n)
        simpa [show (P n).1 = w from hn] using h.2
      · intro ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ hfeq
        have hP_eq : P n₁ = P n₂ := Prod.ext (hn₁.trans hn₂.symm) (congrArg Fin.val hfeq)
        have hn₁_len : n₁ < (zeroPairsList Δ (ball 0 R)).length := by
          rw [length_zeroPairsList_ball hΔ hz₀ R, hball_iff R n₁, hn₁]; exact hw_ball
        have hn₂_len : n₂ < (zeroPairsList Δ (ball 0 R)).length := by
          rw [length_zeroPairsList_ball hΔ hz₀ R, hball_iff R n₂, hn₂]; exact hw_ball
        rw [hP_ball n₁ R hn₁_len, hP_ball n₂ R hn₂_len] at hP_eq
        have hidx := (List.nodup_iff_injective_getElem.mp
          (Finset.sort_nodup (zeroPairsFin Δ (ball 0 R)) leKey))
          (a₁ := ⟨n₁, hn₁_len⟩) (a₂ := ⟨n₂, hn₂_len⟩) hP_eq
        exact Subtype.ext (congrArg Fin.val hidx)
      · intro ⟨j, hj⟩
        have hmem_ball : (w, j) ∈ zeroPairsList Δ (ball 0 R) :=
          (mem_zeroPairsList_iff hΔ hz₀ ball_subset_closedBall (w, j)).mpr ⟨hw_ball, hj⟩
        obtain ⟨n, hn_len, hn_eq⟩ := List.mem_iff_getElem.mp hmem_ball
        have hPn : P n = (w, j) := (hP_ball n R hn_len).trans hn_eq
        exact ⟨⟨n, congrArg Prod.fst hPn⟩, Fin.ext (congrArg Prod.snd hPn)⟩
    obtain ⟨f, hf_bij⟩ := hbij
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).trans (Nat.card_fin _)
  have hrange : Set.range μ = {w : ℂ | Δ w = 0} := by
    ext w
    refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ hμ_zero n, fun hw0 ↦ ?_⟩
    obtain ⟨n, hn⟩ := (Set.ncard_pos (hmult w).1).mp
      (by rw [(hmult w).2]; exact Nat.pos_of_ne_zero ((hm_ne_zero w).mpr hw0))
    exact ⟨n, hn⟩
  exact ⟨μ, hμ_mono, hμ_zero, hrange, hmult, hball_iff⟩

/-- **Northcott modulus-ordered zero sequence** of a non-identically-zero entire function `Δ` with
infinitely many zeros: enumerates all zeros of `Δ` with exact multiplicity by nondecreasing modulus.
Defaults to `0` outside this domain. -/
@[expose] noncomputable def modulusOrderedZeroSeq (Δ : ℂ → ℂ) : ℕ → ℂ :=
  @dite _ (AnalyticOnNhd ℂ Δ univ ∧ (∃ z, Δ z ≠ 0) ∧ {z : ℂ | Δ z = 0}.Infinite)
    (Classical.propDecidable _)
    (fun h ↦ (exists_modulusOrderedZeroSeq h.1 h.2.1 h.2.2).choose)
    (fun _ _ ↦ 0)

/-- Defining equation for `Complex.modulusOrderedZeroSeq`. -/
theorem modulusOrderedZeroSeq_def (Δ : ℂ → ℂ) :
    modulusOrderedZeroSeq Δ =
      @dite _ (AnalyticOnNhd ℂ Δ univ ∧ (∃ z, Δ z ≠ 0) ∧ {z : ℂ | Δ z = 0}.Infinite)
        (Classical.propDecidable _)
        (fun h ↦ (exists_modulusOrderedZeroSeq h.1 h.2.1 h.2.2).choose)
        (fun _ _ ↦ 0) :=
  rfl

/-- Specification of `Complex.modulusOrderedZeroSeq`: for a non-identically-zero entire function `Δ`
with infinitely many zeros, `modulusOrderedZeroSeq Δ` is nondecreasing in modulus, takes values
exactly on `{w | Δ w = 0}` with multiplicity `analyticOrderNatAt Δ w`, and places the first
`∑ᶠ w ∈ Metric.ball 0 R, analyticOrderNatAt Δ w` indices precisely inside `Metric.ball 0 R`. -/
theorem modulusOrderedZeroSeq_spec {Δ : ℂ → ℂ}
    (hΔ : AnalyticOnNhd ℂ Δ univ) (hne : ∃ z, Δ z ≠ 0) (hinf : {z : ℂ | Δ z = 0}.Infinite) :
    Monotone (fun n ↦ ‖modulusOrderedZeroSeq Δ n‖) ∧
    (∀ n : ℕ, Δ (modulusOrderedZeroSeq Δ n) = 0) ∧
    Set.range (modulusOrderedZeroSeq Δ) = {w : ℂ | Δ w = 0} ∧
    (∀ w : ℂ, {n : ℕ | modulusOrderedZeroSeq Δ n = w}.Finite ∧
      Set.ncard {n : ℕ | modulusOrderedZeroSeq Δ n = w} = analyticOrderNatAt Δ w) ∧
    (∀ R : ℝ, ∀ n : ℕ,
      n < ∑ᶠ w ∈ ball (0 : ℂ) R, analyticOrderNatAt Δ w ↔
        modulusOrderedZeroSeq Δ n ∈ ball (0 : ℂ) R) := by
  have heq : modulusOrderedZeroSeq Δ =
      (exists_modulusOrderedZeroSeq hΔ hne hinf).choose := by
    rw [modulusOrderedZeroSeq_def]
    exact dite_eq_left ⟨hΔ, hne, hinf⟩
  rw [heq]
  exact (exists_modulusOrderedZeroSeq hΔ hne hinf).choose_spec

/-- **Spectral enumeration from annular zero counting**: if a non-identically-zero entire function
`Δ` satisfies `∑ᶠ w ∈ Metric.ball 0 (r N ^ 2), analyticOrderNatAt Δ w = N + c₀` for all
`N ≥ N₀`, and `lam n` is a root of `Δ` in
`Metric.ball 0 (r n ^ 2) \ Metric.ball 0 (r (n - 1) ^ 2)` for every `n ≥ N₀ + 1`, then `Δ` has
infinitely many zeros and `modulusOrderedZeroSeq Δ (n - 1 + c₀) = lam n` for every `n ≥ N₀ + 1`. -/
theorem modulusOrderedZeroSeq_eq_of_ball_count {Δ : ℂ → ℂ}
    (hΔ : AnalyticOnNhd ℂ Δ univ) (hne : ∃ z, Δ z ≠ 0)
    {r : ℕ → ℝ} {N₀ c₀ : ℕ}
    (hcount : ∀ N ≥ N₀,
      (∑ᶠ w ∈ ball (0 : ℂ) (r N ^ 2), analyticOrderNatAt Δ w) = N + c₀)
    {lam : ℕ → ℂ}
    (hlam : ∀ n ≥ N₀ + 1,
      lam n ∈ ball (0 : ℂ) (r n ^ 2) \ ball (0 : ℂ) (r (n - 1) ^ 2) ∧ Δ (lam n) = 0) :
    {z : ℂ | Δ z = 0}.Infinite ∧
      ∀ n ≥ N₀ + 1, modulusOrderedZeroSeq Δ (n - 1 + c₀) = lam n := by
  classical
  have hinf : {z : ℂ | Δ z = 0}.Infinite := by
    intro hfin
    let S : Finset ℂ := hfin.toFinset
    let M : ℕ := ∑ z ∈ S, analyticOrderNatAt Δ z
    have hle : ∀ N : ℕ, (∑ᶠ w ∈ ball (0 : ℂ) (r N ^ 2), analyticOrderNatAt Δ w) ≤ M := by
      intro N
      let SN : Finset ℂ := S.filter (fun w ↦ w ∈ ball (0 : ℂ) (r N ^ 2))
      have hsum : (∑ᶠ w ∈ ball (0 : ℂ) (r N ^ 2), analyticOrderNatAt Δ w) =
          ∑ w ∈ SN, analyticOrderNatAt Δ w :=
        finsum_mem_eq_sum_of_subset _
          (fun w ⟨hwb, hwsup⟩ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr
            (apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hwsup)), hwb⟩))
          fun _ hw ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      rw [hsum]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
    have hcontra := hle (max N₀ (M + 1))
    rw [hcount _ (le_max_left _ _)] at hcontra
    have hge : M + 1 ≤ max N₀ (M + 1) + c₀ := (le_max_right N₀ (M + 1)).trans (Nat.le_add_right _ _)
    omega
  refine ⟨hinf, fun n hn ↦ ?_⟩
  obtain ⟨_, _, hrange, _, hball_iff⟩ := modulusOrderedZeroSeq_spec hΔ hne hinf
  obtain ⟨⟨hmem_n, hnot_prev⟩, hlam_zero⟩ := hlam n hn
  obtain ⟨j, hj⟩ := hrange.symm.subset hlam_zero
  have hj_lt : j < n + c₀ := by
    rw [← hcount n (by omega), hball_iff (r n ^ 2) j, hj]; exact hmem_n
  have hj_ge : n - 1 + c₀ ≤ j := by
    by_contra hlt; push Not at hlt
    have hprev := (hball_iff (r (n - 1) ^ 2) j).mp (by rwa [hcount (n - 1) (by omega)])
    rw [hj] at hprev; exact hnot_prev hprev
  have hj_eq : j = n - 1 + c₀ := by omega
  rw [← hj_eq, hj]

end NorthcottEnumeration

end Complex
