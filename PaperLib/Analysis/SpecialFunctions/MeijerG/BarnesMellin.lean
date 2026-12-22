module

public import PaperLib.Analysis.SpecialFunctions.MeijerG.ContourShift
public import PaperLib.Analysis.SpecialFunctions.Racah

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Mellin–Barnes Contour Representations of Generalized Hypergeometric Functions

This module proves complex-contour Mellin–Barnes integral representations for the generalized
hypergeometric series ${}_p F_q(a; b; z)$ on top of `Complex.meijerGKernel`,
`MeasureTheory.holomorphicMellinInv`, `Hypergeometric.generalized`, and the vertical contour-shift
machinery of `PaperLib.Analysis.SpecialFunctions.MeijerG.ContourShift`:

1. **General Barnes–Mellin representation of ${}_p F_q$**
   (`Hypergeometric.generalized_eq_holomorphicMellinInv`): shifting the vertical contour
   $\mathrm{Re}(u) = c$ to $-\infty$ along $\mathrm{Re}(u) = -N - \frac{1}{2}$ across the left
   poles $u = -k$ ($k \in \mathbb{N}$) of $\Gamma(u)$ expresses ${}_p F_q(a; b; z)$ for
   $p \le q + 1$, $\|z\| < 1$, $-z \in \mathrm{slitPlane}$, and
   $|\arg(-z)| < \frac{\pi}{2}(1 + p - q)$ as a normalized vertical `holomorphicMellinInv`
   integral.
2. **Specialization to ${}_{q+1} F_q$ on the cut disk and on the boundary ray**
   (`Hypergeometric.generalized_succ_eq_holomorphicMellinInv`,
   `Hypergeometric.generalized_succ_eq_holomorphicMellinInv_of_sum_lt`): for $p = q + 1$, the
   sector condition holds automatically on the cut unit disk $-z \in \mathrm{slitPlane}$; moreover,
   under the parametric balance $\sum_i \mathrm{Re}(a_i) < \sum_j \mathrm{Re}(b_j)$, Euler
   reflection and Stirling cancellation extend the identity to all $0 < \|z\| < 1$, including the
   positive real ray $0 < z < 1$ where $\arg(-z) = \pi$.
3. **Concrete evaluation and sector-sharpness witnesses**
   (`Hypergeometric.holomorphicMellinInv_meijerGKernel_one_one_half`,
   `Hypergeometric.not_generalized_eq_holomorphicMellinInv_zero_one`): exact evaluation at
   $(p, q) = (1, 0)$ (geometric series at $z = -1/2$) and failure of the contour representation at
   $(p, q) = (0, 1)$ where $|\arg(-z)| = 0 = \frac{\pi}{2}(1 + p - q)$ violates the strict sector
   inequality.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Hypergeometric.generalized_eq_holomorphicMellinInv`
* `Hypergeometric.generalized_succ_eq_holomorphicMellinInv`
* `Hypergeometric.generalized_succ_eq_holomorphicMellinInv_of_sum_lt`
* `Hypergeometric.holomorphicMellinInv_meijerGKernel_one_one_half`
* `Hypergeometric.not_generalized_eq_holomorphicMellinInv_zero_one`

## References

* K. A. Penson, K. Górska, A. Horzela, G. H. E. Duchamp, *Hausdorff moment problem for
  combinatorial numbers of Brown and Tutte: exact solution*, arXiv:2209.06574 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Complex
open scoped Topology Interval

/-! ### 1. Right-half-plane Stirling, argument, and sine estimates -/

section LargeContourStirling

private lemma abs_arg_le_pi_div_two_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    |s.arg| ≤ Real.pi / 2 := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hcos : 0 < Real.cos s.arg := by
    rw [Complex.cos_arg hs0]; exact div_pos hs (norm_pos_iff.mpr hs0)
  by_contra hnot; push Not at hnot
  have hneg : Real.cos |s.arg| < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hnot (by linarith [Complex.abs_arg_le_pi s])
  rw [Real.cos_abs] at hneg; linarith

private lemma arg_eq_arctan_of_re_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ((x : ℂ) + (y : ℂ) * I).arg = Real.arctan (y / x) := by
  let s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hs_re : s.re = x := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re; linarith
  have hcos_pos : 0 < Real.cos s.arg := by
    rw [Complex.cos_arg hs0]; exact div_pos (hs_re ▸ hx) (norm_pos_iff.mpr hs0)
  have harg_lt : |s.arg| < Real.pi / 2 :=
    lt_of_le_of_ne (abs_arg_le_pi_div_two_of_re_pos (hs_re ▸ hx)) fun heq ↦ by
      have h0 : Real.cos s.arg = 0 := by rw [← Real.cos_abs, heq, Real.cos_pi_div_two]
      linarith
  have htan : Real.tan s.arg = y / x := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hs0, hs_re, hs_im]
    field_simp [hx.ne', (norm_pos_iff.mpr hs0).ne']
  rw [← htan, Real.arctan_tan (abs_lt.mp harg_lt).1 (abs_lt.mp harg_lt).2]

private lemma abs_im_mul_arg_sub_re_of_re_pos {x₁ x₂ t : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    |t * ((x₁ : ℂ) + (t : ℂ) * I).arg - t * ((x₂ : ℂ) + (t : ℂ) * I).arg| ≤ |x₁ - x₂| := by
  rw [arg_eq_arctan_of_re_pos hx₁ t, arg_eq_arctan_of_re_pos hx₂ t]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ ↦ t * Real.arctan (t / x))
    (f' := fun x : ℝ ↦ t * (1 / (1 + (t / x) ^ 2) * (-t / x ^ 2))) (C := 1)
    (fun x hx ↦ by
      have hdiv : HasDerivAt (fun u : ℝ ↦ t / u) (-t / x ^ 2) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv (ne_of_gt hx)).const_mul t
      have hcomp : HasDerivAt (fun u : ℝ ↦ Real.arctan (t / u))
          (1 / (1 + (t / x) ^ 2) * (-t / x ^ 2)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan (t / x)).comp x hdiv
      exact (hcomp.const_mul t).hasDerivWithinAt)
    (fun x hx ↦ by
      have hden : 0 < x ^ 2 + t ^ 2 := by nlinarith [show 0 < x from hx, sq_nonneg t]
      have hval : t * (1 / (1 + (t / x) ^ 2) * (-t / x ^ 2)) = -(t ^ 2 / (x ^ 2 + t ^ 2)) := by
        field_simp [ne_of_gt hx, hden.ne']
      rw [hval, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      exact (div_le_one hden).mpr (by linarith [sq_nonneg x]))
    (convex_Ioi (0 : ℝ)) hx₂ hx₁
  simpa [Real.norm_eq_abs, abs_sub_comm] using hmv

private lemma abs_im_mul_arg_sub_im_of_re_pos {x : ℝ} (hx : 0 < x) (y₁ y₂ : ℝ) :
    |y₁ * ((x : ℂ) + (y₁ : ℂ) * I).arg - y₂ * ((x : ℂ) + (y₂ : ℂ) * I).arg| ≤
      (Real.pi / 2 + 1 / 2) * |y₁ - y₂| := by
  rw [arg_eq_arctan_of_re_pos hx y₁, arg_eq_arctan_of_re_pos hx y₂]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ ↦ y * Real.arctan (y / x))
    (f' := fun y : ℝ ↦ 1 * Real.arctan (y / x) + y * (1 / (1 + (y / x) ^ 2) * (1 / x)))
    (C := Real.pi / 2 + 1 / 2)
    (fun y _ ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ u / x) (1 / x) y := (hasDerivAt_id y).div_const x
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.arctan (u / x))
          (1 / (1 + (y / x) ^ 2) * (1 / x)) y := by
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan (y / x)).comp y hd1
      exact ((hasDerivAt_id y).mul hd2).hasDerivWithinAt)
    (fun y _ ↦ by
      rw [Real.norm_eq_abs, one_mul]
      have h1 : |Real.arctan (y / x)| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have h2 : |y * (1 / (1 + (y / x) ^ 2) * (1 / x))| ≤ 1 / 2 := by
        have hval : y * (1 / (1 + (y / x) ^ 2) * (1 / x)) = (y / x) / (1 + (y / x) ^ 2) := by
          field_simp [hx.ne']
        rw [hval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (y / x) ^ 2),
          div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|y / x| - 1), sq_abs (y / x)]
      exact (abs_add_le _ _).trans (add_le_add h1 h2))
    convex_univ (mem_univ y₂) (mem_univ y₁)
  simpa [Real.norm_eq_abs, abs_sub_comm] using hmv

private lemma norm_Gamma_of_one_le_re_bounds {s : ℂ} (hs1 : 1 ≤ s.re) :
    Real.exp (-2) * Real.sqrt (2 * Real.pi) *
        Real.exp ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re) ≤ ‖Complex.Gamma s‖ ∧
      ‖Complex.Gamma s‖ ≤
        Real.exp 2 * Real.sqrt (2 * Real.pi) *
          Real.exp ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re) := by
  have hs_pos : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
  have hnorm1 : 1 ≤ ‖s‖ := hs1.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_lt (s := s) (δ := Real.pi / 2)
    (by positivity) (by linarith [abs_arg_le_pi_div_two_of_re_pos hs_pos]) hs0
  have hsin : Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  rw [hsin] at hst
  have herr : 1 / (12 * (1 / 2) * ‖s‖) ≤ 2 := by
    have : (1 : ℝ) ≤ 12 * (1 / 2) * ‖s‖ := by linarith
    exact (div_le_one (by linarith)).mpr this |>.trans (by norm_num)
  have ⟨hlo, hhi⟩ := abs_le.mp hst.le
  have hgn_pos : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs_pos)
  have hsqrt : Real.exp (Real.log (2 * Real.pi) / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), mul_comm,
      div_eq_mul_inv, one_div]
  refine ⟨?_, ?_⟩
  · have h := Real.exp_le_exp.mpr
      (show ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re) +
          Real.log (2 * Real.pi) / 2 + (-2) ≤ Real.log ‖Complex.Gamma s‖ by linarith)
    rw [Real.exp_log hgn_pos, Real.exp_add, Real.exp_add, hsqrt] at h; linarith
  · have h := Real.exp_le_exp.mpr
      (show Real.log ‖Complex.Gamma s‖ ≤
          ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re) +
            Real.log (2 * Real.pi) / 2 + 2 by linarith)
    rw [Real.exp_log hgn_pos, Real.exp_add, Real.exp_add, hsqrt] at h; linarith

private lemma norm_sin_pi_neg_nat_sub_half_add_mul_I (N : ℕ) (t : ℝ) :
    Real.exp (Real.pi * |t|) / 2 ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I))‖ := by
  let u : ℂ := (-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I
  have harg : (Real.pi : ℂ) * u =
      -(((N : ℂ) * (Real.pi : ℂ)) + ((Real.pi : ℂ) / 2 - ((Real.pi * t : ℝ) : ℂ) * I)) := by
    dsimp only [u]; push_cast; ring
  have hcos_n : Complex.cos ((N : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ N := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast; rfl
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * u) =
      (-1 : ℂ) ^ (N + 1) * Complex.cosh ((Real.pi * t : ℝ) : ℂ) := by
    rw [harg, Complex.sin_neg, Complex.sin_add, Complex.sin_nat_mul_pi, hcos_n, zero_mul, zero_add,
      Complex.sin_sub, Complex.sin_pi_div_two, Complex.cos_pi_div_two, zero_mul, sub_zero, one_mul,
      Complex.cos_mul_I, pow_succ]
    ring
  have hnorm : ‖Complex.sin ((Real.pi : ℂ) * u)‖ = Real.cosh (Real.pi * t) := by
    rw [hsin_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  rw [hnorm, ← Real.cosh_abs (Real.pi * t), abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
  linarith [Real.exp_pos (-(Real.pi * |t|))]

private lemma norm_Gamma_neg_nat_sub_half_add_mul_I_eq (N : ℕ) (t : ℝ) :
    let u : ℂ := (-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I
    ‖Complex.Gamma u‖ = Real.pi / (‖Complex.sin ((Real.pi : ℂ) * u)‖ * ‖Complex.Gamma (1 - u)‖) ∧
      Real.pi / ‖Complex.sin ((Real.pi : ℂ) * u)‖ ≤
        (2 * Real.pi) * Real.exp (-Real.pi * |t|) := by
  intro u
  have hlow := norm_sin_pi_neg_nat_sub_half_add_mul_I N t
  have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * u)‖ := lt_of_lt_of_le (by positivity) hlow
  refine ⟨?_, ?_⟩
  · have hnorm := congrArg norm (Complex.Gamma_mul_Gamma_one_sub u)
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hnorm
    have hG1_ne : ‖Complex.Gamma (1 - u)‖ ≠ 0 := norm_ne_zero_iff.mpr
      (Complex.Gamma_ne_zero_of_re_pos (by simp [u]; linarith [Nat.cast_nonneg (α := ℝ) N]))
    rw [eq_div_iff (mul_ne_zero hsin_pos.ne' hG1_ne)]
    calc ‖Complex.Gamma u‖ * (‖Complex.sin ((Real.pi : ℂ) * u)‖ * ‖Complex.Gamma (1 - u)‖)
        = (‖Complex.Gamma u‖ * ‖Complex.Gamma (1 - u)‖) * ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
          ring
      _ = Real.pi := by rw [hnorm, div_mul_cancel₀ _ hsin_pos.ne']
  · calc Real.pi / ‖Complex.sin ((Real.pi : ℂ) * u)‖
        ≤ Real.pi / (Real.exp (Real.pi * |t|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hlow
      _ = (2 * Real.pi) * Real.exp (-Real.pi * |t|) := by
          rw [div_div_eq_mul_div, show -Real.pi * |t| = -(Real.pi * |t|) by ring, Real.exp_neg,
            div_eq_mul_inv]
          ring

private lemma norm_Gamma_div_Gamma_shift_le (w₁ w₂ : ℂ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 2 ≤ N₀ ∧ ∀ (N : ℕ) (t : ℝ), N₀ ≤ N →
      ‖Complex.Gamma (w₁ - ((-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I))‖ /
          ‖Complex.Gamma (w₂ - ((-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I))‖ ≤
        C * Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) ^ (w₁.re - w₂.re) := by
  let M : ℝ := |w₁.re| + |w₁.im| + |w₂.re| + |w₂.im| + 4
  let N₀ : ℕ := ⌈2 * M⌉₊ + 4
  let C : ℝ :=
    Real.exp 4 * Real.exp (w₂.re - w₁.re) *
      Real.exp (|w₁.re - w₂.re| + (Real.pi / 2 + 1 / 2) * |w₁.im - w₂.im|) *
      Real.exp (3 * ‖w₁ - w₂‖) * (2 : ℝ) ^ |w₁.re - w₂.re|
  refine ⟨C, N₀, by positivity, by dsimp only [N₀]; omega, fun N t hN ↦ ?_⟩
  have hN_2M : 2 * M ≤ (N : ℝ) := by
    have h1 : 2 * M ≤ (⌈2 * M⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * M⌉₊ : ℝ) + 4 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hM4 : (4 : ℝ) ≤ M := by
    have hnn := add_nonneg (add_nonneg (abs_nonneg w₁.re) (abs_nonneg w₁.im))
      (add_nonneg (abs_nonneg w₂.re) (abs_nonneg w₂.im))
    dsimp only [M]; linarith
  let u : ℂ := (-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I
  let s₁ : ℂ := w₁ - u
  let s₂ : ℂ := w₂ - u
  let R : ℝ := Real.sqrt ((N : ℝ) ^ 2 + t ^ 2)
  have hR_geN : (N : ℝ) ≤ R :=
    calc (N : ℝ) = Real.sqrt ((N : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg N)).symm
      _ ≤ R := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  have hR_pos : 0 < R := by linarith
  have hs₁_re : s₁.re = w₁.re + (N : ℝ) + 1 / 2 := by simp [s₁, u]; ring
  have hs₂_re : s₂.re = w₂.re + (N : ℝ) + 1 / 2 := by simp [s₂, u]; ring
  have hs₁_im : s₁.im = w₁.im - t := by simp [s₁, u]
  have hs₂_im : s₂.im = w₂.im - t := by simp [s₂, u]
  have hs₁_ge1 : 1 ≤ s₁.re := by
    have := neg_abs_le w₁.re; dsimp only [M] at hN_2M
    linarith [abs_nonneg w₁.im, abs_nonneg w₂.re, abs_nonneg w₂.im]
  have hs₂_ge1 : 1 ≤ s₂.re := by
    have := neg_abs_le w₂.re; dsimp only [M] at hN_2M
    linarith [abs_nonneg w₁.re, abs_nonneg w₁.im, abs_nonneg w₂.im]
  have hnorm_cmp : ∀ w : ℂ, |w.re| + |w.im| + 1 ≤ M → R / 2 ≤ ‖w - u‖ ∧ ‖w - u‖ ≤ 3 / 2 * R := by
    intro w hw
    let rem : ℂ := ((w.re + 1 / 2 : ℝ) : ℂ) + (w.im : ℂ) * I
    let base : ℂ := ((N : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I
    have hsum : w - u = base + rem := by apply Complex.ext <;> simp [u, base, rem] <;> ring
    have hrem : ‖rem‖ ≤ M :=
      calc ‖rem‖ ≤ |w.re + 1 / 2| + |w.im| := by
            simpa [rem] using Complex.norm_le_abs_re_add_abs_im rem
        _ ≤ |w.re| + |1 / 2| + |w.im| := by linarith [abs_add_le w.re (1 / 2)]
        _ ≤ M := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have hbase : ‖base‖ = R := by dsimp only [base, R]; rw [Complex.norm_add_mul_I, neg_sq]
    refine ⟨?_, ?_⟩
    · have htr := norm_sub_norm_le base (w - u)
      have hsub : base - (w - u) = -rem := by rw [hsum]; ring
      rw [hsub, norm_neg, hbase] at htr; linarith
    · have htr := norm_add_le base rem
      rw [← hsum, hbase] at htr; linarith
  have hs₁_norm := hnorm_cmp w₁ (by dsimp only [M]; linarith [abs_nonneg w₂.re, abs_nonneg w₂.im])
  have hs₂_norm := hnorm_cmp w₂ (by dsimp only [M]; linarith [abs_nonneg w₁.re, abs_nonneg w₁.im])
  have hs₁_npos : 0 < ‖s₁‖ := by linarith [hs₁_norm.1]
  have hs₂_npos : 0 < ‖s₂‖ := by linarith [hs₂_norm.1]
  have hst₁ := (norm_Gamma_of_one_le_re_bounds hs₁_ge1).2
  have hst₂ := (norm_Gamma_of_one_le_re_bounds hs₂_ge1).1
  have harg_diff :
      -(s₁.im * s₁.arg - s₂.im * s₂.arg) ≤
        |w₁.re - w₂.re| + (Real.pi / 2 + 1 / 2) * |w₁.im - w₂.im| := by
    let mid : ℂ := (s₂.re : ℂ) + (s₁.im : ℂ) * I
    have h1 : |s₁.im * s₁.arg - s₁.im * mid.arg| ≤ |s₁.re - s₂.re| := by
      have h := abs_im_mul_arg_sub_re_of_re_pos (x₁ := s₁.re) (x₂ := s₂.re) (t := s₁.im)
        (by linarith) (by linarith)
      rwa [Complex.re_add_im s₁] at h
    have h2 : |s₁.im * mid.arg - s₂.im * s₂.arg| ≤ (Real.pi / 2 + 1 / 2) * |s₁.im - s₂.im| := by
      have h := abs_im_mul_arg_sub_im_of_re_pos (x := s₂.re) (by linarith) s₁.im s₂.im
      rwa [Complex.re_add_im s₂] at h
    rw [show s₁.re - s₂.re = w₁.re - w₂.re by linarith] at h1
    rw [show s₁.im - s₂.im = w₁.im - w₂.im by linarith] at h2
    have htri := abs_sub_le (s₁.im * s₁.arg) (s₁.im * mid.arg) (s₂.im * s₂.arg)
    linarith [neg_abs_le (s₁.im * s₁.arg - s₂.im * s₂.arg)]
  have hlog_ratio : (s₁.re - 1 / 2) * Real.log (‖s₁‖ / ‖s₂‖) ≤ 3 * ‖w₁ - w₂‖ := by
    have hlog_le : Real.log (‖s₁‖ / ‖s₂‖) ≤ ‖w₁ - w₂‖ / ‖s₂‖ :=
      calc Real.log (‖s₁‖ / ‖s₂‖) ≤ ‖s₁‖ / ‖s₂‖ - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hs₁_npos hs₂_npos)
        _ = (‖s₁‖ - ‖s₂‖) / ‖s₂‖ := by field_simp [hs₂_npos.ne']
        _ ≤ ‖s₁ - s₂‖ / ‖s₂‖ :=
            div_le_div_of_nonneg_right (norm_sub_norm_le s₁ s₂) hs₂_npos.le
        _ = ‖w₁ - w₂‖ / ‖s₂‖ := by congr 1; dsimp only [s₁, s₂]; ring_nf
    have hs₁_le_3s₂ : s₁.re - 1 / 2 ≤ 3 * ‖s₂‖ := by
      have : s₁.re ≤ ‖s₁‖ := (le_abs_self s₁.re).trans (Complex.abs_re_le_norm s₁)
      linarith [hs₁_norm.2, hs₂_norm.1]
    calc (s₁.re - 1 / 2) * Real.log (‖s₁‖ / ‖s₂‖)
        ≤ (s₁.re - 1 / 2) * (‖w₁ - w₂‖ / ‖s₂‖) :=
          mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ = ((s₁.re - 1 / 2) / ‖s₂‖) * ‖w₁ - w₂‖ := by ring
      _ ≤ 3 * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hs₂_npos).mpr hs₁_le_3s₂) (norm_nonneg _)
  have hrpow_s₂ : ‖s₂‖ ^ (w₁.re - w₂.re) ≤ (2 : ℝ) ^ |w₁.re - w₂.re| * R ^ (w₁.re - w₂.re) := by
    rcases le_total 0 (w₁.re - w₂.re) with he | he
    · rw [abs_of_nonneg he]
      calc ‖s₂‖ ^ (w₁.re - w₂.re) ≤ (2 * R) ^ (w₁.re - w₂.re) :=
            Real.rpow_le_rpow hs₂_npos.le (by linarith [hs₂_norm.2]) he
        _ = 2 ^ (w₁.re - w₂.re) * R ^ (w₁.re - w₂.re) := Real.mul_rpow zero_le_two hR_pos.le
    · rw [abs_of_nonpos he]
      calc ‖s₂‖ ^ (w₁.re - w₂.re) ≤ (R / 2) ^ (w₁.re - w₂.re) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hs₂_norm.1 he
        _ = 2 ^ (-(w₁.re - w₂.re)) * R ^ (w₁.re - w₂.re) := by
            rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hR_pos.le,
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  have hden_pos : 0 < Real.exp (-2) * Real.sqrt (2 * Real.pi) *
      Real.exp ((s₂.re - 1 / 2) * Real.log ‖s₂‖ - s₂.im * s₂.arg - s₂.re) := by positivity
  calc ‖Complex.Gamma s₁‖ / ‖Complex.Gamma s₂‖
      ≤ (Real.exp 2 * Real.sqrt (2 * Real.pi) *
            Real.exp ((s₁.re - 1 / 2) * Real.log ‖s₁‖ - s₁.im * s₁.arg - s₁.re)) /
          (Real.exp (-2) * Real.sqrt (2 * Real.pi) *
            Real.exp ((s₂.re - 1 / 2) * Real.log ‖s₂‖ - s₂.im * s₂.arg - s₂.re)) :=
        div_le_div₀ (by positivity) hst₁ hden_pos hst₂
    _ = Real.exp 4 * Real.exp (w₂.re - w₁.re) *
          Real.exp (-(s₁.im * s₁.arg - s₂.im * s₂.arg)) *
          Real.exp ((s₁.re - 1 / 2) * Real.log (‖s₁‖ / ‖s₂‖)) *
          ‖s₂‖ ^ (w₁.re - w₂.re) := by
        have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        rw [Real.rpow_def_of_pos hs₂_npos, Real.log_div hs₁_npos.ne' hs₂_npos.ne',
          mul_div_mul_comm, mul_div_mul_comm, div_self hsqrt_ne, mul_one,
          ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add, ← Real.exp_add]
        congr 1; rw [hs₁_re, hs₂_re]; ring
    _ ≤ C * R ^ (w₁.re - w₂.re) := by
        dsimp only [C]
        rw [mul_assoc (Real.exp 4 * Real.exp (w₂.re - w₁.re) * _ * _)]
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_diff)
          (by positivity)) (Real.exp_le_exp.mpr hlog_ratio) (Real.exp_pos _).le (by positivity))
          hrpow_s₂ (Real.rpow_nonneg hs₂_npos.le _) (by positivity)

private lemma inv_norm_Gamma_shift_le (w : ℂ) :
    ∃ (C B : ℝ) (N₀ : ℕ), 0 < C ∧ 0 ≤ B ∧ 2 ≤ N₀ ∧ ∀ (N : ℕ) (t : ℝ), N₀ ≤ N →
      (‖Complex.Gamma (w - ((-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I))‖)⁻¹ ≤
        C * ((N : ℝ) + 2) ^ B * (|t| + 2) ^ B * Real.exp (Real.pi * |t| / 2) := by
  let M : ℝ := |w.re| + |w.im| + 4
  let B : ℝ := |w.re| + 2
  let N₀ : ℕ := ⌈2 * M + 2 * Real.exp 2⌉₊ + 4
  let C : ℝ :=
    Real.exp 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 + |w.re|) *
      Real.exp (Real.pi * |w.im| / 2) * (M + 2) ^ B
  refine ⟨C, B, N₀, by positivity, by positivity, by dsimp only [N₀]; omega, fun N t hN ↦ ?_⟩
  have hN_big : 2 * M + 2 * Real.exp 2 ≤ (N : ℝ) := by
    have h1 : 2 * M + 2 * Real.exp 2 ≤ (⌈2 * M + 2 * Real.exp 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * M + 2 * Real.exp 2⌉₊ : ℝ) + 4 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let u : ℂ := (-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I
  let s : ℂ := w - u
  have hs_re : s.re = w.re + (N : ℝ) + 1 / 2 := by simp [s, u]; ring
  have hs_im : s.im = w.im - t := by simp [s, u]
  have hs_ge1 : 1 ≤ s.re := by
    have := neg_abs_le w.re; dsimp only [M] at hN_big
    linarith [abs_nonneg w.im, Real.exp_pos 2]
  have hnorm_ge_exp2 : Real.exp 2 ≤ ‖s‖ :=
    (show Real.exp 2 ≤ s.re by
      have := neg_abs_le w.re; dsimp only [M] at hN_big; linarith [abs_nonneg w.im]).trans
      ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
  have hnorm_pos : 0 < ‖s‖ := lt_of_lt_of_le (Real.exp_pos 2) hnorm_ge_exp2
  have hlog_ge2 : 2 ≤ Real.log ‖s‖ := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hnorm_ge_exp2
  have hnorm_le : ‖s‖ ≤ (M + 2) * ((N : ℝ) + 2) * (|t| + 2) := by
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h2 : |s.re| ≤ (N : ℝ) + M := by
      rw [hs_re, abs_of_pos (by linarith)]
      dsimp only [M]; linarith [le_abs_self w.re, abs_nonneg w.im]
    have h3 : |s.im| ≤ |t| + M := by
      rw [hs_im]; dsimp only [M]; linarith [abs_sub w.im t, abs_nonneg w.re]
    have hM0 : 0 ≤ M := by dsimp only [M]; positivity
    have hprod1 : (N : ℝ) + |t| + 2 ≤ ((N : ℝ) + 2) * (|t| + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N, abs_nonneg t]
    have hprod2 : (2 : ℝ) ≤ ((N : ℝ) + 2) * (|t| + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N, abs_nonneg t]
    have hprod3 : (N : ℝ) + |t| + 2 * M ≤ (M + 2) * (((N : ℝ) + 2) * (|t| + 2)) := by nlinarith
    linarith
  have hst := (norm_Gamma_of_one_le_re_bounds hs_ge1).1
  have hlow_pos : 0 < Real.exp (-2) * Real.sqrt (2 * Real.pi) *
      Real.exp ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re) := by positivity
  have hexp_bound :
      Real.exp (-(s.re - 1 / 2) * Real.log ‖s‖ + s.im * s.arg + s.re) ≤
        Real.exp (1 + |w.re|) * Real.exp (Real.pi * |w.im| / 2) *
          ‖s‖ ^ B * Real.exp (Real.pi * |t| / 2) := by
    rw [Real.rpow_def_of_pos hnorm_pos, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hN_term : -(N : ℝ) * Real.log ‖s‖ + (N : ℝ) ≤ 0 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hB_term : -(w.re * Real.log ‖s‖) ≤ B * Real.log ‖s‖ := by
      have : -w.re ≤ B := by dsimp only [B]; linarith [neg_abs_le w.re]
      nlinarith
    have harg_le := abs_arg_le_pi_div_two_of_re_pos (s := s) (by linarith)
    have him_term : s.im * s.arg ≤ Real.pi * |w.im| / 2 + Real.pi * |t| / 2 := by
      have h1 : s.im * s.arg ≤ |s.im| * (Real.pi / 2) :=
        (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left harg_le (abs_nonneg _))
      rw [hs_im] at h1 ⊢
      nlinarith [abs_sub w.im t, Real.pi_pos]
    have hre_split : -(s.re - 1 / 2) * Real.log ‖s‖ + s.re =
        (-(N : ℝ) * Real.log ‖s‖ + (N : ℝ)) + (-(w.re * Real.log ‖s‖)) + (w.re + 1 / 2) := by
      rw [hs_re]; ring
    linarith [le_abs_self w.re]
  have hrpow_norm : ‖s‖ ^ B ≤ (M + 2) ^ B * ((N : ℝ) + 2) ^ B * (|t| + 2) ^ B :=
    (Real.rpow_le_rpow hnorm_pos.le hnorm_le (by positivity)).trans (by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)])
  calc (‖Complex.Gamma s‖)⁻¹
      ≤ (Real.exp (-2) * Real.sqrt (2 * Real.pi) *
            Real.exp ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re))⁻¹ :=
        inv_anti₀ hlow_pos hst
    _ = Real.exp 2 * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(s.re - 1 / 2) * Real.log ‖s‖ + s.im * s.arg + s.re) := by
        rw [mul_inv, mul_inv, Real.exp_neg, inv_inv, ← Real.exp_neg]; congr 2; ring
    _ ≤ Real.exp 2 * (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (1 + |w.re|) * Real.exp (Real.pi * |w.im| / 2) *
            ((M + 2) ^ B * ((N : ℝ) + 2) ^ B * (|t| + 2) ^ B) *
            Real.exp (Real.pi * |t| / 2)) :=
        mul_le_mul_of_nonneg_left (hexp_bound.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow_norm (by positivity)) (Real.exp_pos _).le))
          (by positivity)
    _ = C * ((N : ℝ) + 2) ^ B * (|t| + 2) ^ B * Real.exp (Real.pi * |t| / 2) := by
        dsimp only [C]; ring

end LargeContourStirling

/-! ### 2. Integrability, summability, and left-contour estimates for ${}_p F_q$ -/

namespace Hypergeometric

private lemma rpow_add_two_mul_exp_neg_le {E η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (x + 2) ^ E * Real.exp (-η * x) ≤ C * Real.exp (-(η / 2) * x) := by
  let k : ℕ := ⌈E⌉₊
  let C : ℝ := (k.factorial : ℝ) * (2 / η) ^ k * Real.exp η
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have h1 : (x + 2) ^ E ≤ (x + 2) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil E)
  have h2 : (x + 2) ^ k ≤ (k.factorial : ℝ) * (2 / η) ^ k * Real.exp ((η / 2) * (x + 2)) := by
    have hpow := Real.pow_div_factorial_le_exp ((η / 2) * (x + 2)) (by positivity) k
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_pow] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / η) k)
    have hcancel : (2 / η) ^ k * ((η / 2) ^ k * (x + 2) ^ k) = (x + 2) ^ k := by
      rw [← mul_assoc, ← mul_pow, show (2 / η) * (η / 2) = 1 by field_simp [hη.ne'], one_pow,
        one_mul]
    rw [hcancel] at hmul; linarith
  calc (x + 2) ^ E * Real.exp (-η * x)
      ≤ ((k.factorial : ℝ) * (2 / η) ^ k * Real.exp ((η / 2) * (x + 2))) * Real.exp (-η * x) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = C * Real.exp (-(η / 2) * x) := by
        dsimp only [C]
        rw [mul_assoc ((k.factorial : ℝ) * (2 / η) ^ k), ← Real.exp_add,
          mul_assoc ((k.factorial : ℝ) * (2 / η) ^ k), ← Real.exp_add]
        congr 2; ring

private lemma integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ Real.exp (-α * |t|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hα 0).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos ht]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioi
    rw [abs_of_pos ht]

private lemma integrable_one_add_abs_rpow {E : ℝ} (hE : E < -1) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ E) volume := by
  have hpos : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ E) (Ioi (0 : ℝ)) volume := by
    have hshift : IntegrableOn (fun t : ℝ ↦ (t + 1) ^ E) (Ioi (0 : ℝ)) volume := by
      have hpre : (fun t : ℝ ↦ t + 1) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by ext t; simp
      rw [← hpre]
      exact ((measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding).mpr
        (integrableOn_Ioi_rpow_of_lt hE zero_lt_one)
    refine hshift.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos ht, add_comm]
  have hneg : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ E) (Iio (0 : ℝ)) volume := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext t; simp
    have h1 : IntegrableOn (fun t : ℝ ↦ (1 + |-t|) ^ E) (Iio (0 : ℝ)) volume := by
      rw [← hpre]
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos
    refine h1.congr_fun (fun t _ ↦ by simp) measurableSet_Iio
  have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
    have hdiff : (univ : Set ℝ) \ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = {(0 : ℝ)} := by ext t; simp
    rw [ae_eq_set]
    exact ⟨by simp, by rw [hdiff, measure_singleton]⟩
  exact integrableOn_univ.mp ((hneg.union hpos).congr_set_ae hae.symm)

private lemma integrable_of_continuous_and_tail {f : ℝ → ℂ} {g : ℝ → ℝ} {T : ℝ}
    (hf : Continuous f) (hg : Integrable g volume) (hg_pos : ∀ t : ℝ, 0 < g t)
    (hg_anti : ∀ t : ℝ, |t| ≤ T → g T ≤ g t)
    (htail : ∀ t : ℝ, T ≤ |t| → ‖f t‖ ≤ g t) (hT : 0 ≤ T) :
    Integrable f volume := by
  obtain ⟨t_max, _, ht_max⟩ := (isCompact_Icc (a := -T) (b := T)).exists_isMaxOn
    ⟨0, ⟨by linarith, by linarith⟩⟩ hf.norm.continuousOn
  let M : ℝ := max 1 (‖f t_max‖ / g T)
  refine (hg.const_mul M).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rcases le_or_gt T |t| with hge | hlt
  · exact (htail t hge).trans (by
      calc g t = 1 * g t := (one_mul _).symm
        _ ≤ M * g t := mul_le_mul_of_nonneg_right (le_max_left _ _) (hg_pos t).le)
  · have h1 : ‖f t‖ ≤ ‖f t_max‖ := ht_max (abs_le.mp hlt.le)
    have h2 : ‖f t_max‖ ≤ (‖f t_max‖ / g T) * g t := by
      calc ‖f t_max‖ = (‖f t_max‖ / g T) * g T := (div_mul_cancel₀ _ (hg_pos T).ne').symm
        _ ≤ (‖f t_max‖ / g T) * g t :=
            mul_le_mul_of_nonneg_left (hg_anti t hlt.le) (div_nonneg (norm_nonneg _) (hg_pos T).le)
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg_pos t).le)

private lemma norm_exp_neg_mul_log_vertical {w : ℂ} (hw : w ≠ 0) (σ t : ℝ) :
    ‖Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * Complex.log w)‖ =
      ‖w‖ ^ (-σ) * Real.exp (t * w.arg) := by
  have hn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [Complex.norm_exp]
  have hre : (-((σ : ℂ) + (t : ℂ) * I) * Complex.log w).re = -σ * Real.log ‖w‖ + t * w.arg := by
    simp only [mul_re, neg_re, add_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, neg_im, add_im, mul_im, zero_add, Complex.log_re, Complex.log_im]
    ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log ‖w‖) (-σ)]

private lemma norm_rpow_neg_le_max_of_mem_Icc {w : ℂ} (hw : w ≠ 0) {a b σ : ℝ}
    (hσ : σ ∈ Icc a b) : ‖w‖ ^ (-σ) ≤ max (‖w‖ ^ (-a)) (‖w‖ ^ (-b)) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rcases le_or_gt 1 ‖w‖ with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hσ.1)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hwn h1.le (neg_le_neg hσ.2)).trans (le_max_right _ _)

private lemma ascPochhammer_eval_one_eq_factorial (k : ℕ) :
    (ascPochhammer ℂ k).eval (1 : ℂ) = (k.factorial : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma complex_gamma_add_nat_eq_mul_ascPochhammer' {w : ℂ} (k : ℕ)
    (hw : ∀ n < k, w + (n : ℂ) ≠ 0) :
    Complex.Gamma (w + k) = Complex.Gamma w * (ascPochhammer ℂ k).eval w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w + (k : ℂ) ≠ 0 := hw k (Nat.lt_succ_self k)
    have hadd : w + ((k + 1 : ℕ) : ℂ) = (w + k) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one (w + k) hwk, ih (fun n hn ↦ hw n (Nat.lt_succ_of_lt hn)),
      ascPochhammer_succ_eval]
    ring

private lemma summable_generalizedCoeff {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j + (m : ℂ) ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (generalizedCoeff a b z) := by
  let A : Multiset ℂ := Multiset.ofList (List.ofFn a)
  let B : Multiset ℂ := Multiset.ofList (List.ofFn b)
  have hA : A.card = p := by simp [A]
  have hB : B.card = q := by simp [B]
  have hrad : (1 : ENNReal) ≤ (Complex.regularizedHGFunSeries A B).radius := by
    rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
    · exact Complex.radius_regularizedHGFunSeries_ge_one (by rw [hA, hB])
    · rw [Complex.radius_regularizedHGFunSeries_eq_top (by rw [hA, hB]; omega)]; exact le_top
  have hmem : z ∈ Metric.eball (0 : ℂ) (Complex.regularizedHGFunSeries A B).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact lt_of_lt_of_le (by exact_mod_cast (show (‖z‖₊ : ℝ) < 1 from hz)) hrad
  have hsum_reg : Summable (fun k : ℕ ↦ z ^ k * Complex.regularizedHGFunCoeff A B k) := by
    refine ((Complex.regularizedHGFunSeries A B).summable hmem).congr fun k ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, Complex.regularizedHGFunSeries_coeff,
      smul_eq_mul]
  refine (hsum_reg.mul_left (∏ j : Fin q, Complex.Gamma (b j))).congr fun k ↦ ?_
  have hcoeff := gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b z k hb
  dsimp only [A, B] at hcoeff ⊢; linear_combination hcoeff

private lemma meijerGKernel_one_p_residue_eq_generalizedCoeff {p q : ℕ}
    (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i : Fin p, 0 < (a i).re)
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j + (m : ℂ) ≠ 0)
    {z : ℂ} (hnegz_ne : -z ≠ 0) (k : ℕ) :
    Complex.exp (-(-(k : ℂ)) * Complex.log (-z)) *
        (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          ((∏ i : Fin p, Complex.Gamma (a i - (-(k : ℂ)))) /
            (∏ j : Fin q, Complex.Gamma (b j - (-(k : ℂ)))))) =
      ((∏ i : Fin p, Complex.Gamma (a i)) / (∏ j : Fin q, Complex.Gamma (b j))) *
        generalizedCoeff a b z k := by
  have hexp : Complex.exp (-(-(k : ℂ)) * Complex.log (-z)) = (-1 : ℂ) ^ k * z ^ k := by
    rw [neg_neg, exp_natCast_mul, Complex.exp_log hnegz_ne, neg_eq_neg_one_mul, mul_pow]
  have hnum : (∏ i : Fin p, Complex.Gamma (a i - (-(k : ℂ)))) =
      (∏ i : Fin p, Complex.Gamma (a i)) * (∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sub_neg_eq_add]
    exact complex_gamma_add_nat_eq_mul_ascPochhammer' k fun n _ h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, natCast_re, zero_re] at hre
      linarith [ha i, Nat.cast_nonneg (α := ℝ) n]
  have hden : (∏ j : Fin q, Complex.Gamma (b j - (-(k : ℂ)))) =
      (∏ j : Fin q, Complex.Gamma (b j)) * (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [sub_neg_eq_add]
    exact complex_gamma_add_nat_eq_mul_ascPochhammer' k fun n _ ↦ hb j n
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [hexp, hnum, hden, generalizedCoeff_def, div_mul_div_comm, div_mul_div_comm]
  calc ((-1 : ℂ) ^ k * z ^ k) * (((-1 : ℂ) ^ k * ((∏ i : Fin p, Complex.Gamma (a i)) *
          ∏ i : Fin p, (ascPochhammer ℂ k).eval (a i))) /
        ((k.factorial : ℂ) * ((∏ j : Fin q, Complex.Gamma (b j)) *
          ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j))))
      = (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
          ((∏ i : Fin p, Complex.Gamma (a i)) *
            ((∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) * z ^ k))) /
        ((∏ j : Fin q, Complex.Gamma (b j)) *
          ((k.factorial : ℂ) * ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j))) := by
        rw [← mul_div_assoc]; congr 1 <;> ring
    _ = ((∏ i : Fin p, Complex.Gamma (a i)) *
          ((∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) * z ^ k)) /
        ((∏ j : Fin q, Complex.Gamma (b j)) *
          ((k.factorial : ℂ) * ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j))) := by
        rw [hsign, one_mul]

private lemma norm_meijerGKernel_one_p_left_master {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ) :
    ∃ (C B : ℝ) (N₀ : ℕ), 0 < C ∧ 0 ≤ B ∧ (p = q + 1 → B = 0) ∧ 2 ≤ N₀ ∧
      ∀ (N : ℕ) (t : ℝ), N₀ ≤ N →
        ‖Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j))
            ((-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I)‖ ≤
          C * Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) ^
              (∑ i : Fin p, ((a i).re -
                ((Fin.cons 1 b : Fin (q + 1) → ℂ) ⟨i.val, lt_of_lt_of_le i.isLt hpq⟩).re)) *
            ((N : ℝ) + 2) ^ B * (|t| + 2) ^ B *
            Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|) := by
  let b' : Fin (q + 1) → ℂ := Fin.cons 1 b
  let d : ℕ := q + 1 - p
  have hp_idx : ∀ i : Fin p, i.val < q + 1 := fun i ↦ lt_of_lt_of_le i.isLt hpq
  have hd_idx : ∀ k : Fin d, p + k.val < q + 1 := fun k ↦ by
    have := k.isLt; dsimp only [d] at this; omega
  choose C_r N_r hC_r _ h_ratio using
    fun i : Fin p ↦ norm_Gamma_div_Gamma_shift_le (a i) (b' ⟨i.val, hp_idx i⟩)
  choose C_d B_d N_d hC_d hB_d _ h_extra using
    fun k : Fin d ↦ inv_norm_Gamma_shift_le (b' ⟨p + k.val, hd_idx k⟩)
  let N₀ : ℕ := 2 + (∑ i : Fin p, N_r i) + (∑ k : Fin d, N_d k)
  let E_r : ℝ := ∑ i : Fin p, ((a i).re - (b' ⟨i.val, hp_idx i⟩).re)
  let B : ℝ := ∑ k : Fin d, B_d k
  let C : ℝ := (2 * Real.pi) * (∏ i : Fin p, C_r i) * (∏ k : Fin d, C_d k)
  have hCr_pos : 0 < ∏ i : Fin p, C_r i := Finset.prod_pos fun i _ ↦ hC_r i
  have hCd_pos : 0 < ∏ k : Fin d, C_d k := Finset.prod_pos fun k _ ↦ hC_d k
  refine ⟨C, B, N₀, mul_pos (mul_pos (by positivity) hCr_pos) hCd_pos,
    Finset.sum_nonneg fun k _ ↦ hB_d k,
    fun hEq ↦ Finset.sum_eq_zero fun k _ ↦ absurd k.isLt (by dsimp only [d]; omega),
    by dsimp only [N₀]; omega, fun N t hN ↦ ?_⟩
  let u : ℂ := (-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I
  let R : ℝ := Real.sqrt ((N : ℝ) ^ 2 + t ^ 2)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by dsimp only [N₀] at hN; omega)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])
  obtain ⟨hGamma_u, hsin_bd⟩ := norm_Gamma_neg_nat_sub_half_add_mul_I_eq N t
  have hden_split :
      ‖Complex.Gamma (1 - u)‖ * (∏ j : Fin q, ‖Complex.Gamma (b j - u)‖) =
        (∏ i : Fin p, ‖Complex.Gamma (b' ⟨i.val, hp_idx i⟩ - u)‖) *
          (∏ k : Fin d, ‖Complex.Gamma (b' ⟨p + k.val, hd_idx k⟩ - u)‖) := by
    have hcons : ‖Complex.Gamma (1 - u)‖ * (∏ j : Fin q, ‖Complex.Gamma (b j - u)‖) =
        ∏ j : Fin (q + 1), ‖Complex.Gamma (b' j - u)‖ := by
      rw [Fin.prod_univ_succ]; simp [b']
    rw [hcons, ← Equiv.prod_comp (finCongr (show p + d = q + 1 by dsimp only [d]; omega))
      (fun j : Fin (q + 1) ↦ ‖Complex.Gamma (b' j - u)‖), Fin.prod_univ_add]
    rfl
  have hK_eq :
      ‖Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)) u‖ =
        (Real.pi / ‖Complex.sin ((Real.pi : ℂ) * u)‖) *
          (∏ i : Fin p, ‖Complex.Gamma (a i - u)‖ /
            ‖Complex.Gamma (b' ⟨i.val, hp_idx i⟩ - u)‖) *
          (∏ k : Fin d, (‖Complex.Gamma (b' ⟨p + k.val, hd_idx k⟩ - u)‖)⁻¹) := by
    rw [Complex.meijerGKernel_one_p_eq, norm_mul, norm_div, norm_prod, norm_prod, hGamma_u,
      Finset.prod_div_distrib, Finset.prod_inv_distrib]
    calc (Real.pi / (‖Complex.sin ((Real.pi : ℂ) * u)‖ * ‖Complex.Gamma (1 - u)‖)) *
            ((∏ i : Fin p, ‖Complex.Gamma (a i - u)‖) / ∏ j : Fin q, ‖Complex.Gamma (b j - u)‖)
        = (Real.pi / ‖Complex.sin ((Real.pi : ℂ) * u)‖) *
            ((∏ i : Fin p, ‖Complex.Gamma (a i - u)‖) /
              (‖Complex.Gamma (1 - u)‖ * ∏ j : Fin q, ‖Complex.Gamma (b j - u)‖)) := by ring
      _ = _ := by rw [hden_split]; ring
  have hprod_r :
      (∏ i : Fin p, ‖Complex.Gamma (a i - u)‖ /
          ‖Complex.Gamma (b' ⟨i.val, hp_idx i⟩ - u)‖) ≤ (∏ i : Fin p, C_r i) * R ^ E_r := by
    have hi_le : ∀ i : Fin p, N_r i ≤ N := fun i ↦ by
      have := Finset.single_le_sum (f := N_r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [N₀] at hN; omega
    calc _ ≤ ∏ i : Fin p, (C_r i * R ^ ((a i).re - (b' ⟨i.val, hp_idx i⟩).re)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
            fun i _ ↦ h_ratio i N t (hi_le i)
      _ = _ := by rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hR_pos]
  have hprod_d :
      (∏ k : Fin d, (‖Complex.Gamma (b' ⟨p + k.val, hd_idx k⟩ - u)‖)⁻¹) ≤
        (∏ k : Fin d, C_d k) * ((N : ℝ) + 2) ^ B * (|t| + 2) ^ B *
          Real.exp ((d : ℝ) * (Real.pi * |t| / 2)) := by
    have hk_le : ∀ k : Fin d, N_d k ≤ N := fun k ↦ by
      have := Finset.single_le_sum (f := N_d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      dsimp only [N₀] at hN; omega
    calc _ ≤ ∏ k : Fin d, (C_d k * ((N : ℝ) + 2) ^ B_d k * (|t| + 2) ^ B_d k *
            Real.exp (Real.pi * |t| / 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
            fun k _ ↦ h_extra k N t (hk_le k)
      _ = _ := by
          simp only [Finset.prod_mul_distrib,
            ← Real.rpow_sum_of_pos (by linarith : (0 : ℝ) < (N : ℝ) + 2),
            ← Real.rpow_sum_of_pos (by linarith [abs_nonneg t] : (0 : ℝ) < |t| + 2),
            Finset.prod_const, Finset.card_fin, ← Real.exp_natCast_mul, B]
  have hexp_comb :
      Real.exp (-Real.pi * |t|) * Real.exp ((d : ℝ) * (Real.pi * |t| / 2)) =
        Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|) := by
    rw [← Real.exp_add]; congr 1
    rw [show (d : ℝ) = (q : ℝ) + 1 - (p : ℝ) by
      dsimp only [d]; rw [Nat.cast_sub hpq]; push_cast; ring]
    ring
  rw [hK_eq]
  have hmid_nn : 0 ≤ (2 * Real.pi * Real.exp (-Real.pi * |t|)) * ((∏ i : Fin p, C_r i) * R ^ E_r) :=
    mul_nonneg (by positivity) (mul_nonneg hCr_pos.le (Real.rpow_nonneg hR_pos.le _))
  calc _ ≤ ((2 * Real.pi) * Real.exp (-Real.pi * |t|)) * ((∏ i : Fin p, C_r i) * R ^ E_r) *
          ((∏ k : Fin d, C_d k) * ((N : ℝ) + 2) ^ B * (|t| + 2) ^ B *
            Real.exp ((d : ℝ) * (Real.pi * |t| / 2))) :=
        mul_le_mul (mul_le_mul hsin_bd hprod_r
          (Finset.prod_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
          (by positivity)) hprod_d (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
          hmid_nn
    _ = C * R ^ E_r * ((N : ℝ) + 2) ^ B * (|t| + 2) ^ B *
          (Real.exp (-Real.pi * |t|) * Real.exp ((d : ℝ) * (Real.pi * |t| / 2))) := by
        dsimp only [C]; ring
    _ = _ := by rw [hexp_comb]

private lemma norm_meijerGKernel_one_p_left_bound {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ) :
    ∃ (C B : ℝ) (N₀ : ℕ), 0 < C ∧ 0 ≤ B ∧ 2 ≤ N₀ ∧ ∀ (N : ℕ) (t : ℝ), N₀ ≤ N →
      ‖Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j))
          ((-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I)‖ ≤
        C * ((N : ℝ) + 2) ^ B * (|t| + 2) ^ B *
          Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|) := by
  obtain ⟨C, B_d, N₀, hC, hB_d, _, hN₀, hmaster⟩ := norm_meijerGKernel_one_p_left_master hpq a b
  let E_r : ℝ := ∑ i : Fin p, ((a i).re -
    ((Fin.cons 1 b : Fin (q + 1) → ℂ) ⟨i.val, lt_of_lt_of_le i.isLt hpq⟩).re)
  refine ⟨C, max 0 E_r + B_d, N₀, hC, add_nonneg (le_max_left 0 E_r) hB_d, hN₀, fun N t hN ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hR_ge1 : 1 ≤ Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  have hR_le : Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) ≤ ((N : ℝ) + 2) * (|t| + 2) := by
    have h1 : (N : ℝ) + |t| ≤ ((N : ℝ) + 2) * (|t| + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N, abs_nonneg t]
    have h2 : (N : ℝ) ^ 2 + t ^ 2 ≤ ((N : ℝ) + |t|) ^ 2 := by
      nlinarith [sq_abs t, Nat.cast_nonneg (α := ℝ) N, abs_nonneg t]
    exact (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_sq (by positivity)]; exact h1)
  have hR_E : Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) ^ E_r ≤
      ((N : ℝ) + 2) ^ max 0 E_r * (|t| + 2) ^ max 0 E_r :=
    ((Real.rpow_le_rpow_of_exponent_le hR_ge1 (le_max_right 0 E_r)).trans
      (Real.rpow_le_rpow (by linarith) hR_le (le_max_left 0 E_r))).trans_eq
      (Real.mul_rpow (by positivity) (by positivity))
  refine (hmaster N t hN).trans ?_
  calc C * Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) ^ E_r * ((N : ℝ) + 2) ^ B_d * (|t| + 2) ^ B_d *
          Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|)
      ≤ C * (((N : ℝ) + 2) ^ max 0 E_r * (|t| + 2) ^ max 0 E_r) * ((N : ℝ) + 2) ^ B_d *
          (|t| + 2) ^ B_d * Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR_E hC.le) (by positivity)) (by positivity))
          (Real.exp_pos _).le
    _ = C * (((N : ℝ) + 2) ^ max 0 E_r * ((N : ℝ) + 2) ^ B_d) *
          ((|t| + 2) ^ max 0 E_r * (|t| + 2) ^ B_d) *
          Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|) := by ring
    _ = _ := by rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith [abs_nonneg t])]

private lemma norm_meijerGKernel_one_succ_left_bound {q : ℕ}
    (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 2 ≤ N₀ ∧ ∀ (N : ℕ) (t : ℝ), N₀ ≤ N →
      ‖Complex.meijerGKernel 1 (q + 1) (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j))
          ((-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * I)‖ ≤
        C * Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) ^
            ((∑ i : Fin (q + 1), (a i).re) - (∑ j : Fin q, (b j).re) - 1) *
          Real.exp (-Real.pi * |t|) := by
  obtain ⟨C, B, N₀, hC, _, hB0, hN₀, hmaster⟩ := norm_meijerGKernel_one_p_left_master le_rfl a b
  have hB : B = 0 := hB0 rfl
  refine ⟨C, N₀, hC, hN₀, fun N t hN ↦ ?_⟩
  have hE : (∑ i : Fin (q + 1), ((a i).re -
      ((Fin.cons 1 b : Fin (q + 1) → ℂ) ⟨i.val, i.isLt⟩).re)) =
      (∑ i : Fin (q + 1), (a i).re) - (∑ j : Fin q, (b j).re) - 1 := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succ (f := fun i : Fin (q + 1) ↦
      ((Fin.cons 1 b : Fin (q + 1) → ℂ) i).re)]
    simp only [Fin.cons_zero, Fin.cons_succ, one_re]; ring
  have hrate : -Real.pi / 2 * (1 + ((q + 1 : ℕ) : ℝ) - (q : ℝ)) * |t| = -Real.pi * |t| := by
    push_cast; ring
  have hm := hmaster N t hN
  rw [hB, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one, hE, hrate] at hm
  exact hm

private lemma differentiableAt_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {u : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) u) :
    DifferentiableAt ℂ (fun v ↦ ∏ i ∈ s, f i v) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert i s hi ih =>
    have h1 : (fun v ↦ ∏ j ∈ insert i s, f j v) = fun v ↦ f i v * ∏ j ∈ s, f j v := by
      ext v; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiableAt_G_reg {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) {u : ℂ}
    (hu : ∀ i : Fin p, u.re < (a i).re) :
    DifferentiableAt ℂ
      (fun v : ℂ ↦ (∏ i : Fin p, Complex.Gamma (a i - v)) / (∏ j : Fin q, Complex.Gamma (b j - v)))
      u := by
  have heq : (fun v : ℂ ↦
        (∏ i : Fin p, Complex.Gamma (a i - v)) / (∏ j : Fin q, Complex.Gamma (b j - v))) =
      fun v : ℂ ↦ (∏ i : Fin p, Complex.Gamma (a i - v)) *
        (∏ j : Fin q, (Complex.Gamma (b j - v))⁻¹) := by
    ext v; rw [div_eq_mul_inv, Finset.prod_inv_distrib]
  rw [heq]
  refine (differentiableAt_finset_prod fun i _ ↦ ?_).mul (differentiableAt_finset_prod fun j _ ↦ ?_)
  · refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp u
      ((differentiableAt_const (a i)).sub differentiableAt_id)
    have hre := congrArg Complex.re hm
    simp only [sub_re, neg_re, natCast_re] at hre
    linarith [hu i, Nat.cast_nonneg (α := ℝ) m]
  · exact Complex.differentiable_one_div_Gamma.differentiableAt.comp u
      ((differentiableAt_const (b j)).sub differentiableAt_id)

private lemma continuous_meijerGKernel_one_p_line {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i : Fin p, 0 < (a i).re) {c : ℝ} (hc0 : 0 < c) (hca : ∀ i : Fin p, c < (a i).re)
    (N : ℕ) {σ : ℝ} (hσ : σ = -(N : ℝ) - 1 / 2 ∨ σ = c) (w : ℂ) :
    Continuous (fun t : ℝ ↦
      Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * Complex.log w) *
        Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j))
          ((σ : ℂ) + (t : ℂ) * I)) := by
  refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.mpr fun t ↦ ?_)
  have hK : Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)) =
      fun v ↦ Complex.Gamma v *
        ((∏ i : Fin p, Complex.Gamma (a i - v)) / (∏ j : Fin q, Complex.Gamma (b j - v))) :=
    funext (Complex.meijerGKernel_one_p_eq a b)
  rw [hK]
  have hσ_a : ∀ i : Fin p, σ < (a i).re := fun i ↦
    hσ.elim (fun h ↦ by rw [h]; linarith [ha i, Nat.cast_nonneg (α := ℝ) N])
      (fun h ↦ by rw [h]; exact hca i)
  have hdiff : DifferentiableAt ℂ
      (fun v ↦ Complex.Gamma v *
        ((∏ i : Fin p, Complex.Gamma (a i - v)) / (∏ j : Fin q, Complex.Gamma (b j - v))))
      ((σ : ℂ) + (t : ℂ) * I) := by
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).mul
      (differentiableAt_G_reg a b fun i ↦ by simpa using hσ_a i)
    have hre := congrArg Complex.re hm
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, neg_re, natCast_re] at hre
    rcases hσ with rfl | rfl
    · have hm_lt : m < N + 1 := by exact_mod_cast (show (m : ℝ) < (N : ℝ) + 1 by linarith)
      have hN_lt : N < m := by exact_mod_cast (show (N : ℝ) < (m : ℝ) by linarith)
      omega
    · linarith [Nat.cast_nonneg (α := ℝ) m]
  have hline : ContinuousAt (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) t := by fun_prop
  exact ContinuousAt.comp
    (g := fun v ↦ Complex.Gamma v *
      ((∏ i : Fin p, Complex.Gamma (a i - v)) / (∏ j : Fin q, Complex.Gamma (b j - v))))
    (f := fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I)
    hdiff.continuousAt hline

private lemma norm_holomorphicMellinInv_le_const_mul_integral {φ : ℂ → ℂ} {c : ℝ} {w : ℂ}
    {M : ℝ} {g : ℝ → ℝ} (hg : Integrable g volume)
    (hpt : ∀ t : ℝ, ‖Complex.exp (-((c : ℂ) + (t : ℂ) * I) * Complex.log w) *
      φ ((c : ℂ) + (t : ℂ) * I)‖ ≤ M * g t) :
    ‖MeasureTheory.holomorphicMellinInv c φ w‖ ≤ (2 * Real.pi)⁻¹ * (M * ∫ t : ℝ, g t) := by
  rw [MeasureTheory.holomorphicMellinInv_apply, norm_smul, norm_inv, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ t : ℝ, Complex.exp (-((c : ℂ) + (t : ℂ) * I) * Complex.log w) •
            φ ((c : ℂ) + (t : ℂ) * I)‖
      ≤ ∫ t : ℝ, ‖Complex.exp (-((c : ℂ) + (t : ℂ) * I) * Complex.log w) *
            φ ((c : ℂ) + (t : ℂ) * I)‖ := by
        simpa only [smul_eq_mul] using norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, M * g t :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hg.const_mul M) (Filter.Eventually.of_forall hpt)
    _ = M * ∫ t : ℝ, g t := integral_const_mul M g

private lemma generalized_eq_holomorphicMellinInv_of_contour_data {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i : Fin p, 0 < (a i).re)
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j + (m : ℂ) ≠ 0)
    {c : ℝ} (hc0 : 0 < c) (hca : ∀ i : Fin p, c < (a i).re)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_pos : ∀ t : ℝ, 0 < g t)
    (hg_abs : ∀ t : ℝ, g |t| = g t)
    (hg_anti : ∀ t T : ℝ, 0 < T → |t| ≤ T → g T ≤ g t)
    (hg_zero : Tendsto g atTop (𝓝 0))
    (hstrip : ∀ N : ℕ, ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧
      ∀ σ ∈ Icc (-(N : ℝ) - 1 / 2) c, ∀ t : ℝ, T ≤ |t| →
        ‖Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * Complex.log (-z)) *
          Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j))
            ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * g t)
    (hrem : Tendsto (fun N : ℕ ↦
      MeasureTheory.holomorphicMellinInv (-(N : ℝ) - 1 / 2)
        (Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)))
        (-z)) atTop (𝓝 0)) :
    generalized a b z =
      ((∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin p, Complex.Gamma (a i))) *
        MeasureTheory.holomorphicMellinInv c
          (Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)))
          (-z) := by
  have hnegz_ne : -z ≠ 0 := neg_ne_zero.mpr hz0
  let K : ℂ → ℂ := Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j))
  let G_reg : ℂ → ℂ := fun u ↦
    (∏ i : Fin p, Complex.Gamma (a i - u)) / (∏ j : Fin q, Complex.Gamma (b j - u))
  have hres : ∀ k : ℕ, ∃ L : ℂ, Tendsto
      (fun u ↦ K u - (((-1 : ℂ) ^ k / (k.factorial : ℂ)) * G_reg (-(k : ℂ))) *
        (u - (-(k : ℂ)))⁻¹)
      (𝓝[≠] (-(k : ℂ))) (𝓝 L) := by
    intro k
    obtain ⟨L₀, hL₀⟩ := Complex.tendsto_gamma_sub_residue_neg_nat k
    rw [show K = fun u ↦ Complex.Gamma u * G_reg u from funext (Complex.meijerGKernel_one_p_eq a b)]
    exact Complex.tendsto_mul_holomorphic_sub_residue hL₀ (differentiableAt_G_reg a b fun i ↦ by
      simp only [neg_re, natCast_re]; linarith [ha i, Nat.cast_nonneg (α := ℝ) k])
  choose L_res hres using hres
  have hpartial : ∀ N : ℕ,
      MeasureTheory.holomorphicMellinInv c K (-z) -
        MeasureTheory.holomorphicMellinInv (-(N : ℝ) - 1 / 2) K (-z) =
        ((∏ i : Fin p, Complex.Gamma (a i)) / (∏ j : Fin q, Complex.Gamma (b j))) *
          ∑ k ∈ Finset.range (N + 1), generalizedCoeff a b z k := by
    intro N
    let σN : ℝ := -(N : ℝ) - 1 / 2
    obtain ⟨C_d, T_d, hC_d, hT_d, hbd⟩ := hstrip N
    have hint_line : ∀ σ : ℝ, σ = σN ∨ σ = c → Integrable (fun t : ℝ ↦
        Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * Complex.log (-z)) *
          K ((σ : ℂ) + (t : ℂ) * I)) volume := fun σ hσ ↦ by
      have hσ_le : σN ≤ c := by dsimp only [σN]; linarith [Nat.cast_nonneg (α := ℝ) N]
      have hσ_mem : σ ∈ Icc σN c :=
        hσ.elim (fun h ↦ by rw [h]; exact left_mem_Icc.mpr hσ_le)
          (fun h ↦ by rw [h]; exact right_mem_Icc.mpr hσ_le)
      exact integrable_of_continuous_and_tail
        (continuous_meijerGKernel_one_p_line a b ha hc0 hca N hσ (-z))
        (hg_int.const_mul C_d) (fun t ↦ mul_pos hC_d (hg_pos t))
        (fun t ht ↦ mul_le_mul_of_nonneg_left (hg_anti t T_d (by linarith) ht) hC_d.le)
        (fun t ht ↦ hbd σ hσ_mem t ht) (by linarith)
    have hhoriz : ∀ ε > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ |R| → ∀ σ ∈ Icc σN c,
        ‖Complex.exp (-((σ : ℂ) + (R : ℂ) * I) * Complex.log (-z)) *
          K ((σ : ℂ) + (R : ℂ) * I)‖ ≤ ε := fun ε hε ↦ by
      have htend : Tendsto (fun R : ℝ ↦ C_d * g R) atTop (𝓝 0) := by
        simpa using hg_zero.const_mul C_d
      obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      refine ⟨max T_d (max 1 R₁), lt_of_lt_of_le (by linarith) (le_max_left _ _),
        fun R hR σ hσ ↦ ?_⟩
      have h := hR₁ |R| ((le_max_right 1 R₁).trans ((le_max_right _ _).trans hR))
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hC_d (hg_pos |R|)), hg_abs R] at h
      exact (hbd σ hσ R ((le_max_left _ _).trans hR)).trans h.le
    have hshift := MeasureTheory.holomorphicMellinInv_sub_eq_of_simple_poles
      (show σN < c by dsimp only [σN]; linarith [Nat.cast_nonneg (α := ℝ) N])
      (φ := K) (w := -z) (Finset.range (N + 1)) (fun k : ℕ ↦ -(k : ℂ))
      (fun k : ℕ ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * G_reg (-(k : ℂ))) L_res
      (fun k hk ↦ by
        have hkN : (k : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [neg_re, natCast_re, mem_Ioo, σN]
        exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩)
      (fun k₁ _ k₂ _ heq ↦ Nat.cast_inj.mp (neg_inj.mp heq))
      (fun u hu hne ↦ by
        rw [show K = fun v ↦ Complex.Gamma v * G_reg v from
          funext (Complex.meijerGKernel_one_p_eq a b)]
        refine (Complex.differentiableAt_Gamma u fun m hm ↦ ?_).mul
          (differentiableAt_G_reg a b fun i ↦ lt_of_le_of_lt hu.2 (hca i))
        have hre := congrArg Complex.re hm
        simp only [neg_re, natCast_re] at hre
        dsimp only [σN] at hu
        exact hne m (Finset.mem_range.mpr
          (by exact_mod_cast (show (m : ℝ) < (N : ℝ) + 1 by linarith [hu.1]))) hm)
      (fun k _ ↦ hres k) (hint_line σN (Or.inl rfl)) (hint_line c (Or.inr rfl)) hhoriz
    rw [hshift, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      meijerGKernel_one_p_residue_eq_generalizedCoeff a b ha hb hnegz_ne k
  have hGa_ne : (∏ i : Fin p, Complex.Gamma (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero_of_re_pos (ha i)
  have hGb_ne : (∏ j : Fin q, Complex.Gamma (b j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Complex.Gamma_ne_zero fun m hm ↦ hb j m (by linear_combination hm)
  have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), generalizedCoeff a b z k)
      atTop (𝓝 (generalized a b z)) := by
    rw [generalized_def]
    exact ((summable_generalizedCoeff hpq a b hb hz).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      ((∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin p, Complex.Gamma (a i))) *
        (MeasureTheory.holomorphicMellinInv c K (-z) -
          MeasureTheory.holomorphicMellinInv (-(N : ℝ) - 1 / 2) K (-z)))
      atTop (𝓝 (((∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin p, Complex.Gamma (a i))) *
        MeasureTheory.holomorphicMellinInv c K (-z))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hrem).const_mul _
  exact tendsto_nhds_unique hsum_tend (hrhs_tend.congr fun N ↦ by
    rw [hpartial N]; field_simp [hGa_ne, hGb_ne])

/-! ### 3. Barnes–Mellin contour representations of ${}_p F_q$ and ${}_{q+1} F_q$ -/

/-- **Barnes–Mellin contour integral representation of ${}_p F_q$**: for $p \le q + 1$,
$\mathrm{Re}(a_i) > 0$, $b_j + m \ne 0$ ($m \in \mathbb{N}$), $0 < c < \min_i \mathrm{Re}(a_i)$,
$\|z\| < 1$, $-z \in \mathrm{slitPlane}$, and $|\arg(-z)| < \frac{\pi}{2}(1 + p - q)$,
${}_p F_q(a; b; z)$ equals the normalized vertical `holomorphicMellinInv` transform of
$K^{1,p}_{p,q+1}(1 - a, 0 :: 1 - b; u)$ evaluated at $-z$. -/
theorem generalized_eq_holomorphicMellinInv {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i : Fin p, 0 < (a i).re)
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j + (m : ℂ) ≠ 0)
    {c : ℝ} (hc0 : 0 < c) (hca : ∀ i : Fin p, c < (a i).re)
    {z : ℂ} (hz : ‖z‖ < 1) (hnegz : -z ∈ Complex.slitPlane)
    (harg : |(-z).arg| < Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ))) :
    generalized a b z =
      ((∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin p, Complex.Gamma (a i))) *
        MeasureTheory.holomorphicMellinInv c
          (Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)))
          (-z) := by
  have hnegz_ne : -z ≠ 0 := Complex.slitPlane_ne_zero hnegz
  have hz0 : z ≠ 0 := neg_ne_zero.mp hnegz_ne
  let K : ℂ → ℂ := Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j))
  let η : ℝ := Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) - |(-z).arg|
  have hη : 0 < η := sub_pos.mpr harg
  have hexp_t : ∀ t : ℝ, Real.exp (t * (-z).arg) *
      Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|) ≤ Real.exp (-η * |t|) := fun t ↦ by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 : t * (-z).arg ≤ |t| * |(-z).arg| :=
      (le_abs_self _).trans (by rw [abs_mul, mul_comm])
    dsimp only [η]; nlinarith [abs_nonneg t]
  have hstrip_data : ∀ N : ℕ, ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧
      ∀ σ ∈ Icc (-(N : ℝ) - 1 / 2) c, ∀ t : ℝ, T ≤ |t| →
        ‖Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * Complex.log (-z)) *
            K ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.exp (-(η / 2) * |t|) := by
    intro N
    let σN : ℝ := -(N : ℝ) - 1 / 2
    obtain ⟨C_st, T_st, hC_st, hT_st, hst⟩ := Complex.exists_vertical_strip_meijerGKernel_bounds
      (m := 1) (n := p) (p := p) (q := q + 1) (Nat.le_add_left 1 q) le_rfl
      (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)) σN c
    let expAt : ℝ → ℝ := fun σ ↦
      (∑ j : Fin (q + 1),
        if j.val < 1 then ((Fin.cons 0 (fun k ↦ 1 - b k) : Fin (q + 1) → ℂ) j).re + σ - 1 / 2
        else -((1 - (Fin.cons 0 (fun k ↦ 1 - b k) : Fin (q + 1) → ℂ) j).re - σ - 1 / 2)) +
      ∑ i : Fin p,
        if i.val < p then (1 - (1 - a i)).re - σ - 1 / 2 else -((1 - a i).re + σ - 1 / 2)
    let E_sup : ℝ := max 0 (max (expAt σN) (expAt c))
    obtain ⟨C_e, hC_e, hCe_bd⟩ := rpow_add_two_mul_exp_neg_le (E := E_sup) hη
    refine ⟨max (‖-z‖ ^ (-σN)) (‖-z‖ ^ (-c)) * C_st * C_e, T_st,
      mul_pos (mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr hnegz_ne) _)
        (le_max_left _ _)) hC_st) hC_e,
      hT_st, fun σ hσ t ht ↦ ?_⟩
    rw [norm_mul, norm_exp_neg_mul_log_vertical hnegz_ne]
    have hK_t := hst σ hσ t ht
    rw [show -Real.pi / 2 * (2 * (((1 : ℕ) : ℝ) + (p : ℝ)) - ((p : ℝ) + ((q + 1 : ℕ) : ℝ))) * |t| =
        -Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t| by push_cast; ring] at hK_t
    have hE_le : expAt σ ≤ E_sup := by
      have hdiff_aff : ∀ σ' : ℝ,
          expAt σ' - expAt σN = (((q + 1 : ℕ) : ℝ) - (p : ℝ)) * (σ' - σN) := fun σ' ↦ by
        dsimp only [expAt]
        rw [← sub_add_sub_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        trans (∑ _ : Fin (q + 1), (σ' - σN)) + ∑ _ : Fin p, -(σ' - σN)
        · congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
          · refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
        · simp; ring
      have h1 := hdiff_aff σ; have h2 := hdiff_aff c
      have hcoeff : 0 ≤ ((q + 1 : ℕ) : ℝ) - (p : ℝ) := by
        have : (p : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hpq
        linarith
      have hle_c := mul_le_mul_of_nonneg_left (show σ - σN ≤ c - σN by linarith [hσ.2]) hcoeff
      have hle_right : expAt c ≤ E_sup := (le_max_right _ _).trans (le_max_right 0 _)
      linarith
    have ht_pow_le : |t| ^ expAt σ ≤ (|t| + 2) ^ E_sup :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hE_le).trans
        (Real.rpow_le_rpow (by linarith) (by linarith) (le_max_left 0 _))
    calc ‖-z‖ ^ (-σ) * Real.exp (t * (-z).arg) * ‖K ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ max (‖-z‖ ^ (-σN)) (‖-z‖ ^ (-c)) * Real.exp (t * (-z).arg) *
            (C_st * (|t| + 2) ^ E_sup *
              Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (norm_rpow_neg_le_max_of_mem_Icc hnegz_ne hσ) (Real.exp_pos _).le)
            (hK_t.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht_pow_le hC_st.le) (Real.exp_pos _).le))
            (norm_nonneg _) (by positivity)
      _ = max (‖-z‖ ^ (-σN)) (‖-z‖ ^ (-c)) * C_st * ((|t| + 2) ^ E_sup *
            (Real.exp (t * (-z).arg) *
              Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|))) := by ring
      _ ≤ max (‖-z‖ ^ (-σN)) (‖-z‖ ^ (-c)) * C_st * (C_e * Real.exp (-(η / 2) * |t|)) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hexp_t t) (by positivity)).trans
            (hCe_bd |t| (abs_nonneg t))) (by positivity)
      _ = max (‖-z‖ ^ (-σN)) (‖-z‖ ^ (-c)) * C_st * C_e * Real.exp (-(η / 2) * |t|) := by ring
  refine generalized_eq_holomorphicMellinInv_of_contour_data hpq a b ha hb hc0 hca hz0 hz
    (integrable_exp_neg_mul_abs (half_pos hη)) (fun _ ↦ Real.exp_pos _) (fun _ ↦ by simp)
    (fun t T hT ht ↦ Real.exp_le_exp.mpr (by rw [abs_of_pos hT]; nlinarith))
    (by
      have h1 : Tendsto (fun x : ℝ ↦ -(η / 2) * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      exact (Real.tendsto_exp_atBot.comp h1).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by simp [abs_of_nonneg hx]))
    hstrip_data ?_
  · obtain ⟨C_bd, B_bd, N₀, hC_bd, _, _, hK_left⟩ := norm_meijerGKernel_one_p_left_bound hpq a b
    obtain ⟨C_e, hC_e, hCe_bd⟩ := rpow_add_two_mul_exp_neg_le (E := B_bd) hη
    let m : ℕ := ⌈B_bd⌉₊
    let I₀ : ℝ := ∫ t : ℝ, Real.exp (-(η / 2) * |t|)
    have hdom_tend : Tendsto (fun N : ℕ ↦
        (2 * Real.pi)⁻¹ * ((‖z‖ ^ (1 / 2 : ℝ) * C_bd * C_e *
          (((N + 2 : ℕ) : ℝ) ^ m * ‖z‖ ^ N)) * I₀)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ) ^ m * ‖z‖ ^ N) atTop (𝓝 0) := by
        have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one m
          (r := ‖z‖) (by rwa [abs_of_nonneg (norm_nonneg z)])
        have h2 := (h1.comp (tendsto_add_atTop_nat 2)).mul_const ((‖z‖ ^ 2)⁻¹)
        rw [zero_mul] at h2
        refine h2.congr fun N ↦ ?_
        dsimp only [Function.comp_apply]; rw [pow_add]
        field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hz0)]
      simpa [mul_zero, zero_mul] using
        (((h0.const_mul (‖z‖ ^ (1 / 2 : ℝ) * C_bd * C_e)).mul_const I₀).const_mul (2 * Real.pi)⁻¹)
    refine squeeze_zero_norm' ?_ hdom_tend
    filter_upwards [eventually_ge_atTop N₀] with N hN
    refine norm_holomorphicMellinInv_le_const_mul_integral
      (integrable_exp_neg_mul_abs (half_pos hη)) fun t ↦ ?_
    rw [norm_mul, norm_exp_neg_mul_log_vertical hnegz_ne, norm_neg,
      show -(-(N : ℝ) - 1 / 2) = (N : ℝ) + 1 / 2 by ring,
      Real.rpow_add (norm_pos_iff.mpr hz0), Real.rpow_natCast]
    have hpow_N : ((N : ℝ) + 2) ^ B_bd ≤ ((N + 2 : ℕ) : ℝ) ^ m := by
      have h1 : ((N : ℝ) + 2) ^ B_bd ≤ ((N : ℝ) + 2) ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
          (Nat.le_ceil B_bd)
      rw [Real.rpow_natCast] at h1; exact_mod_cast h1
    calc ‖z‖ ^ N * ‖z‖ ^ (1 / 2 : ℝ) * Real.exp (t * (-z).arg) *
            ‖K (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ ‖z‖ ^ N * ‖z‖ ^ (1 / 2 : ℝ) * Real.exp (t * (-z).arg) *
            (C_bd * ((N : ℝ) + 2) ^ B_bd * (|t| + 2) ^ B_bd *
              Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|)) :=
          mul_le_mul_of_nonneg_left (hK_left N t hN) (by positivity)
      _ = ‖z‖ ^ (1 / 2 : ℝ) * C_bd * (((N : ℝ) + 2) ^ B_bd * ‖z‖ ^ N) *
            ((|t| + 2) ^ B_bd * (Real.exp (t * (-z).arg) *
              Real.exp (-Real.pi / 2 * (1 + (p : ℝ) - (q : ℝ)) * |t|))) := by ring
      _ ≤ ‖z‖ ^ (1 / 2 : ℝ) * C_bd * (((N + 2 : ℕ) : ℝ) ^ m * ‖z‖ ^ N) *
            (C_e * Real.exp (-(η / 2) * |t|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_N (pow_nonneg (norm_nonneg z) N)) (by positivity))
            ((mul_le_mul_of_nonneg_left (hexp_t t) (by positivity)).trans
              (hCe_bd |t| (abs_nonneg t)))
            (by positivity) (by positivity)
      _ = ‖z‖ ^ (1 / 2 : ℝ) * C_bd * C_e * (((N + 2 : ℕ) : ℝ) ^ m * ‖z‖ ^ N) *
            Real.exp (-(η / 2) * |t|) := by ring

/-- Specialization of `Hypergeometric.generalized_eq_holomorphicMellinInv` to $p = q + 1$: for
$-z \in \mathrm{slitPlane}$ and $\|z\| < 1$, the sector condition $|\arg(-z)| < \pi$ holds
automatically, yielding the Mellin–Barnes representation of ${}_{q+1} F_q(a; b; z)$ on the full
cut unit disk. -/
theorem generalized_succ_eq_holomorphicMellinInv {q : ℕ}
    (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i : Fin (q + 1), 0 < (a i).re)
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j + (m : ℂ) ≠ 0)
    {c : ℝ} (hc0 : 0 < c) (hca : ∀ i : Fin (q + 1), c < (a i).re)
    {z : ℂ} (hz : ‖z‖ < 1) (hnegz : -z ∈ Complex.slitPlane) :
    generalized a b z =
      ((∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin (q + 1), Complex.Gamma (a i))) *
        MeasureTheory.holomorphicMellinInv c
          (Complex.meijerGKernel 1 (q + 1) (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)))
          (-z) := by
  refine generalized_eq_holomorphicMellinInv le_rfl a b ha hb hc0 hca hz hnegz ?_
  have harg : |(-z).arg| < Real.pi := by
    rw [abs_lt]
    refine ⟨Complex.neg_pi_lt_arg (-z), Complex.arg_lt_pi_iff.mpr ?_⟩
    rcases Complex.mem_slitPlane_iff.mp hnegz with hpos | him
    · exact Or.inl hpos.le
    · exact Or.inr him
  have hpi : Real.pi / 2 * (1 + ((q + 1 : ℕ) : ℝ) - (q : ℝ)) = Real.pi := by push_cast; ring
  rwa [hpi]

/-- **Boundary-ray Barnes–Mellin representation of ${}_{q+1} F_q$**: under the parametric balance
$\sum_{i=0}^q \mathrm{Re}(a_i) < \sum_{j=0}^{q-1} \mathrm{Re}(b_j)$, the Mellin–Barnes contour
integral representation of ${}_{q+1} F_q(a; b; z)$ holds for all nonzero $z$ with $\|z\| < 1$,
including the positive real ray $0 < z < 1$ where $-z < 0$ lies on the branch cut
$\arg(-z) = \pi$. -/
theorem generalized_succ_eq_holomorphicMellinInv_of_sum_lt {q : ℕ}
    (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i : Fin (q + 1), 0 < (a i).re)
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j + (m : ℂ) ≠ 0)
    (hsum : (∑ i : Fin (q + 1), (a i).re) < ∑ j : Fin q, (b j).re)
    {c : ℝ} (hc0 : 0 < c) (hca : ∀ i : Fin (q + 1), c < (a i).re)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    generalized a b z =
      ((∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin (q + 1), Complex.Gamma (a i))) *
        MeasureTheory.holomorphicMellinInv c
          (Complex.meijerGKernel 1 (q + 1) (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)))
          (-z) := by
  have hnegz_ne : -z ≠ 0 := neg_ne_zero.mpr hz0
  let K : ℂ → ℂ :=
    Complex.meijerGKernel 1 (q + 1) (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j))
  let E₀ : ℝ := (∑ i : Fin (q + 1), (a i).re) - (∑ j : Fin q, (b j).re) - 1
  have hE₀ : E₀ < -1 := by dsimp only [E₀]; linarith
  have hexp_cancel : ∀ t : ℝ, Real.exp (t * (-z).arg) * Real.exp (-Real.pi * |t|) ≤ 1 := fun t ↦ by
    rw [← Real.exp_add, ← Real.exp_zero]; refine Real.exp_le_exp.mpr ?_
    have h1 : t * (-z).arg ≤ |t| * |(-z).arg| :=
      (le_abs_self _).trans (by rw [abs_mul, mul_comm])
    nlinarith [Complex.abs_arg_le_pi (-z), abs_nonneg t]
  have hstrip_data : ∀ N : ℕ, ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧
      ∀ σ ∈ Icc (-(N : ℝ) - 1 / 2) c, ∀ t : ℝ, T ≤ |t| →
        ‖Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * Complex.log (-z)) *
            K ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ E₀ := by
    intro N
    let σN : ℝ := -(N : ℝ) - 1 / 2
    obtain ⟨C_st, T_st, hC_st, hT_st, hst⟩ := Complex.exists_vertical_strip_meijerGKernel_bounds
      (m := 1) (n := q + 1) (p := q + 1) (q := q + 1) (Nat.le_add_left 1 q) le_rfl
      (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)) σN c
    refine ⟨max (‖-z‖ ^ (-σN)) (‖-z‖ ^ (-c)) * C_st * (2 : ℝ) ^ (-E₀), T_st,
      mul_pos (mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr hnegz_ne) _)
        (le_max_left _ _)) hC_st) (by positivity),
      hT_st, fun σ hσ t ht ↦ ?_⟩
    rw [norm_mul, norm_exp_neg_mul_log_vertical hnegz_ne]
    have hK_t := hst σ hσ t ht
    have hexp_eq :
        ((∑ j : Fin (q + 1),
            if j.val < 1 then ((Fin.cons 0 (fun k ↦ 1 - b k) : Fin (q + 1) → ℂ) j).re + σ - 1 / 2
            else -((1 - (Fin.cons 0 (fun k ↦ 1 - b k) : Fin (q + 1) → ℂ) j).re - σ - 1 / 2)) +
          ∑ i : Fin (q + 1),
            if i.val < q + 1 then (1 - (1 - a i)).re - σ - 1 / 2
            else -((1 - a i).re + σ - 1 / 2)) = E₀ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, Fin.cons_zero, zero_re, zero_add,
        Fin.cons_succ]
      trans (σ - 1 / 2 + ∑ k : Fin q, (-(b k).re + σ + 1 / 2)) +
          ∑ i : Fin (q + 1), ((a i).re - σ - 1 / 2)
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by
            rw [ite_eq_right_iff.mpr (by simp)]; simp only [sub_sub_cancel]; ring
        · refine Finset.sum_congr rfl fun i _ ↦ by
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd i.isLt h)]; simp only [sub_sub_cancel]
      · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul, E₀]
        push_cast; ring
    rw [show -Real.pi / 2 * (2 * (((1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ)) -
        (((q + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ))) * |t| = -Real.pi * |t| by push_cast; ring,
      hexp_eq] at hK_t
    have ht_pow : |t| ^ E₀ ≤ (2 : ℝ) ^ (-E₀) * (1 + |t|) ^ E₀ :=
      calc |t| ^ E₀ = (2 : ℝ) ^ (-E₀) * (2 * |t|) ^ E₀ := by
            rw [Real.mul_rpow zero_le_two (abs_nonneg t), ← mul_assoc,
              ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ (-E₀) * (1 + |t|) ^ E₀ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
                (by positivity)
    calc ‖-z‖ ^ (-σ) * Real.exp (t * (-z).arg) * ‖K ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ max (‖-z‖ ^ (-σN)) (‖-z‖ ^ (-c)) * Real.exp (t * (-z).arg) *
            (C_st * |t| ^ E₀ * Real.exp (-Real.pi * |t|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (norm_rpow_neg_le_max_of_mem_Icc hnegz_ne hσ) (Real.exp_pos _).le) hK_t
            (norm_nonneg _) (by positivity)
      _ = max (‖-z‖ ^ (-σN)) (‖-z‖ ^ (-c)) * C_st * |t| ^ E₀ *
            (Real.exp (t * (-z).arg) * Real.exp (-Real.pi * |t|)) := by ring
      _ ≤ max (‖-z‖ ^ (-σN)) (‖-z‖ ^ (-c)) * C_st * ((2 : ℝ) ^ (-E₀) * (1 + |t|) ^ E₀) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht_pow (by positivity)) (hexp_cancel t)
            (by positivity) (by positivity)
      _ = max (‖-z‖ ^ (-σN)) (‖-z‖ ^ (-c)) * C_st * (2 : ℝ) ^ (-E₀) * (1 + |t|) ^ E₀ := by ring
  refine generalized_eq_holomorphicMellinInv_of_contour_data le_rfl a b ha hb hc0 hca hz0 hz
    (integrable_one_add_abs_rpow hE₀) (fun _ ↦ by positivity) (fun _ ↦ by simp)
    (fun t T hT ht ↦ Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg t])
      (by rw [abs_of_pos hT]; linarith) (by linarith))
    (by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ (-(-E₀))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      simp only [neg_neg] at h0
      exact (h0.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by simp [abs_of_nonneg hx]))
    hstrip_data ?_
  · obtain ⟨C_bd, N₀, hC_bd, hN₀2, hK_left⟩ := norm_meijerGKernel_one_succ_left_bound a b
    let I₀ : ℝ := ∫ t : ℝ, (1 + |t|) ^ E₀
    have hdom_tend : Tendsto (fun N : ℕ ↦
        (2 * Real.pi)⁻¹ * ((‖z‖ ^ (1 / 2 : ℝ) * C_bd * (2 : ℝ) ^ (-E₀) * ‖z‖ ^ N) * I₀))
        atTop (𝓝 0) := by
      simpa [mul_zero, zero_mul] using
        ((((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).const_mul
          (‖z‖ ^ (1 / 2 : ℝ) * C_bd * (2 : ℝ) ^ (-E₀))).mul_const I₀).const_mul (2 * Real.pi)⁻¹)
    refine squeeze_zero_norm' ?_ hdom_tend
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    refine norm_holomorphicMellinInv_le_const_mul_integral
      (integrable_one_add_abs_rpow hE₀) fun t ↦ ?_
    rw [norm_mul, norm_exp_neg_mul_log_vertical hnegz_ne, norm_neg,
      show -(-(N : ℝ) - 1 / 2) = (N : ℝ) + 1 / 2 by ring,
      Real.rpow_add (norm_pos_iff.mpr hz0), Real.rpow_natCast]
    have hR_ge : (1 + |t|) / 2 ≤ Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have hR_pow : Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) ^ E₀ ≤ (2 : ℝ) ^ (-E₀) * (1 + |t|) ^ E₀ :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hR_ge (by linarith)).trans_eq (by
        rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two])
    calc ‖z‖ ^ N * ‖z‖ ^ (1 / 2 : ℝ) * Real.exp (t * (-z).arg) *
            ‖K (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ ‖z‖ ^ N * ‖z‖ ^ (1 / 2 : ℝ) * Real.exp (t * (-z).arg) *
            (C_bd * Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) ^ E₀ * Real.exp (-Real.pi * |t|)) :=
          mul_le_mul_of_nonneg_left (hK_left N t hN) (by positivity)
      _ = ‖z‖ ^ (1 / 2 : ℝ) * C_bd * ‖z‖ ^ N * Real.sqrt ((N : ℝ) ^ 2 + t ^ 2) ^ E₀ *
            (Real.exp (t * (-z).arg) * Real.exp (-Real.pi * |t|)) := by ring
      _ ≤ ‖z‖ ^ (1 / 2 : ℝ) * C_bd * ‖z‖ ^ N * ((2 : ℝ) ^ (-E₀) * (1 + |t|) ^ E₀) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR_pow (by positivity)) (hexp_cancel t)
            (by positivity) (by positivity)
      _ = ‖z‖ ^ (1 / 2 : ℝ) * C_bd * (2 : ℝ) ^ (-E₀) * ‖z‖ ^ N * (1 + |t|) ^ E₀ := by ring

/-! ### 4. Concrete evaluation and sector-sharpness witnesses -/

/-- Concrete evaluation witness for `Hypergeometric.generalized_eq_holomorphicMellinInv` at
$(p, q) = (1, 0)$, $a = (1)$, $z = -1/2$, $c = 1/2$:
$\frac{1}{2\pi i} \int_{1/2 - i\infty}^{1/2 + i\infty} \Gamma(u)\Gamma(1-u)(1/2)^{-u}\,du =
\sum_{k=0}^\infty (-1/2)^k = 2/3$. -/
theorem holomorphicMellinInv_meijerGKernel_one_one_half :
    MeasureTheory.holomorphicMellinInv (1 / 2 : ℝ)
      (Complex.meijerGKernel 1 1 (fun i : Fin 1 ↦ 1 - (![(1 : ℂ)] : Fin 1 → ℂ) i)
        (Fin.cons 0 (fun j : Fin 0 ↦ 1 - Fin.elim0 j)))
      (1 / 2 : ℂ) = 2 / 3 := by
  have hmain := generalized_succ_eq_holomorphicMellinInv (q := 0)
    (![(1 : ℂ)] : Fin 1 → ℂ) Fin.elim0
    (fun i ↦ by fin_cases i; norm_num) (fun j ↦ j.elim0)
    (c := (1 / 2 : ℝ)) (by norm_num) (fun i ↦ by fin_cases i; norm_num)
    (z := -(1 / 2 : ℂ)) (by norm_num)
    (by rw [neg_neg, Complex.mem_slitPlane_iff]; left; norm_num)
  have hnorm_fac :
      ((∏ j : Fin 0, Complex.Gamma (Fin.elim0 j)) /
        (∏ i : Fin 1, Complex.Gamma ((![(1 : ℂ)] : Fin 1 → ℂ) i))) = 1 := by
    simp [Complex.Gamma_one]
  rw [hnorm_fac, one_mul, neg_neg] at hmain
  rw [← hmain, generalized_def]
  have hcoeff : ∀ k : ℕ, generalizedCoeff (![(1 : ℂ)] : Fin 1 → ℂ) Fin.elim0 (-(1 / 2 : ℂ)) k =
      (-(1 / 2 : ℂ)) ^ k := fun k ↦ by
    rw [generalizedCoeff_def]
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Fin.prod_univ_zero, mul_one,
      ascPochhammer_eval_one_eq_factorial]
    field_simp [hfac_ne]
  simp_rw [hcoeff]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖-(1 / 2 : ℂ)‖ < 1)]
  norm_num

/-- Sector-sharpness witness for `Hypergeometric.generalized_eq_holomorphicMellinInv` at
$(p, q) = (0, 1)$, $b = (1)$, $c = 1/2$, $z = -1/4$: every hypothesis of
`generalized_eq_holomorphicMellinInv` holds except the strict sector condition
$|\arg(-z)| < \frac{\pi}{2}(1 + p - q) = 0$ (since $|\arg(1/4)| = 0$), and the Mellin integrand
has constant norm $2$ on $\mathrm{Re}(u) = 1/2$, so it is not integrable and the contour identity
fails. -/
theorem not_generalized_eq_holomorphicMellinInv_zero_one :
    generalized (Fin.elim0 : Fin 0 → ℂ) (![(1 : ℂ)] : Fin 1 → ℂ) (-(1 / 4 : ℂ)) ≠
      ((∏ j : Fin 1, Complex.Gamma ((![(1 : ℂ)] : Fin 1 → ℂ) j)) /
        (∏ i : Fin 0, Complex.Gamma (Fin.elim0 i))) *
        MeasureTheory.holomorphicMellinInv (1 / 2 : ℝ)
          (Complex.meijerGKernel 1 0 (fun i : Fin 0 ↦ 1 - Fin.elim0 i)
            (Fin.cons 0 (fun j : Fin 1 ↦ 1 - (![(1 : ℂ)] : Fin 1 → ℂ) j)))
          (-(-(1 / 4 : ℂ))) := by
  let K : ℂ → ℂ := Complex.meijerGKernel 1 0 (fun i : Fin 0 ↦ 1 - Fin.elim0 i)
    (Fin.cons 0 (fun j : Fin 1 ↦ 1 - (![(1 : ℂ)] : Fin 1 → ℂ) j))
  have hnorm_integrand : ∀ t : ℝ,
      ‖Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) * Complex.log (1 / 4 : ℂ)) *
          K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ = 2 := by
    intro t
    let u : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
    have hK_u : K u = Complex.Gamma u / Complex.Gamma (1 - u) := by
      dsimp only [K]; rw [Complex.meijerGKernel_one_p_eq]; simp [div_eq_mul_inv]
    have hconj : 1 - u = starRingEnd ℂ u := by apply Complex.ext <;> simp [u]; norm_num
    have hG_ne : ‖Complex.Gamma u‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [u]))
    have hK_norm : ‖K u‖ = 1 := by
      rw [hK_u, norm_div, hconj, Complex.Gamma_conj, RCLike.norm_conj, div_self hG_ne]
    have harg : (1 / 4 : ℂ).arg = 0 := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
    have hE_norm : ‖Complex.exp (-u * Complex.log (1 / 4 : ℂ))‖ = 2 := by
      rw [norm_exp_neg_mul_log_vertical (by norm_num : (1 / 4 : ℂ) ≠ 0), harg, mul_zero,
        Real.exp_zero, mul_one, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
        ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [norm_mul, hE_norm, hK_norm, mul_one]
  have hnot_int : ¬ Integrable (fun t : ℝ ↦
      Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) * Complex.log (1 / 4 : ℂ)) *
        K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) volume := by
    intro hint
    have hconst : Integrable (fun _ : ℝ ↦ (2 : ℝ)) volume :=
      hint.norm.congr (Filter.Eventually.of_forall hnorm_integrand)
    rcases integrable_const_iff.mp hconst with h2 | hfin
    · norm_num at h2
    · have hlt : (volume : Measure ℝ) univ < ⊤ := hfin.measure_univ_lt_top
      rw [Real.volume_univ] at hlt; exact lt_irrefl _ hlt
  have hmellin_zero : MeasureTheory.holomorphicMellinInv (1 / 2 : ℝ) K (-(-(1 / 4 : ℂ))) = 0 := by
    rw [neg_neg, MeasureTheory.holomorphicMellinInv_apply]
    simp_rw [smul_eq_mul]; rw [integral_undef hnot_int, mul_zero]
  change generalized (Fin.elim0 : Fin 0 → ℂ) (![(1 : ℂ)] : Fin 1 → ℂ) (-(1 / 4 : ℂ)) ≠
    ((∏ j : Fin 1, Complex.Gamma ((![(1 : ℂ)] : Fin 1 → ℂ) j)) /
      (∏ i : Fin 0, Complex.Gamma (Fin.elim0 i))) *
      MeasureTheory.holomorphicMellinInv (1 / 2 : ℝ) K (-(-(1 / 4 : ℂ)))
  rw [hmellin_zero, mul_zero]
  have hsum : Summable (generalizedCoeff (Fin.elim0 : Fin 0 → ℂ) (![(1 : ℂ)] : Fin 1 → ℂ)
      (-(1 / 4 : ℂ))) :=
    summable_generalizedCoeff (by omega) _ _
      (fun j m h0 ↦ by
        fin_cases j; have hre := congrArg Complex.re h0; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)
  have hcoeff_norm : ∀ k : ℕ,
      ‖generalizedCoeff (Fin.elim0 : Fin 0 → ℂ) (![(1 : ℂ)] : Fin 1 → ℂ) (-(1 / 4 : ℂ)) k‖ ≤
        (1 / 4 : ℝ) ^ k := fun k ↦ by
    rw [generalizedCoeff_def]
    simp only [Fin.prod_univ_zero, one_mul, Fin.prod_univ_one, Matrix.cons_val_zero,
      ascPochhammer_eval_one_eq_factorial, norm_div, norm_pow, norm_mul, Complex.norm_natCast]
    have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [show ‖-(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
    exact div_le_self (by positivity) (by nlinarith)
  have htail_le :
      ‖∑' k : ℕ, generalizedCoeff (Fin.elim0 : Fin 0 → ℂ) (![(1 : ℂ)] : Fin 1 → ℂ)
          (-(1 / 4 : ℂ)) (k + 1)‖ ≤ 1 / 3 := by
    have hsum_s := (summable_nat_add_iff 1).mpr hsum
    have hgeom := (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
    calc _ ≤ ∑' k : ℕ, ‖generalizedCoeff (Fin.elim0 : Fin 0 → ℂ) (![(1 : ℂ)] : Fin 1 → ℂ)
            (-(1 / 4 : ℂ)) (k + 1)‖ := norm_tsum_le_tsum_norm hsum_s.norm
      _ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) :=
          Summable.tsum_le_tsum (fun k ↦ hcoeff_norm (k + 1)) hsum_s.norm hgeom
      _ = (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by simp_rw [pow_succ', tsum_mul_left]
      _ = 1 / 3 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  intro hzero
  rw [generalized_def, hsum.tsum_eq_zero_add, generalizedCoeff_zero] at hzero
  have htail_eq := eq_neg_of_add_eq_zero_right hzero
  rw [htail_eq, norm_neg, norm_one] at htail_le
  norm_num at htail_le

end Hypergeometric
