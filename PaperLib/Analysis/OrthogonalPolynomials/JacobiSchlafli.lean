module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Cycle.Basic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.StarConvex

/-!
# Divided Parameter Shifts, Exterior Rodrigues Formula, and Schläfli Integrals

Develops divided parameter-shift formulas for `Polynomial.jacobiPoly K α β n` over any
characteristic-zero field `K`, the real Rodrigues differentiation formula on `(1, ∞)`, the two
slit domains `Polynomial.jacobiMidSlitDomain` and `Polynomial.jacobiRightSlitDomain` on which the
complex Jacobi Rodrigues kernels are holomorphic, and Schläfli's contour integral representation
of `Polynomial.jacobiPoly ℝ α β n` on both `(-1, 1)` and `(1, ∞)` for arbitrary piecewise-`C¹`
closed curves, contour cycles, and small circles, together with concrete `n = 0` and `n = 1`
circle witnesses.

## Main declarations

* Divided parameter shifts:
  `Polynomial.one_sub_X_mul_jacobiPoly_cleared`,
  `Polynomial.jacobiPoly_eval_alpha_add_one`,
  `Polynomial.jacobiPoly_eval_beta_add_one`.
* Real Rodrigues differentiation formula on `(1, ∞)`:
  `Polynomial.jacobiPoly_eq_iteratedDeriv_of_one_lt`.
* Slit domains and holomorphy of the complex Rodrigues kernels:
  `Polynomial.jacobiMidSlitDomain`, `Polynomial.jacobiMidSlitDomain_def`,
  `Polynomial.mem_jacobiMidSlitDomain_iff`,
  `Polynomial.one_sub_mem_slitPlane_of_mem_jacobiMidSlitDomain`,
  `Polynomial.one_add_mem_slitPlane_of_mem_jacobiMidSlitDomain`,
  `Polynomial.isOpen_jacobiMidSlitDomain`, `Polynomial.starConvex_jacobiMidSlitDomain`,
  `Polynomial.ball_subset_jacobiMidSlitDomain`, `Polynomial.differentiableOn_jacobiMidKernel`,
  `Polynomial.jacobiRightSlitDomain`, `Polynomial.jacobiRightSlitDomain_def`,
  `Polynomial.mem_jacobiRightSlitDomain_iff`,
  `Polynomial.sub_one_mem_slitPlane_of_mem_jacobiRightSlitDomain`,
  `Polynomial.add_one_mem_slitPlane_of_mem_jacobiRightSlitDomain`,
  `Polynomial.isOpen_jacobiRightSlitDomain`, `Polynomial.starConvex_jacobiRightSlitDomain`,
  `Polynomial.ball_subset_jacobiRightSlitDomain`, `Polynomial.differentiableOn_jacobiRightKernel`.
* Schläfli contour integral representations on `(-1, 1)`:
  `Polynomial.jacobiPoly_eval_eq_schlafli_curve_of_mem_Ioo`,
  `Polynomial.jacobiPoly_eval_eq_schlafli_cycle_of_mem_Ioo`,
  `Polynomial.jacobiPoly_eval_eq_schlafli_circle_of_mem_Ioo`.
* Schläfli contour integral representations on `(1, ∞)`:
  `Polynomial.jacobiPoly_eval_eq_schlafli_curve_of_one_lt`,
  `Polynomial.jacobiPoly_eval_eq_schlafli_cycle_of_one_lt`,
  `Polynomial.jacobiPoly_eval_eq_schlafli_circle_of_one_lt`.
* Concrete witnesses:
  `Polynomial.jacobiPoly_zero_schlafli_circle_of_mem_Ioo`,
  `Polynomial.jacobiPoly_one_schlafli_circle_of_mem_Ioo`,
  `Polynomial.jacobiPoly_zero_schlafli_circle_of_one_lt`,
  `Polynomial.jacobiPoly_one_schlafli_circle_of_one_lt`.

## References

* Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang, R. Wong, *Error bounds for the asymptotic expansions
  of the Jacobi polynomials*, arXiv:2508.04520 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory Metric Set TauCeti TauCeti.Contour
open scoped Interval Nat Real

namespace Polynomial

/-! ### Section 1: Divided Parameter Shifts -/

section DividedParameterShifts

variable (K : Type*) [Field K] [CharZero K]

/-- Multiplication by `(1 - X) / 2` lowering `α + 1` to `α` (cleared denominator form) over any
characteristic-zero field `K`:
`(2n + α + β + 2) ((1 - X) / 2) P_n^{(α + 1, β)}
  = (n + α + 1) P_n^{(α, β)} - (n + 1) P_{n + 1}^{(α, β)}`. -/
theorem one_sub_X_mul_jacobiPoly_cleared (α β : K) (n : ℕ) :
    C (2 * (n : K) + α + β + 2) * (C (2 : K)⁻¹ * (1 - X)) * jacobiPoly K (α + 1) β n =
      C ((n : K) + α + 1) * jacobiPoly K α β n -
        C ((n : K) + 1) * jacobiPoly K α β (n + 1) := by
  have h := congrArg (fun P : K[X] ↦ P.comp (-X)) (one_add_X_mul_jacobiPoly_cleared K β α n)
  simp only [mul_comp, add_comp, C_comp, X_comp, one_comp, jacobiPoly_comp_neg_X] at h
  have hsign : C ((-1 : K) ^ n) * C ((-1 : K) ^ n) = 1 := by
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one]
  have hsign' : C ((-1 : K) ^ n) * C ((-1 : K) ^ (n + 1)) = -1 := by
    rw [← map_mul, ← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul,
      neg_one_sq, one_pow, one_mul, map_neg, map_one]
  have hmul := congrArg (C ((-1 : K) ^ n) * ·) h
  rw [show 2 * (n : K) + β + α + 2 = 2 * (n : K) + α + β + 2 by ring,
    show (-X + 1 : K[X]) = 1 - X by ring] at hmul
  linear_combination hmul -
    (C (2 * (n : K) + α + β + 2) * (C (2 : K)⁻¹ * (1 - X)) * jacobiPoly K (α + 1) β n -
      C ((n : K) + α + 1) * jacobiPoly K α β n) * hsign +
    (C ((n : K) + 1) * jacobiPoly K α β (n + 1)) * hsign'

/-- Pointwise divided parameter-shift formula raising `α` to `α + 1` away from `x = 1` and the
resonance `2n + α + β + 2 = 0`:
`P_n^{(α + 1, β)}(x) = (2 / (2n + α + β + 2)) *
  ((n + α + 1) P_n^{(α, β)}(x) - (n + 1) P_{n + 1}^{(α, β)}(x)) / (1 - x)`. -/
theorem jacobiPoly_eval_alpha_add_one (α β : K) (n : ℕ) {x : K}
    (hx : x ≠ 1) (hden : 2 * (n : K) + α + β + 2 ≠ 0) :
    (jacobiPoly K (α + 1) β n).eval x =
      (2 / (2 * (n : K) + α + β + 2)) *
        (((n : K) + α + 1) * (jacobiPoly K α β n).eval x -
          ((n : K) + 1) * (jacobiPoly K α β (n + 1)).eval x) / (1 - x) := by
  have hev := congrArg (eval x) (one_sub_X_mul_jacobiPoly_cleared K α β n)
  simp only [eval_mul, eval_sub, eval_C, eval_one, eval_X] at hev
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [h1x, hden]
  linear_combination 2 * hev

/-- Pointwise divided parameter-shift formula raising `β` to `β + 1` away from `x = -1` and the
resonance `2n + α + β + 2 = 0`:
`P_n^{(α, β + 1)}(x) = (2 / (2n + α + β + 2)) *
  ((n + β + 1) P_n^{(α, β)}(x) + (n + 1) P_{n + 1}^{(α, β)}(x)) / (1 + x)`. -/
theorem jacobiPoly_eval_beta_add_one (α β : K) (n : ℕ) {x : K}
    (hx : x ≠ -1) (hden : 2 * (n : K) + α + β + 2 ≠ 0) :
    (jacobiPoly K α (β + 1) n).eval x =
      (2 / (2 * (n : K) + α + β + 2)) *
        (((n : K) + β + 1) * (jacobiPoly K α β n).eval x +
          ((n : K) + 1) * (jacobiPoly K α β (n + 1)).eval x) / (1 + x) := by
  have hev := congrArg (eval x) (one_add_X_mul_jacobiPoly_cleared K α β n)
  simp only [eval_mul, eval_add, eval_C, eval_one, eval_X] at hev
  have hx1 : 1 + x ≠ 0 := by
    intro h0
    apply hx
    linear_combination h0
  field_simp [hx1, hden]
  linear_combination 2 * hev

end DividedParameterShifts

/-! ### Section 2: Real Rodrigues Formula on `(1, ∞)` -/

section RealRodriguesRight

private lemma factorial_mul_ringChoose_real (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma iteratedDeriv_rpow_pos (p : ℝ) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv k (fun t : ℝ ↦ t ^ p) x = (k ! : ℝ) * Ring.choose p k * x ^ (p - k) := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hch : ((k + 1)! : ℝ) * Ring.choose p (k + 1) =
        (k ! : ℝ) * Ring.choose p k * (p - k) := by
      have h1 := factorial_mul_ringChoose_real (p - k) (k + 1)
      have h2 := factorial_mul_ringChoose_real (p - k + 1) k
      rw [show p - k + ((k + 1 : ℕ) : ℝ) - 1 = p by push_cast; ring] at h1
      rw [show p - k + 1 + k - 1 = p by ring] at h2
      rw [h1, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
        ← h2]
      ring
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (eventually_gt_nhds hx) fun _ ht ↦ ih ht),
      ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _).deriv,
      show p - ((k + 1 : ℕ) : ℝ) = p - k - 1 by push_cast; ring, hch]
    ring

/-- **Real Rodrigues differentiation formula** for classical Jacobi polynomials on `(1, ∞)`, valid
for all real parameters `α β : ℝ`:
`(x - 1)^α (x + 1)^β P_n^{(α, β)}(x)
  = (1 / (2^n n!)) * d^n/dx^n [(x - 1)^{α + n} (x + 1)^{β + n}]`. -/
theorem jacobiPoly_eq_iteratedDeriv_of_one_lt (α β : ℝ) (n : ℕ) {x : ℝ} (hx : 1 < x) :
    (x - 1) ^ α * (x + 1) ^ β * (jacobiPoly ℝ α β n).eval x =
      (1 : ℝ) / ((2 : ℝ) ^ n * (n ! : ℝ)) *
        iteratedDeriv n (fun t : ℝ ↦ (t - 1) ^ (α + n) * (t + 1) ^ (β + n)) x := by
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hx2 : 0 < x + 1 := by linarith
  have hf : ContDiffAt ℝ n (fun t : ℝ ↦ (t - 1) ^ (α + n)) x :=
    ((contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne hx1.ne').of_le le_top
  have hg : ContDiffAt ℝ n (fun t : ℝ ↦ (t + 1) ^ (β + n)) x :=
    ((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne hx2.ne').of_le le_top
  have hiter : iteratedDeriv n (fun t : ℝ ↦ (t - 1) ^ (α + n) * (t + 1) ^ (β + n)) x =
      (2 : ℝ) ^ n * (n ! : ℝ) * ((x - 1) ^ α * (x + 1) ^ β) *
        (jacobiPoly ℝ α β n).eval x := by
    rw [show (fun t : ℝ ↦ (t - 1) ^ (α + n) * (t + 1) ^ (β + n)) =
        (fun t : ℝ ↦ (t - 1) ^ (α + n)) * (fun t : ℝ ↦ (t + 1) ^ (β + n)) by rfl,
      iteratedDeriv_mul hf hg, jacobiPoly_def, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hdf : iteratedDeriv k (fun t : ℝ ↦ (t - 1) ^ (α + n)) x =
        (k ! : ℝ) * Ring.choose (α + n) k * (x - 1) ^ α * (x - 1) ^ (n - k) := by
      have hsub : (fun t : ℝ ↦ (t - 1) ^ (α + n)) = fun t : ℝ ↦ (t + (-1 : ℝ)) ^ (α + n) := by
        ext t; rw [sub_eq_add_neg]
      rw [hsub, congrFun (iteratedDeriv_comp_add_const (n := k)
          (f := fun u : ℝ ↦ u ^ (α + n)) (-1 : ℝ)) x,
        ← sub_eq_add_neg, iteratedDeriv_rpow_pos (α + n) k hx1,
        show (x - 1) ^ (α + (n : ℝ) - k) = (x - 1) ^ α * (x - 1) ^ (n - k) by
          rw [← Real.rpow_natCast (x - 1) (n - k), ← Real.rpow_add hx1]
          congr 1; rw [Nat.cast_sub hkn]; ring]
      ring
    have hdg : iteratedDeriv (n - k) (fun t : ℝ ↦ (t + 1) ^ (β + n)) x =
        ((n - k)! : ℝ) * Ring.choose (β + n) (n - k) * (x + 1) ^ β * (x + 1) ^ k := by
      rw [congrFun (iteratedDeriv_comp_add_const (n := n - k)
          (f := fun u : ℝ ↦ u ^ (β + n)) (1 : ℝ)) x,
        iteratedDeriv_rpow_pos (β + n) (n - k) hx2,
        show (x + 1) ^ (β + (n : ℝ) - ((n - k : ℕ) : ℝ)) = (x + 1) ^ β * (x + 1) ^ k by
          rw [← Real.rpow_natCast (x + 1) k, ← Real.rpow_add hx2]
          congr 1; rw [Nat.cast_sub hkn]; ring]
      ring
    have hchoose : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hpow2 : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ (n - k) * (2 : ℝ)⁻¹ ^ k) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hkn, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    rw [hdf, hdg]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one, mul_pow]
    set P_k := (x - 1) ^ α * (x + 1) ^ β *
      (Ring.choose (α + n) k * Ring.choose (β + n) (n - k) * ((x - 1) ^ (n - k) * (x + 1) ^ k))
    calc (n.choose k : ℝ) * ((k ! : ℝ) * Ring.choose (α + n) k * (x - 1) ^ α * (x - 1) ^ (n - k)) *
          (((n - k)! : ℝ) * Ring.choose (β + n) (n - k) * (x + 1) ^ β * (x + 1) ^ k)
        = ((n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ)) * P_k := by dsimp [P_k]; ring
      _ = (n ! : ℝ) * P_k * ((2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ (n - k) * (2 : ℝ)⁻¹ ^ k)) := by
          rw [hchoose, hpow2, mul_one]
      _ = _ := by dsimp [P_k]; ring
  rw [hiter]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [h2ne, hfne]

end RealRodriguesRight

/-! ### Section 3: Slit Domains and Holomorphic Complex Rodrigues Kernels -/

section SlitDomains

/-- The doubly slit complex plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`, on which both `1 - z` and `1 + z`
lie in `Complex.slitPlane`. -/
def jacobiMidSlitDomain : Set ℂ :=
  {z : ℂ | z.im ≠ 0 ∨ (-1 < z.re ∧ z.re < 1)}

/-- Definitional expansion of `Polynomial.jacobiMidSlitDomain`. -/
theorem jacobiMidSlitDomain_def :
    jacobiMidSlitDomain = {z : ℂ | z.im ≠ 0 ∨ (-1 < z.re ∧ z.re < 1)} :=
  rfl

/-- Membership characterization for `Polynomial.jacobiMidSlitDomain`. -/
@[simp]
theorem mem_jacobiMidSlitDomain_iff {z : ℂ} :
    z ∈ jacobiMidSlitDomain ↔ z.im ≠ 0 ∨ (-1 < z.re ∧ z.re < 1) :=
  Iff.rfl

/-- Every point `z ∈ jacobiMidSlitDomain` satisfies `1 - z ∈ Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane_of_mem_jacobiMidSlitDomain {z : ℂ}
    (hz : z ∈ jacobiMidSlitDomain) : (1 : ℂ) - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hz with him | ⟨_, hre⟩
  · right; simp [him]
  · left; simp; linarith

/-- Every point `z ∈ jacobiMidSlitDomain` satisfies `1 + z ∈ Complex.slitPlane`. -/
theorem one_add_mem_slitPlane_of_mem_jacobiMidSlitDomain {z : ℂ}
    (hz : z ∈ jacobiMidSlitDomain) : (1 : ℂ) + z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hz with him | ⟨hre, _⟩
  · right; simp [him]
  · left; simp; linarith

/-- The doubly slit plane `jacobiMidSlitDomain` is open in `ℂ`. -/
theorem isOpen_jacobiMidSlitDomain : IsOpen jacobiMidSlitDomain := by
  have heq : jacobiMidSlitDomain =
      {z : ℂ | z.im ≠ 0} ∪ ({z : ℂ | -1 < z.re} ∩ {z : ℂ | z.re < 1}) := by
    ext z; simp [jacobiMidSlitDomain]
  rw [heq]
  exact (isOpen_ne.preimage Complex.continuous_im).union
    ((isOpen_Ioi.preimage Complex.continuous_re).inter
      (isOpen_Iio.preimage Complex.continuous_re))

/-- The doubly slit plane `jacobiMidSlitDomain` is star-shaped about every real point
`x ∈ (-1, 1)`. -/
theorem starConvex_jacobiMidSlitDomain {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    StarConvex ℝ (x : ℂ) jacobiMidSlitDomain := by
  intro z hz a b ha hb hab
  rw [mem_jacobiMidSlitDomain_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    right
    constructor <;> linarith [hx.1, hx.2]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    rcases hz with him | ⟨hlo, hhi⟩
    · left; exact mul_ne_zero hbpos.ne' him
    · right
      constructor <;> nlinarith [hx.1, hx.2, ha, hb, hab]

/-- Every open ball `Metric.ball (x : ℂ) r` centered at `x : ℝ` with radius
`r ≤ min (1 - x) (1 + x)` lies inside `jacobiMidSlitDomain`. -/
theorem ball_subset_jacobiMidSlitDomain {x r : ℝ} (hr : r ≤ min (1 - x) (1 + x)) :
    Metric.ball (x : ℂ) r ⊆ jacobiMidSlitDomain := by
  intro z hz
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have hre : |z.re - x| < r := by
    have hle : |z.re - x| ≤ ‖z - (x : ℂ)‖ := by
      simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (x : ℂ))
    exact hle.trans_lt hz
  have h1 : r ≤ 1 - x := hr.trans (min_le_left _ _)
  have h2 : r ≤ 1 + x := hr.trans (min_le_right _ _)
  rw [mem_jacobiMidSlitDomain_iff]
  right
  have habs := abs_lt.mp hre
  constructor <;> linarith [h1, h2, habs.1, habs.2]

/-- The complex Rodrigues kernel `z ↦ (1 - z) ^ (n + α) * (1 + z) ^ (n + β)` is holomorphic on
`jacobiMidSlitDomain`. -/
theorem differentiableOn_jacobiMidKernel (α β : ℝ) (n : ℕ) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 - z) ^ ((n : ℂ) + α) * (1 + z) ^ ((n : ℂ) + β))
      jacobiMidSlitDomain := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w) ^ ((n : ℂ) + α)) z :=
    (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id).cpow_const
      (one_sub_mem_slitPlane_of_mem_jacobiMidSlitDomain hz)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w) ^ ((n : ℂ) + β)) z :=
    (differentiableAt_const (1 : ℂ) |>.add differentiableAt_id).cpow_const
      (one_add_mem_slitPlane_of_mem_jacobiMidSlitDomain hz)
  exact (h1.mul h2).differentiableWithinAt

/-- The right-slit complex plane `ℂ \ (-∞, 1]`, on which both `z - 1` and `z + 1` lie in
`Complex.slitPlane`. -/
def jacobiRightSlitDomain : Set ℂ :=
  {z : ℂ | z.im ≠ 0 ∨ 1 < z.re}

/-- Definitional expansion of `Polynomial.jacobiRightSlitDomain`. -/
theorem jacobiRightSlitDomain_def :
    jacobiRightSlitDomain = {z : ℂ | z.im ≠ 0 ∨ 1 < z.re} :=
  rfl

/-- Membership characterization for `Polynomial.jacobiRightSlitDomain`. -/
@[simp]
theorem mem_jacobiRightSlitDomain_iff {z : ℂ} :
    z ∈ jacobiRightSlitDomain ↔ z.im ≠ 0 ∨ 1 < z.re :=
  Iff.rfl

/-- Every point `z ∈ jacobiRightSlitDomain` satisfies `z - 1 ∈ Complex.slitPlane`. -/
theorem sub_one_mem_slitPlane_of_mem_jacobiRightSlitDomain {z : ℂ}
    (hz : z ∈ jacobiRightSlitDomain) : z - (1 : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hz with him | hre
  · right; simp [him]
  · left; simp; linarith

/-- Every point `z ∈ jacobiRightSlitDomain` satisfies `z + 1 ∈ Complex.slitPlane`. -/
theorem add_one_mem_slitPlane_of_mem_jacobiRightSlitDomain {z : ℂ}
    (hz : z ∈ jacobiRightSlitDomain) : z + (1 : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hz with him | hre
  · right; simp [him]
  · left; simp; linarith

/-- The right-slit plane `jacobiRightSlitDomain` is open in `ℂ`. -/
theorem isOpen_jacobiRightSlitDomain : IsOpen jacobiRightSlitDomain := by
  have heq : jacobiRightSlitDomain = {z : ℂ | z.im ≠ 0} ∪ {z : ℂ | 1 < z.re} := by
    ext z; simp [jacobiRightSlitDomain]
  rw [heq]
  exact (isOpen_ne.preimage Complex.continuous_im).union
    (isOpen_Ioi.preimage Complex.continuous_re)

/-- The right-slit plane `jacobiRightSlitDomain` is star-shaped about every real point `x > 1`. -/
theorem starConvex_jacobiRightSlitDomain {x : ℝ} (hx : 1 < x) :
    StarConvex ℝ (x : ℂ) jacobiRightSlitDomain := by
  intro z hz a b ha hb hab
  rw [mem_jacobiRightSlitDomain_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    right; linarith
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    rcases hz with him | hre
    · left; exact mul_ne_zero hbpos.ne' him
    · right; nlinarith [hx, ha, hb, hab]

/-- Every open ball `Metric.ball (x : ℂ) r` centered at `x : ℝ` with radius `r ≤ x - 1` lies
inside `jacobiRightSlitDomain`. -/
theorem ball_subset_jacobiRightSlitDomain {x r : ℝ} (hr : r ≤ x - 1) :
    Metric.ball (x : ℂ) r ⊆ jacobiRightSlitDomain := by
  intro z hz
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have hre : |z.re - x| < r := by
    have hle : |z.re - x| ≤ ‖z - (x : ℂ)‖ := by
      simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (x : ℂ))
    exact hle.trans_lt hz
  rw [mem_jacobiRightSlitDomain_iff]
  right
  linarith [(abs_lt.mp hre).1, hr]

/-- The complex Rodrigues kernel `z ↦ (z - 1) ^ (n + α) * (z + 1) ^ (n + β)` is holomorphic on
`jacobiRightSlitDomain`. -/
theorem differentiableOn_jacobiRightKernel (α β : ℝ) (n : ℕ) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ (z - 1) ^ ((n : ℂ) + α) * (z + 1) ^ ((n : ℂ) + β))
      jacobiRightSlitDomain := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) ^ ((n : ℂ) + α)) z :=
    (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).cpow_const
      (sub_one_mem_slitPlane_of_mem_jacobiRightSlitDomain hz)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (w + 1) ^ ((n : ℂ) + β)) z :=
    (differentiableAt_id.add (differentiableAt_const (1 : ℂ))).cpow_const
      (add_one_mem_slitPlane_of_mem_jacobiRightSlitDomain hz)
  exact (h1.mul h2).differentiableWithinAt

end SlitDomains

/-! ### Section 4: Complex-to-Real Iterated Derivative Bridge and Schläfli Integrals -/

section SchlafliIntegrals

private lemma iteratedDeriv_comp_ofReal_eq {F : ℂ → ℂ} {g : ℝ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hfg : ∀ t : ℝ, (t : ℂ) ∈ U → F (t : ℂ) = (g t : ℂ)) :
    ∀ (k : ℕ) {x : ℝ}, (x : ℂ) ∈ U →
      iteratedDeriv k F (x : ℂ) = ((iteratedDeriv k g x : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simpa [iteratedDeriv_zero] using hfg x hx
  | succ k ih =>
    intro x hx
    have hF_diff : DifferentiableAt ℂ (iteratedDeriv k F) (x : ℂ) := by
      have hcd : ContDiffOn ℂ (k + 1 : ℕ) F U := hF.contDiffOn (n := (k + 1 : ℕ)) hU
      have hdiff_within : DifferentiableOn ℂ (iteratedDerivWithin k F U) U :=
        hcd.differentiableOn_iteratedDerivWithin (by norm_cast; omega) hU.uniqueDiffOn
      have hdiff_at : DifferentiableAt ℂ (iteratedDerivWithin k F U) (x : ℂ) :=
        hdiff_within.differentiableAt (hU.mem_nhds hx)
      have heq_within : iteratedDerivWithin k F U =ᶠ[nhds (x : ℂ)] iteratedDeriv k F := by
        filter_upwards [hU.mem_nhds hx] with z hz
        exact iteratedDerivWithin_of_isOpen hU hz
      exact hdiff_at.congr_of_eventuallyEq heq_within.symm
    have h1 : HasDerivAt (fun t : ℝ ↦ iteratedDeriv k F (t : ℂ))
        (deriv (iteratedDeriv k F) (x : ℂ)) x :=
      hF_diff.hasDerivAt.comp_ofReal
    have hUreal : ∀ᶠ t : ℝ in nhds x, (t : ℂ) ∈ U :=
      Complex.continuous_ofReal.continuousAt.eventually (hU.mem_nhds hx)
    have heq : (fun t : ℝ ↦ iteratedDeriv k F (t : ℂ)) =ᶠ[nhds x]
        fun t : ℝ ↦ ((iteratedDeriv k g t : ℝ) : ℂ) := by
      filter_upwards [hUreal] with t ht
      exact ih ht
    have h2 : HasDerivAt (fun t : ℝ ↦ ((iteratedDeriv k g t : ℝ) : ℂ))
        (deriv (iteratedDeriv k F) (x : ℂ)) x :=
      h1.congr_of_eventuallyEq heq.symm
    have hre : HasDerivAt (iteratedDeriv k g)
        ((deriv (iteratedDeriv k F) (x : ℂ)).re) x := by
      simpa [Function.comp_def, Complex.reCLM_apply] using
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2)
    have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
        ((deriv (iteratedDeriv k F) (x : ℂ)).im) x := by
      simpa [Function.comp_def, Complex.imCLM_apply] using
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h2)
    have him0 : (deriv (iteratedDeriv k F) (x : ℂ)).im = 0 :=
      him.unique (hasDerivAt_const x (0 : ℝ))
    have hre_eq : deriv (iteratedDeriv k g) x = (deriv (iteratedDeriv k F) (x : ℂ)).re :=
      hre.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    apply Complex.ext
    · simp [hre_eq]
    · simp [him0]

private lemma jacobiMidKernel_ofReal (α β : ℝ) (n : ℕ) {t : ℝ}
    (ht : (t : ℂ) ∈ jacobiMidSlitDomain) :
    ((1 : ℂ) - (t : ℂ)) ^ ((n : ℂ) + α) * ((1 : ℂ) + (t : ℂ)) ^ ((n : ℂ) + β) =
      (((1 - t) ^ (α + n) * (1 + t) ^ (β + n) : ℝ) : ℂ) := by
  rw [mem_jacobiMidSlitDomain_iff] at ht
  have hIoo : -1 < t ∧ t < 1 := by
    rcases ht with him | hre
    · simp at him
    · exact hre
  have h1t : 0 ≤ 1 - t := by linarith [hIoo.2]
  have ht1 : 0 ≤ 1 + t := by linarith [hIoo.1]
  have hL : ((1 : ℂ) - (t : ℂ)) ^ ((n : ℂ) + α) = (((1 - t) ^ (α + n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      show (n : ℂ) + (α : ℂ) = ((α + n : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow h1t]
  have hR : ((1 : ℂ) + (t : ℂ)) ^ ((n : ℂ) + β) = (((1 + t) ^ (β + n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,
      show (n : ℂ) + (β : ℂ) = ((β + n : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow ht1]
  rw [hL, hR, Complex.ofReal_mul]

private lemma jacobiRightKernel_ofReal (α β : ℝ) (n : ℕ) {t : ℝ}
    (ht : (t : ℂ) ∈ jacobiRightSlitDomain) :
    ((t : ℂ) - (1 : ℂ)) ^ ((n : ℂ) + α) * ((t : ℂ) + (1 : ℂ)) ^ ((n : ℂ) + β) =
      (((t - 1) ^ (α + n) * (t + 1) ^ (β + n) : ℝ) : ℂ) := by
  rw [mem_jacobiRightSlitDomain_iff] at ht
  have h1t : 1 < t := by
    rcases ht with him | hre
    · simp at him
    · exact hre
  have ht1 : 0 ≤ t - 1 := by linarith
  have ht2 : 0 ≤ t + 1 := by linarith
  have hL : ((t : ℂ) - (1 : ℂ)) ^ ((n : ℂ) + α) = (((t - 1) ^ (α + n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      show (n : ℂ) + (α : ℂ) = ((α + n : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow ht1]
  have hR : ((t : ℂ) + (1 : ℂ)) ^ ((n : ℂ) + β) = (((t + 1) ^ (β + n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,
      show (n : ℂ) + (β : ℂ) = ((β + n : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow ht2]
  rw [hL, hR, Complex.ofReal_mul]

private lemma iteratedDeriv_jacobiMidKernel_of_mem_Ioo (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv n (fun z : ℂ ↦ (1 - z) ^ ((n : ℂ) + α) * (1 + z) ^ ((n : ℂ) + β)) (x : ℂ) =
      ((iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x : ℝ) : ℂ) :=
  iteratedDeriv_comp_ofReal_eq isOpen_jacobiMidSlitDomain
    (differentiableOn_jacobiMidKernel α β n) (fun _ ht ↦ jacobiMidKernel_ofReal α β n ht) n
    (mem_jacobiMidSlitDomain_iff.mpr (Or.inr ⟨hx.1, hx.2⟩))

private lemma iteratedDeriv_jacobiRightKernel_of_one_lt (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : 1 < x) :
    iteratedDeriv n (fun z : ℂ ↦ (z - 1) ^ ((n : ℂ) + α) * (z + 1) ^ ((n : ℂ) + β)) (x : ℂ) =
      ((iteratedDeriv n (fun t : ℝ ↦ (t - 1) ^ (α + n) * (t + 1) ^ (β + n)) x : ℝ) : ℂ) :=
  iteratedDeriv_comp_ofReal_eq isOpen_jacobiRightSlitDomain
    (differentiableOn_jacobiRightKernel α β n) (fun _ ht ↦ jacobiRightKernel_ofReal α β n ht) n
    (mem_jacobiRightSlitDomain_iff.mpr (Or.inr hx))

private lemma schlafli_mid_algebra (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    {Ival : ℂ}
    (hI : Ival = 2 * (Real.pi : ℂ) * Complex.I *
      (iteratedDeriv n (fun z : ℂ ↦ (1 - z) ^ ((n : ℂ) + α) * (1 + z) ^ ((n : ℂ) + β)) (x : ℂ) /
        (n ! : ℂ))) :
    (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
      ((-1 : ℂ) ^ n * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ))) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) * Ival := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hrod := jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv α β n hx
  rw [jacobiWeight_def] at hrod
  have hrodC :
      (((1 - x) ^ α : ℝ) : ℂ) * (((1 + x) ^ β : ℝ) : ℂ) *
          (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
        (-1 : ℂ) ^ n / ((2 : ℂ) ^ n * (n ! : ℂ)) *
          ((iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x : ℝ) : ℂ) := by
    have h := congrArg (Complex.ofReal) hrod
    simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_natCast] using h
  rw [iteratedDeriv_jacobiMidKernel_of_mem_Ioo α β n hx] at hI
  have hpow1 : (((1 - x : ℝ) : ℂ)) ^ (-(α : ℂ)) * (((1 - x) ^ α : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_cpow h1x.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h1x.ne'),
      neg_add_cancel, Complex.cpow_zero]
  have hpow2 : (((1 + x : ℝ) : ℂ)) ^ (-(β : ℂ)) * (((1 + x) ^ β : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_cpow hx1.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx1.ne'),
      neg_add_cancel, Complex.cpow_zero]
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hIne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hval : (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
      (((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ))) *
        ((-1 : ℂ) ^ n / ((2 : ℂ) ^ n * (n ! : ℂ)) *
          ((iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x : ℝ) : ℂ)) := by
    rw [← hrodC]
    calc (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ)
        = ((((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * (((1 - x) ^ α : ℝ) : ℂ)) *
            (((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * (((1 + x) ^ β : ℝ) : ℂ))) *
              (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) := by rw [hpow1, hpow2, mul_one, one_mul]
      _ = _ := by ring
  rw [hval, hI, pow_succ]
  field_simp [h2ne, hfne, hpi, hIne]

private lemma schlafli_right_algebra (α β : ℝ) (n : ℕ) {x : ℝ} (hx : 1 < x)
    {Ival : ℂ}
    (hI : Ival = 2 * (Real.pi : ℂ) * Complex.I *
      (iteratedDeriv n (fun z : ℂ ↦ (z - 1) ^ ((n : ℂ) + α) * (z + 1) ^ ((n : ℂ) + β)) (x : ℂ) /
        (n ! : ℂ))) :
    (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
      (((x - 1 : ℝ) : ℂ) ^ (-(α : ℂ)) * ((x + 1 : ℝ) : ℂ) ^ (-(β : ℂ))) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) * Ival := by
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hx2 : 0 < x + 1 := by linarith
  have hrod := jacobiPoly_eq_iteratedDeriv_of_one_lt α β n hx
  have hrodC :
      (((x - 1) ^ α : ℝ) : ℂ) * (((x + 1) ^ β : ℝ) : ℂ) *
          (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
        (1 : ℂ) / ((2 : ℂ) ^ n * (n ! : ℂ)) *
          ((iteratedDeriv n (fun t : ℝ ↦ (t - 1) ^ (α + n) * (t + 1) ^ (β + n)) x : ℝ) : ℂ) := by
    have h := congrArg (Complex.ofReal) hrod
    simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_natCast] using h
  rw [iteratedDeriv_jacobiRightKernel_of_one_lt α β n hx] at hI
  have hpow1 : (((x - 1 : ℝ) : ℂ)) ^ (-(α : ℂ)) * (((x - 1) ^ α : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_cpow hx1.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx1.ne'),
      neg_add_cancel, Complex.cpow_zero]
  have hpow2 : (((x + 1 : ℝ) : ℂ)) ^ (-(β : ℂ)) * (((x + 1) ^ β : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_cpow hx2.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx2.ne'),
      neg_add_cancel, Complex.cpow_zero]
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hIne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hval : (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
      (((x - 1 : ℝ) : ℂ) ^ (-(α : ℂ)) * ((x + 1 : ℝ) : ℂ) ^ (-(β : ℂ))) *
        ((1 : ℂ) / ((2 : ℂ) ^ n * (n ! : ℂ)) *
          ((iteratedDeriv n (fun t : ℝ ↦ (t - 1) ^ (α + n) * (t + 1) ^ (β + n)) x : ℝ) : ℂ)) := by
    rw [← hrodC]
    calc (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ)
        = ((((x - 1 : ℝ) : ℂ) ^ (-(α : ℂ)) * (((x - 1) ^ α : ℝ) : ℂ)) *
            (((x + 1 : ℝ) : ℂ) ^ (-(β : ℂ)) * (((x + 1) ^ β : ℝ) : ℂ))) *
              (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) := by rw [hpow1, hpow2, mul_one, one_mul]
      _ = _ := by ring
  rw [hval, hI, pow_succ]
  field_simp [h2ne, hfne, hpi, hIne]

/-- **Schläfli's contour integral representation on `(-1, 1)` for a closed piecewise-`C¹` curve**:
for any `α β : ℝ`, `n : ℕ`, `x ∈ (-1, 1)`, and any closed piecewise-`C¹` curve `γ` in
`jacobiMidSlitDomain` avoiding `x` with `windingNumber γ a b x = 1`,
`P_n^{(α, β)}(x) = ((-1)^n (1 - x)^{-α} (1 + x)^{-β} / (2^{n + 1} π i))
  ∮_γ ((1 - z)^{n + α} (1 + z)^{n + β} / (z - x)^{n + 1}) dz`. -/
theorem jacobiPoly_eval_eq_schlafli_curve_of_mem_Ioo (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ jacobiMidSlitDomain) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ (x : ℂ))
    (hwind : TauCeti.Contour.windingNumber γ a b (x : ℂ) = 1) :
    (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
      ((-1 : ℂ) ^ n * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ))) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
        ∫ t in a..b, deriv γ t •
          (((1 - γ t) ^ ((n : ℂ) + α) * (1 + γ t) ^ ((n : ℂ) + β)) /
            (γ t - (x : ℂ)) ^ (n + 1)) := by
  have hcif := TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_starConvex
    (starConvex_jacobiMidSlitDomain hx) isOpen_jacobiMidSlitDomain
    (differentiableOn_jacobiMidKernel α β n) hγ.absolutelyContinuousOnInterval hγΩ hclosed hoff n
  rw [hwind, mul_one] at hcif
  exact schlafli_mid_algebra α β n hx hcif

/-- **Schläfli's contour integral representation on `(-1, 1)` for a contour cycle**:
for any `α β : ℝ`, `n : ℕ`, `x ∈ (-1, 1)`, and any contour cycle `Γ` in `jacobiMidSlitDomain`
avoiding `x` with `Cycle.windingNumber x Γ = 1`,
`P_n^{(α, β)}(x) = ((-1)^n (1 - x)^{-α} (1 + x)^{-β} / (2^{n + 1} π i))
  ∮_Γ ((1 - z)^{n + α} (1 + z)^{n + β} / (z - x)^{n + 1}) dz`. -/
theorem jacobiPoly_eval_eq_schlafli_cycle_of_mem_Ioo (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) {Γ : Cycle} (hΓΩ : Cycle.IsIn Γ jacobiMidSlitDomain)
    (hoff : (x : ℂ) ∉ Cycle.trace Γ) (hwind : Cycle.windingNumber (x : ℂ) Γ = 1) :
    (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
      ((-1 : ℂ) ^ n * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ))) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
        Cycle.integral
          (fun z : ℂ ↦ ((1 - z) ^ ((n : ℂ) + α) * (1 + z) ^ ((n : ℂ) + β)) /
            (z - (x : ℂ)) ^ (n + 1)) Γ := by
  have hnull := Cycle.isNullHomologous_of_starConvex (starConvex_jacobiMidSlitDomain hx) hΓΩ
  have hcif := Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous
    isOpen_jacobiMidSlitDomain (differentiableOn_jacobiMidKernel α β n) hΓΩ hnull hoff n
  rw [hwind, mul_one] at hcif
  exact schlafli_mid_algebra α β n hx hcif

/-- **Schläfli's circle integral representation on `(-1, 1)`**: for any `α β : ℝ`, `n : ℕ`,
`x ∈ (-1, 1)`, and radius `0 < r < min (1 - x) (1 + x)`,
`P_n^{(α, β)}(x) = ((-1)^n (1 - x)^{-α} (1 + x)^{-β} / (2^{n + 1} π i))
  ∮_{C(x, r)} ((1 - z)^{n + α} (1 + z)^{n + β} / (z - x)^{n + 1}) dz`. -/
theorem jacobiPoly_eval_eq_schlafli_circle_of_mem_Ioo (α β : ℝ) (n : ℕ) {x r : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hr0 : 0 < r) (hr : r < min (1 - x) (1 + x)) :
    (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
      ((-1 : ℂ) ^ n * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ))) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
        ∮ z in C((x : ℂ), r),
          ((1 - z) ^ ((n : ℂ) + α) * (1 + z) ^ ((n : ℂ) + β)) /
            (z - (x : ℂ)) ^ (n + 1) := by
  have hIn : Cycle.IsIn (circleCycle (x : ℂ) r) jacobiMidSlitDomain := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr0]
    intro z hz
    refine ball_subset_jacobiMidSlitDomain (x := x) (r := min (1 - x) (1 + x)) le_rfl ?_
    rw [Metric.mem_ball]
    rw [Metric.mem_sphere] at hz
    linarith
  have hoff : (x : ℂ) ∉ Cycle.trace (circleCycle (x : ℂ) r) := by
    rw [Cycle.trace_circleCycle, abs_of_pos hr0, Metric.mem_sphere, dist_self]
    exact hr0.ne
  have hwind : Cycle.windingNumber (x : ℂ) (circleCycle (x : ℂ) r) = 1 :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr0)
  simpa [Cycle.integral_circleCycle] using
    jacobiPoly_eval_eq_schlafli_cycle_of_mem_Ioo α β n hx hIn hoff hwind

/-- **Schläfli's contour integral representation on `(1, ∞)` for a closed piecewise-`C¹` curve**:
for any `α β : ℝ`, `n : ℕ`, `1 < x`, and any closed piecewise-`C¹` curve `γ` in
`jacobiRightSlitDomain` avoiding `x` with `windingNumber γ a b x = 1`,
`P_n^{(α, β)}(x) = ((x - 1)^{-α} (x + 1)^{-β} / (2^{n + 1} π i))
  ∮_γ ((z - 1)^{n + α} (z + 1)^{n + β} / (z - x)^{n + 1}) dz`. -/
theorem jacobiPoly_eval_eq_schlafli_curve_of_one_lt (α β : ℝ) (n : ℕ) {x : ℝ} (hx : 1 < x)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ jacobiRightSlitDomain) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ (x : ℂ))
    (hwind : TauCeti.Contour.windingNumber γ a b (x : ℂ) = 1) :
    (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
      (((x - 1 : ℝ) : ℂ) ^ (-(α : ℂ)) * ((x + 1 : ℝ) : ℂ) ^ (-(β : ℂ))) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
        ∫ t in a..b, deriv γ t •
          (((γ t - 1) ^ ((n : ℂ) + α) * (γ t + 1) ^ ((n : ℂ) + β)) /
            (γ t - (x : ℂ)) ^ (n + 1)) := by
  have hcif := TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_starConvex
    (starConvex_jacobiRightSlitDomain hx) isOpen_jacobiRightSlitDomain
    (differentiableOn_jacobiRightKernel α β n) hγ.absolutelyContinuousOnInterval hγΩ hclosed hoff n
  rw [hwind, mul_one] at hcif
  exact schlafli_right_algebra α β n hx hcif

/-- **Schläfli's contour integral representation on `(1, ∞)` for a contour cycle**:
for any `α β : ℝ`, `n : ℕ`, `1 < x`, and any contour cycle `Γ` in `jacobiRightSlitDomain`
avoiding `x` with `Cycle.windingNumber x Γ = 1`,
`P_n^{(α, β)}(x) = ((x - 1)^{-α} (x + 1)^{-β} / (2^{n + 1} π i))
  ∮_Γ ((z - 1)^{n + α} (z + 1)^{n + β} / (z - x)^{n + 1}) dz`. -/
theorem jacobiPoly_eval_eq_schlafli_cycle_of_one_lt (α β : ℝ) (n : ℕ) {x : ℝ} (hx : 1 < x)
    {Γ : Cycle} (hΓΩ : Cycle.IsIn Γ jacobiRightSlitDomain)
    (hoff : (x : ℂ) ∉ Cycle.trace Γ) (hwind : Cycle.windingNumber (x : ℂ) Γ = 1) :
    (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
      (((x - 1 : ℝ) : ℂ) ^ (-(α : ℂ)) * ((x + 1 : ℝ) : ℂ) ^ (-(β : ℂ))) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
        Cycle.integral
          (fun z : ℂ ↦ ((z - 1) ^ ((n : ℂ) + α) * (z + 1) ^ ((n : ℂ) + β)) /
            (z - (x : ℂ)) ^ (n + 1)) Γ := by
  have hnull := Cycle.isNullHomologous_of_starConvex (starConvex_jacobiRightSlitDomain hx) hΓΩ
  have hcif := Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous
    isOpen_jacobiRightSlitDomain (differentiableOn_jacobiRightKernel α β n) hΓΩ hnull hoff n
  rw [hwind, mul_one] at hcif
  exact schlafli_right_algebra α β n hx hcif

/-- **Schläfli's circle integral representation on `(1, ∞)`**: for any `α β : ℝ`, `n : ℕ`,
`1 < x`, and radius `0 < r < x - 1`,
`P_n^{(α, β)}(x) = ((x - 1)^{-α} (x + 1)^{-β} / (2^{n + 1} π i))
  ∮_{C(x, r)} ((z - 1)^{n + α} (z + 1)^{n + β} / (z - x)^{n + 1}) dz`. -/
theorem jacobiPoly_eval_eq_schlafli_circle_of_one_lt (α β : ℝ) (n : ℕ) {x r : ℝ}
    (hx : 1 < x) (hr0 : 0 < r) (hr : r < x - 1) :
    (((jacobiPoly ℝ α β n).eval x : ℝ) : ℂ) =
      (((x - 1 : ℝ) : ℂ) ^ (-(α : ℂ)) * ((x + 1 : ℝ) : ℂ) ^ (-(β : ℂ))) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
        ∮ z in C((x : ℂ), r),
          ((z - 1) ^ ((n : ℂ) + α) * (z + 1) ^ ((n : ℂ) + β)) /
            (z - (x : ℂ)) ^ (n + 1) := by
  have hIn : Cycle.IsIn (circleCycle (x : ℂ) r) jacobiRightSlitDomain := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr0]
    intro z hz
    refine ball_subset_jacobiRightSlitDomain (x := x) (r := x - 1) le_rfl ?_
    rw [Metric.mem_ball]
    rw [Metric.mem_sphere] at hz
    linarith
  have hoff : (x : ℂ) ∉ Cycle.trace (circleCycle (x : ℂ) r) := by
    rw [Cycle.trace_circleCycle, abs_of_pos hr0, Metric.mem_sphere, dist_self]
    exact hr0.ne
  have hwind : Cycle.windingNumber (x : ℂ) (circleCycle (x : ℂ) r) = 1 :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr0)
  simpa [Cycle.integral_circleCycle] using
    jacobiPoly_eval_eq_schlafli_cycle_of_one_lt α β n hx hIn hoff hwind

end SchlafliIntegrals

/-! ### Section 5: Concrete Witnesses -/

section Witnesses

/-- Concrete `n = 0` Schläfli circle witness on `(-1, 1)` at `x = 0`, `r = 1/2`:
`∮_{C(0, 1/2)} ((1 - z)^α (1 + z)^β / z) dz = 2 π i`. -/
theorem jacobiPoly_zero_schlafli_circle_of_mem_Ioo (α β : ℝ) :
    (∮ z in C((0 : ℂ), (1 / 2 : ℝ)),
      ((1 - z) ^ (α : ℂ) * (1 + z) ^ (β : ℂ)) / z) = 2 * (Real.pi : ℂ) * Complex.I := by
  have hx : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have h := jacobiPoly_eval_eq_schlafli_circle_of_mem_Ioo α β 0 (r := (1 / 2 : ℝ))
    hx (by norm_num) (by norm_num)
  simp only [jacobiPoly_zero, eval_one, Complex.ofReal_one, pow_zero, one_mul, sub_zero, add_zero,
    Complex.one_cpow, zero_add, Nat.cast_zero, pow_one, Complex.ofReal_zero] at h
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h' : (1 : ℂ) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ z in C((0 : ℂ), (1 / 2 : ℝ)), ((1 - z) ^ (α : ℂ) * (1 + z) ^ (β : ℂ)) / z := by
    simpa [one_div] using h
  have hmul := congrArg (2 * (Real.pi : ℂ) * Complex.I * ·) h'
  rw [mul_one, mul_inv_cancel_left₀ h2piI] at hmul
  exact hmul.symm

/-- Concrete `n = 1` Schläfli circle witness on `(-1, 1)` at `x = 0`, `r = 1/2`:
`((-1) / (4 π i)) ∮_{C(0, 1/2)} ((1 - z)^{1 + α} (1 + z)^{1 + β} / z^2) dz = (α - β) / 2`. -/
theorem jacobiPoly_one_schlafli_circle_of_mem_Ioo (α β : ℝ) :
    (((-1 : ℂ) / (4 * (Real.pi : ℂ) * Complex.I)) *
      ∮ z in C((0 : ℂ), (1 / 2 : ℝ)),
        ((1 - z) ^ (1 + (α : ℂ)) * (1 + z) ^ (1 + (β : ℂ))) / z ^ 2) =
      (((α - β) / 2 : ℝ) : ℂ) := by
  have hx : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have h := jacobiPoly_eval_eq_schlafli_circle_of_mem_Ioo α β 1 (r := (1 / 2 : ℝ))
    hx (by norm_num) (by norm_num)
  rw [jacobiPoly_one] at h
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, sub_zero, add_zero,
    Complex.ofReal_one, Complex.one_cpow, mul_one, pow_one, Nat.cast_one,
    Complex.ofReal_zero] at h
  have h4 : (2 : ℂ) ^ (1 + 1) = 4 := by norm_num
  rw [h4] at h
  exact h.symm

/-- Concrete `n = 0` Schläfli circle witness on `(1, ∞)` at `x = 2`, `r = 1/2`:
`∮_{C(2, 1/2)} ((z - 1)^α (z + 1)^β / (z - 2)) dz = 2 π i * 3^β`. -/
theorem jacobiPoly_zero_schlafli_circle_of_one_lt (α β : ℝ) :
    (∮ z in C((2 : ℂ), (1 / 2 : ℝ)),
      ((z - 1) ^ (α : ℂ) * (z + 1) ^ (β : ℂ)) / (z - 2)) =
      2 * (Real.pi : ℂ) * Complex.I * ((3 : ℂ) ^ (β : ℂ)) := by
  have hx : (1 : ℝ) < 2 := by norm_num
  have h := jacobiPoly_eval_eq_schlafli_circle_of_one_lt α β 0 (r := (1 / 2 : ℝ))
    hx (by norm_num) (by norm_num)
  simp only [jacobiPoly_zero, eval_one, Complex.ofReal_one, Nat.cast_zero, zero_add, pow_one,
    Complex.ofReal_ofNat] at h
  have h21 : ((2 - 1 : ℝ) : ℂ) = 1 := by norm_num
  have h22 : ((2 + 1 : ℝ) : ℂ) = 3 := by norm_num
  rw [h21, h22, Complex.one_cpow, one_mul] at h
  have h3ne : (3 : ℂ) ≠ 0 := by norm_num
  have hpow : (3 : ℂ) ^ (β : ℂ) * (3 : ℂ) ^ (-(β : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ h3ne, add_neg_cancel, Complex.cpow_zero]
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (fun w : ℂ ↦ 2 * (Real.pi : ℂ) * Complex.I * (3 : ℂ) ^ (β : ℂ) * w) h
  rw [mul_one] at hmul
  calc (∮ z in C((2 : ℂ), (1 / 2 : ℝ)),
        ((z - 1) ^ (α : ℂ) * (z + 1) ^ (β : ℂ)) / (z - 2))
      = (2 * (Real.pi : ℂ) * Complex.I * (3 : ℂ) ^ (β : ℂ)) *
          ((3 : ℂ) ^ (-(β : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I) *
            ∮ z in C((2 : ℂ), (1 / 2 : ℝ)),
              ((z - 1) ^ (α : ℂ) * (z + 1) ^ (β : ℂ)) / (z - 2)) := by
        have hcancel : (2 * (Real.pi : ℂ) * Complex.I * (3 : ℂ) ^ (β : ℂ)) *
            ((3 : ℂ) ^ (-(β : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
          calc (2 * (Real.pi : ℂ) * Complex.I * (3 : ℂ) ^ (β : ℂ)) *
                ((3 : ℂ) ^ (-(β : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I))
              = ((2 * (Real.pi : ℂ) * Complex.I) / (2 * (Real.pi : ℂ) * Complex.I)) *
                  ((3 : ℂ) ^ (β : ℂ) * (3 : ℂ) ^ (-(β : ℂ))) := by ring
            _ = 1 := by rw [div_self h2piI, hpow, mul_one]
        rw [← mul_assoc, hcancel, one_mul]
    _ = 2 * (Real.pi : ℂ) * Complex.I * (3 : ℂ) ^ (β : ℂ) := hmul.symm

/-- Concrete `n = 1` Schläfli circle witness on `(1, ∞)` at `x = 2`, `r = 1/2`, `α = β = 0`:
`(1 / (4 π i)) ∮_{C(2, 1/2)} ((z - 1) (z + 1) / (z - 2)^2) dz = 2`, matching `P_1^{(0, 0)}(2)`. -/
theorem jacobiPoly_one_schlafli_circle_of_one_lt :
    (((1 : ℂ) / (4 * (Real.pi : ℂ) * Complex.I)) *
      ∮ z in C((2 : ℂ), (1 / 2 : ℝ)),
        ((z - 1) ^ (1 : ℂ) * (z + 1) ^ (1 : ℂ)) / (z - 2) ^ 2) = 2 := by
  have hx : (1 : ℝ) < 2 := by norm_num
  have h := jacobiPoly_eval_eq_schlafli_circle_of_one_lt 0 0 1 (r := (1 / 2 : ℝ))
    hx (by norm_num) (by norm_num)
  rw [jacobiPoly_one] at h
  simp only [eval_add, eval_mul, eval_C, eval_X, Complex.ofReal_zero, neg_zero, Complex.cpow_zero,
    mul_one, Nat.cast_one, add_zero, Complex.ofReal_ofNat] at h
  have hlhs : (((0 + 2) / 2 * 2 + (0 - 0) / 2 : ℝ) : ℂ) = 2 := by norm_num
  have h4 : (2 : ℂ) ^ (1 + 1) = 4 := by norm_num
  rw [hlhs, h4] at h
  exact h.symm

end Witnesses

end Polynomial
