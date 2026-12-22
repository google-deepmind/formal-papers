module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Radial Weights and Peak Estimates for Harmonic $\alpha$-Bloch Monomials

This module develops the real-analytic estimates for the radial weight function
$$H_{n, \alpha}(x) = x^{n - 1}(1 - x^2)^\alpha \qquad (n \ge 1,\ \alpha > 0,\ x \in [0, 1])$$
governing the Wirtinger derivative norm of the harmonic monomials $u_n(z) = z^n + \bar{z}^n$ on
the unit disc $\mathbb{D}$. It establishes closed-form formulas at the radial peaks
$r_n = \sqrt{(n - 1)/(n - 1 + 2\alpha)}$ (with $r_1 = 0$), unimodality on $[0, 1]$,
asymptotics $n^\alpha H_{n, \alpha}(r_n) \to (2\alpha / e)^\alpha$ and
$H_{n, \alpha}(r_{n+1}) / H_{n, \alpha}(r_n) \to 1$, uniform positivity of that ratio, and the
lacunary geometric summation bound used for weak-null Cesàro annihilation.

## Main declarations

* `Complex.harmonicBlochRadialWeight`, `Complex.harmonicBlochRadialWeight_def`,
  `Complex.harmonicBlochRadialWeight_apply`, `Complex.harmonicBlochRadialWeight_nonneg`:
  definition, simplification API, and nonnegativity on `[0, 1]`.
* `Complex.harmonicBlochRadialPeak`, `Complex.harmonicBlochRadialPeak_def`,
  `Complex.harmonicBlochRadialPeak_one`, `Complex.harmonicBlochRadialPeak_of_two_le`,
  `Complex.harmonicBlochRadialPeak_nonneg`, `Complex.harmonicBlochRadialPeak_lt_one`,
  `Complex.harmonicBlochRadialPeak_mono`, `Complex.harmonicBlochRadialPeak_lt_succ`:
  the radial peak sequence $r_n$, bounds in $[0, 1)$, and strict monotonicity for $n \ge 1$.
* `Complex.harmonicBlochRadialWeight_peak_one`,
  `Complex.harmonicBlochRadialWeight_peak_of_two_le`,
  `Complex.harmonicBlochRadialWeight_peak_succ`: closed-form values at $r_n$ and $r_{n+1}$.
* `Complex.monotoneOn_harmonicBlochRadialWeight_left`,
  `Complex.antitoneOn_harmonicBlochRadialWeight_right`,
  `Complex.isMaxOn_harmonicBlochRadialWeight_peak`, `Complex.harmonicBlochRadialWeight_le_peak`,
  `Complex.antitoneOn_harmonicBlochRadialWeight_peak_interval`,
  `Complex.isMinOn_harmonicBlochRadialWeight_peak_succ`,
  `Complex.harmonicBlochRadialWeight_peak_pos`, `Complex.harmonicBlochRadialWeight_peak_succ_pos`:
  unimodality, global maximum at $r_n$, minimum on $[r_n, r_{n+1}]$ at $r_{n+1}$, and positivity.
* `Complex.tendsto_rpow_mul_harmonicBlochRadialWeight_peak`,
  `Complex.tendsto_rpow_mul_harmonicBlochRadialWeight_peak_succ`,
  `Complex.tendsto_harmonicBlochRadialWeight_peak_succ_div_peak`,
  `Complex.exists_pos_le_harmonicBlochRadialWeight_peak_succ_div_peak`: peak asymptotics and
  uniform lower bound on $H_{n, \alpha}(r_{n+1}) / H_{n, \alpha}(r_n)$.
* `Complex.const_mul_rpow_neg_le_harmonicBlochRadialWeight_peak`,
  `Complex.harmonicBlochRadialWeight_le_one_sub_sq_rpow_mul_exp`,
  `Complex.exists_lacunary_sum_harmonicBlochRadialWeight_div_peak_le`: uniform lacunary Cesàro
  summation bound for $H_{m_k, \alpha}(x) / H_{m_k, \alpha}(r_{m_k})$ with $m_{k+1} \ge 2 m_k$.

## References

* Y. Estaremi, S. Esmaeili, A. Ebadian, *Essential norm of composition operators Harmonic Bloch
  spaces*, arXiv:2202.04326 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Real

namespace Complex

/-! ### 1. Radial Weight and Peak Sequence -/

/-- Radial weight $H_{n, \alpha}(x) = x^{n - 1} (1 - x^2)^\alpha$ associated with the harmonic
monomials $z^n + \bar{z}^n$ in the harmonic $\alpha$-Bloch norm. -/
noncomputable def harmonicBlochRadialWeight (n : ℕ) (α x : ℝ) : ℝ :=
  x ^ (n - 1) * (1 - x ^ 2) ^ α

/-- Function-level unfolding lemma for `Complex.harmonicBlochRadialWeight`. -/
theorem harmonicBlochRadialWeight_def (n : ℕ) (α : ℝ) :
    harmonicBlochRadialWeight n α = fun x : ℝ ↦ x ^ (n - 1) * (1 - x ^ 2) ^ α := rfl

/-- Pointwise unfolding lemma for `Complex.harmonicBlochRadialWeight`. -/
@[simp, grind =]
theorem harmonicBlochRadialWeight_apply (n : ℕ) (α x : ℝ) :
    harmonicBlochRadialWeight n α x = x ^ (n - 1) * (1 - x ^ 2) ^ α := rfl

/-- Nonnegativity of `Complex.harmonicBlochRadialWeight` on `[0, 1]`. -/
theorem harmonicBlochRadialWeight_nonneg {n : ℕ} {α x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ harmonicBlochRadialWeight n α x := by
  rw [harmonicBlochRadialWeight_apply]
  refine mul_nonneg (pow_nonneg hx0 _) (Real.rpow_nonneg ?_ α)
  nlinarith

/-- Strict positivity of `Complex.harmonicBlochRadialWeight` on `(0, 1)`. -/
theorem harmonicBlochRadialWeight_pos {n : ℕ} {α x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < harmonicBlochRadialWeight n α x := by
  rw [harmonicBlochRadialWeight_apply]
  refine mul_pos (pow_pos hx0 _) (Real.rpow_pos_of_pos ?_ α)
  nlinarith

/-- Continuity of `Complex.harmonicBlochRadialWeight n α` on `ℝ` for `0 ≤ α`. -/
theorem continuous_harmonicBlochRadialWeight (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    Continuous (harmonicBlochRadialWeight n α) := by
  rw [harmonicBlochRadialWeight_def]
  exact (continuous_pow (n - 1)).mul
    ((Real.continuous_rpow_const hα).comp (continuous_const.sub (continuous_pow 2)))

/-- Radial peak $r_n(\alpha)$ maximizing $x \mapsto x^{n-1}(1 - x^2)^\alpha$ on $[0, 1]$, given
by $0$ for $n \le 1$ and $\sqrt{(n - 1) / (n - 1 + 2\alpha)}$ for $n \ge 2$. -/
noncomputable def harmonicBlochRadialPeak (n : ℕ) (α : ℝ) : ℝ :=
  if n ≤ 1 then 0 else Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α))

/-- Unfolding lemma for `Complex.harmonicBlochRadialPeak`. -/
theorem harmonicBlochRadialPeak_def (n : ℕ) (α : ℝ) :
    harmonicBlochRadialPeak n α =
      if n ≤ 1 then 0 else Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α)) := rfl

/-- At `n = 0`, the radial peak equals `0`. -/
@[simp]
theorem harmonicBlochRadialPeak_zero (α : ℝ) : harmonicBlochRadialPeak 0 α = 0 := by
  simp [harmonicBlochRadialPeak_def]

/-- At `n = 1`, the radial peak equals `0`. -/
@[simp]
theorem harmonicBlochRadialPeak_one (α : ℝ) : harmonicBlochRadialPeak 1 α = 0 := by
  simp [harmonicBlochRadialPeak_def]

/-- Closed form for `Complex.harmonicBlochRadialPeak` when `2 ≤ n`. -/
theorem harmonicBlochRadialPeak_of_two_le {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    harmonicBlochRadialPeak n α = Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α)) := by
  rw [harmonicBlochRadialPeak_def, ite_eq_right_iff]
  intro h
  omega

/-- Nonnegativity of `Complex.harmonicBlochRadialPeak`. -/
theorem harmonicBlochRadialPeak_nonneg (n : ℕ) (α : ℝ) : 0 ≤ harmonicBlochRadialPeak n α := by
  rw [harmonicBlochRadialPeak_def]
  split_ifs
  · exact le_rfl
  · exact Real.sqrt_nonneg _

/-- Strict positivity of `Complex.harmonicBlochRadialPeak n α` for `2 ≤ n` and `0 < α`. -/
theorem harmonicBlochRadialPeak_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    0 < harmonicBlochRadialPeak n α := by
  rw [harmonicBlochRadialPeak_of_two_le hn α]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- Strict upper bound `harmonicBlochRadialPeak n α < 1` for `0 < α`. -/
theorem harmonicBlochRadialPeak_lt_one (n : ℕ) {α : ℝ} (hα : 0 < α) :
    harmonicBlochRadialPeak n α < 1 := by
  by_cases hn : n ≤ 1
  · rw [harmonicBlochRadialPeak_def, ite_eq_left_iff.mpr (fun h ↦ (h hn).elim)]
    exact zero_lt_one
  · have hn2 : 2 ≤ n := by omega
    rw [harmonicBlochRadialPeak_of_two_le hn2 α]
    conv_rhs => rw [← Real.sqrt_one]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith)) ?_
    rw [div_lt_one (by linarith)]
    linarith

/-- Non-strict upper bound `harmonicBlochRadialPeak n α ≤ 1` for `0 < α`. -/
theorem harmonicBlochRadialPeak_le_one (n : ℕ) {α : ℝ} (hα : 0 < α) :
    harmonicBlochRadialPeak n α ≤ 1 :=
  (harmonicBlochRadialPeak_lt_one n hα).le

/-- Square of `Complex.harmonicBlochRadialPeak` for `2 ≤ n` and `0 < α`. -/
theorem harmonicBlochRadialPeak_sq_of_two_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    harmonicBlochRadialPeak n α ^ 2 = ((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α) := by
  rw [harmonicBlochRadialPeak_of_two_le hn α, Real.sq_sqrt]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact div_nonneg (by linarith) (by linarith)

/-- Strict step monotonicity `r_n < r_{n + 1}` for `1 ≤ n` and `0 < α`. -/
theorem harmonicBlochRadialPeak_lt_succ {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    harmonicBlochRadialPeak n α < harmonicBlochRadialPeak (n + 1) α := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [harmonicBlochRadialPeak_one]
    exact harmonicBlochRadialPeak_pos (by omega) hα
  · have hn2' : 2 ≤ n := hn2
    rw [harmonicBlochRadialPeak_of_two_le hn2' α, harmonicBlochRadialPeak_of_two_le (by omega) α]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
      linarith
    have hden1 : 0 < (n : ℝ) - 1 + 2 * α := by linarith
    have hden2 : 0 < ((n + 1 : ℕ) : ℝ) - 1 + 2 * α := by push_cast; linarith
    refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) hden1.le) ?_
    rw [div_lt_div_iff₀ hden1 hden2]
    push_cast
    nlinarith

/-- Step monotonicity `r_n ≤ r_{n + 1}` for `1 ≤ n` and `0 < α`. -/
theorem harmonicBlochRadialPeak_mono {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    harmonicBlochRadialPeak n α ≤ harmonicBlochRadialPeak (n + 1) α :=
  (harmonicBlochRadialPeak_lt_succ hn hα).le

/-- Global monotonicity of `n ↦ harmonicBlochRadialPeak n α` on `ℕ` for `0 < α`. -/
theorem monotone_harmonicBlochRadialPeak {α : ℝ} (hα : 0 < α) :
    Monotone (fun n : ℕ ↦ harmonicBlochRadialPeak n α) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact harmonicBlochRadialPeak_mono hn hα

/-- Strict monotonicity of `n ↦ harmonicBlochRadialPeak n α` on `{n : ℕ | 1 ≤ n}` for
`0 < α`. -/
theorem strictMonoOn_harmonicBlochRadialPeak {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun n : ℕ ↦ harmonicBlochRadialPeak n α) {n : ℕ | 1 ≤ n} := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  induction b, hab using Nat.le_induction with
  | base => exact harmonicBlochRadialPeak_lt_succ ha1 hα
  | succ k hk ih =>
    have hk1 : k ∈ {n : ℕ | 1 ≤ n} := Nat.le_trans ha1 (Nat.le_of_succ_le hk)
    exact (ih hk1).trans (harmonicBlochRadialPeak_lt_succ hk1 hα)

/-! ### 2. Closed-Form Peak Evaluations -/

/-- At `n = 1`, the peak value is `1`. -/
theorem harmonicBlochRadialWeight_peak_one {α : ℝ} :
    harmonicBlochRadialWeight 1 α (harmonicBlochRadialPeak 1 α) = 1 := by
  simp [harmonicBlochRadialWeight_apply, harmonicBlochRadialPeak_one]

/-- Closed-form evaluation of `harmonicBlochRadialWeight n α` at `r_n` for `2 ≤ n` and
`0 < α`. -/
theorem harmonicBlochRadialWeight_peak_of_two_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α) =
      (2 * α / ((n : ℝ) - 1 + 2 * α)) ^ α *
        (((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α)) ^ (((n : ℝ) - 1) / 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden : 0 < (n : ℝ) - 1 + 2 * α := by linarith
  set q : ℝ := ((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α)
  have hq_nonneg : 0 ≤ q := div_nonneg (by linarith) hden.le
  have h_one_sub : 1 - harmonicBlochRadialPeak n α ^ 2 = 2 * α / ((n : ℝ) - 1 + 2 * α) := by
    rw [harmonicBlochRadialPeak_sq_of_two_le hn hα, one_sub_div hden.ne']
    ring
  have h_pow : harmonicBlochRadialPeak n α ^ (n - 1) = q ^ (((n : ℝ) - 1) / 2) := by
    rw [harmonicBlochRadialPeak_of_two_le hn α, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) (n - 1), ← Real.rpow_mul hq_nonneg,
      Nat.cast_sub (by omega), Nat.cast_one]
    congr 1
    ring
  rw [harmonicBlochRadialWeight_apply, h_one_sub, h_pow, mul_comm]

/-- Closed-form evaluation of `harmonicBlochRadialWeight n α` at `r_{n+1}` for `1 ≤ n` and
`0 < α`. -/
theorem harmonicBlochRadialWeight_peak_succ {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) =
      (2 * α / ((n : ℝ) + 2 * α)) ^ α *
        ((n : ℝ) / ((n : ℝ) + 2 * α)) ^ (((n : ℝ) - 1) / 2) := by
  have hden : 0 < (n : ℝ) + 2 * α := by positivity
  set q : ℝ := (n : ℝ) / ((n : ℝ) + 2 * α)
  have hq_nonneg : 0 ≤ q := by positivity
  have hr : harmonicBlochRadialPeak (n + 1) α = Real.sqrt q := by
    rw [harmonicBlochRadialPeak_of_two_le (by omega) α]
    push_cast
    simp [q]
  have hr_sq : harmonicBlochRadialPeak (n + 1) α ^ 2 = q := by
    rw [hr, Real.sq_sqrt hq_nonneg]
  have h_one_sub : 1 - harmonicBlochRadialPeak (n + 1) α ^ 2 = 2 * α / ((n : ℝ) + 2 * α) := by
    rw [hr_sq]
    dsimp [q]
    rw [one_sub_div hden.ne']
    ring
  have h_pow : harmonicBlochRadialPeak (n + 1) α ^ (n - 1) = q ^ (((n : ℝ) - 1) / 2) := by
    rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) (n - 1),
      ← Real.rpow_mul hq_nonneg, Nat.cast_sub hn, Nat.cast_one]
    congr 1
    ring
  rw [harmonicBlochRadialWeight_apply, h_one_sub, h_pow, mul_comm]

/-! ### 3. Derivatives, Monotonicity, and Extrema on `[0, 1]` -/

private lemma hasDerivAt_harmonicBlochRadialWeight {n : ℕ} (hn : 2 ≤ n) (α : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    HasDerivAt (harmonicBlochRadialWeight n α)
      (x ^ (n - 2) * (1 - x ^ 2) ^ (α - 1) *
        (((n : ℝ) - 1) - ((n : ℝ) - 1 + 2 * α) * x ^ 2)) x := by
  have hx_sq : x ^ 2 < 1 := by
    have h := abs_lt.mp hx
    nlinarith
  have h1x : 0 < 1 - x ^ 2 := sub_pos.mpr hx_sq
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (n - 1)) (((n - 1 : ℕ) : ℝ) * x ^ (n - 2)) x := by
    simpa [Nat.sub_sub] using hasDerivAt_pow (n - 1) x
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (0 - 2 * x) x :=
    (hasDerivAt_const x 1).sub (by simpa using hasDerivAt_pow 2 x)
  have hrpow : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ α)
      ((0 - 2 * x) * α * (1 - x ^ 2) ^ (α - 1)) x :=
    hsub.rpow_const (Or.inl h1x.ne')
  have hmul : HasDerivAt (harmonicBlochRadialWeight n α)
      (((n - 1 : ℕ) : ℝ) * x ^ (n - 2) * (1 - x ^ 2) ^ α +
        x ^ (n - 1) * ((0 - 2 * x) * α * (1 - x ^ 2) ^ (α - 1))) x :=
    hpow.mul hrpow
  refine hmul.congr_deriv ?_
  have hsplit : (1 - x ^ 2) ^ α = (1 - x ^ 2) * (1 - x ^ 2) ^ (α - 1) := by
    have h := Real.rpow_add h1x 1 (α - 1)
    rw [Real.rpow_one] at h
    simpa [add_sub_cancel] using h
  have hxpow : x ^ (n - 1) = x ^ (n - 2) * x := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  rw [hsplit, hxpow, Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- `harmonicBlochRadialWeight n α` is monotone on `[0, r_n]` for `1 ≤ n` and `0 < α`. -/
theorem monotoneOn_harmonicBlochRadialWeight_left {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    MonotoneOn (harmonicBlochRadialWeight n α) (Icc 0 (harmonicBlochRadialPeak n α)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [harmonicBlochRadialPeak_one]
    intro x hx y hy hxy
    have hx0 : x = 0 := le_antisymm hx.2 hx.1
    have hy0 : y = 0 := le_antisymm hy.2 hy.1
    rw [hx0, hy0]
  · have hn2' : 2 ≤ n := hn2
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x : ℝ ↦
        x ^ (n - 2) * (1 - x ^ 2) ^ (α - 1) *
          (((n : ℝ) - 1) - ((n : ℝ) - 1 + 2 * α) * x ^ 2))
      (convex_Icc 0 (harmonicBlochRadialPeak n α))
      (continuous_harmonicBlochRadialWeight n hα.le).continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hr1 : harmonicBlochRadialPeak n α < 1 := harmonicBlochRadialPeak_lt_one n hα
      have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2, hr1]⟩
      exact (hasDerivAt_harmonicBlochRadialWeight hn2' α hx_abs).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hr1 : harmonicBlochRadialPeak n α < 1 := harmonicBlochRadialPeak_lt_one n hα
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hr1]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
        linarith
      have hden : 0 < (n : ℝ) - 1 + 2 * α := by linarith
      have hxsq : x ^ 2 ≤ harmonicBlochRadialPeak n α ^ 2 :=
        sq_le_sq' (by linarith [hx.1, harmonicBlochRadialPeak_nonneg n α]) hx.2.le
      rw [harmonicBlochRadialPeak_sq_of_two_le hn2' hα] at hxsq
      have hmul : ((n : ℝ) - 1 + 2 * α) * x ^ 2 ≤ (n : ℝ) - 1 := by
        calc ((n : ℝ) - 1 + 2 * α) * x ^ 2
            ≤ ((n : ℝ) - 1 + 2 * α) * (((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α)) :=
              mul_le_mul_of_nonneg_left hxsq hden.le
          _ = (n : ℝ) - 1 := mul_div_cancel₀ _ hden.ne'
      exact mul_nonneg
        (mul_nonneg (pow_nonneg hx.1.le _) (Real.rpow_nonneg h1x _)) (sub_nonneg.mpr hmul)

/-- `harmonicBlochRadialWeight n α` is antitone on `[r_n, 1]` for `1 ≤ n` and `0 < α`. -/
theorem antitoneOn_harmonicBlochRadialWeight_right {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    AntitoneOn (harmonicBlochRadialWeight n α) (Icc (harmonicBlochRadialPeak n α) 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [harmonicBlochRadialPeak_one]
    intro x hx y hy hxy
    simp only [harmonicBlochRadialWeight_apply, Nat.sub_self, pow_zero, one_mul]
    exact Real.rpow_le_rpow (by nlinarith [hy.1, hy.2]) (by nlinarith [hx.1, hy.2]) hα.le
  · have hn2' : 2 ≤ n := hn2
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x : ℝ ↦
        x ^ (n - 2) * (1 - x ^ 2) ^ (α - 1) *
          (((n : ℝ) - 1) - ((n : ℝ) - 1 + 2 * α) * x ^ 2))
      (convex_Icc (harmonicBlochRadialPeak n α) 1)
      (continuous_harmonicBlochRadialWeight n hα.le).continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hr0 : 0 ≤ harmonicBlochRadialPeak n α := harmonicBlochRadialPeak_nonneg n α
      have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1, hr0], hx.2⟩
      exact (hasDerivAt_harmonicBlochRadialWeight hn2' α hx_abs).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hr0 : 0 ≤ harmonicBlochRadialPeak n α := harmonicBlochRadialPeak_nonneg n α
      have hx0 : 0 ≤ x := le_trans hr0 hx.1.le
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx0, hx.2]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
        linarith
      have hden : 0 < (n : ℝ) - 1 + 2 * α := by linarith
      have hxsq : harmonicBlochRadialPeak n α ^ 2 ≤ x ^ 2 :=
        sq_le_sq' (by linarith) hx.1.le
      rw [harmonicBlochRadialPeak_sq_of_two_le hn2' hα] at hxsq
      have hmul : (n : ℝ) - 1 ≤ ((n : ℝ) - 1 + 2 * α) * x ^ 2 := by
        calc (n : ℝ) - 1
            = ((n : ℝ) - 1 + 2 * α) * (((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α)) :=
              (mul_div_cancel₀ _ hden.ne').symm
          _ ≤ ((n : ℝ) - 1 + 2 * α) * x ^ 2 :=
              mul_le_mul_of_nonneg_left hxsq hden.le
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (pow_nonneg hx0 _) (Real.rpow_nonneg h1x _)) (sub_nonpos.mpr hmul)

/-- `harmonicBlochRadialWeight n α` attains its global maximum on `[0, 1]` at `r_n`. -/
theorem isMaxOn_harmonicBlochRadialWeight_peak {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    IsMaxOn (harmonicBlochRadialWeight n α) (Icc 0 1) (harmonicBlochRadialPeak n α) := by
  intro x hx
  rcases le_total x (harmonicBlochRadialPeak n α) with hxr | hrx
  · exact monotoneOn_harmonicBlochRadialWeight_left hn hα ⟨hx.1, hxr⟩
      ⟨harmonicBlochRadialPeak_nonneg n α, le_rfl⟩ hxr
  · exact antitoneOn_harmonicBlochRadialWeight_right hn hα
      ⟨le_rfl, harmonicBlochRadialPeak_le_one n hα⟩ ⟨hrx, hx.2⟩ hrx

/-- Pointwise peak upper bound `H_{n, α}(x) ≤ H_{n, α}(r_n)` on `[0, 1]`. -/
theorem harmonicBlochRadialWeight_le_peak {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    harmonicBlochRadialWeight n α x ≤
      harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α) :=
  isMaxOn_harmonicBlochRadialWeight_peak hn hα ⟨hx0, hx1⟩

/-- `harmonicBlochRadialWeight n α` is antitone on `[r_n, r_{n + 1}]` for `1 ≤ n` and `0 < α`. -/
theorem antitoneOn_harmonicBlochRadialWeight_peak_interval {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : 0 < α) :
    AntitoneOn (harmonicBlochRadialWeight n α)
      (Icc (harmonicBlochRadialPeak n α) (harmonicBlochRadialPeak (n + 1) α)) :=
  (antitoneOn_harmonicBlochRadialWeight_right hn hα).mono
    (Icc_subset_Icc_right (harmonicBlochRadialPeak_le_one (n + 1) hα))

/-- `harmonicBlochRadialWeight n α` attains its minimum on `[r_n, r_{n + 1}]` at `r_{n + 1}`. -/
theorem isMinOn_harmonicBlochRadialWeight_peak_succ {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    IsMinOn (harmonicBlochRadialWeight n α)
      (Icc (harmonicBlochRadialPeak n α) (harmonicBlochRadialPeak (n + 1) α))
      (harmonicBlochRadialPeak (n + 1) α) := by
  intro x hx
  exact antitoneOn_harmonicBlochRadialWeight_peak_interval hn hα hx
    ⟨harmonicBlochRadialPeak_mono hn hα, le_rfl⟩ hx.2

/-- Strict positivity of `harmonicBlochRadialWeight n α (r_n)` for `1 ≤ n` and `0 < α`. -/
theorem harmonicBlochRadialWeight_peak_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    0 < harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [harmonicBlochRadialWeight_peak_one]
    exact zero_lt_one
  · exact harmonicBlochRadialWeight_pos
      (harmonicBlochRadialPeak_pos hn2 hα) (harmonicBlochRadialPeak_lt_one n hα)

/-- Strict positivity of `harmonicBlochRadialWeight n α (r_{n+1})` for `1 ≤ n` and `0 < α`. -/
theorem harmonicBlochRadialWeight_peak_succ_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    0 < harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) :=
  harmonicBlochRadialWeight_pos
    (harmonicBlochRadialPeak_pos (by omega) hα) (harmonicBlochRadialPeak_lt_one (n + 1) hα)

/-! ### 4. Peak Asymptotics and Uniform Ratio Bound -/

private lemma exp_neg_eq_inv_exp_rpow (α : ℝ) :
    Real.exp (-α) = (1 / Real.exp 1) ^ α := by
  rw [one_div, Real.inv_rpow (Real.exp_pos 1).le, ← Real.rpow_neg (Real.exp_pos 1).le,
    Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
  ring_nf

private lemma exp_two_mul_rpow_neg_half (α : ℝ) :
    (Real.exp (2 * α)) ^ (-(1 / 2 : ℝ)) = Real.exp (-α) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos (2 * α)), Real.log_exp]
  ring_nf

/-- Asymptotic limit `n ^ α * H_{n, α}(r_n) → (2α / e) ^ α` as `n → ∞`. -/
theorem tendsto_rpow_mul_harmonicBlochRadialWeight_peak {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α))
      atTop (𝓝 ((2 * α / Real.exp 1) ^ α)) := by
  have heq :
      (fun n : ℕ ↦ (n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α))
        =ᶠ[atTop]
      (fun n : ℕ ↦
        (2 * α / (1 + (2 * α - 1) / (n : ℝ))) ^ α *
          ((1 + 2 * α / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hden : 0 < (n : ℝ) - 1 + 2 * α := by linarith
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hfac1 :
        (n : ℝ) ^ α * (2 * α / ((n : ℝ) - 1 + 2 * α)) ^ α =
          (2 * α / (1 + (2 * α - 1) / (n : ℝ))) ^ α := by
      rw [← Real.mul_rpow hn_pos.le (div_nonneg (by linarith) hden.le)]
      congr 1
      have hden2 : 1 + (2 * α - 1) / (n : ℝ) ≠ 0 := by
        rw [one_add_div hn_pos.ne']
        exact div_ne_zero (by linarith) hn_pos.ne'
      rw [eq_div_iff hden2]
      field_simp [hn_pos.ne', hden.ne']
      ring
    have hbase : ((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α) =
        (1 + 2 * α / ((n - 1 : ℕ) : ℝ))⁻¹ := by
      rw [hcast]
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hn1_ne, hden.ne']
    have hb_pos : 0 < 1 + 2 * α / ((n - 1 : ℕ) : ℝ) := by
      rw [hcast]
      positivity
    have hfac2 :
        (((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α)) ^ (((n : ℝ) - 1) / 2) =
          ((1 + 2 * α / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)) ^ (-(1 / 2 : ℝ)) := by
      rw [hbase, ← Real.rpow_neg_one, ← Real.rpow_mul hb_pos.le]
      have hexp : (-1 : ℝ) * (((n : ℝ) - 1) / 2) = ((n - 1 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) := by
        rw [hcast]; ring
      rw [hexp, Real.rpow_mul hb_pos.le, Real.rpow_natCast]
    rw [harmonicBlochRadialWeight_peak_of_two_le hn hα, ← mul_assoc, hfac1, hfac2]
  have hden_lim : Tendsto (fun n : ℕ ↦ 1 + (2 * α - 1) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2 * α - 1) / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := 2 * α - 1)).div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  have hdiv : Tendsto (fun n : ℕ ↦ 2 * α / (1 + (2 * α - 1) / (n : ℝ))) atTop (𝓝 (2 * α)) := by
    have h' :
        Tendsto (fun n : ℕ ↦ 2 * α / (1 + (2 * α - 1) / (n : ℝ))) atTop (𝓝 (2 * α / 1)) :=
      (tendsto_const_nhds (x := 2 * α)).div hden_lim one_ne_zero
    rwa [div_one] at h'
  have h1 : Tendsto (fun n : ℕ ↦ (2 * α / (1 + (2 * α - 1) / (n : ℝ))) ^ α)
      atTop (𝓝 ((2 * α) ^ α)) :=
    hdiv.rpow_const (Or.inl (by linarith))
  have hexp : Tendsto (fun n : ℕ ↦ (1 + 2 * α / ((n - 1 : ℕ) : ℝ)) ^ (n - 1))
      atTop (𝓝 (Real.exp (2 * α))) :=
    (Real.tendsto_one_add_div_pow_exp (2 * α)).comp (tendsto_sub_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ ↦ ((1 + 2 * α / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 (Real.exp (-α))) := by
    have h2' := hexp.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (Real.exp_pos _).ne')
    rwa [exp_two_mul_rpow_neg_half] at h2'
  have hlim : (2 * α) ^ α * Real.exp (-α) = (2 * α / Real.exp 1) ^ α := by
    rw [exp_neg_eq_inv_exp_rpow, ← Real.mul_rpow (by linarith) (by positivity), mul_one_div]
  have hprod := h1.mul h2
  rw [hlim] at hprod
  exact hprod.congr' heq.symm

/-- Asymptotic limit `n ^ α * H_{n, α}(r_{n+1}) → (2α / e) ^ α` as `n → ∞`. -/
theorem tendsto_rpow_mul_harmonicBlochRadialWeight_peak_succ {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α))
      atTop (𝓝 ((2 * α / Real.exp 1) ^ α)) := by
  have heq :
      (fun n : ℕ ↦
        (n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α))
        =ᶠ[atTop]
      (fun n : ℕ ↦
        (2 * α / (1 + 2 * α / (n : ℝ))) ^ α *
          (((1 + 2 * α / (n : ℝ)) ^ n) ^ (-(1 / 2 : ℝ)) *
            (1 / (1 + 2 * α / (n : ℝ))) ^ (-(1 / 2 : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hden : 0 < (n : ℝ) + 2 * α := by positivity
    have hfac1 :
        (n : ℝ) ^ α * (2 * α / ((n : ℝ) + 2 * α)) ^ α =
          (2 * α / (1 + 2 * α / (n : ℝ))) ^ α := by
      rw [← Real.mul_rpow hn_pos.le (div_nonneg (by linarith) hden.le)]
      congr 1
      field_simp [hn_pos.ne']
    have hq_pos : 0 < (n : ℝ) / ((n : ℝ) + 2 * α) := div_pos hn_pos hden
    have hq_inv : (n : ℝ) / ((n : ℝ) + 2 * α) = (1 + 2 * α / (n : ℝ))⁻¹ := by
      field_simp [hn_pos.ne', hden.ne']
    have hq_one : (n : ℝ) / ((n : ℝ) + 2 * α) = 1 / (1 + 2 * α / (n : ℝ)) := by
      rw [hq_inv, one_div]
    have hb_pos : 0 < 1 + 2 * α / (n : ℝ) := by positivity
    have hfac2 :
        ((n : ℝ) / ((n : ℝ) + 2 * α)) ^ (((n : ℝ) - 1) / 2) =
          ((1 + 2 * α / (n : ℝ)) ^ n) ^ (-(1 / 2 : ℝ)) *
            (1 / (1 + 2 * α / (n : ℝ))) ^ (-(1 / 2 : ℝ)) := by
      have hsplit : (((n : ℝ) - 1) / 2) = (n : ℝ) / 2 + (-(1 / 2 : ℝ)) := by ring
      rw [hsplit, Real.rpow_add hq_pos, hq_one, one_div, ← Real.rpow_neg_one (1 + 2 * α / (n : ℝ)),
        ← Real.rpow_mul hb_pos.le, show (-1 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) * (-(1 / 2 : ℝ)) by ring,
        Real.rpow_mul hb_pos.le, Real.rpow_natCast, Real.rpow_neg_one]
    rw [harmonicBlochRadialWeight_peak_succ hn hα, ← mul_assoc, hfac1, hfac2]
  have hden_lim : Tendsto (fun n : ℕ ↦ 1 + 2 * α / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * α / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := 2 * α)).div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  have hdiv1 : Tendsto (fun n : ℕ ↦ 2 * α / (1 + 2 * α / (n : ℝ))) atTop (𝓝 (2 * α)) := by
    have h' : Tendsto (fun n : ℕ ↦ 2 * α / (1 + 2 * α / (n : ℝ))) atTop (𝓝 (2 * α / 1)) :=
      (tendsto_const_nhds (x := 2 * α)).div hden_lim one_ne_zero
    rwa [div_one] at h'
  have h1 : Tendsto (fun n : ℕ ↦ (2 * α / (1 + 2 * α / (n : ℝ))) ^ α)
      atTop (𝓝 ((2 * α) ^ α)) :=
    hdiv1.rpow_const (Or.inl (by linarith))
  have h2 : Tendsto (fun n : ℕ ↦ ((1 + 2 * α / (n : ℝ)) ^ n) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 (Real.exp (-α))) := by
    have h2' := (Real.tendsto_one_add_div_pow_exp (2 * α)).rpow_const
      (p := -(1 / 2 : ℝ)) (Or.inl (Real.exp_pos _).ne')
    rwa [exp_two_mul_rpow_neg_half] at h2'
  have hdiv3 : Tendsto (fun n : ℕ ↦ 1 / (1 + 2 * α / (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
    have h' : Tendsto (fun n : ℕ ↦ 1 / (1 + 2 * α / (n : ℝ))) atTop (𝓝 (1 / 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hden_lim one_ne_zero
    rwa [div_one] at h'
  have h3 : Tendsto (fun n : ℕ ↦ (1 / (1 + 2 * α / (n : ℝ))) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 (1 : ℝ)) := by
    have h3' := hdiv3.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl one_ne_zero)
    simpa using h3'
  have hlim : (2 * α) ^ α * (Real.exp (-α) * 1) = (2 * α / Real.exp 1) ^ α := by
    rw [mul_one, exp_neg_eq_inv_exp_rpow, ← Real.mul_rpow (by linarith) (by positivity),
      mul_one_div]
  have hprod := h1.mul (h2.mul h3)
  rw [hlim] at hprod
  exact hprod.congr' heq.symm

/-- Asymptotic ratio limit `H_{n, α}(r_{n+1}) / H_{n, α}(r_n) → 1` as `n → ∞`. -/
theorem tendsto_harmonicBlochRadialWeight_peak_succ_div_peak {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun n : ℕ ↦
        harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) /
          harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α))
      atTop (𝓝 1) := by
  have heq :
      (fun n : ℕ ↦
        harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) /
          harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α))
        =ᶠ[atTop]
      (fun n : ℕ ↦
        ((n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α)) /
          ((n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hna : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
    field_simp [hna]
  have hlim_pos : (2 * α / Real.exp 1) ^ α ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos (by linarith) (Real.exp_pos 1)) α).ne'
  have hdiv :
      Tendsto
        (fun n : ℕ ↦
          ((n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α)) /
            ((n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α)))
        atTop (𝓝 ((2 * α / Real.exp 1) ^ α / (2 * α / Real.exp 1) ^ α)) :=
    (tendsto_rpow_mul_harmonicBlochRadialWeight_peak_succ hα).div
      (tendsto_rpow_mul_harmonicBlochRadialWeight_peak hα) hlim_pos
  rw [div_self hlim_pos] at hdiv
  exact hdiv.congr' heq.symm

/-- Uniform positive lower bound on `H_{n, α}(r_{n+1}) / H_{n, α}(r_n)` for all `1 ≤ n`. -/
theorem exists_pos_le_harmonicBlochRadialWeight_peak_succ_div_peak {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
      δ ≤ harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) /
        harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α) := by
  let q : ℕ → ℝ := fun n ↦
    harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) /
      harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α)
  have h_ev : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ q n := by
    have hmem : Ici (1 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) := Ici_mem_nhds (by norm_num)
    exact (tendsto_harmonicBlochRadialWeight_peak_succ_div_peak hα).eventually hmem
  rcases eventually_atTop.mp h_ev with ⟨N, hN⟩
  have h_fin : ∀ M : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → n < M → c ≤ q n := by
    intro M
    induction M with
    | zero => exact ⟨1, zero_lt_one, fun n _ hn ↦ absurd hn (Nat.not_lt_zero n)⟩
    | succ k ih =>
      rcases ih with ⟨c, hc, hck⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨1, zero_lt_one, fun n hn1 hn2 ↦ by omega⟩
      · have hqk : 0 < q k :=
          div_pos (harmonicBlochRadialWeight_peak_succ_pos hk hα)
            (harmonicBlochRadialWeight_peak_pos hk hα)
        refine ⟨min c (q k), lt_min hc hqk, fun n hn1 hn2 ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn2 with hlt | rfl
        · exact (min_le_left _ _).trans (hck n hn1 hlt)
        · exact min_le_right _ _
  rcases h_fin N with ⟨c, hc, hc_bound⟩
  refine ⟨min (1 / 2) c, lt_min (by norm_num) hc, fun n hn ↦ ?_⟩
  rcases lt_or_ge n N with hnN | hNn
  · exact (min_le_right _ _).trans (hc_bound n hn hnN)
  · exact (min_le_left _ _).trans (hN n hNn)

/-! ### 5. Lacunary Summation Bound -/

/-- Uniform polynomial lower bound on the peak value for `2 ≤ m` and `0 < α`. -/
theorem const_mul_rpow_neg_le_harmonicBlochRadialWeight_peak {m : ℕ} (hm : 2 ≤ m) {α : ℝ}
    (hα : 0 < α) :
    ((2 * α) / ((1 + 2 * α) * Real.exp 1)) ^ α * (m : ℝ) ^ (-α) ≤
      harmonicBlochRadialWeight m α (harmonicBlochRadialPeak m α) := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hden : 0 < (m : ℝ) - 1 + 2 * α := by linarith
  have hden_le : (m : ℝ) - 1 + 2 * α ≤ (1 + 2 * α) * (m : ℝ) := by nlinarith
  have hfac1 :
      (2 * α / ((1 + 2 * α) * (m : ℝ))) ^ α ≤ (2 * α / ((m : ℝ) - 1 + 2 * α)) ^ α := by
    refine Real.rpow_le_rpow (by positivity) ?_ hα.le
    exact div_le_div_of_nonneg_left (by linarith) hden hden_le
  have hlog : Real.log (1 + 2 * α / ((m : ℝ) - 1)) ≤ 2 * α / ((m : ℝ) - 1) := by
    have hpos : 0 < 1 + 2 * α / ((m : ℝ) - 1) := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hbase_eq : ((m : ℝ) - 1) / ((m : ℝ) - 1 + 2 * α) =
      (1 + 2 * α / ((m : ℝ) - 1))⁻¹ := by
    field_simp [hm1_pos.ne', hden.ne']
  have hfac2 :
      Real.exp (-α) ≤ (((m : ℝ) - 1) / ((m : ℝ) - 1 + 2 * α)) ^ (((m : ℝ) - 1) / 2) := by
    have hq_pos : 0 < ((m : ℝ) - 1) / ((m : ℝ) - 1 + 2 * α) := div_pos hm1_pos hden
    rw [Real.rpow_def_of_pos hq_pos, Real.exp_le_exp, hbase_eq,
      Real.log_inv (1 + 2 * α / ((m : ℝ) - 1))]
    have hmul : -(((m : ℝ) - 1) / 2) * (2 * α / ((m : ℝ) - 1)) = -α := by
      field_simp [hm1_pos.ne']
    nlinarith
  have hprod :
      (2 * α / ((1 + 2 * α) * (m : ℝ))) ^ α * Real.exp (-α) ≤
        (2 * α / ((m : ℝ) - 1 + 2 * α)) ^ α *
          (((m : ℝ) - 1) / ((m : ℝ) - 1 + 2 * α)) ^ (((m : ℝ) - 1) / 2) :=
    mul_le_mul hfac1 hfac2 (Real.exp_pos _).le
      (Real.rpow_nonneg (div_nonneg (by linarith) hden.le) _)
  rw [← harmonicBlochRadialWeight_peak_of_two_le hm hα] at hprod
  refine le_trans ?_ hprod
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [exp_neg_eq_inv_exp_rpow, ← Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg hm_pos.le, ← Real.inv_rpow hm_pos.le, ← one_div,
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  field_simp [hm_pos.ne', (Real.exp_pos 1).ne']

/-- Exponential upper bound on `harmonicBlochRadialWeight m α x` for `2 ≤ m` and `x ∈ [0, 1]`. -/
theorem harmonicBlochRadialWeight_le_one_sub_sq_rpow_mul_exp {m : ℕ} (hm : 2 ≤ m) {α x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    harmonicBlochRadialWeight m α x ≤
      (1 - x ^ 2) ^ α * Real.exp (-((m : ℝ) * (1 - x ^ 2) / 4)) := by
  rw [harmonicBlochRadialWeight_apply, mul_comm ((1 - x ^ 2) ^ α)]
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1x α)
  have hexp1 : x ^ 2 ≤ Real.exp (-(1 - x ^ 2)) := by
    linarith [Real.add_one_le_exp (-(1 - x ^ 2))]
  have hsq : (x ^ (m - 1)) ^ 2 ≤ (Real.exp (-((m : ℝ) * (1 - x ^ 2) / 4))) ^ 2 := by
    calc (x ^ (m - 1)) ^ 2
        = (x ^ 2) ^ (m - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (Real.exp (-(1 - x ^ 2))) ^ (m - 1) := pow_le_pow_left₀ (sq_nonneg x) hexp1 _
      _ = Real.exp (((m - 1 : ℕ) : ℝ) * -(1 - x ^ 2)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (-((m : ℝ) * (1 - x ^ 2) / 2)) := by
        rw [Real.exp_le_exp, Nat.cast_sub (by omega), Nat.cast_one]
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      _ = (Real.exp (-((m : ℝ) * (1 - x ^ 2) / 4))) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
  nlinarith [pow_nonneg hx0 (m - 1), Real.exp_pos (-((m : ℝ) * (1 - x ^ 2) / 4))]

private lemma pow_le_factorial_mul_exp {y : ℝ} (hy : 0 ≤ y) (M : ℕ) :
    y ^ M ≤ (Nat.factorial M : ℝ) * Real.exp y := by
  have hsum : y ^ M / (Nat.factorial M : ℝ) ≤ Real.exp y := by
    have h1 := Finset.single_le_sum
      (f := fun i : ℕ ↦ y ^ i / (Nat.factorial i : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hy i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self M))
    exact h1.trans (Real.sum_le_exp_of_nonneg hy (M + 1))
  have hfac : (0 : ℝ) < (Nat.factorial M : ℝ) := by positivity
  exact ((div_le_iff₀ hfac).mp hsum).trans_eq (mul_comm _ _)

private lemma lacunary_seq_ge_two {m : ℕ → ℕ} (hm0 : 2 ≤ m 0)
    (hm_lac : ∀ k : ℕ, 2 * m k ≤ m (k + 1)) (k : ℕ) :
    2 ≤ m k := by
  induction k with
  | zero => exact hm0
  | succ k ih => exact le_trans ih (by linarith [hm_lac k])

private lemma lacunary_seq_mul_pow_le {m : ℕ → ℕ} (hm_lac : ∀ k : ℕ, 2 * m k ≤ m (k + 1))
    {a b : ℕ} (hab : a ≤ b) :
    2 ^ (b - a) * m a ≤ m b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.succ_sub hk, pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (hm_lac k)

/-- Uniform lacunary geometric summation estimate on `[0, 1)` for `0 < α`. -/
theorem exists_lacunary_sum_harmonicBlochRadialWeight_div_peak_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ → ℕ}, 2 ≤ m 0 → (∀ k : ℕ, 2 * m k ≤ m (k + 1)) →
      ∀ N : ℕ, ∀ x : ℝ, 0 ≤ x → x < 1 →
        ∑ k ∈ Finset.range N,
          harmonicBlochRadialWeight (m k) α x /
            harmonicBlochRadialWeight (m k) α (harmonicBlochRadialPeak (m k) α) ≤ C := by
  let cα : ℝ := ((2 * α) / ((1 + 2 * α) * Real.exp 1)) ^ α
  have hcα_pos : 0 < cα := Real.rpow_pos_of_pos (by positivity) α
  let M : ℕ := Nat.ceil (α + 1)
  have hM : α + 1 ≤ (M : ℝ) := Nat.le_ceil (α + 1)
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two (-α)
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [Real.rpow_neg zero_lt_two.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hα)
  let C1 : ℝ := 1 / (1 - r)
  let C2 : ℝ := 2 * ((Nat.factorial M : ℝ) * (4 : ℝ) ^ M)
  have hC1_nonneg : 0 ≤ C1 := div_nonneg zero_le_one (sub_nonneg.mpr hr_lt.le)
  have hC2_nonneg : 0 ≤ C2 := by positivity
  refine ⟨cα⁻¹ * (C1 + C2), by positivity, ?_⟩
  intro m hm0 hm_lac N x hx0 hx1
  set u : ℝ := 1 - x ^ 2
  have hu_pos : 0 < u := by nlinarith
  have h_term : ∀ k : ℕ,
      harmonicBlochRadialWeight (m k) α x /
        harmonicBlochRadialWeight (m k) α (harmonicBlochRadialPeak (m k) α) ≤
        cα⁻¹ * (((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4))) := by
    intro k
    have hmk : 2 ≤ m k := lacunary_seq_ge_two hm0 hm_lac k
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := by positivity
    have hnum : harmonicBlochRadialWeight (m k) α x ≤
        u ^ α * Real.exp (-((m k : ℝ) * u / 4)) :=
      harmonicBlochRadialWeight_le_one_sub_sq_rpow_mul_exp hmk hx0 hx1.le
    have hden := const_mul_rpow_neg_le_harmonicBlochRadialWeight_peak hmk hα
    have hden_pos : 0 < cα * (m k : ℝ) ^ (-α) :=
      mul_pos hcα_pos (Real.rpow_pos_of_pos hmk_pos (-α))
    calc harmonicBlochRadialWeight (m k) α x /
          harmonicBlochRadialWeight (m k) α (harmonicBlochRadialPeak (m k) α)
        ≤ (u ^ α * Real.exp (-((m k : ℝ) * u / 4))) / (cα * (m k : ℝ) ^ (-α)) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
      _ = cα⁻¹ * (((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4))) := by
        rw [Real.mul_rpow hmk_pos.le hu_pos.le, Real.rpow_neg hmk_pos.le]
        field_simp [hcα_pos.ne']
  calc ∑ k ∈ Finset.range N,
        harmonicBlochRadialWeight (m k) α x /
          harmonicBlochRadialWeight (m k) α (harmonicBlochRadialPeak (m k) α)
      ≤ ∑ k ∈ Finset.range N,
          cα⁻¹ * (((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4))) :=
        Finset.sum_le_sum fun k _ ↦ h_term k
    _ = cα⁻¹ * ∑ k ∈ Finset.range N, ((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4)) := by
        rw [← Finset.mul_sum]
    _ ≤ cα⁻¹ * (C1 + C2) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcα_pos.le)
        let S1 := (Finset.range N).filter fun k ↦ (m k : ℝ) * u ≤ 1
        let S2 := (Finset.range N).filter fun k ↦ ¬ ((m k : ℝ) * u ≤ 1)
        have hpart :
            ∑ k ∈ Finset.range N, ((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4)) =
              ∑ k ∈ S1, ((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4)) +
                ∑ k ∈ S2, ((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4)) :=
          (Finset.sum_filter_add_sum_filter_not (Finset.range N)
            (fun k ↦ (m k : ℝ) * u ≤ 1) _).symm
        rw [hpart]
        refine add_le_add ?_ ?_
        · by_cases hS1 : S1.Nonempty
          · set K := S1.max' hS1
            have hK_mem : K ∈ S1 := Finset.max'_mem S1 hS1
            have hKu : (m K : ℝ) * u ≤ 1 := (Finset.mem_filter.mp hK_mem).2
            have hS1_sub : S1 ⊆ Finset.range (K + 1) := by
              intro k hk
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S1 k hk))
            have h_le_S1 : ∀ k ∈ S1,
                ((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4)) ≤ r ^ (K - k) := by
              intro k hk
              have hkK : k ≤ K := Finset.le_max' S1 k hk
              have hmk_le : (2 : ℝ) ^ (K - k) * (m k : ℝ) ≤ (m K : ℝ) := by
                exact_mod_cast lacunary_seq_mul_pow_le hm_lac hkK
              have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (K - k) := by positivity
              have hmku_le : (m k : ℝ) * u ≤ ((2 : ℝ) ^ (K - k))⁻¹ := by
                have h1 : (2 : ℝ) ^ (K - k) * ((m k : ℝ) * u) ≤ (m K : ℝ) * u := by
                  rw [← mul_assoc]
                  exact mul_le_mul_of_nonneg_right hmk_le hu_pos.le
                have h2 : (2 : ℝ) ^ (K - k) * ((m k : ℝ) * u) ≤ 1 := h1.trans hKu
                rw [← one_div, le_div_iff₀ hpow_pos, mul_comm]
                exact h2
              have hexp_le : Real.exp (-((m k : ℝ) * u / 4)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
              have hrpow_le : ((m k : ℝ) * u) ^ α ≤ r ^ (K - k) := by
                calc ((m k : ℝ) * u) ^ α
                    ≤ (((2 : ℝ) ^ (K - k))⁻¹) ^ α :=
                      Real.rpow_le_rpow (by positivity) hmku_le hα.le
                  _ = r ^ (K - k) := by
                    dsimp only [r]
                    rw [Real.inv_rpow hpow_pos.le, ← Real.rpow_natCast (2 : ℝ) (K - k),
                      ← Real.rpow_mul zero_lt_two.le, ← Real.rpow_neg zero_lt_two.le,
                      ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) (K - k), ← Real.rpow_mul zero_lt_two.le]
                    congr 1
                    ring
              calc ((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4))
                  ≤ ((m k : ℝ) * u) ^ α * 1 :=
                    mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (by positivity) α)
                _ = ((m k : ℝ) * u) ^ α := mul_one _
                _ ≤ r ^ (K - k) := hrpow_le
            calc ∑ k ∈ S1, ((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4))
                ≤ ∑ k ∈ S1, r ^ (K - k) := Finset.sum_le_sum h_le_S1
              _ ≤ ∑ k ∈ Finset.range (K + 1), r ^ (K - k) :=
                Finset.sum_le_sum_of_subset_of_nonneg hS1_sub fun k _ _ ↦ pow_nonneg hr_pos.le _
              _ = ∑ j ∈ Finset.range (K + 1), r ^ j := by
                simpa using Finset.sum_range_reflect (fun j : ℕ ↦ r ^ j) (K + 1)
              _ ≤ C1 := by
                rw [geom_sum_eq hr_lt.ne]
                have hden1 : 0 < 1 - r := sub_pos.mpr hr_lt
                have hquot : (r ^ (K + 1) - 1) / (r - 1) = (1 - r ^ (K + 1)) / (1 - r) := by
                  rw [← neg_div_neg_eq, neg_sub, neg_sub]
                rw [hquot]
                exact div_le_div_of_nonneg_right
                  (by linarith [pow_nonneg hr_pos.le (K + 1)]) hden1.le
          · rw [Finset.not_nonempty_iff_eq_empty.mp hS1, Finset.sum_empty]
            exact hC1_nonneg
        · by_cases hS2 : S2.Nonempty
          · set K₂ := S2.min' hS2
            have hK2_mem : K₂ ∈ S2 := Finset.min'_mem S2 hS2
            have hK2u : 1 < (m K₂ : ℝ) * u := lt_of_not_ge (Finset.mem_filter.mp hK2_mem).2
            have hS2_sub : S2 ⊆ Finset.Ico K₂ N := by
              intro k hk
              exact Finset.mem_Ico.mpr
                ⟨Finset.min'_le S2 k hk, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩
            have h_le_S2 : ∀ k ∈ S2,
                ((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4)) ≤
                  ((Nat.factorial M : ℝ) * (4 : ℝ) ^ M) * (1 / 2 : ℝ) ^ (k - K₂) := by
              intro k hk
              have hK2k : K₂ ≤ k := Finset.min'_le S2 k hk
              have hku_gt1 : 1 < (m k : ℝ) * u := lt_of_not_ge (Finset.mem_filter.mp hk).2
              set t : ℝ := (m k : ℝ) * u
              have ht_pos : 0 < t := lt_trans zero_lt_one hku_gt1
              have htail :
                  Real.exp (-(t / 4)) ≤ ((Nat.factorial M : ℝ) * (4 : ℝ) ^ M) * t ^ (-(M : ℝ)) := by
                have hpow : (t / 4) ^ M ≤ (Nat.factorial M : ℝ) * Real.exp (t / 4) :=
                  pow_le_factorial_mul_exp (by positivity) M
                rw [div_pow] at hpow
                rw [Real.exp_neg, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
                have hexp_pos : 0 < Real.exp (t / 4) := Real.exp_pos _
                have htM_pos : 0 < t ^ M := pow_pos ht_pos M
                have h4M_pos : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
                rw [← one_div, div_le_iff₀ hexp_pos]
                calc 1 = (t ^ M / (4 : ℝ) ^ M) * ((4 : ℝ) ^ M * (t ^ M)⁻¹) := by
                      field_simp [htM_pos.ne', h4M_pos.ne']
                  _ ≤ ((Nat.factorial M : ℝ) * Real.exp (t / 4)) *
                        ((4 : ℝ) ^ M * (t ^ M)⁻¹) :=
                      mul_le_mul_of_nonneg_right hpow (by positivity)
                  _ = ((Nat.factorial M : ℝ) * (4 : ℝ) ^ M * (t ^ M)⁻¹) * Real.exp (t / 4) := by
                      ring
              have hrpow_exp : t ^ α * t ^ (-(M : ℝ)) ≤ t⁻¹ := by
                rw [← Real.rpow_add ht_pos, ← Real.rpow_neg_one t]
                exact Real.rpow_le_rpow_of_exponent_le hku_gt1.le (by linarith)
              have hmku_ge : (2 : ℝ) ^ (k - K₂) ≤ t := by
                have hmk_le : (2 : ℝ) ^ (k - K₂) * (m K₂ : ℝ) ≤ (m k : ℝ) := by
                  exact_mod_cast lacunary_seq_mul_pow_le hm_lac hK2k
                calc (2 : ℝ) ^ (k - K₂)
                    = (2 : ℝ) ^ (k - K₂) * 1 := (mul_one _).symm
                  _ ≤ (2 : ℝ) ^ (k - K₂) * ((m K₂ : ℝ) * u) :=
                      mul_le_mul_of_nonneg_left hK2u.le (by positivity)
                  _ = ((2 : ℝ) ^ (k - K₂) * (m K₂ : ℝ)) * u := by ring
                  _ ≤ (m k : ℝ) * u := mul_le_mul_of_nonneg_right hmk_le hu_pos.le
              have ht_inv : t⁻¹ ≤ (1 / 2 : ℝ) ^ (k - K₂) := by
                rw [one_div, inv_pow]
                exact inv_anti₀ (by positivity) hmku_ge
              calc t ^ α * Real.exp (-(t / 4))
                  ≤ t ^ α * (((Nat.factorial M : ℝ) * (4 : ℝ) ^ M) * t ^ (-(M : ℝ))) :=
                    mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg ht_pos.le α)
                _ = ((Nat.factorial M : ℝ) * (4 : ℝ) ^ M) * (t ^ α * t ^ (-(M : ℝ))) := by ring
                _ ≤ ((Nat.factorial M : ℝ) * (4 : ℝ) ^ M) * t⁻¹ :=
                    mul_le_mul_of_nonneg_left hrpow_exp (by positivity)
                _ ≤ ((Nat.factorial M : ℝ) * (4 : ℝ) ^ M) * (1 / 2 : ℝ) ^ (k - K₂) :=
                    mul_le_mul_of_nonneg_left ht_inv (by positivity)
            calc ∑ k ∈ S2, ((m k : ℝ) * u) ^ α * Real.exp (-((m k : ℝ) * u / 4))
                ≤ ∑ k ∈ S2, ((Nat.factorial M : ℝ) * (4 : ℝ) ^ M) * (1 / 2 : ℝ) ^ (k - K₂) :=
                  Finset.sum_le_sum h_le_S2
              _ ≤ ∑ k ∈ Finset.Ico K₂ N,
                    ((Nat.factorial M : ℝ) * (4 : ℝ) ^ M) * (1 / 2 : ℝ) ^ (k - K₂) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hS2_sub fun k _ _ ↦ by positivity
              _ = ((Nat.factorial M : ℝ) * (4 : ℝ) ^ M) *
                    ∑ j ∈ Finset.range (N - K₂), (1 / 2 : ℝ) ^ j := by
                  rw [Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum]
                  simp
              _ ≤ C2 := by
                  have hgeom : ∑ j ∈ Finset.range (N - K₂), (1 / 2 : ℝ) ^ j ≤ 2 := by
                    rw [geom_sum_eq (by norm_num)]
                    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - K₂) := by positivity
                    rw [show ((1 / 2 : ℝ) ^ (N - K₂) - 1) / (1 / 2 - 1) =
                      2 * (1 - (1 / 2 : ℝ) ^ (N - K₂)) by ring]
                    linarith
                  exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hS2, Finset.sum_empty]
            exact hC2_nonneg

end Complex
