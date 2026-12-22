module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.Analysis.OrthogonalPolynomials.JacobiBernstein
import PaperLib.Analysis.OrthogonalPolynomials.JacobiBernstein.Prufer
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Szegő Addition Formula, Endpoint Dominance, and Weighted `L¹` Asymptotics of Jacobi Polynomials

Establishes Szegő's addition formula, Szegő's endpoint dominance bounds on `[x₀, 1]` and `[-1, x₀]`
(`x₀ = (β - α) / (α + β + 1)`), the global uniform Liouville–Sonin `O(n^(-1/2))` bound on `[0, π]`
for all `α, β ≥ -1 / 2`, a uniform Riemann–Lebesgue average lemma for `|cos(N_n θ + φ_n)|`, and
Szegő's (1933) weighted `L¹` asymptotic for `√p ∫_0^1 (1 - s)^μ (1 + s)^ν |P_p^{(α, β)}(s)| ds`.

## Main declarations

* `Polynomial.sum_Icc_jacobiPoly_eq_jacobiPoly_add_one`,
  `Polynomial.sum_jacobiPoly_eq_jacobiPoly_add_one`: Szegő's addition formula raising `α` to
  `α + 1` (pole-free `ν ≥ 1` form for `-1 < α, β`, and `range (d + 1)` form for `α + β + 1 ≠ 0`).
* `Polynomial.abs_jacobiPoly_le_choose_right`, `Polynomial.abs_jacobiPoly_le_choose_left`:
  Szegő's endpoint dominance bounds on `[x₀, 1]` and `[-1, x₀]`.
* `Polynomial.integral_jacobiWeight_sq_trig`,
  `Polynomial.exists_uniform_bound_jacobiWeight_abs`: exact trigonometric `L²` norm and global
  uniform `O(n^(-1/2))` Liouville–Sonin bound for all `α, β ≥ -1 / 2`.
* `Polynomial.tendsto_integral_mul_abs_cos`,
  `Polynomial.tendsto_sqrt_mul_integral_jacobiPoly_abs`: uniform Riemann–Lebesgue average for
  arbitrary phase sequences and Szegő's (1933) weighted `L¹` asymptotic on `[0, 1]`.
* `Polynomial.sum_jacobiPoly_eq_jacobiPoly_add_one_one`,
  `Polynomial.sum_jacobiPoly_eq_jacobiPoly_add_one_sharpness`,
  `Polynomial.tendsto_sqrt_mul_integral_legendre_abs`: degree-one, sharpness, and Legendre checks.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Ryll-Wojtaszczyk Formulas for bihomogeneous polynomials on the sphere*, arXiv:2411.12579
  (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Set
open scoped Nat Topology
namespace Polynomial
open JacobiBernstein

/-! ### Section 1: Szegő's Addition Formula -/

/-- Pole-free form of **Szegő's addition formula**, valid unconditionally for all `-1 < α` and
`-1 < β` (including `α + β + 1 = 0`), with the `ν = 0` term `Γ(α + β + 2) / Γ(β + 1)`. -/
theorem sum_Icc_jacobiPoly_eq_jacobiPoly_add_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (d : ℕ) (x : ℝ) : Real.Gamma (α + β + 2) / Real.Gamma (β + 1) +
      ∑ ν ∈ Finset.Icc 1 d, ((2 * (ν : ℝ) + α + β + 1) * Real.Gamma ((ν : ℝ) + α + β + 1) /
        Real.Gamma ((ν : ℝ) + β + 1)) * (jacobiPoly ℝ α β ν).eval x =
      (Real.Gamma ((d : ℝ) + α + β + 2) / Real.Gamma ((d : ℝ) + β + 1)) *
        (jacobiPoly ℝ (α + 1) β d).eval x := by
  induction d with
  | zero => simp [jacobiPoly_zero]
  | succ d ih =>
    rw [show Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), add_left_comm, ih]
    have hβd : 0 < (d : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hαβd : 0 < (d : ℝ) + α + β + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hshift := congrArg (eval x) (jacobiPoly_param_shift_alpha_cleared ℝ (α + 1) β d)
    simp only [eval_mul, eval_sub, eval_C, add_sub_cancel_right] at hshift
    rw [show ((d + 1 : ℕ) : ℝ) + β + 1 = ((d : ℝ) + β + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one hβd.ne',
      show ((d + 1 : ℕ) : ℝ) + α + β + 2 = ((d : ℝ) + α + β + 2) + 1 by push_cast; ring,
      Real.Gamma_add_one hαβd.ne',
      show ((d + 1 : ℕ) : ℝ) + α + β + 1 = (d : ℝ) + α + β + 2 by push_cast; ring,
      show 2 * ((d + 1 : ℕ) : ℝ) + α + β + 1 = 2 * ((d : ℝ) + 1) + (α + 1) + β by push_cast; ring]
    field_simp [hβd.ne', (Real.Gamma_pos_of_pos hβd).ne']; linear_combination hshift

/-- **Szegő's addition formula (parameter-raising identity)**: for `-1 < α`, `-1 < β`, and
`α + β + 1 ≠ 0`, summing `P_ν^{(α, β)}(x)` against
`(2ν + α + β + 1) Γ(ν + α + β + 1) / Γ(ν + β + 1)` over `0 ≤ ν ≤ d` yields
`(Γ(d + α + β + 2) / Γ(d + β + 1)) P_d^{(α + 1, β)}(x)`. -/
theorem sum_jacobiPoly_eq_jacobiPoly_add_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαβ : α + β + 1 ≠ 0) (d : ℕ) (x : ℝ) :
    ∑ ν ∈ Finset.range (d + 1), ((2 * (ν : ℝ) + α + β + 1) * Real.Gamma ((ν : ℝ) + α + β + 1) /
        Real.Gamma ((ν : ℝ) + β + 1)) * (jacobiPoly ℝ α β ν).eval x =
      (Real.Gamma ((d : ℝ) + α + β + 2) / Real.Gamma ((d : ℝ) + β + 1)) *
        (jacobiPoly ℝ (α + 1) β d).eval x := by
  rw [show Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, mul_zero, zero_add, jacobiPoly_zero, eval_one, mul_one]
  rw [show (α + β + 1) * Real.Gamma (α + β + 1) = Real.Gamma (α + β + 2) by
    rw [show α + β + 2 = (α + β + 1) + 1 by ring, Real.Gamma_add_one hαβ]]
  exact sum_Icc_jacobiPoly_eq_jacobiPoly_add_one hα hβ d x

/-! ### Section 2: Szegő Theorem 7.32.1 (Endpoint Dominance on Subintervals) -/

private lemma ring_choose_add_pos {α : ℝ} (hα : -1 < α) (n : ℕ) :
    0 < Ring.choose (α + (n : ℝ)) n := by
  simpa [eval_one_jacobiPoly] using
    (JacobiBernstein.jacobiPoly_eval_one_gamma_and_deriv (β := 0) hα n).2.1

private lemma abs_jacobiPoly_le_choose_right_aux {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
    (hαβ : 0 < α + β + 1) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc ((β - α) / (α + β + 1)) 1) :
    |(jacobiPoly ℝ α β n).eval x| ≤ Ring.choose (α + (n : ℝ)) n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  set P := jacobiPoly ℝ α β n; set lam : ℝ := (n : ℝ) * ((n : ℝ) + α + β + 1)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlam : 0 < lam := mul_pos (by linarith) (by linarith); set x₀ : ℝ := (β - α) / (α + β + 1)
  have hx₀_ge : -1 ≤ x₀ := by dsimp only [x₀]; rw [le_div_iff₀ hαβ]; linarith
  let f : ℝ → ℝ := fun t ↦ P.eval t ^ 2 + (1 - t ^ 2) / lam * P.derivative.eval t ^ 2
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      (2 * P.derivative.eval t ^ 2 / lam * ((α - β) + (α + β + 1) * t)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ P.eval s ^ 2) (2 * P.eval t * P.derivative.eval t) t := by
      simpa [pow_one] using (P.hasDerivAt t).fun_pow 2
    have hd2 : HasDerivAt (fun s ↦ (1 - s ^ 2) / lam) (-2 * t / lam) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).div_const lam).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun s ↦ P.derivative.eval s ^ 2)
        (2 * P.derivative.eval t * P.derivative.derivative.eval t) t := by
      simpa [pow_one] using (P.derivative.hasDerivAt t).fun_pow 2
    refine (hd1.add (hd2.mul hd3)).congr_deriv ?_
    have hode := congrArg (eval t) (jacobiPoly_ode ℝ α β n)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hode
    field_simp [hlam.ne']; dsimp only [lam, P]; linear_combination P.derivative.eval t * hode
  have hf_mono := monotoneOn_of_deriv_nonneg (convex_Icc x₀ 1)
    (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hf_deriv t).deriv]
      exact mul_nonneg (by positivity) (by linarith [(div_le_iff₀ hαβ).mp (interior_subset ht).1])
  have hPx_sq : P.eval x ^ 2 ≤ Ring.choose (α + (n : ℝ)) n ^ 2 :=
    (le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (by nlinarith [hx.2, hx₀_ge.trans hx.1]) hlam.le) (sq_nonneg _))).trans
      ((hf_mono hx ⟨by dsimp only [x₀]; rw [div_le_iff₀ hαβ]; linarith, le_rfl⟩ hx.2).trans_eq
        (by dsimp only [f, P]; rw [eval_one_jacobiPoly]; norm_num))
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (ring_choose_add_pos (by linarith) n).le]
  exact Real.sqrt_le_sqrt hPx_sq

/-- **Szegő Theorem 7.32.1 (right subinterval)**: for `-1 / 2 < α`, `-1 / 2 < β`, and every
`x ∈ [(β - α) / (α + β + 1), 1]`, `|P_n^{(α, β)}(x)| ≤ Ring.choose (α + n) n`. -/
theorem abs_jacobiPoly_le_choose_right {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc ((β - α) / (α + β + 1)) 1) :
    |(jacobiPoly ℝ α β n).eval x| ≤ Ring.choose (α + (n : ℝ)) n :=
  abs_jacobiPoly_le_choose_right_aux hα.le hβ.le (by linarith) n hx

/-- **Szegő Theorem 7.32.1 (left subinterval)**: for `-1 / 2 < α`, `-1 / 2 < β`, and every
`x ∈ [-1, (β - α) / (α + β + 1)]`, `|P_n^{(α, β)}(x)| ≤ Ring.choose (β + n) n`. -/
theorem abs_jacobiPoly_le_choose_left {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1) ((β - α) / (α + β + 1))) :
    |(jacobiPoly ℝ α β n).eval x| ≤ Ring.choose (β + (n : ℝ)) n := by
  have h := abs_jacobiPoly_le_choose_right hβ hα n (x := -x)
    ⟨by rw [show (α - β) / (β + α + 1) = -((β - α) / (α + β + 1)) by ring]; linarith [hx.2],
      by linarith [hx.1]⟩
  rwa [jacobiPoly_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h

/-! ### Section 3: Variation of Parameters, `L²` Norm, and Global Liouville–Sonin Bound -/

private lemma jacU_eq (α β : ℝ) (n : ℕ) (t : ℝ) : jacU α β n t =
    Real.sin (t / 2) ^ (α + 1 / 2) * Real.cos (t / 2) ^ (β + 1 / 2) *
      (jacobiPoly ℝ α β n).eval (Real.cos t) := rfl

private lemma jacPhi_eq (N A B t : ℝ) : jacPhi N A B t =
    N ^ 2 + A / (4 * Real.sin (t / 2) ^ 2) + B / (4 * Real.cos (t / 2) ^ 2) := rfl

private lemma jacPhiDeriv_eq (A B t : ℝ) : jacPhiDeriv A B t =
    -A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) +
      B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3) := rfl

private lemma sin_half_pos_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin (t / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos ht.1) (by linarith [ht.2, Real.pi_pos])

private lemma cos_half_pos_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) : 0 < Real.cos (t / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩

private lemma sin_half_nonneg_of_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) : 0 ≤ Real.sin (t / 2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])

private lemma cos_half_nonneg_of_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) : 0 ≤ Real.cos (t / 2) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩

private lemma div_pi_le_sin_half {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    t / Real.pi ≤ Real.sin (t / 2) :=
  (show t / Real.pi = 2 / Real.pi * (t / 2) by ring).le.trans
    (Real.mul_le_sin (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos]))

private lemma sin_half_ge_of_div_le {c N θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (h : c / N ≤ θ) :
    c / (Real.pi * N) ≤ Real.sin (θ / 2) :=
  ((show c / (Real.pi * N) = (c / N) / Real.pi by rw [div_mul_eq_div_div, div_right_comm]).le.trans
    (div_le_div_of_nonneg_right h Real.pi_pos.le)).trans (div_pi_le_sin_half hθ)

private lemma monotoneOn_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ interior s, 0 ≤ f' t) : MonotoneOn f s :=
  monotoneOn_of_deriv_nonneg hs (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv]; exact hnn t ht

private lemma antitoneOn_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (hnp : ∀ t ∈ interior s, f' t ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_deriv_nonpos hs (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv]; exact hnp t ht

private lemma half_angle_trig (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 ∧
    1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 ∧
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have hc := Real.cos_two_mul' (θ / 2); have hs := Real.sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hc hs
  exact ⟨by linarith [Real.sin_sq_add_cos_sq (θ / 2)],
    by linarith [Real.sin_sq_add_cos_sq (θ / 2)], hs⟩

private lemma abs_jacU_eq {α β : ℝ} (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) : |jacU α β n θ| =
    Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
      |(jacobiPoly ℝ α β n).eval (Real.cos θ)| := by
  rw [jacU_eq, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sin_half_nonneg_of_Icc hθ) _),
    abs_of_nonneg (Real.rpow_nonneg (cos_half_nonneg_of_Icc hθ) _)]

private lemma abs_jacU_pi_sub (α β : ℝ) (n : ℕ) (θ : ℝ) :
    |jacU α β n θ| = |jacU β α n (Real.pi - θ)| := by
  have h := jacU_pi_sub α β n (Real.pi - θ); rw [sub_sub_cancel] at h
  rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma continuous_jacU {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (n : ℕ) :
    Continuous (jacU α β n) := by
  have hrpow : ∀ (f : ℝ → ℝ) (p : ℝ), Continuous f → 0 ≤ p → Continuous fun t ↦ f t ^ p := by
    intro f p hf hp; rcases eq_or_lt_of_le hp with rfl | hpos
    · exact continuous_const.congr fun t ↦ (Real.rpow_zero _).symm
    · exact hf.rpow_const fun _ ↦ Or.inr hpos.le
  exact (((hrpow _ _ (Real.continuous_sin.comp (continuous_id.div_const 2)) (by linarith)).mul
    (hrpow _ _ (Real.continuous_cos.comp (continuous_id.div_const 2)) (by linarith))).mul
    ((jacobiPoly ℝ α β n).continuous.comp Real.continuous_cos)).congr fun t ↦ (jacU_eq α β n t).symm

private lemma jacU_sq_integral_split {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
    (n : ℕ) (δ : ℝ) : ∫ θ in (0 : ℝ)..Real.pi, jacU α β n θ ^ 2 =
      (∫ θ in (0 : ℝ)..δ, jacU α β n θ ^ 2) + (∫ θ in δ..(Real.pi - δ), jacU α β n θ ^ 2) +
      (∫ θ in (Real.pi - δ)..Real.pi, jacU α β n θ ^ 2) := by
  have hc : Continuous (fun θ ↦ jacU α β n θ ^ 2) := (continuous_jacU hα hβ n).pow 2
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 δ)
      (hc.intervalIntegrable (μ := volume) δ (Real.pi - δ)),
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (Real.pi - δ))
      (hc.intervalIntegrable (μ := volume) (Real.pi - δ) Real.pi)]

private lemma exists_bound_nat_of_eventually (f : ℕ → ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, f n ≤ C₀) : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → f n ≤ C := by
  induction N₀ generalizing C₀ with
  | zero => exact ⟨C₀, hC₀, fun n _ ↦ hN₀ n (Nat.zero_le n)⟩
  | succ k ih =>
    refine ih (C₀ := max C₀ (f k)) (hC₀.trans_le (le_max_left _ _)) fun n hn ↦
      (eq_or_lt_of_le hn).elim (fun h ↦ h ▸ le_max_right _ _)
        fun h ↦ (hN₀ n h).trans (le_max_left _ _)

private lemma tendsto_gamma_div_rpow_factorial (s : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + s + 1) / ((n : ℝ) ^ s * (n ! : ℝ))) atTop (𝓝 1) := by
  refine ((Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) s).ne'
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))).mp
    (Real.isEquivalent_Gamma_natCast_add_one_add s)).congr fun n ↦ ?_
  simp only [Pi.div_apply]; rw [show (n : ℝ) + 1 + s = (n : ℝ) + s + 1 by ring]

private lemma integral_cos_subst {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (g : ℝ → ℝ) :
    ∫ x in (Real.cos b)..(Real.cos a), g x = ∫ θ in a..b, g (Real.cos θ) * Real.sin θ := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := a) (b := b)
    (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := g) Real.continuous_cos.continuousOn
    (fun θ _ ↦ Real.hasDerivAt_cos θ) fun θ hθ ↦ by
      rw [min_eq_left hab, max_eq_right hab] at hθ
      exact neg_nonpos.mpr
        (Real.sin_nonneg_of_nonneg_of_le_pi (ha.trans hθ.1.le) (hθ.2.le.trans hb))
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm (Real.cos a) (Real.cos b)]; linarith

/-- Exact trigonometric `L²` squared norm of the Liouville-normalized Jacobi function
`u_n(θ) = sin^(α + 1 / 2)(θ / 2) cos^(β + 1 / 2)(θ / 2) P_n^{(α, β)}(cos θ)` on `[0, π]`. -/
theorem integral_jacobiWeight_sq_trig {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
          (jacobiPoly ℝ α β n).eval (Real.cos θ)) ^ 2 =
      (1 / (2 * (n : ℝ) + α + β + 1)) * (Real.Gamma ((n : ℝ) + α + 1) *
        Real.Gamma ((n : ℝ) + β + 1) / (Real.Gamma ((n : ℝ) + α + β + 1) * (n ! : ℝ))) := by
  have hsub := integral_cos_subst le_rfl Real.pi_pos.le le_rfl
    (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2)
  rw [Real.cos_pi, Real.cos_zero] at hsub
  have hcon : ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ α * (1 + Real.cos θ) ^ β *
        ((jacobiPoly ℝ α β n).eval (Real.cos θ)) ^ 2 * Real.sin θ =
      (2 : ℝ) ^ (α + β + 1) * ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
          (jacobiPoly ℝ α β n).eval (Real.cos θ)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ θ : ℝ ∂volume, θ ≠ Real.pi by rw [ae_iff]; simp] with θ hθne hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    have hθ_oo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθne⟩
    have hs := sin_half_pos_of_Ioo hθ_oo; have hc := cos_half_pos_of_Ioo hθ_oo
    obtain ⟨h1mc, h1pc, hsin2⟩ := half_angle_trig θ
    rw [h1mc, h1pc, hsin2, Real.mul_rpow zero_le_two (sq_nonneg _),
      Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast (Real.sin (θ / 2)) 2,
      ← Real.rpow_mul hs.le, ← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hc.le,
      mul_pow, mul_pow, ← Real.rpow_natCast (Real.sin (θ / 2) ^ _) 2, ← Real.rpow_mul hs.le,
      ← Real.rpow_natCast (Real.cos (θ / 2) ^ _) 2, ← Real.rpow_mul hc.le,
      show (α + 1 / 2) * (2 : ℕ) = 2 * α + 1 by push_cast; ring, Real.rpow_add_one hs.ne',
      show (β + 1 / 2) * (2 : ℕ) = 2 * β + 1 by push_cast; ring, Real.rpow_add_one hc.ne',
      ← show (2 : ℝ) ^ α * (2 : ℝ) ^ β * 2 = (2 : ℝ) ^ (α + β + 1) by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add_one two_pos.ne']]
    push_cast; ring
  have hsq := integral_jacobiPoly_sq hα hβ n hn; rw [hsub, hcon] at hsq
  refine mul_left_cancel₀ (Real.rpow_pos_of_pos two_pos (α + β + 1)).ne' ?_; rw [hsq]; ring

private lemma tendsto_natCast_mul_integral_jacU_sq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, (jacU α β n θ) ^ 2)
      atTop (𝓝 (1 / 2)) := by
  have hrat : Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
      (Real.Gamma ((n : ℝ) + α + β + 1) * (n ! : ℝ))) atTop (𝓝 1) := by
    have h1 := ((tendsto_gamma_div_rpow_factorial α).mul
      (tendsto_gamma_div_rpow_factorial β)).div (tendsto_gamma_div_rpow_factorial (α + β))
      one_ne_zero
    rw [mul_one, div_one] at h1; refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; have hn_pos : (0 : ℝ) < n := by linarith
    simp only [Pi.div_apply]; rw [show (n : ℝ) + (α + β) + 1 = (n : ℝ) + α + β + 1 by ring,
      Real.rpow_add hn_pos]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      (Real.Gamma_pos_of_pos (show 0 < (n : ℝ) + α + β + 1 by linarith)).ne',
      (Real.rpow_pos_of_pos hn_pos α).ne', (Real.rpow_pos_of_pos hn_pos β).ne']
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * (n : ℝ) + α + β + 1)) atTop (𝓝 (1 / 2)) := by
    have hden : Tendsto (fun n : ℕ ↦ (2 : ℝ) + (α + β + 1) / (n : ℝ)) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := α + β + 1)).div_atTop tendsto_natCast_atTop_atTop)
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div hden two_ne_zero).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Pi.div_apply]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring
  have hprod := hlin.mul hrat; rw [mul_one] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [jacU_eq]; rw [integral_jacobiWeight_sq_trig hα hβ n (Or.inl (by omega))]; ring

private lemma exists_bound_choose_div_rpow {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → Ring.choose (α + (n : ℝ)) n ≤ C * (n : ℝ) ^ α := by
  have hGα : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hlim : Tendsto (fun n : ℕ ↦ Ring.choose (α + (n : ℝ)) n / (n : ℝ) ^ α) atTop
      (𝓝 (1 / Real.Gamma (α + 1))) := by
    refine ((tendsto_gamma_div_rpow_factorial α).div_const (Real.Gamma (α + 1))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hch := (jacobiPoly_eval_one_gamma_and_deriv (β := 0) hα n).1
    rw [eval_one_jacobiPoly] at hch; rw [hch]
    field_simp [hGα.ne', (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (div_lt_div_of_pos_right one_lt_two hGα)))
  obtain ⟨C, hCpos, hC⟩ := exists_bound_nat_of_eventually
    (fun n ↦ Ring.choose (α + (n : ℝ)) n / (n : ℝ) ^ α) (by positivity) fun n hn ↦ (hN₀ n hn).le
  exact ⟨C, hCpos, fun n hn ↦
    (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α)).mp (hC n hn)⟩

private lemma exists_amp_phase (a b ω θ₀ : ℝ) : ∃ phi : ℝ, ∀ θ : ℝ,
    a * Real.cos (ω * (θ - θ₀)) + b * Real.sin (ω * (θ - θ₀)) =
      Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (ω * θ + phi) := by
  set R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hR : R = 0
  · have hsq : a ^ 2 + b ^ 2 = 0 := by
      have := congrArg (· ^ 2) hR; rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
    exact ⟨0, fun θ ↦ by simp [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg b] : a ^ 2 = 0),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a] : b ^ 2 = 0), hR]⟩
  · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    have habs : |a / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hRpos, div_le_one hRpos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
    let ψ : ℝ := if 0 ≤ b then Real.arccos (a / R) else -Real.arccos (a / R)
    have hcosψ : Real.cos ψ = a / R := by
      dsimp only [ψ]; split_ifs <;> simp [Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
    have hsinψ : Real.sin ψ = b / R := by
      have h1 : Real.sin (Real.arccos (a / R)) = |b| / R := by
        rw [Real.sin_arccos, show 1 - (a / R) ^ 2 = (|b| / R) ^ 2 by
          rw [div_pow, div_pow, sq_abs]; field_simp [hRpos.ne']
          linarith [Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)]]
        exact Real.sqrt_sq (by positivity)
      dsimp only [ψ]; split_ifs with hb
      · rw [h1, abs_of_nonneg hb]
      · rw [Real.sin_neg, h1, abs_of_neg (lt_of_not_ge hb)]; ring
    refine ⟨-ω * θ₀ - ψ, fun θ ↦ ?_⟩
    rw [show ω * θ + (-ω * θ₀ - ψ) = ω * (θ - θ₀) - ψ by ring, Real.cos_sub, hcosψ, hsinψ]
    field_simp [hRpos.ne']

private lemma jacU_variation_of_parameters (α β : ℝ) (n : ℕ) {θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hN : 0 < (n : ℝ) + (α + β + 1) / 2) :
    jacU α β n θ = jacU α β n θ₀ * Real.cos (((n : ℝ) + (α + β + 1) / 2) * (θ - θ₀)) +
      (jacUDeriv α β n θ₀ / ((n : ℝ) + (α + β + 1) / 2)) *
        Real.sin (((n : ℝ) + (α + β + 1) / 2) * (θ - θ₀)) -
      (1 / ((n : ℝ) + (α + β + 1) / 2)) * ∫ t in θ₀..θ,
        ((1 / 4 - α ^ 2) / (4 * Real.sin (t / 2) ^ 2) +
          (1 / 4 - β ^ 2) / (4 * Real.cos (t / 2) ^ 2)) *
        jacU α β n t * Real.sin (((n : ℝ) + (α + β + 1) / 2) * (θ - t)) := by
  set N : ℝ := (n : ℝ) + (α + β + 1) / 2
  set q : ℝ → ℝ := fun t ↦ (1 / 4 - α ^ 2) / (4 * Real.sin (t / 2) ^ 2) +
    (1 / 4 - β ^ 2) / (4 * Real.cos (t / 2) ^ 2)
  have hsub := (convex_Ioo 0 Real.pi).ordConnected.uIcc_subset hθ₀ hθ
  let g : ℝ → ℝ := fun t ↦
    jacUDeriv α β n t * Real.sin (N * (θ - t)) + N * jacU α β n t * Real.cos (N * (θ - t))
  have hg_deriv : ∀ t ∈ Set.uIcc θ₀ θ, HasDerivAt g
      (-q t * jacU α β n t * Real.sin (N * (θ - t))) t := fun t ht ↦ by
    obtain ⟨hu, hu'⟩ := hasDerivAt_jacU_and_ode α β n (hsub ht)
    have harg : HasDerivAt (fun τ ↦ N * (θ - τ)) (-N) t := by
      simpa using ((hasDerivAt_const t θ).sub (hasDerivAt_id t)).const_mul N
    refine ((hu'.mul harg.sin).add ((hu.const_mul N).mul harg.cos)).congr_deriv ?_
    rw [show jacPhi N (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t = N ^ 2 + q t by
      rw [jacPhi_eq]; dsimp only [q]; ring]; ring
  have hq_cont : ContinuousOn q (Set.uIcc θ₀ θ) :=
    (continuousOn_const.div (by fun_prop) fun t ht ↦
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (sin_half_pos_of_Ioo (hsub ht)).ne')).add
      (continuousOn_const.div (by fun_prop) fun t ht ↦
        mul_ne_zero (by norm_num) (pow_ne_zero 2 (cos_half_pos_of_Ioo (hsub ht)).ne'))
  have hu_cont : ContinuousOn (jacU α β n) (Set.uIcc θ₀ θ) := fun t ht ↦
    (hasDerivAt_jacU_and_ode α β n (hsub ht)).1.continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (((hq_cont.neg.mul hu_cont).mul (by fun_prop)).intervalIntegrable)
  rw [show ∫ t in θ₀..θ, -q t * jacU α β n t * Real.sin (N * (θ - t)) =
      -(∫ t in θ₀..θ, q t * jacU α β n t * Real.sin (N * (θ - t))) by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
    show g θ = N * jacU α β n θ by simp [g]] at hftc
  dsimp only [g] at hftc; apply mul_left_cancel₀ (show N ≠ 0 from hN.ne')
  rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hN.ne',
    ← mul_assoc N (1 / N), mul_one_div_cancel hN.ne', one_mul]; linarith [hftc]

private lemma abs_integral_cos_sq_sub_le {a b ω : ℝ} (hω : 0 < ω) (phi : ℝ) :
    |(∫ θ in a..b, Real.cos (ω * θ + phi) ^ 2) - (b - a) / 2| ≤ 1 / (2 * ω) := by
  let F : ℝ → ℝ := fun θ ↦ θ / 2 + Real.sin (2 * (ω * θ + phi)) / (4 * ω)
  have hF : ∀ θ ∈ Set.uIcc a b, HasDerivAt F (Real.cos (ω * θ + phi) ^ 2) θ := fun θ _ ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * (ω * t + phi)) (2 * ω) θ := by
      simpa using (((hasDerivAt_id θ).const_mul ω).add_const phi).const_mul 2
    refine (((hasDerivAt_id θ).div_const 2).add (harg.sin.div_const (4 * ω))).congr_deriv ?_
    rw [Real.cos_two_mul (ω * θ + phi)]; field_simp [hω.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun θ ↦ Real.cos (ω * θ + phi) ^ 2).intervalIntegrable a b),
    show F b - F a - (b - a) / 2 =
      (Real.sin (2 * (ω * b + phi)) - Real.sin (2 * (ω * a + phi))) / (4 * ω) by
        dsimp only [F]; ring,
    abs_div, abs_of_pos (by positivity : 0 < 4 * ω)]
  have hbd : |Real.sin (2 * (ω * b + phi)) - Real.sin (2 * (ω * a + phi))| ≤ 2 :=
    (abs_sub _ _).trans
      ((add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans_eq (by norm_num))
  exact (div_le_div_of_nonneg_right hbd (by positivity)).trans_eq (by field_simp [hω.ne']; ring)

private lemma jacU_interior_approx (α β : ℝ) (n : ℕ) {δ θ₀ : ℝ}
    (hδ0 : 0 < δ) (hδπ : δ < Real.pi / 2) (hθ₀ : θ₀ ∈ Set.Icc δ (Real.pi - δ))
    (hN_pos : 0 < (n : ℝ) + (α + β + 1) / 2)
    (hN_big : 2 * Real.pi * ((|1 / 4 - α ^ 2| + |1 / 4 - β ^ 2|) /
        (4 * Real.sin (δ / 2) ^ 2)) ≤ (n : ℝ) + (α + β + 1) / 2) :
    let N : ℝ := (n : ℝ) + (α + β + 1) / 2
    let M : ℝ := (|1 / 4 - α ^ 2| + |1 / 4 - β ^ 2|) / (4 * Real.sin (δ / 2) ^ 2)
    let amp : ℝ := Real.sqrt (jacU α β n θ₀ ^ 2 + (jacUDeriv α β n θ₀ / N) ^ 2)
    ∃ phi : ℝ,
      (∀ θ ∈ Set.Icc δ (Real.pi - δ), |jacU α β n θ| ≤ 2 * amp) ∧
      (∀ θ ∈ Set.Icc δ (Real.pi - δ),
        |jacU α β n θ - amp * Real.cos (N * θ + phi)| ≤ (2 * Real.pi * M / N) * amp) ∧
      |(∫ θ in δ..(Real.pi - δ), jacU α β n θ ^ 2) - amp ^ 2 * ((Real.pi - 2 * δ) / 2)| ≤
        ((6 * Real.pi ^ 2 * M + 1 / 2) / N) * amp ^ 2 := by
  intro N M amp
  have hIcc_sub : Set.Icc δ (Real.pi - δ) ⊆ Set.Ioo 0 Real.pi := fun t ht ↦
    ⟨hδ0.trans_le ht.1, ht.2.trans_lt (by linarith)⟩
  have hδ_le : δ ≤ Real.pi - δ := by linarith
  have hsinδ_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith [Real.pi_pos])
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  let q : ℝ → ℝ := fun t ↦ (1 / 4 - α ^ 2) / (4 * Real.sin (t / 2) ^ 2) +
    (1 / 4 - β ^ 2) / (4 * Real.cos (t / 2) ^ 2)
  have hq_le : ∀ t ∈ Set.Icc δ (Real.pi - δ), |q t| ≤ M := fun t ht ↦ by
    have hdiv : ∀ c s : ℝ, 0 < s → Real.sin (δ / 2) ≤ s →
        |c / (4 * s ^ 2)| ≤ |c| / (4 * Real.sin (δ / 2) ^ 2) := fun c s hs hle ↦ by
      rw [abs_div, abs_of_pos (show 0 < 4 * s ^ 2 by positivity)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by gcongr)
    exact (abs_add_le _ _).trans ((add_le_add
      (hdiv _ _ (sin_half_pos_of_Ioo (hIcc_sub ht)) (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith) (by linarith [ht.2]) (by linarith [ht.1])))
      (hdiv _ _ (cos_half_pos_of_Ioo (hIcc_sub ht)) (by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.1])
          (by linarith [ht.2])))).trans_eq (by dsimp only [M]; ring))
  obtain ⟨phi, hphi⟩ := exists_amp_phase (jacU α β n θ₀) (jacUDeriv α β n θ₀ / N) N θ₀
  have hu_cont : ContinuousOn (jacU α β n) (Set.Icc δ (Real.pi - δ)) := fun t ht ↦
    (hasDerivAt_jacU_and_ode α β n (hIcc_sub ht)).1.continuousAt.continuousWithinAt
  obtain ⟨θm, hθm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hδ_le) hu_cont.abs
  set S : ℝ := |jacU α β n θm|
  have hdiff_S : ∀ θ ∈ Set.Icc δ (Real.pi - δ),
      |jacU α β n θ - amp * Real.cos (N * θ + phi)| ≤ Real.pi * M / N * S := fun θ hθ ↦ by
    have hv := jacU_variation_of_parameters α β n (hIcc_sub hθ₀) (hIcc_sub hθ) hN_pos
    rw [hphi θ] at hv
    rw [show jacU α β n θ - amp * Real.cos (N * θ + phi) =
        -(1 / N) * ∫ t in θ₀..θ, q t * jacU α β n t * Real.sin (N * (θ - t)) by linarith,
      abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / N)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₀) (b := θ) (C := M * S)
      (f := fun t ↦ q t * jacU α β n t * Real.sin (N * (θ - t))) fun t ht ↦ by
        have ht' := (convex_Icc δ (Real.pi - δ)).ordConnected.uIcc_subset hθ₀ hθ
          (Set.uIoc_subset_uIcc ht)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
          (mul_le_mul (hq_le t ht') (hmax ht') (abs_nonneg _) hM_nn)
    simp only [Real.norm_eq_abs] at hnorm
    have hdist : |θ - θ₀| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [hθ.1, hθ₀.2], by linarith [hθ.2, hθ₀.1]⟩
    exact ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist (by positivity))
        (by positivity))).trans_eq (by ring)
  have hcos_le : ∀ θ : ℝ, |amp * Real.cos (N * θ + phi)| ≤ amp := fun θ ↦ by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  have hS_le : S ≤ 2 * amp := by
    have htri := abs_add_le (amp * Real.cos (N * θm + phi))
      (jacU α β n θm - amp * Real.cos (N * θm + phi))
    rw [add_sub_cancel] at htri; linarith [hdiff_S θm hθm, hcos_le θm, mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hN_pos).mpr (by dsimp only [N, M]; linarith : Real.pi * M ≤ (1 / 2) * N))
      (abs_nonneg (jacU α β n θm))]
  have hu_le : ∀ θ ∈ Set.Icc δ (Real.pi - δ), |jacU α β n θ| ≤ 2 * amp :=
    fun θ hθ ↦ (hmax hθ).trans hS_le
  have hdiff : ∀ θ ∈ Set.Icc δ (Real.pi - δ),
      |jacU α β n θ - amp * Real.cos (N * θ + phi)| ≤ (2 * Real.pi * M / N) * amp :=
    fun θ hθ ↦ (hdiff_S θ hθ).trans ((by gcongr : Real.pi * M / N * S ≤
      Real.pi * M / N * (2 * amp)).trans_eq (by ring))
  refine ⟨phi, hu_le, hdiff, ?_⟩
  have hsq_int : |(∫ θ in δ..(Real.pi - δ), jacU α β n θ ^ 2) -
      ∫ θ in δ..(Real.pi - δ), (amp * Real.cos (N * θ + phi)) ^ 2| ≤
      (6 * Real.pi ^ 2 * M / N) * amp ^ 2 := by
    have hc_int : IntervalIntegrable (fun θ ↦ (amp * Real.cos (N * θ + phi)) ^ 2)
        volume δ (Real.pi - δ) :=
      (by fun_prop : Continuous fun θ ↦ (amp * Real.cos (N * θ + phi)) ^ 2).intervalIntegrable _ _
    have hu_int : IntervalIntegrable (fun θ ↦ jacU α β n θ ^ 2) volume δ (Real.pi - δ) :=
      ((hu_cont.pow 2).mono (by rw [Set.uIcc_of_le hδ_le])).intervalIntegrable
    rw [← intervalIntegral.integral_sub hu_int hc_int]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi - δ)
      (C := (6 * Real.pi * M / N) * amp ^ 2)
      (f := fun θ ↦ jacU α β n θ ^ 2 - (amp * Real.cos (N * θ + phi)) ^ 2) fun θ hθ ↦ by
        rw [Set.uIoc_of_le hδ_le] at hθ; have hθ' : θ ∈ Set.Icc δ (Real.pi - δ) := ⟨hθ.1.le, hθ.2⟩
        rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
        have hsum : |jacU α β n θ + amp * Real.cos (N * θ + phi)| ≤ 3 * amp :=
          (abs_add_le _ _).trans (by linarith [hu_le θ hθ', hcos_le θ])
        exact (mul_le_mul hsum (hdiff θ hθ') (abs_nonneg _) (by positivity)).trans_eq (by ring)
    simp only [Real.norm_eq_abs] at h
    have hlen : |Real.pi - δ - δ| ≤ Real.pi := by rw [abs_of_nonneg (by linarith)]; linarith
    calc _ ≤ (6 * Real.pi * M / N) * amp ^ 2 * |Real.pi - δ - δ| := h
      _ ≤ (6 * Real.pi * M / N) * amp ^ 2 * Real.pi := by gcongr
      _ = (6 * Real.pi ^ 2 * M / N) * amp ^ 2 := by ring
  have hcos_int : |(∫ θ in δ..(Real.pi - δ), (amp * Real.cos (N * θ + phi)) ^ 2) -
      amp ^ 2 * ((Real.pi - 2 * δ) / 2)| ≤ (1 / (2 * N)) * amp ^ 2 := by
    rw [show ∫ θ in δ..(Real.pi - δ), (amp * Real.cos (N * θ + phi)) ^ 2 =
        amp ^ 2 * ∫ θ in δ..(Real.pi - δ), Real.cos (N * θ + phi) ^ 2 by
          simp_rw [mul_pow, intervalIntegral.integral_const_mul],
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg amp)]
    have h := abs_integral_cos_sq_sub_le (a := δ) (b := Real.pi - δ) hN_pos phi
    rw [show Real.pi - δ - δ = Real.pi - 2 * δ by ring] at h
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (mul_comm _ _)
  exact (abs_sub_le _ (∫ θ in δ..(Real.pi - δ), (amp * Real.cos (N * θ + phi)) ^ 2) _).trans
    ((add_le_add hsq_int hcos_int).trans_eq (by field_simp [hN_pos.ne']))

private lemma exists_bound_jacAmp {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → Real.sqrt (jacU α β n θ₀ ^ 2 +
        (jacUDeriv α β n θ₀ / ((n : ℝ) + (α + β + 1) / 2)) ^ 2) ≤ C / Real.sqrt n := by
  let δ : ℝ := min θ₀ (Real.pi - θ₀) / 2
  have hδ0 : 0 < δ := half_pos (lt_min hθ₀.1 (sub_pos.mpr hθ₀.2))
  have hδπ : δ < Real.pi / 2 := by
    have : min θ₀ (Real.pi - θ₀) ≤ Real.pi / 2 :=
      (le_total θ₀ (Real.pi / 2)).elim (fun h ↦ (min_le_left _ _).trans h)
        fun h ↦ (min_le_right _ _).trans (by linarith)
    dsimp only [δ]; linarith [Real.pi_pos]
  have hθ₀_mem : θ₀ ∈ Set.Icc δ (Real.pi - δ) :=
    ⟨by dsimp only [δ]; linarith [min_le_left θ₀ (Real.pi - θ₀), hθ₀.1],
      by dsimp only [δ]; linarith [min_le_right θ₀ (Real.pi - θ₀), hθ₀.2]⟩
  set M : ℝ := (|1 / 4 - α ^ 2| + |1 / 4 - β ^ 2|) / (4 * Real.sin (δ / 2) ^ 2)
  set K : ℝ := 6 * Real.pi ^ 2 * M + 1 / 2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_natCast_mul_integral_jacU_sq (α := α) (β := β) (by linarith) (by linarith)).eventually
      (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (2 * Real.pi * M) (4 * K / (Real.pi - 2 * δ)))
  let amp : ℕ → ℝ := fun n ↦ Real.sqrt (jacU α β n θ₀ ^ 2 +
    (jacUDeriv α β n θ₀ / ((n : ℝ) + (α + β + 1) / 2)) ^ 2)
  have htail : ∀ n ≥ max (max N₁ N₂) 1,
      Real.sqrt n * amp n ≤ Real.sqrt (4 / (Real.pi - 2 * δ)) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
    have hN_ge : (n : ℝ) ≤ (n : ℝ) + (α + β + 1) / 2 := by linarith
    have hN_pos : 0 < (n : ℝ) + (α + β + 1) / 2 := lt_of_lt_of_le hn_pos hN_ge
    have hn_gt := hN₂.trans_le (Nat.cast_le.mpr
      ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)))
    obtain ⟨_, _, _, hint_bd⟩ := jacU_interior_approx α β n hδ0 hδπ hθ₀_mem hN_pos
      (((le_max_left _ _).trans hn_gt.le).trans hN_ge)
    have hK_le : K / ((n : ℝ) + (α + β + 1) / 2) ≤ (Real.pi - 2 * δ) / 4 := by
      rw [div_le_iff₀ hN_pos]
      linarith [(div_le_iff₀ (show 0 < Real.pi - 2 * δ by linarith)).mp
        (((le_max_right _ _).trans hn_gt.le).trans hN_ge)]
    have hsub_int : ∫ θ in δ..(Real.pi - δ), jacU α β n θ ^ 2 ≤
        ∫ θ in (0 : ℝ)..Real.pi, jacU α β n θ ^ 2 := by
      rw [jacU_sq_integral_split hα hβ n δ]
      have h1 : 0 ≤ ∫ θ in (0 : ℝ)..δ, jacU α β n θ ^ 2 :=
        intervalIntegral.integral_nonneg hδ0.le fun _ _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∫ θ in (Real.pi - δ)..Real.pi, jacU α β n θ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      linarith
    have hlow : ((Real.pi - 2 * δ) / 4) * amp n ^ 2 ≤
        ∫ θ in (0 : ℝ)..Real.pi, jacU α β n θ ^ 2 := by
      have habs := (abs_le.mp hint_bd).1
      have hmul := mul_le_mul_of_nonneg_right hK_le (sq_nonneg (amp n))
      dsimp only [amp, K] at hmul habs ⊢; linarith
    have hamp_sq : (n : ℝ) * amp n ^ 2 ≤ 4 / (Real.pi - 2 * δ) := by
      rw [le_div_iff₀ (show 0 < Real.pi - 2 * δ by linarith)]
      linarith [(mul_le_mul_of_nonneg_left hlow hn_pos.le).trans
        (hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn))).le]
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      mul_pow, Real.sq_sqrt hn_pos.le]
    exact Real.sqrt_le_sqrt hamp_sq
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_nat_of_eventually (fun n ↦ Real.sqrt n * amp n)
    (Real.sqrt_pos.mpr (div_pos (by norm_num) (by linarith))) htail
  exact ⟨C, hC_pos, fun n hn ↦
    (le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr (by rw [mul_comm]; exact hC n hn)⟩

private lemma exists_global_bound_of_eventually {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
    (h : ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ θ ∈ Set.Ioo 0 Real.pi, |jacU α β n θ| ≤ C / Real.sqrt n) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Set.Icc 0 Real.pi, |jacU α β n θ| ≤ C / Real.sqrt n := by
  obtain ⟨C₁, hC₁pos, N₀, hN₀⟩ := h
  have hIcc : ∀ n ≥ N₀, ∀ θ ∈ Set.Icc 0 Real.pi, |jacU α β n θ| ≤ C₁ / Real.sqrt n := by
    intro n hn θ hθ
    have hc : Continuous fun t ↦ |jacU α β n t| := (continuous_jacU hα hβ n).abs
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · exact le_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun t ht ↦ hN₀ n hn t ht)
    · rcases eq_or_lt_of_le hθ.2 with rfl | hπ
      · exact le_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT Real.pi_pos) fun t ht ↦ hN₀ n hn t ht)
      · exact hN₀ n hn θ ⟨h0, hπ⟩
  have hfin : ∀ n : ℕ, ∃ M ≥ 0, ∀ θ ∈ Set.Icc 0 Real.pi, |jacU α β n θ| ≤ M := fun n ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_jacU hα hβ n).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun θ hθ ↦ by
      simpa only [Real.norm_eq_abs] using (hM θ hθ).trans (le_max_left _ _)⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_nat_of_eventually (N₀ := N₀)
    (fun n ↦ if n < N₀ then Real.sqrt n * (hfin n).choose else C₁) hC₁pos
    fun n hn ↦ by simp [Nat.not_lt.mpr hn]
  refine ⟨C, hC_pos, fun n hn θ hθ ↦ ?_⟩
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  by_cases hlt : n < N₀
  · have hle : Real.sqrt n * (hfin n).choose ≤ C := by simpa [hlt] using hC n hn
    exact (le_div_iff₀ hsqn_pos).mpr (by nlinarith [(hfin n).choose_spec.2 θ hθ])
  · exact (hIcc n (Nat.le_of_not_lt hlt) θ hθ).trans
      (div_le_div_of_nonneg_right (by simpa [hlt] using hC n hn) hsqn_pos.le)

private lemma hasDerivAt_modified_sonin (α β : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    let N : ℝ := (n : ℝ) + (α + β + 1) / 2
    HasDerivAt (fun τ ↦ jacPhi N (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) τ * jacU α β n τ ^ 2 +
        jacUDeriv α β n τ ^ 2)
      (jacPhiDeriv (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t * jacU α β n t ^ 2) t := by
  intro N; obtain ⟨hu, hu'⟩ := hasDerivAt_jacU_and_ode α β n ht
  have hu2 : HasDerivAt (fun τ ↦ jacU α β n τ ^ 2) (2 * jacU α β n t * jacUDeriv α β n t) t := by
    simpa [pow_one] using hu.fun_pow 2
  have hu'2 : HasDerivAt (fun τ ↦ jacUDeriv α β n τ ^ 2)
      (2 * jacUDeriv α β n t * (-jacPhi N (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t * jacU α β n t)) t := by
    simpa [pow_one] using hu'.fun_pow 2
  exact (((hasDerivAt_jacPhi N (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) ht).mul hu2).add hu'2).congr_deriv
    (by ring)

private lemma abs_jacU_le_of_modified_sonin {α β N C₁ κ θ θ₀ : ℝ} {n : ℕ}
    (hN : 0 < N) (hC₁ : 0 < C₁) (hκ : 1 ≤ κ)
    (hΦ_lo : N ^ 2 / 2 ≤ jacPhi N (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) θ)
    (hΦ_hi : jacPhi N (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) θ₀ ≤ κ * N ^ 2)
    (hEt : jacPhi N (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) θ * jacU α β n θ ^ 2 + jacUDeriv α β n θ ^ 2 ≤
      jacPhi N (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) θ₀ * jacU α β n θ₀ ^ 2 + jacUDeriv α β n θ₀ ^ 2)
    (hamp : Real.sqrt (jacU α β n θ₀ ^ 2 + (jacUDeriv α β n θ₀ / N) ^ 2) ≤ C₁ / Real.sqrt n) :
    |jacU α β n θ| ≤ Real.sqrt (2 * κ) * C₁ / Real.sqrt n := by
  have hamp_sq : jacU α β n θ₀ ^ 2 + (jacUDeriv α β n θ₀ / N) ^ 2 ≤ C₁ ^ 2 / (n : ℝ) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hamp 2
    rwa [Real.sq_sqrt (by positivity), div_pow C₁ (Real.sqrt n),
      Real.sq_sqrt (Nat.cast_nonneg n)] at h1
  have h1 : (N ^ 2 / 2) * jacU α β n θ ^ 2 ≤ κ * N ^ 2 * (C₁ ^ 2 / (n : ℝ)) := by
    have h2 : jacUDeriv α β n θ₀ ^ 2 = N ^ 2 * (jacUDeriv α β n θ₀ / N) ^ 2 := by
      rw [div_pow]; field_simp [hN.ne']
    have h4 := mul_le_mul_of_nonneg_right hΦ_hi (sq_nonneg (jacU α β n θ₀))
    have h5 : jacUDeriv α β n θ₀ ^ 2 ≤ κ * N ^ 2 * (jacUDeriv α β n θ₀ / N) ^ 2 := by
      rw [h2]; nlinarith [sq_nonneg (jacUDeriv α β n θ₀ / N), sq_nonneg N]
    exact (mul_le_mul_of_nonneg_right hΦ_lo (sq_nonneg _)).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (hEt.trans
        ((by linarith : _ ≤ κ * N ^ 2 * (jacU α β n θ₀ ^ 2 + (jacUDeriv α β n θ₀ / N) ^ 2)).trans
          (by gcongr))))
  have hu_sq : jacU α β n θ ^ 2 ≤ (Real.sqrt (2 * κ) * C₁) ^ 2 / (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show 2 * κ * C₁ ^ 2 / (n : ℝ) = 2 * κ * (C₁ ^ 2 / (n : ℝ)) by ring]
    have : 0 < N ^ 2 := sq_pos_of_pos hN; nlinarith
  exact ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hu_sq)).trans_eq
    (by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)])

private lemma jacU_boundary_bound_left {α β : ℝ} (hα : 1 / 2 < α) (hβ : -1 / 2 ≤ β)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ θ ∈ Set.Ioo 0 (c / ((n : ℝ) + (α + β + 1) / 2)),
      |jacU α β n θ| ≤ C / Real.sqrt n := by
  have hαβ : 0 < α + β + 1 := by linarith
  set x₀ : ℝ := (β - α) / (α + β + 1)
  have hx₀_lt : x₀ < 1 := by dsimp only [x₀]; rw [div_lt_one hαβ]; linarith
  obtain ⟨η₀, hη₀, hη₀_sub⟩ := Metric.mem_nhds_iff.mp
    ((Real.continuous_cos.tendsto 0).eventually (Ioi_mem_nhds (by simpa using hx₀_lt)))
  let η : ℝ := min (η₀ / 2) (Real.pi / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀) (half_pos Real.pi_pos)
  obtain ⟨Cα, hCα_pos, hCα⟩ := exists_bound_choose_div_rpow (α := α) (by linarith)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (c / η)
  refine ⟨(c / 2) ^ (α + 1 / 2) * Cα, by positivity, max N₁ 1, fun n hn θ hθ ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hN_pos : 0 < (n : ℝ) + (α + β + 1) / 2 := by linarith
  have hθ_lt_η : θ < η := hθ.2.trans ((div_lt_iff₀ hN_pos).mpr <| by
    nlinarith [(div_lt_iff₀ hη_pos).mp
      (hN₁.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hn)))])
  have hθ_Icc : θ ∈ Set.Icc 0 Real.pi :=
    ⟨hθ.1.le, (hθ_lt_η.le.trans (min_le_right _ _)).trans (by linarith [Real.pi_pos])⟩
  have hcos_ge : x₀ ≤ Real.cos θ := (hη₀_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]
    exact hθ_lt_η.trans_le ((min_le_left _ _).trans (by linarith)))).le
  have hP_le : |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤ Cα * (n : ℝ) ^ α :=
    (abs_jacobiPoly_le_choose_right_aux (by linarith) hβ hαβ n ⟨hcos_ge, Real.cos_le_one θ⟩).trans
      (hCα n hn1)
  have hsin_le : Real.sin (θ / 2) ≤ c / (2 * (n : ℝ)) :=
    ((Real.sin_le (by linarith [hθ.1])).trans
      (div_le_div_of_nonneg_right hθ.2.le zero_le_two)).trans
      ((show c / ((n : ℝ) + (α + β + 1) / 2) / 2 = c / (2 * ((n : ℝ) + (α + β + 1) / 2)) by
        rw [div_div, mul_comm]).le.trans
        (div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)))
  have hpow_eq : (c / (2 * (n : ℝ))) ^ (α + 1 / 2) * (Cα * (n : ℝ) ^ α) =
      (c / 2) ^ (α + 1 / 2) * Cα / Real.sqrt n := by
    rw [show c / (2 * (n : ℝ)) = (c / 2) / (n : ℝ) by ring,
      Real.div_rpow (by positivity) hn_pos.le, Real.rpow_add hn_pos, ← Real.sqrt_eq_rpow]
    field_simp [(Real.rpow_pos_of_pos hn_pos α).ne', (Real.sqrt_pos.mpr hn_pos).ne']
  rw [abs_jacU_eq n hθ_Icc]; exact ((mul_le_mul (mul_le_mul
    (Real.rpow_le_rpow (sin_half_nonneg_of_Icc hθ_Icc) hsin_le (by linarith))
    (Real.rpow_le_one (cos_half_nonneg_of_Icc hθ_Icc) (Real.cos_le_one _) (by linarith))
    (Real.rpow_nonneg (cos_half_nonneg_of_Icc hθ_Icc) _) (by positivity))
    hP_le (abs_nonneg _) (by positivity)).trans_eq (by rw [mul_one, hpow_eq]))

private lemma exists_uniform_bound_case_gt_le {α β : ℝ} (hα : 1 / 2 < α) (hβ₁ : -1 / 2 ≤ β)
    (hβ₂ : β ≤ 1 / 2) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Set.Icc 0 Real.pi, |jacU α β n θ| ≤ C / Real.sqrt n := by
  refine exists_global_bound_of_eventually (by linarith) hβ₁ ?_
  set A : ℝ := 1 / 4 - α ^ 2; set B : ℝ := 1 / 4 - β ^ 2; set A' : ℝ := α ^ 2 - 1 / 4
  have hA' : 0 < A' := by dsimp only [A']; nlinarith
  have hB : 0 ≤ B := by dsimp only [B]; nlinarith
  have hΦ'_pos : ∀ t ∈ Set.Ioo 0 Real.pi, 0 < jacPhiDeriv A B t := fun t ht ↦ by
    rw [jacPhiDeriv_eq]; have := sin_half_pos_of_Ioo ht; have := cos_half_pos_of_Ioo ht
    have h1 : 0 < -A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) := by
      rw [show -A = A' by dsimp only [A, A']; ring]; positivity
    have h2 : 0 ≤ B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3) := by positivity
    linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_bound_jacAmp (α := α) (β := β) (by linarith) hβ₁
    (θ₀ := Real.pi / 2) ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  set c : ℝ := Real.pi * Real.sqrt A'
  have hc_pos : 0 < c := mul_pos Real.pi_pos (Real.sqrt_pos.mpr hA')
  obtain ⟨C₂, _, N₂, hN₂⟩ := jacU_boundary_bound_left (α := α) (β := β) hα hβ₁ hc_pos
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.sqrt (2 * |A + B|))
  refine ⟨max (2 * C₁) C₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), max (max N₁ N₂) 1,
    fun n hn θ hθ ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn; set N : ℝ := (n : ℝ) + (α + β + 1) / 2
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.cast_pos.mpr hn1) (by dsimp only [N]; linarith)
  have hAB_le : |A + B| ≤ N ^ 2 / 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((hN₁.le.trans (Nat.cast_le.mpr ((le_max_left N₁ N₂).trans
        ((le_max_left _ _).trans hn)))).trans (show (n : ℝ) ≤ N by dsimp only [N]; linarith)) 2
    rw [Real.sq_sqrt (by positivity)] at h1; linarith
  have hΦ_mid : jacPhi N A B (Real.pi / 2) = N ^ 2 + (A + B) / 2 := by
    rw [jacPhi_eq, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four,
      Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; ring
  have hΦ_mid_lo : N ^ 2 / 2 ≤ jacPhi N A B (Real.pi / 2) := by
    rw [hΦ_mid]; linarith [sq_nonneg N, (abs_le.mp hAB_le).1]
  have hΦ_mid_hi : jacPhi N A B (Real.pi / 2) ≤ 2 * N ^ 2 := by
    rw [hΦ_mid]; linarith [sq_nonneg N, (abs_le.mp hAB_le).2]
  rcases lt_or_ge θ (c / N) with hlt | hge_cN
  · exact (hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)) θ ⟨hθ.1, hlt⟩).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  · rcases le_or_gt θ (Real.pi / 2) with hle_mid | hgt_mid
    · have hΦ_lo : N ^ 2 / 2 ≤ jacPhi N A B θ := by
        rw [jacPhi_eq, show A = -A' by dsimp only [A, A']; ring, neg_div]
        have hsin_c := sin_half_ge_of_div_le (Ioo_subset_Icc_self hθ) hge_cN
        have hBterm : 0 ≤ B / (4 * Real.cos (θ / 2) ^ 2) := by positivity
        have hAterm : A' / (4 * Real.sin (θ / 2) ^ 2) ≤ N ^ 2 / 4 :=
          (div_le_div_of_nonneg_left hA'.le (show 0 < 4 * (c / (Real.pi * N)) ^ 2 by positivity)
            (by gcongr)).trans_eq <| by
              dsimp only [c]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hA'.le]
              field_simp [hA'.ne', Real.pi_pos.ne', hN_pos.ne']
        linarith [sq_nonneg N]
      have hEt_mono := monotoneOn_of_hasDerivAt (convex_Ioo 0 Real.pi)
        (fun t ht ↦ hasDerivAt_modified_sonin α β n ht) fun t ht ↦
          mul_nonneg (hΦ'_pos t (interior_subset ht)).le (sq_nonneg _)
      have hbd := abs_jacU_le_of_modified_sonin hN_pos hC₁_pos (by norm_num : (1 : ℝ) ≤ 2)
        hΦ_lo hΦ_mid_hi (hEt_mono hθ ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩ hle_mid)
        (hC₁ n hn1)
      rw [show Real.sqrt (2 * 2) = 2 by
        rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at hbd
      exact hbd.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · have hΦ_mono := monotoneOn_of_hasDerivAt (convex_Ioo 0 Real.pi)
        (fun t ht ↦ hasDerivAt_jacPhi N A B ht) fun t ht ↦ (hΦ'_pos t (interior_subset ht)).le
      have hΦ_pos_R : ∀ t ∈ Set.Ico (Real.pi / 2) Real.pi, 0 < jacPhi N A B t := fun t ht ↦
        (by positivity : 0 < N ^ 2 / 2).trans_le
          (hΦ_mid_lo.trans (hΦ_mono ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
            ⟨(half_pos Real.pi_pos).trans_le ht.1, ht.2⟩ ht.1))
      have hE_anti := antitoneOn_of_hasDerivAt (convex_Ico (Real.pi / 2) Real.pi)
        (fun t ht ↦ hasDerivAt_soninEnergy
          (hasDerivAt_jacU_and_ode α β n ⟨(half_pos Real.pi_pos).trans_le ht.1, ht.2⟩).1
          (hasDerivAt_jacU_and_ode α β n ⟨(half_pos Real.pi_pos).trans_le ht.1, ht.2⟩).2
          (hasDerivAt_jacPhi N A B ⟨(half_pos Real.pi_pos).trans_le ht.1, ht.2⟩) (hΦ_pos_R t ht))
        fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (hΦ'_pos t ⟨(half_pos Real.pi_pos).trans_le (interior_subset ht).1,
            (interior_subset ht).2⟩).le) (sq_nonneg _)) (sq_nonneg _)
      have hamp_sq : jacU α β n (Real.pi / 2) ^ 2 + (jacUDeriv α β n (Real.pi / 2) / N) ^ 2 ≤
          C₁ ^ 2 / (n : ℝ) := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hC₁ n hn1) 2
        rwa [Real.sq_sqrt (by positivity), div_pow C₁ (Real.sqrt n),
          Real.sq_sqrt (Nat.cast_nonneg n)] at h1
      have hu_sq : jacU α β n θ ^ 2 ≤ (2 * C₁) ^ 2 / (n : ℝ) := by
        have hdiv := (div_le_div_of_nonneg_left (sq_nonneg (jacUDeriv α β n (Real.pi / 2)))
          (by positivity : 0 < N ^ 2 / 2) hΦ_mid_lo).trans_eq
            (show jacUDeriv α β n (Real.pi / 2) ^ 2 / (N ^ 2 / 2) =
              2 * (jacUDeriv α β n (Real.pi / 2) / N) ^ 2 by rw [div_pow]; field_simp [hN_pos.ne'])
        have hEθ := (le_add_of_nonneg_right
          (div_nonneg (sq_nonneg _) (hΦ_pos_R θ ⟨hgt_mid.le, hθ.2⟩).le)).trans
          (hE_anti ⟨le_rfl, half_lt_self Real.pi_pos⟩ ⟨hgt_mid.le, hθ.2⟩ hgt_mid.le)
        rw [show (2 * C₁) ^ 2 / (n : ℝ) = 4 * (C₁ ^ 2 / (n : ℝ)) by ring]
        nlinarith [sq_nonneg (jacU α β n (Real.pi / 2)), hamp_sq]
      exact (((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hu_sq)).trans_eq
        (by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)])).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

private lemma exists_uniform_bound_case_gt_gt {α β : ℝ} (hα : 1 / 2 < α) (hβ : 1 / 2 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Set.Icc 0 Real.pi, |jacU α β n θ| ≤ C / Real.sqrt n := by
  refine exists_global_bound_of_eventually (by linarith) (by linarith) ?_
  set A : ℝ := 1 / 4 - α ^ 2; set B : ℝ := 1 / 4 - β ^ 2
  set A' : ℝ := α ^ 2 - 1 / 4; set B' : ℝ := β ^ 2 - 1 / 4
  have hA' : 0 < A' := by dsimp only [A']; nlinarith
  have hB' : 0 < B' := by dsimp only [B']; nlinarith
  set θs : ℝ := jacTheta0 A' B'; have hθs : θs ∈ Set.Ioo 0 Real.pi := jacTheta0_mem_Ioo hA' hB'
  have hΦ'_neg : ∀ t : ℝ, jacPhiDeriv A B t = -jacPhiDeriv A' B' t := fun t ↦ by
    rw [jacPhiDeriv_eq, jacPhiDeriv_eq, show A = -A' by dsimp only [A, A']; ring,
      show B = -B' by dsimp only [B, B']; ring]; ring
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_bound_jacAmp (α := α) (β := β) (by linarith) (by linarith) hθs
  set c : ℝ := Real.pi * Real.sqrt (A' + B')
  have hc_pos : 0 < c := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨C₂, _, N₂, hN₂⟩ := jacU_boundary_bound_left (α := α) (β := β) hα (by linarith) hc_pos
  obtain ⟨C₃, _, N₃, hN₃⟩ := jacU_boundary_bound_left (α := β) (β := α) hβ (by linarith) hc_pos
  refine ⟨max (Real.sqrt 2 * C₁) (max C₂ C₃),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), max (max N₂ N₃) 1, fun n hn θ hθ ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn; set N : ℝ := (n : ℝ) + (α + β + 1) / 2
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.cast_pos.mpr hn1) (by dsimp only [N]; linarith)
  rcases lt_or_ge θ (c / N) with hlt_L | hge_L
  · exact (hN₂ n ((le_max_left N₂ N₃).trans ((le_max_left _ _).trans hn)) θ ⟨hθ.1, hlt_L⟩).trans
      (div_le_div_of_nonneg_right ((le_max_left C₂ C₃).trans (le_max_right _ _))
        (Real.sqrt_nonneg _))
  · rcases lt_or_ge (Real.pi - θ) (c / N) with hlt_R | hge_R
    · rw [abs_jacU_pi_sub]
      have hN_sym : (n : ℝ) + (β + α + 1) / 2 = N := by dsimp only [N]; ring
      exact (hN₃ n ((le_max_right N₂ N₃).trans ((le_max_left _ _).trans hn)) (Real.pi - θ)
        ⟨sub_pos.mpr hθ.2, by rwa [hN_sym]⟩).trans
        (div_le_div_of_nonneg_right ((le_max_right C₂ C₃).trans (le_max_right _ _))
          (Real.sqrt_nonneg _))
    · have hsin_c := sin_half_ge_of_div_le (Ioo_subset_Icc_self hθ) hge_L
      have hcos_c : c / (Real.pi * N) ≤ Real.cos (θ / 2) := by
        rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - θ / 2 = (Real.pi - θ) / 2 by ring]
        exact sin_half_ge_of_div_le ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ hge_R
      have hΦ_lo : N ^ 2 / 2 ≤ jacPhi N A B θ := by
        rw [jacPhi_eq, show A = -A' by dsimp only [A, A']; ring,
          show B = -B' by dsimp only [B, B']; ring, neg_div, neg_div]
        have h1 : A' / (4 * Real.sin (θ / 2) ^ 2) + B' / (4 * Real.cos (θ / 2) ^ 2) ≤ N ^ 2 / 4 :=
          (add_le_add (div_le_div_of_nonneg_left hA'.le (show 0 < 4 * (c / (Real.pi * N)) ^ 2 by
              positivity) (by gcongr))
            (div_le_div_of_nonneg_left hB'.le (show 0 < 4 * (c / (Real.pi * N)) ^ 2 by
              positivity) (by gcongr))).trans_eq <| by
              rw [← add_div]; dsimp only [c]
              rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
              field_simp [(by positivity : A' + B' ≠ 0), Real.pi_pos.ne', hN_pos.ne']
        linarith [sq_nonneg N]
      have hΦ_θs : jacPhi N A B θs ≤ 1 * N ^ 2 := by
        rw [one_mul, jacPhi_eq]; have := sin_half_pos_of_Ioo hθs; have := cos_half_pos_of_Ioo hθs
        linarith [div_nonpos_of_nonpos_of_nonneg (show A ≤ 0 by dsimp only [A]; nlinarith)
          (show 0 ≤ 4 * Real.sin (θs / 2) ^ 2 by positivity),
          div_nonpos_of_nonpos_of_nonneg (show B ≤ 0 by dsimp only [B]; nlinarith)
          (show 0 ≤ 4 * Real.cos (θs / 2) ^ 2 by positivity)]
      have hEt_le : jacPhi N A B θ * jacU α β n θ ^ 2 + jacUDeriv α β n θ ^ 2 ≤
          jacPhi N A B θs * jacU α β n θs ^ 2 + jacUDeriv α β n θs ^ 2 := by
        rcases le_total θ θs with hle | hge
        · exact (monotoneOn_of_hasDerivAt (convex_Ioc 0 θs)
            (fun t ht ↦ hasDerivAt_modified_sonin α β n ⟨ht.1, ht.2.trans_lt hθs.2⟩) fun t ht ↦ by
              have ht' : t ∈ Set.Ioo 0 θs := by simpa [interior_Ioc] using ht
              rw [hΦ'_neg]; exact mul_nonneg (neg_pos.mpr
                ((jacPhiDeriv_sign hA' hB' ⟨ht'.1, ht'.2.trans hθs.2⟩).1 ht'.2)).le (sq_nonneg _))
            ⟨hθ.1, hle⟩ ⟨hθs.1, le_rfl⟩ hle
        · exact (antitoneOn_of_hasDerivAt (convex_Ico θs Real.pi)
            (fun t ht ↦ hasDerivAt_modified_sonin α β n ⟨hθs.1.trans_le ht.1, ht.2⟩) fun t ht ↦ by
              have ht' : t ∈ Set.Ioo θs Real.pi := by simpa [interior_Ico] using ht
              rw [hΦ'_neg]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
                ((jacPhiDeriv_sign hA' hB' ⟨hθs.1.trans ht'.1, ht'.2⟩).2.2 ht'.1).le) (sq_nonneg _))
            ⟨le_rfl, hθs.2⟩ ⟨hge, hθ.2⟩ hge
      have hbd := abs_jacU_le_of_modified_sonin hN_pos hC₁_pos le_rfl hΦ_lo hΦ_θs hEt_le (hC₁ n hn1)
      rw [mul_one] at hbd
      exact hbd.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- **Global uniform Liouville–Sonin `O(n^(-1/2))` bound**: for all `α, β ≥ -1 / 2`, there exists
a constant `C > 0` such that for all `n ≥ 1` and all `θ ∈ [0, π]`,
`sin^(α + 1 / 2)(θ / 2) cos^(β + 1 / 2)(θ / 2) |P_n^{(α, β)}(cos θ)| ≤ C / √n`. -/
theorem exists_uniform_bound_jacobiWeight_abs {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Set.Icc 0 Real.pi,
      Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
        |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤ C / Real.sqrt n := by
  suffices h : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Set.Icc 0 Real.pi,
      |jacU α β n θ| ≤ C / Real.sqrt n by
    obtain ⟨C, hC, hbd⟩ := h
    exact ⟨C, hC, fun n hn θ hθ ↦ by rw [← abs_jacU_eq n hθ]; exact hbd n hn θ hθ⟩
  rcases le_or_gt α (1 / 2) with hα_le | hα_gt <;> rcases le_or_gt β (1 / 2) with hβ_le | hβ_gt
  · refine exists_global_bound_of_eventually hα hβ ?_; set m : ℝ := max α β
    have hG_lim : Tendsto (fun n : ℕ ↦ Real.sqrt n * (Real.Gamma ((n : ℝ) + m + 1) /
        (Real.sqrt Real.pi * (n ! : ℝ)) * ((n : ℝ) + (α + β + 1) / 2) ^ (-m - 1 / 2)))
        atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
      have hq : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + (α + β + 1) / 2)) atTop (𝓝 1) := by
        have hd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((α + β + 1) / 2) / (n : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add
            ((tendsto_const_nhds (x := (α + β + 1) / 2)).div_atTop tendsto_natCast_atTop_atTop)
        have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div hd one_ne_zero; rw [div_one] at h1
        refine h1.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
        simp only [Pi.div_apply]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
      have h3 := ((tendsto_gamma_div_rpow_factorial m).mul (show Tendsto (fun n : ℕ ↦
        ((n : ℝ) / ((n : ℝ) + (α + β + 1) / 2)) ^ (m + 1 / 2)) atTop (𝓝 1) by
          simpa using hq.rpow_const (p := m + 1 / 2) (Or.inl one_ne_zero))).div_const
        (Real.sqrt Real.pi)
      rw [mul_one] at h3; refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hN_pos : 0 < (n : ℝ) + (α + β + 1) / 2 := by linarith
      rw [Real.div_rpow hn_pos.le hN_pos.le, Real.rpow_add hn_pos, ← Real.sqrt_eq_rpow,
        show -m - 1 / 2 = -(m + 1 / 2) by ring, Real.rpow_neg hN_pos.le]
      field_simp [(Real.rpow_pos_of_pos hn_pos m).ne', (Real.rpow_pos_of_pos hN_pos _).ne',
        (Real.sqrt_pos.mpr Real.pi_pos).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hG_lim.eventually
      (Iio_mem_nhds (div_lt_div_of_pos_right one_lt_two (Real.sqrt_pos.mpr Real.pi_pos))))
    refine ⟨2 / Real.sqrt Real.pi, by positivity, max N₀ 1, fun n hn θ hθ ↦ ?_⟩
    have hsqn_pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((le_max_right _ _).trans hn))
    have hcgw := sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_le hα hα_le hβ hβ_le n
      (Ioo_subset_Icc_self hθ)
    rw [← abs_jacU_eq n (Ioo_subset_Icc_self hθ)] at hcgw
    exact (le_div_iff₀ hsqn_pos).mpr (by rw [mul_comm]; exact
      (mul_le_mul_of_nonneg_left hcgw hsqn_pos.le).trans (hN₀ n ((le_max_left _ _).trans hn)).le)
  · obtain ⟨C, hC_pos, hC⟩ := exists_uniform_bound_case_gt_le hβ_gt hα hα_le
    exact ⟨C, hC_pos, fun n hn θ hθ ↦ by
      rw [abs_jacU_pi_sub]; exact hC n hn (Real.pi - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩⟩
  · exact exists_uniform_bound_case_gt_le hα_gt hβ hβ_le
  · exact exists_uniform_bound_case_gt_gt hα_gt hβ_gt

/-! ### Section 4: Amplitude Limit, Uniform Riemann–Lebesgue, and Weighted `L¹` Asymptotic -/

private lemma tendsto_sqrt_mul_jacAmp_pi_div_two {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * Real.sqrt (jacU α β n (Real.pi / 2) ^ 2 +
        (jacUDeriv α β n (Real.pi / 2) / ((n : ℝ) + (α + β + 1) / 2)) ^ 2))
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  let amp : ℕ → ℝ := fun n ↦ Real.sqrt (jacU α β n (Real.pi / 2) ^ 2 +
    (jacUDeriv α β n (Real.pi / 2) / ((n : ℝ) + (α + β + 1) / 2)) ^ 2)
  have hsq_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * amp n ^ 2) atTop (𝓝 (1 / Real.pi)) := by
    obtain ⟨C, hCpos, hC⟩ := exists_uniform_bound_jacobiWeight_abs hα hβ
    obtain ⟨B₀, hB₀pos, hB₀⟩ := exists_bound_jacAmp (α := α) (β := β) hα hβ
      (θ₀ := Real.pi / 2) ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    have hL2 := tendsto_natCast_mul_integral_jacU_sq (α := α) (β := β) (by linarith) (by linarith)
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := min (Real.pi / 4) ((Real.pi / 2) * (ε / 2) / (2 * C ^ 2 + B₀ ^ 2 + 1))
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδπ : δ < Real.pi / 2 := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
    have hδ_tail : δ * (2 * C ^ 2 + B₀ ^ 2) < (Real.pi / 2) * (ε / 2) := by
      nlinarith [(le_div_iff₀ (show 0 < 2 * C ^ 2 + B₀ ^ 2 + 1 by positivity)).mp
        (show δ ≤ (Real.pi / 2) * (ε / 2) / (2 * C ^ 2 + B₀ ^ 2 + 1) from min_le_right _ _)]
    set M : ℝ := (|1 / 4 - α ^ 2| + |1 / 4 - β ^ 2|) / (4 * Real.sin (δ / 2) ^ 2)
    set K : ℝ := 6 * Real.pi ^ 2 * M + 1 / 2
    have hsinδ := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith [Real.pi_pos])
    have hK_pos : 0 < K := by dsimp only [K, M]; positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL2 ((Real.pi / 2) * (ε / 4)) (by positivity)
    obtain ⟨N₂, hN₂⟩ :=
      exists_nat_gt (max (2 * Real.pi * M) (K * B₀ ^ 2 / ((Real.pi / 2) * (ε / 4))))
    refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    set N : ℝ := (n : ℝ) + (α + β + 1) / 2; have hN_ge : (n : ℝ) ≤ N := by dsimp only [N]; linarith
    have hN_pos : 0 < N := lt_of_lt_of_le hn_pos hN_ge
    have hn_gt := hN₂.trans_le (Nat.cast_le.mpr
      ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)))
    obtain ⟨_, _, _, hint_bd⟩ := jacU_interior_approx α β n hδ0 hδπ ⟨hδπ.le, by linarith⟩
      hN_pos (((le_max_left _ _).trans hn_gt.le).trans hN_ge)
    have hamp_B : (n : ℝ) * amp n ^ 2 ≤ B₀ ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hB₀ n hn1) 2
      rw [div_pow B₀ (Real.sqrt n), Real.sq_sqrt hn_pos.le] at h1
      linarith [(le_div_iff₀ hn_pos).mp (show amp n ^ 2 ≤ B₀ ^ 2 / (n : ℝ) from h1)]
    have hsub_bd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi →
        0 ≤ (n : ℝ) * (∫ θ in a..b, jacU α β n θ ^ 2) ∧
        (n : ℝ) * (∫ θ in a..b, jacU α β n θ ^ 2) ≤ (b - a) * C ^ 2 := fun a b ha hab hb ↦
      ⟨mul_nonneg hn_pos.le (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _), by
        have h1 := intervalIntegral.integral_mono_on hab
          (((continuous_jacU hα hβ n).pow 2).intervalIntegrable (μ := volume) a b)
          intervalIntegrable_const fun θ hθ ↦ by
            have hθI : θ ∈ Set.Icc 0 Real.pi := ⟨ha.trans hθ.1, hθ.2.trans hb⟩
            have h2 := hC n hn1 θ hθI; rw [← abs_jacU_eq n hθI] at h2
            have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
            rwa [sq_abs, div_pow, Real.sq_sqrt hn_pos.le] at h3
        simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
        exact (mul_le_mul_of_nonneg_left h1 hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])⟩
    have hL_bd := hsub_bd 0 δ le_rfl hδ0.le (by linarith)
    have hR_bd := hsub_bd (Real.pi - δ) Real.pi (by linarith) (by linarith) le_rfl
    have hterm1 : |(n : ℝ) * (∫ θ in δ..(Real.pi - δ), jacU α β n θ ^ 2) -
        (n : ℝ) * amp n ^ 2 * ((Real.pi - 2 * δ) / 2)| < (Real.pi / 2) * (ε / 4) := by
      have hmul : |(n : ℝ) * ((∫ θ in δ..(Real.pi - δ), jacU α β n θ ^ 2) -
          amp n ^ 2 * ((Real.pi - 2 * δ) / 2))| ≤ (n : ℝ) * (K / N * amp n ^ 2) := by
        rw [abs_mul, abs_of_pos hn_pos]
        exact mul_le_mul_of_nonneg_left (by simpa only [K, amp] using hint_bd) hn_pos.le
      rw [mul_sub, ← mul_assoc] at hmul
      have h2 : K * B₀ ^ 2 / N < (Real.pi / 2) * (ε / 4) := (div_lt_iff₀ hN_pos).mpr <| by
        linarith [(div_lt_iff₀ (show 0 < (Real.pi / 2) * (ε / 4) by positivity)).mp
          (((le_max_right _ _).trans_lt hn_gt).trans_le hN_ge)]
      exact ((hmul.trans_eq (by ring)).trans (by gcongr : K / N * ((n : ℝ) * amp n ^ 2) ≤
        K / N * B₀ ^ 2)).trans_lt (by simpa only [div_mul_eq_mul_div] using h2)
    have hterm2 : |(n : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, jacU α β n θ ^ 2) - 1 / 2| <
        (Real.pi / 2) * (ε / 4) := by
      simpa only [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn))
    have hmain : |(Real.pi / 2) * ((n : ℝ) * amp n ^ 2 - 1 / Real.pi)| < (Real.pi / 2) * ε := by
      rw [show (Real.pi / 2) * ((n : ℝ) * amp n ^ 2 - 1 / Real.pi) =
          ((n : ℝ) * amp n ^ 2 * ((Real.pi - 2 * δ) / 2) -
            (n : ℝ) * (∫ θ in δ..(Real.pi - δ), jacU α β n θ ^ 2)) +
          ((n : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, jacU α β n θ ^ 2) - 1 / 2) -
          ((n : ℝ) * (∫ θ in (0 : ℝ)..δ, jacU α β n θ ^ 2) +
            (n : ℝ) * (∫ θ in (Real.pi - δ)..Real.pi, jacU α β n θ ^ 2)) +
          δ * ((n : ℝ) * amp n ^ 2) by
            rw [jacU_sq_integral_split hα hβ n δ]; field_simp [Real.pi_pos.ne']; ring, abs_lt]
      rw [abs_lt] at hterm1 hterm2; constructor <;>
        linarith [hL_bd.1, hL_bd.2, hR_bd.1, hR_bd.2, mul_le_mul_of_nonneg_left hamp_B hδ0.le,
          show 0 ≤ δ * ((n : ℝ) * amp n ^ 2) by positivity]
    rw [Real.dist_eq]; rw [abs_mul, abs_of_pos (half_pos Real.pi_pos)] at hmain
    exact lt_of_mul_lt_mul_left hmain (half_pos Real.pi_pos).le
  have hsqrt := hsq_lim.sqrt; rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
  exact hsqrt.congr fun n ↦ by
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (Real.sqrt_nonneg _)]

private lemma abs_integral_abs_cos_sub_le {c d ω : ℝ} (hcd : c ≤ d) (hω : 0 < ω) (psi : ℝ) :
    |(∫ θ in c..d, |Real.cos (ω * θ + psi)|) - (2 / Real.pi) * (d - c)| ≤ Real.pi / ω := by
  have hc : Continuous fun u : ℝ ↦ |Real.cos u| := Real.continuous_cos.abs
  have hnat : ∀ x : ℝ, ∀ k : ℕ, ∫ t in x..(x + (k : ℝ) * Real.pi), |Real.cos t| = 2 * (k : ℝ) := by
    have hper1 : ∀ y : ℝ, ∫ t in y..(y + Real.pi), |Real.cos t| = 2 := fun y ↦ by
      have hper : Function.Periodic (fun t : ℝ ↦ |Real.cos t|) Real.pi := fun t ↦ by
        simp [Real.cos_add_pi]
      rw [hper.intervalIntegral_add_eq y (-(Real.pi / 2)),
        show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
        intervalIntegral.integral_congr (g := Real.cos) fun t ht ↦ by
          rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
          exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ht),
        integral_cos, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]; norm_num
    intro x k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show x + ((k + 1 : ℕ) : ℝ) * Real.pi = (x + (k : ℝ) * Real.pi) + Real.pi by
            push_cast; ring,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (μ := volume) x (x + (k : ℝ) * Real.pi))
          (hc.intervalIntegrable (μ := volume) (x + (k : ℝ) * Real.pi)
            ((x + (k : ℝ) * Real.pi) + Real.pi)), ih, hper1]; push_cast; ring
  have hsub := intervalIntegral.integral_comp_mul_add (a := c) (b := d)
    (f := fun u : ℝ ↦ |Real.cos u|) hω.ne' psi
  rw [smul_eq_mul] at hsub; set u₀ : ℝ := ω * c + psi; set L : ℝ := ω * (d - c)
  have hL_nn : 0 ≤ L := mul_nonneg hω.le (sub_nonneg.mpr hcd); let k : ℕ := ⌊L / Real.pi⌋₊
  have hk_le := (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (div_nonneg hL_nn Real.pi_pos.le))
  have hk_gt := (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (L / Real.pi))
  rw [hsub, show ω * d + psi = u₀ + L by dsimp only [u₀, L]; ring,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) u₀ (u₀ + (k : ℝ) * Real.pi))
      (hc.intervalIntegrable (μ := volume) (u₀ + (k : ℝ) * Real.pi) (u₀ + L)), hnat]
  set R : ℝ := ∫ u in (u₀ + (k : ℝ) * Real.pi)..(u₀ + L), |Real.cos u|
  have hR_le : R ≤ Real.pi := by
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      (hc.intervalIntegrable (μ := volume) (u₀ + (k : ℝ) * Real.pi) (u₀ + L))
      intervalIntegrable_const fun u _ ↦ Real.abs_cos_le_one u
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1; linarith
  have hrem_le : (2 / Real.pi) * (L - (k : ℝ) * Real.pi) ≤ Real.pi :=
    ((mul_le_mul_of_nonneg_left (by linarith : L - (k : ℝ) * Real.pi ≤ Real.pi)
      (by positivity : 0 ≤ 2 / Real.pi)).trans_eq (div_mul_cancel₀ 2 Real.pi_pos.ne')).trans
      Real.two_le_pi
  rw [show ω⁻¹ * (2 * (k : ℝ) + R) - (2 / Real.pi) * (d - c) =
      ω⁻¹ * (R - (2 / Real.pi) * (L - (k : ℝ) * Real.pi)) by
        dsimp only [L]; field_simp [hω.ne', Real.pi_pos.ne']; ring,
    abs_mul, abs_of_pos (inv_pos.mpr hω), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by linarith [intervalIntegral.integral_nonneg (μ := volume)
          (by linarith : u₀ + (k : ℝ) * Real.pi ≤ u₀ + L) fun u _ ↦ abs_nonneg (Real.cos u)],
     by linarith [mul_nonneg (show 0 ≤ 2 / Real.pi by positivity)
          (show 0 ≤ L - (k : ℝ) * Real.pi by linarith)]⟩) hω.le

/-- **Uniform Riemann–Lebesgue average lemma** for `|cos(N_n θ + φ_n)|`: for any function `g`
continuous on `[a, b]` (`a ≤ b`), any sequence `N_n → +∞`, and any arbitrary phase sequence
`φ : ℕ → ℝ`, the weighted average `∫_a^b g(θ) |cos(N_n θ + φ_n)| dθ` converges to
`(2 / π) ∫_a^b g(θ) dθ`. -/
theorem tendsto_integral_mul_abs_cos {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {N phi : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ ∫ θ in a..b, g θ * |Real.cos (N n * θ + phi n)|) atTop
      (𝓝 ((2 / Real.pi) * ∫ θ in a..b, g θ)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  rw [Metric.tendsto_atTop]; intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hlt; set η : ℝ := ε / (4 * (b - a))
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η (by dsimp only [η]; positivity)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((b - a) / δ); let M : ℕ := max M₀ 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  set h : ℝ := (b - a) / M; have hh_pos : 0 < h := div_pos hba hM_pos
  have hh_lt : h < δ := (div_lt_iff₀ hM_pos).mpr <| by
    linarith [(div_lt_iff₀ hδ).mp (hM₀.trans_le (Nat.cast_le.mpr (le_max_left M₀ 1)))]
  let t : ℕ → ℝ := fun j ↦ a + (j : ℝ) * h
  have ht_step : ∀ j : ℕ, t (j + 1) - t j = h := fun j ↦ by dsimp only [t]; push_cast; ring
  have ht_mem : ∀ j ≤ M, t j ∈ Set.Icc a b := fun j hj ↦
    ⟨by dsimp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) j], by
      dsimp only [t]; have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hj) hh_pos.le
      rw [show (M : ℝ) * h = b - a by dsimp only [h]; exact mul_div_cancel₀ _ hM_pos.ne'] at this
      linarith⟩
  set S_g : ℝ := ∑ j ∈ Finset.range M, |g (t j)|
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hN.eventually (eventually_gt_atTop (max 0 (2 * (S_g + 1) * Real.pi / ε))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hNn_gt := hN₀ n hn; have hNn_pos : 0 < N n := (le_max_left _ _).trans_lt hNn_gt
  have hsub : ∀ j ∈ Finset.range M, Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b := fun j hj ↦
    Set.Icc_subset_Icc (ht_mem j (by have := Finset.mem_range.mp hj; omega)).1
      (ht_mem (j + 1) (Finset.mem_range.mp hj)).2
  have hg_int : ∀ j ∈ Finset.range M, IntervalIntegrable g volume (t j) (t (j + 1)) := fun j hj ↦
    (hg.mono (by rw [Set.uIcc_of_le (by linarith [ht_step j])]; exact hsub j hj)).intervalIntegrable
  have hgc_int : ∀ j ∈ Finset.range M,
      IntervalIntegrable (fun θ ↦ g θ * |Real.cos (N n * θ + phi n)|) volume (t j) (t (j + 1)) :=
    fun j hj ↦ (hg_int j hj).mul_continuousOn
      (by fun_prop : Continuous fun θ ↦ |Real.cos (N n * θ + phi n)|).continuousOn
  have ht_end : a = t 0 ∧ b = t M :=
    ⟨by simp [t], by dsimp only [t, h]; rw [mul_div_cancel₀ _ hM_pos.ne']; ring⟩
  have hsum1 := intervalIntegral.sum_integral_adjacent_intervals
    (a := t) (n := M) fun j hj ↦ hgc_int j (Finset.mem_range.mpr hj)
  have hsum2 := intervalIntegral.sum_integral_adjacent_intervals
    (a := t) (n := M) fun j hj ↦ hg_int j (Finset.mem_range.mpr hj)
  rw [← ht_end.1, ← ht_end.2] at hsum1 hsum2
  have hterm_bd : ∀ j ∈ Finset.range M,
      |(∫ θ in t j..t (j + 1), g θ * |Real.cos (N n * θ + phi n)|) -
        (2 / Real.pi) * (∫ θ in t j..t (j + 1), g θ)| ≤
      2 * η * h + |g (t j)| * (Real.pi / N n) := fun j hj ↦ by
    have hle : t j ≤ t (j + 1) := by linarith [ht_step j]
    have hclose : ∀ θ ∈ Set.Icc (t j) (t (j + 1)), |g θ - g (t j)| ≤ η := fun θ hθ ↦ by
      simpa only [Real.dist_eq] using (hδ_uc θ (hsub j hj hθ) (t j)
        (ht_mem j (by have := Finset.mem_range.mp hj; omega))
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1)]; linarith [hθ.2, ht_step j])).le
    have hI1 : |(∫ θ in t j..t (j + 1), g θ * |Real.cos (N n * θ + phi n)|) -
        g (t j) * (∫ θ in t j..t (j + 1), |Real.cos (N n * θ + phi n)|)| ≤ η * h := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hgc_int j hj)
        ((by fun_prop : Continuous fun θ ↦
          g (t j) * |Real.cos (N n * θ + phi n)|).intervalIntegrable _ _)]
      simpa only [Real.norm_eq_abs, ht_step j, abs_of_pos hh_pos] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := t j) (b := t (j + 1)) (C := η)
          (f := fun θ ↦ g θ * |Real.cos (N n * θ + phi n)| -
            g (t j) * |Real.cos (N n * θ + phi n)|) fun θ hθ ↦ by
          rw [Set.uIoc_of_le hle] at hθ; rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_abs]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
            (hclose θ ⟨hθ.1.le, hθ.2⟩)
    have hI2 : |(2 / Real.pi) * (∫ θ in t j..t (j + 1), g θ) -
        g (t j) * ((2 / Real.pi) * h)| ≤ η * h := by
      rw [show g (t j) * ((2 / Real.pi) * h) = (2 / Real.pi) * (∫ _ in t j..t (j + 1), g (t j)) by
            rw [intervalIntegral.integral_const, ht_step j, smul_eq_mul]; ring,
        ← mul_sub, ← intervalIntegral.integral_sub (hg_int j hj) intervalIntegrable_const,
        abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t j) (b := t (j + 1))
        (C := η) (f := fun θ ↦ g θ - g (t j)) fun θ hθ ↦ by
          rw [Set.uIoc_of_le hle] at hθ; rw [Real.norm_eq_abs]; exact hclose θ ⟨hθ.1.le, hθ.2⟩
      simp only [Real.norm_eq_abs, ht_step j, abs_of_pos hh_pos] at h1
      exact (mul_le_mul ((div_le_one Real.pi_pos).mpr Real.two_le_pi) h1 (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    have hI3 : |g (t j) * (∫ θ in t j..t (j + 1), |Real.cos (N n * θ + phi n)|) -
        g (t j) * ((2 / Real.pi) * h)| ≤ |g (t j)| * (Real.pi / N n) := by
      rw [← mul_sub, abs_mul]; have h1 := abs_integral_abs_cos_sub_le hle hNn_pos (phi n)
      rw [ht_step j] at h1; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have ht1 := abs_sub_le (∫ θ in t j..t (j + 1), g θ * |Real.cos (N n * θ + phi n)|)
      (g (t j) * ((2 / Real.pi) * h)) ((2 / Real.pi) * (∫ θ in t j..t (j + 1), g θ))
    have ht2 := abs_sub_le (∫ θ in t j..t (j + 1), g θ * |Real.cos (N n * θ + phi n)|)
      (g (t j) * (∫ θ in t j..t (j + 1), |Real.cos (N n * θ + phi n)|))
      (g (t j) * ((2 / Real.pi) * h))
    rw [abs_sub_comm (g (t j) * ((2 / Real.pi) * h))] at ht1; linarith
  rw [Real.dist_eq, ← hsum1, ← hsum2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum_le := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    at hsum_le
  have hfirst : (M : ℝ) * (2 * η * h) = ε / 2 := by
    dsimp only [η, h]; field_simp [hM_pos.ne', hba.ne']; ring
  have hsecond : S_g * (Real.pi / N n) < ε / 2 := by
    rw [show S_g * (Real.pi / N n) = S_g * Real.pi / N n by ring, div_lt_iff₀ hNn_pos]
    nlinarith [Real.pi_pos, (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hNn_gt),
      Finset.sum_nonneg (f := fun j ↦ |g (t j)|) (s := Finset.range M) fun _ _ ↦ abs_nonneg _]
  linarith

private lemma intervalIntegrable_sin_half_rpow_mul_cos_half_rpow {γ δ : ℝ} (hγ : -1 < γ) :
    IntervalIntegrable (fun θ ↦ Real.sin (θ / 2) ^ γ * Real.cos (θ / 2) ^ δ)
      volume 0 (Real.pi / 2) := by
  have hsin_int : IntervalIntegrable (fun θ : ℝ ↦ Real.sin (θ / 2) ^ γ) volume 0 (Real.pi / 2) := by
    rcases le_or_gt 0 γ with hγ_nn | hγ_neg
    · rcases eq_or_lt_of_le hγ_nn with rfl | hγ_pos; · simp
      exact ((Real.continuous_sin.comp (continuous_id.div_const 2)).rpow_const
        fun _ ↦ Or.inr hγ_pos.le).intervalIntegrable 0 (Real.pi / 2)
    · refine ((intervalIntegral.intervalIntegrable_rpow' hγ).const_mul (Real.pi ^ (-γ))).mono_fun'
        ((Real.continuous_sin.comp
          (continuous_id.div_const 2)).measurable.pow_const γ).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
      rw [Set.uIoc_of_le (half_pos Real.pi_pos).le] at hθ
      have hθ_Icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sin_half_nonneg_of_Icc hθ_Icc) _)]
      exact (Real.rpow_le_rpow_of_nonpos (div_pos hθ.1 Real.pi_pos) (div_pi_le_sin_half hθ_Icc)
        hγ_neg.le).trans_eq (by
          rw [Real.div_rpow hθ.1.le Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le]; ring)
  exact hsin_int.mul_continuousOn (by
    rw [Set.uIcc_of_le (half_pos Real.pi_pos).le]
    exact ContinuousOn.rpow_const
      (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn fun θ hθ ↦
        Or.inl (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos],
          by linarith [hθ.2, Real.pi_pos]⟩).ne')

private lemma integral_jacobi_abs_cos_subst (α β μ ν : ℝ) (p : ℕ) :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ μ * (1 + s) ^ ν * |(jacobiPoly ℝ α β p).eval s| =
      (2 : ℝ) ^ (μ + ν + 1) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin (θ / 2) ^ (2 * μ - α + 1 / 2) * Real.cos (θ / 2) ^ (2 * ν - β + 1 / 2)) *
          |jacU α β p θ| := by
  have hsub := integral_cos_subst le_rfl (half_pos Real.pi_pos).le (by linarith [Real.pi_pos])
    (fun s ↦ (1 - s) ^ μ * (1 + s) ^ ν * |(jacobiPoly ℝ α β p).eval s|)
  rw [Real.cos_pi_div_two, Real.cos_zero] at hsub; rw [hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
  rw [Set.uIoc_of_le (half_pos Real.pi_pos).le] at hθ
  have hθ_oo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hs := sin_half_pos_of_Ioo hθ_oo; have hc := cos_half_pos_of_Ioo hθ_oo
  obtain ⟨h1mc, h1pc, hsin2⟩ := half_angle_trig θ
  rw [h1mc, h1pc, hsin2, abs_jacU_eq p (Ioo_subset_Icc_self hθ_oo),
    Real.mul_rpow zero_le_two (sq_nonneg _), Real.mul_rpow zero_le_two (sq_nonneg _),
    ← Real.rpow_natCast (Real.sin (θ / 2)) 2, ← Real.rpow_mul hs.le,
    ← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hc.le,
    ← show (2 : ℝ) ^ μ * (2 : ℝ) ^ ν * 2 = (2 : ℝ) ^ (μ + ν + 1) by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add_one two_pos.ne']]
  have hps : Real.sin (θ / 2) ^ ((2 : ℕ) * μ) * Real.sin (θ / 2) =
      Real.sin (θ / 2) ^ (2 * μ - α + 1 / 2) * Real.sin (θ / 2) ^ (α + 1 / 2) := by
    rw [← Real.rpow_add hs, show (2 * μ - α + 1 / 2) + (α + 1 / 2) = 2 * μ + 1 by ring,
      Real.rpow_add_one hs.ne']; push_cast; ring
  have hpc : Real.cos (θ / 2) ^ ((2 : ℕ) * ν) * Real.cos (θ / 2) =
      Real.cos (θ / 2) ^ (2 * ν - β + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) := by
    rw [← Real.rpow_add hc, show (2 * ν - β + 1 / 2) + (β + 1 / 2) = 2 * ν + 1 by ring,
      Real.rpow_add_one hc.ne']; push_cast; ring
  linear_combination ((2 : ℝ) ^ μ * (2 : ℝ) ^ ν * 2) * |(jacobiPoly ℝ α β p).eval (Real.cos θ)| *
    ((Real.cos (θ / 2) ^ ((2 : ℕ) * ν) * Real.cos (θ / 2)) * hps +
      (Real.sin (θ / 2) ^ (2 * μ - α + 1 / 2) * Real.sin (θ / 2) ^ (α + 1 / 2)) * hpc)

private lemma tendsto_sqrt_mul_integral_w_abs_jacU_Icc {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < Real.pi / 4) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc δ (Real.pi / 2)))
    (hw_nn : ∀ θ ∈ Set.Icc δ (Real.pi / 2), 0 ≤ w θ) :
    Tendsto (fun p : ℕ ↦ Real.sqrt p * ∫ θ in δ..(Real.pi / 2), w θ * |jacU α β p θ|) atTop
      (𝓝 ((2 / (Real.pi * Real.sqrt Real.pi)) * ∫ θ in δ..(Real.pi / 2), w θ)) := by
  have hδπ2 : δ < Real.pi / 2 := hδ4.trans (by linarith [Real.pi_pos])
  set cπ : ℝ := 1 / Real.sqrt Real.pi; set L : ℝ := 2 / (Real.pi * Real.sqrt Real.pi)
  let N : ℕ → ℝ := fun p ↦ (p : ℝ) + (α + β + 1) / 2
  let amp : ℕ → ℝ := fun p ↦ Real.sqrt (jacU α β p (Real.pi / 2) ^ 2 +
    (jacUDeriv α β p (Real.pi / 2) / N p) ^ 2)
  have hN_top : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hamp_lim := tendsto_sqrt_mul_jacAmp_pi_div_two hα hβ
  set M : ℝ := (|1 / 4 - α ^ 2| + |1 / 4 - β ^ 2|) / (4 * Real.sin (δ / 2) ^ 2)
  have hsinδ := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith [hδπ2, Real.pi_pos])
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  classical
  let phi : ℕ → ℝ := fun p ↦ if hp : 0 < N p ∧ 2 * Real.pi * M ≤ N p then
    (jacU_interior_approx α β p hδ0 hδπ2 ⟨hδπ2.le, by linarith⟩ hp.1 hp.2).choose else 0
  have hRL := (tendsto_integral_mul_abs_cos hδπ2.le hw_cont hN_top (phi := phi)).const_mul cπ
  rw [show cπ * (2 / Real.pi * ∫ θ in δ..(Real.pi / 2), w θ) =
      L * ∫ θ in δ..(Real.pi / 2), w θ by dsimp only [cπ, L]; ring] at hRL
  let err : ℕ → ℝ := fun p ↦
    (2 * Real.pi * M / N p) * (Real.sqrt p * amp p) + |Real.sqrt p * amp p - cπ|
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using
      ((tendsto_const_nhds.div_atTop hN_top).mul hamp_lim).add
        (show Tendsto (fun p : ℕ ↦ |Real.sqrt p * amp p - cπ|) atTop (𝓝 0) by
          simpa [cπ] using (hamp_lim.sub_const cπ).abs)
  set W_R := ∫ θ in δ..(Real.pi / 2), w θ
  have hWR_nn : 0 ≤ W_R := intervalIntegral.integral_nonneg hδπ2.le hw_nn
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * Real.pi * M)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp herr_lim (ε / (2 * (W_R + 1))) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hRL (ε / 2) (by positivity)
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun p hp ↦ ?_⟩
  have hp_pos : (0 : ℝ) < p :=
    Nat.cast_pos.mpr ((le_max_right N₃ 1).trans ((le_max_right _ _).trans hp))
  have hNp_ge : (p : ℝ) ≤ N p := by dsimp only [N]; linarith
  have hNp_pos : 0 < N p := lt_of_lt_of_le hp_pos hNp_ge
  have hNp_big : 2 * Real.pi * M ≤ N p :=
    (hN₁.le.trans (Nat.cast_le.mpr ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hp)))).trans
      hNp_ge
  have hspec := (jacU_interior_approx α β p hδ0 hδπ2 ⟨hδπ2.le, by linarith⟩
    hNp_pos hNp_big).choose_spec
  have hphi_eq : phi p = (jacU_interior_approx α β p hδ0 hδπ2 ⟨hδπ2.le, by linarith⟩
      hNp_pos hNp_big).choose := by simp only [phi, hNp_pos, hNp_big, and_self, ↓reduceDIte]
  have hw_R : IntervalIntegrable w volume δ (Real.pi / 2) :=
    (hw_cont.mono (by rw [Set.uIcc_of_le hδπ2.le])).intervalIntegrable
  have hwu := hw_R.mul_continuousOn (continuous_jacU hα hβ p).abs.continuousOn
  have hwc := hw_R.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ |Real.cos (N p * θ + phi p)|).continuousOn
  have hmid1 : |Real.sqrt p * (∫ θ in δ..(Real.pi / 2), w θ * |jacU α β p θ|) -
      cπ * (∫ θ in δ..(Real.pi / 2), w θ * |Real.cos (N p * θ + phi p)|)| < ε / 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hwu.const_mul _) (hwc.const_mul _)]
    have hpt : ∀ θ ∈ Set.Icc δ (Real.pi / 2), |Real.sqrt p * (w θ * |jacU α β p θ|) -
        cπ * (w θ * |Real.cos (N p * θ + phi p)|)| ≤ err p * w θ := fun θ hθ ↦ by
      have hsub := hspec.2.1 θ ⟨hθ.1, by linarith [hθ.2]⟩; rw [← hphi_eq] at hsub
      have h1 : abs (Real.sqrt p * |jacU α β p θ| -
          (Real.sqrt p * amp p) * |Real.cos (N p * θ + phi p)|) ≤
          (2 * Real.pi * M / N p) * (Real.sqrt p * amp p) := by
        have habs1 : abs (|jacU α β p θ| - amp p * |Real.cos (N p * θ + phi p)|) ≤
            |jacU α β p θ - amp p * Real.cos (N p * θ + phi p)| := by
          conv_lhs => rw [← abs_of_nonneg (show 0 ≤ amp p from Real.sqrt_nonneg _), ← abs_mul]
          exact abs_abs_sub_abs_le _ _
        rw [show Real.sqrt p * |jacU α β p θ| -
              (Real.sqrt p * amp p) * |Real.cos (N p * θ + phi p)| =
            Real.sqrt p * (|jacU α β p θ| - amp p * |Real.cos (N p * θ + phi p)|) by ring,
          abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (habs1.trans hsub) (Real.sqrt_nonneg _)).trans_eq (by ring)
      have h2 : abs ((Real.sqrt p * amp p) * |Real.cos (N p * θ + phi p)| -
          cπ * |Real.cos (N p * θ + phi p)|) ≤ |Real.sqrt p * amp p - cπ| := by
        rw [← sub_mul, abs_mul, abs_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      rw [show Real.sqrt p * (w θ * |jacU α β p θ|) - cπ * (w θ * |Real.cos (N p * θ + phi p)|) =
          (Real.sqrt p * |jacU α β p θ| - cπ * |Real.cos (N p * θ + phi p)|) * w θ by ring,
        abs_mul, abs_of_nonneg (hw_nn θ hθ)]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub_le (Real.sqrt p * |jacU α β p θ|)
          ((Real.sqrt p * amp p) * |Real.cos (N p * θ + phi p)|)
          (cπ * |Real.cos (N p * θ + phi p)|)).trans (add_le_add h1 h2)) (hw_nn θ hθ)
    have hint_le := (intervalIntegral.abs_integral_le_integral_abs hδπ2.le).trans
      ((intervalIntegral.integral_mono_on hδπ2.le
        ((hwu.const_mul _).sub (hwc.const_mul _)).abs (hw_R.const_mul (err p)) hpt).trans_eq
        (intervalIntegral.integral_const_mul _ _))
    have herr_lt : err p < ε / (2 * (W_R + 1)) := by
      have h := hN₂ p ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hp))
      rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _).trans_lt h
    exact (hint_le.trans (mul_le_mul_of_nonneg_left (by linarith : W_R ≤ W_R + 1)
      (by dsimp only [err]; positivity))).trans_lt
      ((mul_lt_mul_of_pos_right herr_lt (by positivity)).trans_eq
        (by field_simp [(by positivity : W_R + 1 ≠ 0)]))
  rw [Real.dist_eq]
  linarith [abs_sub_le (Real.sqrt p * ∫ θ in δ..(Real.pi / 2), w θ * |jacU α β p θ|)
    (cπ * ∫ θ in δ..(Real.pi / 2), w θ * |Real.cos (N p * θ + phi p)|) (L * W_R),
    show |cπ * (∫ θ in δ..(Real.pi / 2), w θ * |Real.cos (N p * θ + phi p)|) - L * W_R| < ε / 2 by
      simpa only [Real.dist_eq, W_R] using
        hN₃ p ((le_max_left N₃ 1).trans ((le_max_right _ _).trans hp))]

/-- **Szegő (1933) weighted `L¹` asymptotic for Jacobi polynomials**: for `-1 / 2 ≤ α`,
`-1 / 2 ≤ β`, and `0 < 2 * μ - α + 3 / 2` (which automatically implies `-1 < μ`),
`√p ∫_0^1 (1 - s)^μ (1 + s)^ν |P_p^{(α, β)}(s)| ds` converges as `p → ∞` to
`(2^(μ + ν + 2) / π^(3 / 2)) ∫_0^(π / 2) sin^(2μ - α + 1 / 2)(θ / 2)
cos^(2ν - β + 1 / 2)(θ / 2) dθ`. -/
theorem tendsto_sqrt_mul_integral_jacobiPoly_abs {α β μ ν : ℝ}
    (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (hμ : 0 < 2 * μ - α + 3 / 2) :
    Tendsto (fun p : ℕ ↦ Real.sqrt p * ∫ s in (0 : ℝ)..1,
        (1 - s) ^ μ * (1 + s) ^ ν * |(jacobiPoly ℝ α β p).eval s|)
      atTop (𝓝 (2 ^ (μ + ν + 2) / Real.pi ^ (3 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin (θ / 2) ^ (2 * μ - α + 1 / 2) * Real.cos (θ / 2) ^ (2 * ν - β + 1 / 2))) := by
  let w : ℝ → ℝ := fun θ ↦
    Real.sin (θ / 2) ^ (2 * μ - α + 1 / 2) * Real.cos (θ / 2) ^ (2 * ν - β + 1 / 2)
  set L : ℝ := 2 / (Real.pi * Real.sqrt Real.pi)
  have hw_int := intervalIntegrable_sin_half_rpow_mul_cos_half_rpow
    (γ := 2 * μ - α + 1 / 2) (δ := 2 * ν - β + 1 / 2) (by linarith)
  have hw_nn : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), 0 ≤ w θ := fun θ hθ ↦
    mul_nonneg (Real.rpow_nonneg (sin_half_nonneg_of_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩) _)
      (Real.rpow_nonneg (cos_half_nonneg_of_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩) _)
  suffices hmain : Tendsto (fun p : ℕ ↦ Real.sqrt p * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      w θ * |jacU α β p θ|) atTop (𝓝 (L * ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ)) by
    have hpref : (2 : ℝ) ^ (μ + ν + 1) * L = 2 ^ (μ + ν + 2) / Real.pi ^ (3 / 2 : ℝ) := by
      dsimp only [L]
      rw [show Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
              ← Real.sqrt_eq_rpow],
        show (2 : ℝ) ^ (μ + ν + 2) = (2 : ℝ) ^ (μ + ν + 1) * 2 by
            rw [show μ + ν + 2 = (μ + ν + 1) + 1 by ring, Real.rpow_add_one two_pos.ne']]; ring
    have hmul := hmain.const_mul ((2 : ℝ) ^ (μ + ν + 1)); rw [← mul_assoc, hpref] at hmul
    exact hmul.congr fun p ↦ by rw [integral_jacobi_abs_cos_subst α β μ ν p]; ring
  obtain ⟨C, hCpos, hC⟩ := exists_uniform_bound_jacobiWeight_abs hα hβ
  rw [Metric.tendsto_atTop]; intro ε hε
  have hprim : ContinuousOn (fun t ↦ ∫ θ in (0 : ℝ)..t, w θ) (Set.Icc 0 (Real.pi / 2)) := by
    simpa [Set.uIcc_of_le (half_pos Real.pi_pos).le] using
      intervalIntegral.continuousOn_primitive_interval (show IntegrableOn w
        (Set.uIcc 0 (Real.pi / 2)) volume by rwa [Set.uIcc_of_le (half_pos Real.pi_pos).le,
          ← intervalIntegrable_iff_integrableOn_Icc_of_le (half_pos Real.pi_pos).le])
  have htail_lim : Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..t, w θ) (𝓝[>] 0) (𝓝 0) := by
    simpa [intervalIntegral.integral_same] using
      (hprim.continuousWithinAt ⟨le_rfl, (half_pos Real.pi_pos).le⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos Real.pi_pos))
          fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩))
  set K₀ : ℝ := C + L; have hK₀ : 0 < K₀ := by dsimp only [K₀, L]; positivity
  obtain ⟨δ, hδ_Ioo, hδ_small⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 (Real.pi / 4) from
    Ioo_mem_nhdsGT (by positivity)).and (htail_lim.eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε / (2 * K₀) by positivity)))).exists
  have hδ0 : 0 < δ := hδ_Ioo.1
  have hδπ2 : δ < Real.pi / 2 := hδ_Ioo.2.trans (by linarith [Real.pi_pos])
  have hw_cont : ContinuousOn w (Set.Icc δ (Real.pi / 2)) := by
    have hsub : ∀ θ ∈ Set.Icc δ (Real.pi / 2), θ ∈ Set.Ioo 0 Real.pi := fun θ hθ ↦
      ⟨hδ0.trans_le hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    exact (((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn).rpow_const
        fun θ hθ ↦ Or.inl (sin_half_pos_of_Ioo (hsub θ hθ)).ne').mul
      (((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn).rpow_const
        fun θ hθ ↦ Or.inl (cos_half_pos_of_Ioo (hsub θ hθ)).ne')
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_sqrt_mul_integral_w_abs_jacU_Icc hα hβ hδ0 hδ_Ioo.2 hw_cont
      fun θ hθ ↦ hw_nn θ ⟨hδ0.le.trans hθ.1, hθ.2⟩) (ε / 2) (half_pos hε)
  refine ⟨max N₀ 1, fun p hp ↦ ?_⟩
  have hp1 : 1 ≤ p := (le_max_right _ _).trans hp
  have hw_u_int := hw_int.mul_continuousOn (continuous_jacU hα hβ p).abs.continuousOn
  have hmem := Set.mem_uIcc_of_le hδ0.le hδπ2.le
  have hw_u_L := hw_u_int.mono_set (Set.uIcc_subset_uIcc_left hmem)
  have hw_L := hw_int.mono_set (Set.uIcc_subset_uIcc_left hmem)
  have hsplit_u := (intervalIntegral.integral_add_adjacent_intervals hw_u_L
    (hw_u_int.mono_set (Set.uIcc_subset_uIcc_right hmem))).symm
  have hsplit_w := (intervalIntegral.integral_add_adjacent_intervals hw_L
    (hw_int.mono_set (Set.uIcc_subset_uIcc_right hmem))).symm
  set U_L := ∫ θ in (0 : ℝ)..δ, w θ * |jacU α β p θ|
  set U_R := ∫ θ in δ..(Real.pi / 2), w θ * |jacU α β p θ|
  set W_L := ∫ θ in (0 : ℝ)..δ, w θ; set W_R := ∫ θ in δ..(Real.pi / 2), w θ
  have htail_bd : |Real.sqrt p * U_L - L * W_L| < ε / 2 := by
    have hle1 : Real.sqrt p * U_L ≤ C * W_L := by
      dsimp only [U_L, W_L]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hδ0.le (hw_u_L.const_mul _) (hw_L.const_mul _)
        fun θ hθ ↦ ?_
      have hθ_Icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1, hθ.2.trans (by linarith [hδπ2, Real.pi_pos])⟩
      have hu := hC p hp1 θ hθ_Icc
      rw [← abs_jacU_eq p hθ_Icc, le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp1))] at hu
      nlinarith [hw_nn θ ⟨hθ.1, hθ.2.trans hδπ2.le⟩]
    have hK_lt : K₀ * W_L < ε / 2 :=
      (mul_lt_mul_of_pos_left hδ_small hK₀).trans_eq (by field_simp [hK₀.ne'])
    rw [abs_lt]; dsimp only [K₀] at hK_lt; constructor <;> linarith
      [mul_nonneg (Real.sqrt_nonneg p) (intervalIntegral.integral_nonneg (μ := volume) hδ0.le
        fun θ hθ ↦ mul_nonneg (hw_nn θ ⟨hθ.1, hθ.2.trans hδπ2.le⟩) (abs_nonneg (jacU α β p θ))),
       mul_nonneg (show 0 ≤ L by dsimp only [L]; positivity) (intervalIntegral.integral_nonneg
        (μ := volume) hδ0.le fun θ hθ ↦ hw_nn θ ⟨hθ.1, hθ.2.trans hδπ2.le⟩)]
  have hmid_bd : |Real.sqrt p * U_R - L * W_R| < ε / 2 := by
    simpa only [Real.dist_eq, U_R, W_R] using hN₀ p ((le_max_left _ _).trans hp)
  rw [Real.dist_eq, hsplit_u, hsplit_w, mul_add, mul_add,
    show Real.sqrt p * U_L + Real.sqrt p * U_R - (L * W_L + L * W_R) =
      (Real.sqrt p * U_L - L * W_L) + (Real.sqrt p * U_R - L * W_R) by ring]
  linarith [abs_add_le (Real.sqrt p * U_L - L * W_L) (Real.sqrt p * U_R - L * W_R)]

/-! ### Concrete Witnesses and Sharpness Checks -/

/-- Degree-one Legendre witness for Szegő's addition formula (`α = β = 0`, `d = 1`): `3 * x + 1`. -/
theorem sum_jacobiPoly_eq_jacobiPoly_add_one_one (x : ℝ) :
    ∑ ν ∈ Finset.range 2, ((2 * (ν : ℝ) + (0 : ℝ) + (0 : ℝ) + 1) *
        Real.Gamma ((ν : ℝ) + 0 + 0 + 1) / Real.Gamma ((ν : ℝ) + 0 + 1)) *
        (jacobiPoly ℝ 0 0 ν).eval x = 3 * x + 1 := by
  rw [sum_jacobiPoly_eq_jacobiPoly_add_one (by norm_num) (by norm_num) (by norm_num) 1 x,
    jacobiPoly_one]; norm_num [Real.Gamma_nat_eq_factorial,
    show (1 : ℝ) + 0 + 0 + 2 = 3 by norm_num, show (1 : ℝ) + 0 + 1 = 2 by norm_num]; ring

/-- Sharpness of `α + β + 1 ≠ 0` in `sum_jacobiPoly_eq_jacobiPoly_add_one` (`α = β = -1 / 2`,
`d = 0`): Mathlib's `Real.Gamma 0 = 0` gives `0 ≠ 1 / √π`. -/
theorem sum_jacobiPoly_eq_jacobiPoly_add_one_sharpness :
    ∑ ν ∈ Finset.range 1, ((2 * (ν : ℝ) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1) *
        Real.Gamma ((ν : ℝ) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1) /
        Real.Gamma ((ν : ℝ) + (-1 / 2 : ℝ) + 1)) *
        (jacobiPoly ℝ (-1 / 2) (-1 / 2) ν).eval 0 ≠
      (Real.Gamma ((0 : ℕ) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 2) /
          Real.Gamma ((0 : ℕ) + (-1 / 2 : ℝ) + 1)) *
        (jacobiPoly ℝ ((-1 / 2 : ℝ) + 1) (-1 / 2) 0).eval 0 := by
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
    jacobiPoly_zero, eval_one, mul_one]
  rw [show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1 = 0 by norm_num,
    show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 2 = 1 by norm_num,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq]
  simp only [zero_mul, zero_div]; exact ne_of_lt (by positivity)

/-- Legendre specialization (`α = β = μ = ν = 0`) of Szegő's weighted `L¹` asymptotic. -/
theorem tendsto_sqrt_mul_integral_legendre_abs :
    Tendsto (fun p : ℕ ↦ Real.sqrt p * ∫ s in (0 : ℝ)..1, |(jacobiPoly ℝ 0 0 p).eval s|)
      atTop (𝓝 (4 / Real.pi ^ (3 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin (θ / 2) ^ (1 / 2 : ℝ) * Real.cos (θ / 2) ^ (1 / 2 : ℝ))) := by
  have h := tendsto_sqrt_mul_integral_jacobiPoly_abs (α := 0) (β := 0) (μ := 0) (ν := 0)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.rpow_zero] at h; exact h
end Polynomial
end
