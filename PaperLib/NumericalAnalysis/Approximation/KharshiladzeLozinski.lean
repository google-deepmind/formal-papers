module

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.ContinuousMap.Polynomial

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The Kharshiladze–Lozinski Lower Bound for Polynomial Projections

This module formalizes Berman's symmetrization identity, the Dirichlet kernel $L^1$ lower bound,
and the Kharshiladze–Lozinski logarithmic lower bound $\frac{2}{\pi^2}\log n - \frac{1}{2}$ for
continuous linear polynomial projection operators on $C([a, b], \mathbb{R})$.

## Main declarations

* `AddCircle.cosCircle`: continuous lift of $\cos : \mathbb{R} \to [-1, 1]$ to
  `AddCircle (2 * Real.pi)`.
* `AddCircle.integral_abs_re_circleDirichletKernel_ge_harmonic`,
  `AddCircle.integral_abs_re_circleDirichletKernel_ge_log_add_one`,
  `AddCircle.integral_abs_re_circleDirichletKernel_ge_log`: $L^1(\mathbb{T}_{2\pi})$ lower
  bounds for the Dirichlet kernel in terms of harmonic numbers and $\log(n + 1)$, $\log n$.
* `Approximation.evenPullback`, `Approximation.bermanOperator`,
  `Approximation.norm_bermanOperator_le`, `Approximation.bermanOperator_eq`,
  `Approximation.abs_re_circlePartialSum_le`: Berman's even-pullback symmetrization operator,
  its norm bound `‖bermanOperator L‖ ≤ ‖L‖`, Berman's identity, and the resulting partial-sum
  bound `|(circlePartialSum n (fun x ↦ (f x : ℂ)) θ).re| ≤ (2 * ‖L‖ + 1) * ‖f‖`.
* `Approximation.kharshiladze_lozinski_Icc_neg_one_one_add_one`,
  `Approximation.kharshiladze_lozinski_Icc_neg_one_one`,
  `Approximation.kharshiladze_lozinski_Icc_add_one`,
  `Approximation.kharshiladze_lozinski_Icc`: the Kharshiladze–Lozinski lower bounds on
  `[-1, 1]` and arbitrary compact intervals `[a, b]` with `a < b`.
* `Approximation.constMidpointProjector`, `Approximation.constMidpointProjector_witness`,
  `Approximation.zero_operator_non_projection_witness`: non-vacuity witness at `n = 0` under
  standard Lean axioms and non-projection counterexample at `n = 15` showing the `L p = p`
  hypothesis is essential.

## References

* Ludovico Bruni Bruno, Wolfgang Erb, *The Fekete problem in segmental polynomial
  interpolation*, arXiv:2403.09378 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Polynomial Real

namespace AddCircle

section CosineLift

/-- Continuous lift of `t ↦ ⟨Real.cos t, ...⟩` from `ℝ` to `AddCircle (2 * Real.pi) → [-1, 1]`. -/
def cosCircle (x : AddCircle (2 * Real.pi)) : Set.Icc (-1 : ℝ) 1 :=
  Function.Periodic.lift
    (f := fun t : ℝ ↦ (⟨Real.cos t, Real.cos_mem_Icc t⟩ : Set.Icc (-1 : ℝ) 1))
    (c := 2 * Real.pi) (fun t ↦ Subtype.ext (Real.cos_add_two_pi t)) x

/-- Definitional formula for `AddCircle.cosCircle`. -/
theorem cosCircle_def (x : AddCircle (2 * Real.pi)) :
    cosCircle x = Function.Periodic.lift
      (f := fun t : ℝ ↦ (⟨Real.cos t, Real.cos_mem_Icc t⟩ : Set.Icc (-1 : ℝ) 1))
      (c := 2 * Real.pi) (fun t ↦ Subtype.ext (Real.cos_add_two_pi t)) x := rfl

/-- Evaluation of `AddCircle.cosCircle` on a real lift `t : ℝ`. -/
@[simp, grind =]
theorem coe_cosCircle_coe (t : ℝ) :
    (cosCircle (t : AddCircle (2 * Real.pi)) : ℝ) = Real.cos t := by
  rw [cosCircle_def]
  exact congrArg Subtype.val (Function.Periodic.lift_coe
    (f := fun s : ℝ ↦ (⟨Real.cos s, Real.cos_mem_Icc s⟩ : Set.Icc (-1 : ℝ) 1))
    (c := 2 * Real.pi) (fun s ↦ Subtype.ext (Real.cos_add_two_pi s)) t)

/-- Evenness of `AddCircle.cosCircle`. -/
@[simp, grind =]
theorem cosCircle_neg (x : AddCircle (2 * Real.pi)) :
    cosCircle (-x) = cosCircle x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    apply Subtype.ext
    rw [← QuotientAddGroup.mk_neg, coe_cosCircle_coe, coe_cosCircle_coe, Real.cos_neg]

/-- Value of `AddCircle.cosCircle` at `0 : AddCircle (2 * Real.pi)`. -/
@[simp, grind =]
theorem coe_cosCircle_zero :
    (cosCircle (0 : AddCircle (2 * Real.pi)) : ℝ) = 1 := by
  rw [← QuotientAddGroup.mk_zero, coe_cosCircle_coe, Real.cos_zero]

/-- Continuity of `AddCircle.cosCircle`. -/
@[fun_prop]
theorem continuous_cosCircle : Continuous cosCircle := by
  have h : cosCircle = Function.Periodic.lift
      (f := fun t : ℝ ↦ (⟨Real.cos t, Real.cos_mem_Icc t⟩ : Set.Icc (-1 : ℝ) 1))
      (c := 2 * Real.pi) (fun t ↦ Subtype.ext (Real.cos_add_two_pi t)) := funext cosCircle_def
  rw [h]
  refine continuous_coinduced_dom.mpr (Continuous.subtype_mk Real.continuous_cos _)

/-- Evaluating the `k`-th Chebyshev polynomial of the first kind on `AddCircle.cosCircle x`
recovers `(fourier (k : ℤ) x).re`. -/
theorem eval_T_coe_cosCircle (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    (Polynomial.Chebyshev.T ℝ k).eval (cosCircle x : ℝ) = (fourier (k : ℤ) x).re := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [coe_cosCircle_coe, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (t : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [harg, Complex.exp_ofReal_mul_I_re]

end CosineLift

section DirichletL1LowerBound

local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma abs_re_circleDirichletKernel_coe_of_pos_lt_pi (n : ℕ) {t : ℝ}
    (ht0 : 0 < t) (htpi : t < Real.pi) :
    |(circleDirichletKernel (T := 2 * Real.pi) n (t : AddCircle (2 * Real.pi))).re| =
      |Real.sin (((n : ℝ) + 1 / 2) * t)| / Real.sin (t / 2) := by
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have harg : Real.pi * t / (2 * Real.pi) = t / 2 := by field_simp [Real.pi_ne_zero]
  have hnum : (2 * (n : ℝ) + 1) * Real.pi * t / (2 * Real.pi) = ((n : ℝ) + 1 / 2) * t := by
    field_simp [Real.pi_ne_zero]
  rw [circleDirichletKernel_coe_of_sin_ne_zero n (by rw [harg]; exact hsin_pos.ne'),
    Complex.ofReal_re, harg, hnum, abs_div, abs_of_pos hsin_pos]

private lemma integral_abs_sin_interval (n k : ℕ) :
    ∫ t in ((k : ℝ) * Real.pi / ((n : ℝ) + 1 / 2))..
        (((k + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1 / 2)),
      |Real.sin (((n : ℝ) + 1 / 2) * t)| = 2 / ((n : ℝ) + 1 / 2) := by
  have hc : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ |Real.sin u|) hc
    (a := (k : ℝ) * Real.pi / ((n : ℝ) + 1 / 2))
    (b := ((k + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1 / 2))
  have ha : ((n : ℝ) + 1 / 2) * ((k : ℝ) * Real.pi / ((n : ℝ) + 1 / 2)) =
      (k : ℝ) * Real.pi := by field_simp [hc]
  have hb : ((n : ℝ) + 1 / 2) * (((k + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1 / 2)) =
      Real.pi + (k : ℝ) * Real.pi := by
    push_cast
    field_simp [hc]
    ring
  rw [ha, hb, smul_eq_mul] at hmul
  have hadd := intervalIntegral.integral_comp_add_right
    (fun u : ℝ ↦ |Real.sin u|) ((k : ℝ) * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
  rw [zero_add] at hadd
  have hsin_eq : ∫ u in (0 : ℝ)..Real.pi, |Real.sin (u + (k : ℝ) * Real.pi)| =
      ∫ u in (0 : ℝ)..Real.pi, Real.sin u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hu
    rw [Real.sin_add_nat_mul_pi, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)]
  have hint_sin : ∫ u in (0 : ℝ)..Real.pi, Real.sin u = 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (Real.hasDerivAt_cos u).neg.congr_deriv (neg_neg _))
      (Real.continuous_sin.intervalIntegrable 0 Real.pi)
    simp only [Pi.neg_apply, Real.cos_pi, Real.cos_zero] at hftc
    linarith
  rw [← hadd, hsin_eq, hint_sin] at hmul
  rw [hmul, div_eq_inv_mul]
  ring

private lemma integral_abs_re_dirichlet_subinterval {n k : ℕ} (hk : k < n) :
    4 / (Real.pi * ((k : ℝ) + 1)) ≤
      ∫ t in ((k : ℝ) * Real.pi / ((n : ℝ) + 1 / 2))..
          (((k + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1 / 2)),
        |(circleDirichletKernel (T := 2 * Real.pi) n (t : AddCircle (2 * Real.pi))).re| := by
  set c : ℝ := (n : ℝ) + 1 / 2
  set a : ℝ := (k : ℝ) * Real.pi / c
  set b : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / c
  have hc_pos : 0 < c := by positivity
  have hab : a ≤ b := by dsimp [a, b]; gcongr; exact_mod_cast Nat.le_succ k
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hb_lt_pi : b < Real.pi := by
    dsimp [b]
    rw [div_lt_iff₀ hc_pos]
    have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
    dsimp [c]
    nlinarith [Real.pi_pos]
  have hcontD : Continuous fun t : ℝ ↦
      |(circleDirichletKernel (T := 2 * Real.pi) n (t : AddCircle (2 * Real.pi))).re| :=
    continuous_abs.comp (Complex.continuous_re.comp
      ((continuous_circleDirichletKernel n).comp (AddCircle.continuous_mk' _)))
  have hcontS : Continuous fun t : ℝ ↦ (2 / b) * |Real.sin (c * t)| := by fun_prop
  have hmono : ∫ t in a..b, (2 / b) * |Real.sin (c * t)| ≤
      ∫ t in a..b,
        |(circleDirichletKernel (T := 2 * Real.pi) n (t : AddCircle (2 * Real.pi))).re| := by
    refine intervalIntegral.integral_mono_on hab (hcontS.intervalIntegrable _ _)
      (hcontD.intervalIntegrable _ _) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ((by dsimp [a]; positivity : 0 ≤ a).trans ht.1) with rfl | ht_pos
    · simp only [mul_zero, Real.sin_zero, abs_zero, abs_nonneg]
    · rw [abs_re_circleDirichletKernel_coe_of_pos_lt_pi n ht_pos (lt_of_le_of_lt ht.2 hb_lt_pi)]
      have hsin_pos : 0 < Real.sin (t / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [lt_of_le_of_lt ht.2 hb_lt_pi])
      have hinv : 2 / b ≤ (Real.sin (t / 2))⁻¹ := by
        rw [show (2 : ℝ) / b = (b / 2)⁻¹ by ring]
        exact inv_anti₀ hsin_pos ((Real.sin_le (by linarith)).trans (by linarith [ht.2]))
      calc (2 / b) * |Real.sin (c * t)|
          ≤ (Real.sin (t / 2))⁻¹ * |Real.sin (c * t)| :=
            mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
        _ = |Real.sin (c * t)| / Real.sin (t / 2) := by ring
  rw [intervalIntegral.integral_const_mul, integral_abs_sin_interval n k] at hmono
  have heq : (2 / b) * (2 / c) = 4 / (Real.pi * ((k : ℝ) + 1)) := by
    dsimp [b, c]
    push_cast
    field_simp [hc_pos.ne', Real.pi_ne_zero]
    norm_num
  exact hmono.trans_eq' heq

/-- **Dirichlet kernel $L^1$ harmonic lower bound** on `AddCircle (2 * Real.pi)`:
$\frac{4}{\pi^2}\sum_{k=1}^n \frac{1}{k} \le
\int_{\mathbb{T}_{2\pi}} |D_n(\theta)|\,\mathrm{d}\theta$. -/
theorem integral_abs_re_circleDirichletKernel_ge_harmonic (n : ℕ) :
    4 / Real.pi ^ 2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤
      ∫ θ : AddCircle (2 * Real.pi),
        |(circleDirichletKernel (T := 2 * Real.pi) n θ).re| ∂haarAddCircle := by
  set g : ℝ → ℝ := fun t ↦
    |(circleDirichletKernel (T := 2 * Real.pi) n (t : AddCircle (2 * Real.pi))).re|
  have hg_cont : Continuous g :=
    continuous_abs.comp (Complex.continuous_re.comp
      ((continuous_circleDirichletKernel n).comp (AddCircle.continuous_mk' _)))
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    simp only [g, QuotientAddGroup.mk_neg, circleDirichletKernel_neg]
  have hhaar : ∫ θ : AddCircle (2 * Real.pi),
        |(circleDirichletKernel (T := 2 * Real.pi) n θ).re| ∂haarAddCircle =
      Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi, g t := by
    rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring, smul_eq_mul]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (hg_cont.intervalIntegrable (μ := volume) 0 Real.pi)).symm
    have hneg : ∫ t in (-Real.pi)..(0 : ℝ), g t = ∫ t in (0 : ℝ)..Real.pi, g t := by
      have hcomp := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := Real.pi)
      rw [neg_zero] at hcomp
      simpa [hg_even] using hcomp.symm
    rw [hsplit, hneg, two_mul]
    field_simp [Real.pi_ne_zero]
  rw [hhaar]
  set b : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.pi / ((n : ℝ) + 1 / 2)
  have hb0 : b 0 = 0 := by simp [b]
  have hbn : b n ≤ Real.pi := by
    dsimp [b]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have htail : 0 ≤ ∫ t in (b n)..Real.pi, g t :=
    intervalIntegral.integral_nonneg hbn fun _ _ ↦ abs_nonneg _
  have hsplit_pi : ∫ t in (0 : ℝ)..Real.pi, g t =
      (∫ t in (b 0)..(b n), g t) + ∫ t in (b n)..Real.pi, g t := by
    rw [hb0]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (b n))
      (hg_cont.intervalIntegrable (μ := volume) (b n) Real.pi)).symm
  have hsum_adj : ∑ k ∈ Finset.range n, ∫ t in (b k)..(b (k + 1)), g t =
      ∫ t in (b 0)..(b n), g t :=
    intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hg_cont.intervalIntegrable (μ := volume) _ _
  have hsum_ge : ∑ k ∈ Finset.range n, 4 / (Real.pi * ((k : ℝ) + 1)) ≤
      ∫ t in (0 : ℝ)..Real.pi, g t := by
    calc ∑ k ∈ Finset.range n, 4 / (Real.pi * ((k : ℝ) + 1))
        ≤ ∑ k ∈ Finset.range n, ∫ t in (b k)..(b (k + 1)), g t :=
          Finset.sum_le_sum fun k hk ↦
            integral_abs_re_dirichlet_subinterval (Finset.mem_range.mp hk)
      _ = ∫ t in (b 0)..(b n), g t := hsum_adj
      _ ≤ ∫ t in (0 : ℝ)..Real.pi, g t := by linarith [hsplit_pi, htail]
  have hsum_id : Real.pi⁻¹ * ∑ k ∈ Finset.range n, 4 / (Real.pi * ((k : ℝ) + 1)) =
      4 / Real.pi ^ 2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_nbij (fun k ↦ k + 1) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ by dsimp at h; omega) (fun k hk ↦ ?_) (fun k _ ↦ ?_)
    · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · push_cast; field_simp [Real.pi_ne_zero]
  exact hsum_id ▸ mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- **Dirichlet kernel $L^1$ logarithmic lower bound** ($\log(n + 1)$ form) on
`AddCircle (2 * Real.pi)`. -/
theorem integral_abs_re_circleDirichletKernel_ge_log_add_one (n : ℕ) :
    4 / Real.pi ^ 2 * Real.log ((n : ℝ) + 1) ≤
      ∫ θ : AddCircle (2 * Real.pi),
        |(circleDirichletKernel (T := 2 * Real.pi) n θ).re| ∂haarAddCircle := by
  have hlog : Real.log ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
    have h := log_add_one_le_harmonic n
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div, Nat.cast_add, Nat.cast_one] using h
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
    (integral_abs_re_circleDirichletKernel_ge_harmonic n)

/-- **Dirichlet kernel $L^1$ logarithmic lower bound** ($\log n$ form) on
`AddCircle (2 * Real.pi)`. -/
theorem integral_abs_re_circleDirichletKernel_ge_log (n : ℕ) :
    4 / Real.pi ^ 2 * Real.log (n : ℝ) ≤
      ∫ θ : AddCircle (2 * Real.pi),
        |(circleDirichletKernel (T := 2 * Real.pi) n θ).re| ∂haarAddCircle := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.log_zero, mul_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  · have hle : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (Nat.cast_pos.mpr hn) (by linarith)
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
      (integral_abs_re_circleDirichletKernel_ge_log_add_one n)

end DirichletL1LowerBound

end AddCircle

namespace Approximation

local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Berman's Even-Pullback Symmetrization Operator -/

section Berman

/-- Even-symmetrized cosine pullback `(E_α f)(x) = (f(α + arccos x) + f(α - arccos x)) / 2`
mapping `f ∈ C(AddCircle (2 * Real.pi), ℝ)` and `α ∈ AddCircle (2 * Real.pi)` to
`C(Set.Icc (-1 : ℝ) 1, ℝ)`. -/
def evenPullback (f : C(AddCircle (2 * Real.pi), ℝ)) (α : AddCircle (2 * Real.pi)) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun x := (f (α + (Real.arccos x.val : AddCircle (2 * Real.pi))) +
    f (α - (Real.arccos x.val : AddCircle (2 * Real.pi)))) / 2
  continuous_toFun := by fun_prop

/-- Definitional formula for `Approximation.evenPullback`. -/
theorem evenPullback_def (f : C(AddCircle (2 * Real.pi), ℝ)) (α : AddCircle (2 * Real.pi)) :
    evenPullback f α =
      ⟨fun x ↦ (f (α + (Real.arccos x.val : AddCircle (2 * Real.pi))) +
          f (α - (Real.arccos x.val : AddCircle (2 * Real.pi)))) / 2,
        by fun_prop⟩ := rfl

/-- Pointwise evaluation formula for `Approximation.evenPullback`. -/
@[simp, grind =]
theorem evenPullback_apply (f : C(AddCircle (2 * Real.pi), ℝ)) (α : AddCircle (2 * Real.pi))
    (x : Set.Icc (-1 : ℝ) 1) :
    evenPullback f α x =
      (f (α + (Real.arccos x.val : AddCircle (2 * Real.pi))) +
        f (α - (Real.arccos x.val : AddCircle (2 * Real.pi)))) / 2 := rfl

/-- Pointwise additivity of `Approximation.evenPullback` in `f`. -/
@[simp, grind =]
theorem evenPullback_add (f g : C(AddCircle (2 * Real.pi), ℝ)) (α : AddCircle (2 * Real.pi)) :
    evenPullback (f + g) α = evenPullback f α + evenPullback g α := by
  ext x; simp only [evenPullback_apply, add_apply]; ring

/-- Pointwise scalar homogeneity of `Approximation.evenPullback` in `f`. -/
@[simp, grind =]
theorem evenPullback_smul (c : ℝ) (f : C(AddCircle (2 * Real.pi), ℝ))
    (α : AddCircle (2 * Real.pi)) :
    evenPullback (c • f) α = c • evenPullback f α := by
  ext x; simp only [evenPullback_apply, smul_apply, smul_eq_mul]; ring

/-- Even pullback of the constant function `1` is `1`. -/
@[simp, grind =]
theorem evenPullback_one (α : AddCircle (2 * Real.pi)) :
    evenPullback 1 α = 1 := by
  ext x; simp only [evenPullback_apply, one_apply]; norm_num

/-- Sup-norm nonexpansiveness of `Approximation.evenPullback`. -/
theorem norm_evenPullback_le (f : C(AddCircle (2 * Real.pi), ℝ)) (α : AddCircle (2 * Real.pi)) :
    ‖evenPullback f α‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
  rw [evenPullback_apply, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have h1 : |f (α + (Real.arccos x.val : AddCircle (2 * Real.pi)))| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f _
  have h2 : |f (α - (Real.arccos x.val : AddCircle (2 * Real.pi)))| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f _
  linarith [abs_add_le (f (α + (Real.arccos x.val : AddCircle (2 * Real.pi))))
    (f (α - (Real.arccos x.val : AddCircle (2 * Real.pi))))]

/-- Continuity of `α ↦ evenPullback f α` into `C(Set.Icc (-1 : ℝ) 1, ℝ)`. -/
@[fun_prop]
theorem continuous_evenPullback (f : C(AddCircle (2 * Real.pi), ℝ)) :
    Continuous (evenPullback f) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : AddCircle (2 * Real.pi) × Set.Icc (-1 : ℝ) 1 ↦
      (f (p.1 + (Real.arccos p.2.val : AddCircle (2 * Real.pi))) +
        f (p.1 - (Real.arccos p.2.val : AddCircle (2 * Real.pi)))) / 2
    fun_prop)

private lemma evenPullback_re_im_aux (k : ℕ) (α : AddCircle (2 * Real.pi))
    (x : Set.Icc (-1 : ℝ) 1) :
    let γ : ℝ := Real.arccos x.val
    AddCircle.fourier (k : ℤ) (α + (γ : AddCircle (2 * Real.pi))) +
        AddCircle.fourier (k : ℤ) (α - (γ : AddCircle (2 * Real.pi))) =
      AddCircle.fourier (k : ℤ) α * (((2 * (Polynomial.Chebyshev.T ℝ k).eval x.val : ℝ) : ℂ)) := by
  intro γ
  have h1 : AddCircle.fourier (k : ℤ) (α + (γ : AddCircle (2 * Real.pi))) =
      AddCircle.fourier (k : ℤ) α * AddCircle.fourier (k : ℤ) (γ : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]; rfl
  have h2 : AddCircle.fourier (k : ℤ) (α - (γ : AddCircle (2 * Real.pi))) =
      AddCircle.fourier (k : ℤ) α * starRingEnd ℂ (AddCircle.fourier (k : ℤ) (γ : AddCircle
          (2 * Real.pi))) := by
    rw [sub_eq_add_neg, AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
      smul_neg, AddCircle.fourier_neg', ← AddCircle.fourier_apply]
  have hw_re : (AddCircle.fourier (k : ℤ) (γ : AddCircle (2 * Real.pi))).re =
      (Polynomial.Chebyshev.T ℝ k).eval x.val := by
    rw [← AddCircle.eval_T_coe_cosCircle, AddCircle.coe_cosCircle_coe,
      Real.cos_arccos x.property.1 x.property.2]
  rw [h1, h2, ← mul_add, Complex.add_conj, hw_re]

/-- Even pullback on a cosine mode `x ↦ (fourier k x).re` factors as `cos(k α) • T_k`. -/
theorem evenPullback_re_fourier (k : ℕ) (α : AddCircle (2 * Real.pi)) :
    evenPullback ⟨fun y ↦ (AddCircle.fourier (k : ℤ) y).re, by fun_prop⟩ α =
      (AddCircle.fourier (k : ℤ) α).re •
        (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
  ext x
  have hre := congrArg Complex.re (evenPullback_re_im_aux k α x)
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hre
  change ((AddCircle.fourier (k : ℤ) (α + _)).re + (AddCircle.fourier (k : ℤ) (α - _)).re) / 2 =
    (AddCircle.fourier (k : ℤ) α).re * (Polynomial.Chebyshev.T ℝ k).eval x.val
  rw [hre]; ring

/-- Even pullback on a sine mode `x ↦ (fourier k x).im` factors as `sin(k α) • T_k`. -/
theorem evenPullback_im_fourier (k : ℕ) (α : AddCircle (2 * Real.pi)) :
    evenPullback ⟨fun y ↦ (AddCircle.fourier (k : ℤ) y).im, by fun_prop⟩ α =
      (AddCircle.fourier (k : ℤ) α).im •
        (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
  ext x
  have him := congrArg Complex.im (evenPullback_re_im_aux k α x)
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_add] at him
  change ((AddCircle.fourier (k : ℤ) (α + _)).im + (AddCircle.fourier (k : ℤ) (α - _)).im) / 2 =
    (AddCircle.fourier (k : ℤ) α).im * (Polynomial.Chebyshev.T ℝ k).eval x.val
  rw [him]; ring

private lemma continuous_bermanEval
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (f : C(AddCircle (2 * Real.pi), ℝ)) :
    Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      (L (evenPullback f p.2)) (AddCircle.cosCircle (p.1 - p.2))) :=
  continuous_eval.comp <|
    (L.continuous.comp ((continuous_evenPullback f).comp continuous_snd)).prodMk
      (AddCircle.continuous_cosCircle.comp (continuous_fst.sub continuous_snd))

private lemma integrable_bermanEval
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (f : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    Integrable (fun α ↦ (L (evenPullback f α)) (AddCircle.cosCircle (θ - α)))
      AddCircle.haarAddCircle :=
  ((continuous_bermanEval L f).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private lemma norm_bermanEval_le
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (f : C(AddCircle (2 * Real.pi), ℝ)) (θ α : AddCircle (2 * Real.pi)) :
    ‖(L (evenPullback f α)) (AddCircle.cosCircle (θ - α))‖ ≤ ‖L‖ * ‖f‖ := by
  rw [Real.norm_eq_abs]
  have h1 : |(L (evenPullback f α)) (AddCircle.cosCircle (θ - α))| ≤ ‖L (evenPullback f α)‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (L (evenPullback f α)) _
  exact h1.trans ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_evenPullback_le f α) (norm_nonneg L)))

/-- **Berman's symmetrized operator** associated with a continuous linear operator
`L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)`:
`(bermanOperator L f) θ = ∫ α, (L (evenPullback f α)) (cosCircle (θ - α)) ∂haarAddCircle`. -/
def bermanOperator (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    C(AddCircle (2 * Real.pi), ℝ) →L[ℝ] C(AddCircle (2 * Real.pi), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun θ ↦ ∫ α : AddCircle (2 * Real.pi),
            (L (evenPullback f α)) (AddCircle.cosCircle (θ - α)) ∂AddCircle.haarAddCircle
          continuous_toFun := by
            refine continuous_of_dominated (bound := fun _ ↦ ‖L‖ * ‖f‖)
              (fun θ ↦ (integrable_bermanEval L f θ).aestronglyMeasurable)
              (fun θ ↦ Eventually.of_forall fun α ↦ norm_bermanEval_le L f θ α)
              (integrable_const _) (Eventually.of_forall fun α ↦ ?_)
            exact (continuous_bermanEval L f).comp (continuous_id.prodMk continuous_const) }
      map_add' := fun f g ↦ by
        ext θ
        simp only [ContinuousMap.coe_mk, add_apply]
        have hfun : (fun α ↦ (L (evenPullback (f + g) α)) (AddCircle.cosCircle (θ - α))) =
            fun α ↦ (L (evenPullback f α)) (AddCircle.cosCircle (θ - α)) +
              (L (evenPullback g α)) (AddCircle.cosCircle (θ - α)) := by
          ext α; simp
        rw [hfun, integral_add (integrable_bermanEval L f θ) (integrable_bermanEval L g θ)]
      map_smul' := fun c f ↦ by
        ext θ
        simp only [ContinuousMap.coe_mk, RingHom.id_apply, smul_apply, smul_eq_mul]
        have hfun : (fun α ↦ (L (evenPullback (c • f) α)) (AddCircle.cosCircle (θ - α))) =
            fun α ↦ c * (L (evenPullback f α)) (AddCircle.cosCircle (θ - α)) := by
          ext α; simp
        rw [hfun, integral_const_mul] }
    ‖L‖ fun f ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr fun θ ↦ ?_
      calc ‖∫ α : AddCircle (2 * Real.pi),
              (L (evenPullback f α)) (AddCircle.cosCircle (θ - α)) ∂AddCircle.haarAddCircle‖
          ≤ ∫ α : AddCircle (2 * Real.pi),
              ‖(L (evenPullback f α)) (AddCircle.cosCircle (θ - α))‖ ∂AddCircle.haarAddCircle :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : AddCircle (2 * Real.pi), ‖L‖ * ‖f‖ ∂AddCircle.haarAddCircle :=
            integral_mono (integrable_bermanEval L f θ).norm (integrable_const _)
              fun α ↦ norm_bermanEval_le L f θ α
        _ = ‖L‖ * ‖f‖ := by simp

/-- Definitional formula for `Approximation.bermanOperator`. -/
theorem bermanOperator_def (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (f : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    bermanOperator L f θ =
      ∫ α : AddCircle (2 * Real.pi),
        (L (evenPullback f α)) (AddCircle.cosCircle (θ - α)) ∂AddCircle.haarAddCircle := rfl

/-- Pointwise evaluation of `Approximation.bermanOperator`. -/
@[simp, grind =]
theorem bermanOperator_apply (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (f : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    bermanOperator L f θ =
      ∫ α : AddCircle (2 * Real.pi),
        (L (evenPullback f α)) (AddCircle.cosCircle (θ - α)) ∂AddCircle.haarAddCircle := rfl

/-- Operator norm bound `‖bermanOperator L‖ ≤ ‖L‖`. -/
theorem norm_bermanOperator_le (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖bermanOperator L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

/-- Uniform norm bound `‖bermanOperator L f‖ ≤ ‖L‖ * ‖f‖`. -/
theorem norm_bermanOperator_apply_le
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (f : C(AddCircle (2 * Real.pi), ℝ)) :
    ‖bermanOperator L f‖ ≤ ‖L‖ * ‖f‖ :=
  ((bermanOperator L).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_bermanOperator_le L) (norm_nonneg f))

/-! ### 2. Berman's Identity via Trigonometric Modes and Fejér Means -/

private lemma integral_fourier_haar (m : ℤ) :
    ∫ α : AddCircle (2 * Real.pi), AddCircle.fourier m α ∂AddCircle.haarAddCircle =
      if m = 0 then 1 else 0 := by
  have h := congrFun (AddCircle.fourierCoeff_const (T := 2 * Real.pi) (1 : ℂ)) (-m)
  simpa only [AddCircle.fourierCoeff, neg_neg, smul_eq_mul, mul_one, Pi.single_apply,
    neg_eq_zero] using h

private lemma integral_re_fourier_haar (m : ℤ) :
    ∫ α : AddCircle (2 * Real.pi), (AddCircle.fourier m α).re ∂AddCircle.haarAddCircle =
      if m = 0 then 1 else 0 := by
  have hint : Integrable (AddCircle.fourier (T := 2 * Real.pi) m) AddCircle.haarAddCircle :=
    (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcomm := Complex.reCLM.integral_comp_comm hint
  change ∫ α, Complex.reCLM (AddCircle.fourier m α) ∂AddCircle.haarAddCircle = _
  rw [hcomm, Complex.reCLM_apply, integral_fourier_haar]
  split_ifs <;> simp

private lemma integral_im_fourier_haar (m : ℤ) :
    ∫ α : AddCircle (2 * Real.pi), (AddCircle.fourier m α).im ∂AddCircle.haarAddCircle = 0 := by
  have hint : Integrable (AddCircle.fourier (T := 2 * Real.pi) m) AddCircle.haarAddCircle :=
    (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcomm := Complex.imCLM.integral_comp_comm hint
  change ∫ α, Complex.imCLM (AddCircle.fourier m α) ∂AddCircle.haarAddCircle = _
  rw [hcomm, Complex.imCLM_apply, integral_fourier_haar]
  split_ifs <;> simp

private lemma integral_fourier_mul_re_sub {j k : ℕ} (hk : 1 ≤ k)
    (θ : AddCircle (2 * Real.pi)) :
    ∫ α : AddCircle (2 * Real.pi),
        AddCircle.fourier (k : ℤ) α * ((AddCircle.fourier (j : ℤ) (θ -
            α)).re : ℂ) ∂AddCircle.haarAddCircle =
      if j = k then (1 / 2 : ℂ) * AddCircle.fourier (k : ℤ) θ else 0 := by
  have hfun : (fun α : AddCircle (2 * Real.pi) ↦
        AddCircle.fourier (k : ℤ) α * ((AddCircle.fourier (j : ℤ) (θ - α)).re : ℂ)) =
      fun α ↦ (1 / 2 : ℂ) * AddCircle.fourier (j : ℤ) θ * AddCircle.fourier ((k : ℤ) - (j : ℤ)) α +
        (1 / 2 : ℂ) * AddCircle.fourier (-(j : ℤ)) θ * AddCircle.fourier ((k : ℤ) + (j : ℤ)) α := by
    ext α
    have hadd1 : AddCircle.fourier (j : ℤ) (θ - α) =
        AddCircle.fourier (j : ℤ) θ * AddCircle.fourier (-(j : ℤ)) α := by
      rw [sub_eq_add_neg, AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
        smul_neg, ← AddCircle.fourier_apply, ← neg_smul, ← AddCircle.fourier_apply]
    have hconj : starRingEnd ℂ (AddCircle.fourier (j : ℤ) (θ - α)) =
        AddCircle.fourier (-(j : ℤ)) θ * AddCircle.fourier (j : ℤ) α := by
      rw [hadd1, map_mul, ← AddCircle.fourier_neg, ← AddCircle.fourier_neg, neg_neg]
    have hre_z : ((AddCircle.fourier (j : ℤ) (θ - α)).re : ℂ) =
        (AddCircle.fourier (j : ℤ) (θ - α) +
            starRingEnd ℂ (AddCircle.fourier (j : ℤ) (θ - α))) / 2 := by
      rw [Complex.add_conj]; push_cast; ring
    rw [hre_z, hconj, hadd1, sub_eq_add_neg, AddCircle.fourier_add, AddCircle.fourier_add]; ring
  rw [hfun, integral_add
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)),
    integral_const_mul, integral_const_mul, integral_fourier_haar, integral_fourier_haar]
  have hne : (k : ℤ) + (j : ℤ) ≠ 0 := by omega
  simp only [hne, ↓reduceIte, mul_zero, add_zero]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hsub : (k : ℤ) - (j : ℤ) ≠ 0 := by omega
    simp [hjk, hsub]

private lemma integral_re_mul_re_sub {j k : ℕ} (hk : 1 ≤ k) (θ : AddCircle (2 * Real.pi)) :
    ∫ α : AddCircle (2 * Real.pi),
        (AddCircle.fourier (k : ℤ) α).re * (AddCircle.fourier (j : ℤ) (θ -
            α)).re ∂AddCircle.haarAddCircle =
      if j = k then (1 / 2 : ℝ) * (AddCircle.fourier (k : ℤ) θ).re else 0 := by
  have hint : Integrable (fun α : AddCircle (2 * Real.pi) ↦
        AddCircle.fourier (k : ℤ) α * ((AddCircle.fourier (j : ℤ) (θ -
            α)).re : ℂ)) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hc := Complex.reCLM.integral_comp_comm hint
  rw [Complex.reCLM_apply, integral_fourier_mul_re_sub hk θ] at hc
  have hlhs : (fun α : AddCircle (2 * Real.pi) ↦
        (AddCircle.fourier (k : ℤ) α).re * (AddCircle.fourier (j : ℤ) (θ - α)).re) =
      fun α ↦ Complex.reCLM (AddCircle.fourier (k : ℤ) α * ((AddCircle.fourier (j : ℤ) (θ -
          α)).re : ℂ)) := by
    ext α; simp [Complex.reCLM_apply]
  rw [hlhs, hc]
  split_ifs <;> simp

private lemma integral_im_mul_re_sub {j k : ℕ} (hk : 1 ≤ k) (θ : AddCircle (2 * Real.pi)) :
    ∫ α : AddCircle (2 * Real.pi),
        (AddCircle.fourier (k : ℤ) α).im * (AddCircle.fourier (j : ℤ) (θ -
            α)).re ∂AddCircle.haarAddCircle =
      if j = k then (1 / 2 : ℝ) * (AddCircle.fourier (k : ℤ) θ).im else 0 := by
  have hint : Integrable (fun α : AddCircle (2 * Real.pi) ↦
        AddCircle.fourier (k : ℤ) α * ((AddCircle.fourier (j : ℤ) (θ -
            α)).re : ℂ)) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hc := Complex.imCLM.integral_comp_comm hint
  rw [Complex.imCLM_apply, integral_fourier_mul_re_sub hk θ] at hc
  have hlhs : (fun α : AddCircle (2 * Real.pi) ↦
        (AddCircle.fourier (k : ℤ) α).im * (AddCircle.fourier (j : ℤ) (θ - α)).re) =
      fun α ↦ Complex.imCLM (AddCircle.fourier (k : ℤ) α * ((AddCircle.fourier (j : ℤ) (θ -
          α)).re : ℂ)) := by
    ext α; simp [Complex.imCLM_apply]
  rw [hlhs, hc]
  split_ifs <;> simp

private lemma integral_fourier_mul_poly_cos_eq_zero {n k : ℕ} (hkn : n < k) {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLE ℝ n) (θ : AddCircle (2 * Real.pi)) :
    ∫ α : AddCircle (2 * Real.pi),
        AddCircle.fourier (k : ℤ) α * ((q.eval (AddCircle.cosCircle (θ - α) : ℝ) : ℝ) : ℂ)
        ∂AddCircle.haarAddCircle = 0 := by
  have hunit : ∀ i ≤ n, IsUnit ((Polynomial.Chebyshev.chebyshevTSequence ℝ) i).leadingCoeff := by
    intro i _
    change IsUnit (Polynomial.Chebyshev.T ℝ i).leadingCoeff
    rw [Polynomial.Chebyshev.leadingCoeff_T]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hmem := hq
  rw [← Polynomial.Sequence.span_degreeLE (Polynomial.Chebyshev.chebyshevTSequence ℝ) hunit,
    show Set.Iic n = ↑(Finset.range (n + 1)) by ext i; simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  simp_rw [Polynomial.Chebyshev.chebyshevTSequence]
  have hfun : (fun α : AddCircle (2 * Real.pi) ↦
        AddCircle.fourier (k : ℤ) α *
          (((∑ j ∈ Finset.range (n + 1), c j • Polynomial.Chebyshev.T ℝ j).eval
            (AddCircle.cosCircle (θ - α) : ℝ) : ℝ) : ℂ)) =
      fun α ↦ ∑ j ∈ Finset.range (n + 1),
        (c j : ℂ) * (AddCircle.fourier (k : ℤ) α * ((AddCircle.fourier (j : ℤ) (θ -
            α)).re : ℂ)) := by
    ext α
    rw [Polynomial.eval_finsetSum, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul, AddCircle.eval_T_coe_cosCircle]
    push_cast; ring
  rw [hfun, integral_finsetSum _ fun j _ ↦
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [integral_const_mul, integral_fourier_mul_re_sub (by omega : 1 ≤ k) θ]
  simp [show j ≠ k by rw [Finset.mem_range] at hj; omega]

private lemma bermanOperator_re_fourier_of_pos
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)) (n : ℕ)
    (hRange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ n, L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (hFix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    {k : ℕ} (hk : 1 ≤ k) (θ : AddCircle (2 * Real.pi)) :
    bermanOperator L ⟨fun y ↦ (AddCircle.fourier (k : ℤ) y).re, by fun_prop⟩ θ =
      if k ≤ n then (1 / 2 : ℝ) * (AddCircle.fourier (k : ℤ) θ).re else 0 := by
  rw [bermanOperator_apply]
  simp_rw [evenPullback_re_fourier, L.map_smul, smul_apply, smul_eq_mul]
  by_cases hkn : k ≤ n
  · have hTk : Polynomial.Chebyshev.T ℝ k ∈ Polynomial.degreeLE ℝ n := by
      rw [Polynomial.mem_degreeLE, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
      exact Nat.cast_le.mpr hkn
    rw [hFix _ hTk]
    simp_rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      AddCircle.eval_T_coe_cosCircle, integral_re_mul_re_sub hk θ]
    simp [hkn]
  · obtain ⟨q, hq, hLq⟩ :=
      hRange ((Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    rw [hLq]
    simp only [hkn, ↓reduceIte]
    have hint : Integrable (fun α : AddCircle (2 * Real.pi) ↦
          AddCircle.fourier (k : ℤ) α * ((q.eval (AddCircle.cosCircle (θ - α) : ℝ) : ℝ) : ℂ))
        AddCircle.haarAddCircle :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    have hc := Complex.reCLM.integral_comp_comm hint
    rw [Complex.reCLM_apply, integral_fourier_mul_poly_cos_eq_zero (by omega) hq θ,
      Complex.zero_re] at hc
    simpa [Complex.reCLM_apply, Complex.mul_re, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply] using hc

private lemma bermanOperator_im_fourier_of_pos
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)) (n : ℕ)
    (hRange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ n, L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (hFix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    {k : ℕ} (hk : 1 ≤ k) (θ : AddCircle (2 * Real.pi)) :
    bermanOperator L ⟨fun y ↦ (AddCircle.fourier (k : ℤ) y).im, by fun_prop⟩ θ =
      if k ≤ n then (1 / 2 : ℝ) * (AddCircle.fourier (k : ℤ) θ).im else 0 := by
  rw [bermanOperator_apply]
  simp_rw [evenPullback_im_fourier, L.map_smul, smul_apply, smul_eq_mul]
  by_cases hkn : k ≤ n
  · have hTk : Polynomial.Chebyshev.T ℝ k ∈ Polynomial.degreeLE ℝ n := by
      rw [Polynomial.mem_degreeLE, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
      exact Nat.cast_le.mpr hkn
    rw [hFix _ hTk]
    simp_rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      AddCircle.eval_T_coe_cosCircle, integral_im_mul_re_sub hk θ]
    simp [hkn]
  · obtain ⟨q, hq, hLq⟩ :=
      hRange ((Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    rw [hLq]
    simp only [hkn, ↓reduceIte]
    have hint : Integrable (fun α : AddCircle (2 * Real.pi) ↦
          AddCircle.fourier (k : ℤ) α * ((q.eval (AddCircle.cosCircle (θ - α) : ℝ) : ℝ) : ℂ))
        AddCircle.haarAddCircle :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    have hc := Complex.imCLM.integral_comp_comm hint
    rw [Complex.imCLM_apply, integral_fourier_mul_poly_cos_eq_zero (by omega) hq θ,
      Complex.zero_im] at hc
    simpa [Complex.imCLM_apply, Complex.mul_im, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply] using hc

private lemma bermanOperator_one
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)) (n : ℕ)
    (hFix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (θ : AddCircle (2 * Real.pi)) :
    bermanOperator L 1 θ = 1 := by
  have h1mem : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ n := by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_one]
    exact Nat.cast_le.mpr (Nat.zero_le n)
  have hL1 : L 1 = 1 := by
    have hto : (1 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) = 1 :=
      (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1)).map_one
    simpa [hto] using hFix 1 h1mem
  simp [bermanOperator_apply, evenPullback_one, hL1]

private def partialMeanTarget (n : ℕ) (f : C(AddCircle (2 * Real.pi), ℝ))
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  (1 / 2 : ℝ) * (AddCircle.circlePartialSum n (fun x ↦ (f x : ℂ)) θ).re +
    (1 / 2 : ℝ) * ∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle

private lemma partialMeanTarget_add (n : ℕ) (f g : C(AddCircle (2 * Real.pi), ℝ))
    (θ : AddCircle (2 * Real.pi)) :
    partialMeanTarget n (f + g) θ = partialMeanTarget n f θ + partialMeanTarget n g θ := by
  have hf_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp f.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hg_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦ (g x : ℂ)) AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp g.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hfc : (fun x : AddCircle (2 * Real.pi) ↦ ((f + g) x : ℂ)) =
      (fun x ↦ (f x : ℂ)) + (fun x ↦ (g x : ℂ)) := by ext x; simp
  have hps : AddCircle.circlePartialSum n (fun x ↦ ((f + g) x : ℂ)) θ =
      AddCircle.circlePartialSum n (fun x ↦ (f x : ℂ)) θ +
        AddCircle.circlePartialSum n (fun x ↦ (g x : ℂ)) θ := by
    rw [AddCircle.circlePartialSum_apply, AddCircle.circlePartialSum_apply,
      AddCircle.circlePartialSum_apply, hfc, AddCircle.fourierCoeff_add hf_int hg_int]
    simp only [Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [partialMeanTarget, partialMeanTarget, partialMeanTarget, hps, Complex.add_re,
    show (fun x ↦ (f + g) x) = fun x ↦ f x + g x by rfl,
    integral_add (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  ring

private lemma partialMeanTarget_smul (n : ℕ) (c : ℝ) (f : C(AddCircle (2 * Real.pi), ℝ))
    (θ : AddCircle (2 * Real.pi)) :
    partialMeanTarget n (c • f) θ = c * partialMeanTarget n f θ := by
  have hfc : (fun x : AddCircle (2 * Real.pi) ↦ ((c • f) x : ℂ)) =
      (c : ℂ) • (fun x ↦ (f x : ℂ)) := by ext x; simp
  have hps : AddCircle.circlePartialSum n (fun x ↦ ((c • f) x : ℂ)) θ =
      (c : ℂ) * AddCircle.circlePartialSum n (fun x ↦ (f x : ℂ)) θ := by
    rw [AddCircle.circlePartialSum_apply, AddCircle.circlePartialSum_apply, hfc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddCircle.fourierCoeff_const_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  rw [partialMeanTarget, partialMeanTarget, hps, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero,
    show (fun x ↦ (c • f) x) = fun x ↦ c * f x by rfl, integral_const_mul]
  ring

private lemma circlePartialSum_fourier_eq (n : ℕ) (m : ℤ) (θ : AddCircle (2 * Real.pi)) :
    AddCircle.circlePartialSum n (AddCircle.fourier (T := 2 * Real.pi) m) θ =
      if m ∈ Finset.Icc (-(n : ℤ)) n then AddCircle.fourier m θ else 0 := by
  rw [AddCircle.circlePartialSum_apply]
  simp_rw [AddCircle.fourierCoeff_fourier, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hm
  · exact (Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm]) (fun h ↦ absurd hm h)).trans
      (by simp)
  · exact Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ m from fun h ↦ hm (h ▸ hk)]

private lemma partialMeanTarget_one (n : ℕ) (θ : AddCircle (2 * Real.pi)) :
    partialMeanTarget n 1 θ = 1 := by
  have h1 : (fun x : AddCircle (2 * Real.pi) ↦ ((1 : C(AddCircle (2 * Real.pi), ℝ)) x : ℂ)) =
      AddCircle.fourier 0 := by ext x; simp
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [partialMeanTarget, h1, circlePartialSum_fourier_eq]
  simp only [hmem, ↓reduceIte, AddCircle.fourier_zero, Complex.one_re, one_apply,
    integral_const, probReal_univ, one_smul]
  norm_num

private lemma circlePartialSum_linear_comb (n : ℕ) (a b : ℂ) (k : ℕ)
    (θ : AddCircle (2 * Real.pi)) :
    AddCircle.circlePartialSum n
        (fun x : AddCircle (2 * Real.pi) ↦
          a * AddCircle.fourier (k : ℤ) x + b * AddCircle.fourier (-(k : ℤ)) x) θ =
      (if k ≤ n then a * AddCircle.fourier (k : ℤ) θ +
          b * AddCircle.fourier (-(k : ℤ)) θ else 0) := by
  have hf1 : Integrable (AddCircle.fourier (T := 2 * Real.pi) (k : ℤ)) AddCircle.haarAddCircle :=
    (AddCircle.fourier _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf2 : Integrable (AddCircle.fourier (T := 2 * Real.pi) (-(k : ℤ))) AddCircle.haarAddCircle :=
    (AddCircle.fourier _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcoeff (m : ℤ) :
      AddCircle.fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦
          a * AddCircle.fourier (k : ℤ) x + b * AddCircle.fourier (-(k : ℤ)) x) m =
        a * AddCircle.fourierCoeff (AddCircle.fourier (T := 2 * Real.pi) (k : ℤ)) m +
          b * AddCircle.fourierCoeff (AddCircle.fourier (T := 2 * Real.pi) (-(k : ℤ))) m := by
    rw [show (fun x : AddCircle (2 * Real.pi) ↦
          a * AddCircle.fourier (k : ℤ) x + b * AddCircle.fourier (-(k : ℤ)) x) =
        (fun x ↦ a * AddCircle.fourier (T := 2 * Real.pi) (k : ℤ) x) +
          (fun x ↦ b * AddCircle.fourier (T := 2 * Real.pi) (-(k : ℤ)) x) by rfl,
      AddCircle.fourierCoeff_add (hf1.const_mul _) (hf2.const_mul _)]
    simp only [Pi.add_apply, AddCircle.fourierCoeff_const_mul (T := 2 * Real.pi)]
  rw [AddCircle.circlePartialSum_apply]
  simp_rw [hcoeff, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have hsum1 : ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        AddCircle.fourier m θ *
          (a * AddCircle.fourierCoeff (AddCircle.fourier (T := 2 * Real.pi) (k : ℤ)) m) =
      a * AddCircle.circlePartialSum n (AddCircle.fourier (T := 2 * Real.pi) (k : ℤ)) θ := by
    rw [AddCircle.circlePartialSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [smul_eq_mul]; ring
  have hsum2 : ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        AddCircle.fourier m θ *
          (b * AddCircle.fourierCoeff (AddCircle.fourier (T := 2 * Real.pi) (-(k : ℤ))) m) =
      b * AddCircle.circlePartialSum n
        (AddCircle.fourier (T := 2 * Real.pi) (-(k : ℤ))) θ := by
    rw [AddCircle.circlePartialSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [smul_eq_mul]; ring
  rw [hsum1, hsum2, circlePartialSum_fourier_eq, circlePartialSum_fourier_eq]
  by_cases hkn : k ≤ n
  · have h1 : (k : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2 : -(k : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp [hkn, h1, h2]
  · have h1 : (k : ℤ) ∉ Finset.Icc (-(n : ℤ)) n := by rw [Finset.mem_Icc]; omega
    have h2 : -(k : ℤ) ∉ Finset.Icc (-(n : ℤ)) n := by rw [Finset.mem_Icc]; omega
    simp [hkn, h1, h2]

private lemma partialMeanTarget_re_fourier_of_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (θ : AddCircle (2 * Real.pi)) :
    partialMeanTarget n ⟨fun y ↦ (AddCircle.fourier (k : ℤ) y).re, by fun_prop⟩ θ =
      if k ≤ n then (1 / 2 : ℝ) * (AddCircle.fourier (k : ℤ) θ).re else 0 := by
  have hdecomp : (fun x : AddCircle (2 * Real.pi) ↦ (((AddCircle.fourier (k : ℤ) x).re : ℝ) : ℂ)) =
      fun x ↦ (1 / 2 : ℂ) * AddCircle.fourier (k : ℤ) x +
          (1 / 2 : ℂ) * AddCircle.fourier (-(k : ℤ)) x := by
    ext x; rw [AddCircle.fourier_neg, ← mul_add, Complex.add_conj]; push_cast; ring
  rw [partialMeanTarget, ContinuousMap.coe_mk, hdecomp, circlePartialSum_linear_comb,
    integral_re_fourier_haar]
  simp only [show (k : ℤ) ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
  split_ifs
  · rw [AddCircle.fourier_neg, ← mul_add, Complex.add_conj]; simp
  · simp

private lemma partialMeanTarget_im_fourier_of_pos (n k : ℕ)
    (θ : AddCircle (2 * Real.pi)) :
    partialMeanTarget n ⟨fun y ↦ (AddCircle.fourier (k : ℤ) y).im, by fun_prop⟩ θ =
      if k ≤ n then (1 / 2 : ℝ) * (AddCircle.fourier (k : ℤ) θ).im else 0 := by
  have hdecomp : (fun x : AddCircle (2 * Real.pi) ↦ (((AddCircle.fourier (k : ℤ) x).im : ℝ) : ℂ)) =
      fun x ↦ (-(Complex.I / 2)) * AddCircle.fourier (k : ℤ) x +
        (Complex.I / 2) * AddCircle.fourier (-(k : ℤ)) x := by
    ext x
    let z := AddCircle.fourier (T := 2 * Real.pi) (k : ℤ) x
    have hsub := Complex.sub_conj z
    push_cast at hsub
    rw [AddCircle.fourier_neg]
    calc ((z.im : ℝ) : ℂ) = (2 * (z.im : ℂ) * Complex.I) / (2 * Complex.I) := by
          field_simp [Complex.I_ne_zero]
      _ = (z - starRingEnd ℂ z) / (2 * Complex.I) := by rw [hsub]
      _ = -(Complex.I / 2) * z + Complex.I / 2 * starRingEnd ℂ z := by
          field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [partialMeanTarget, ContinuousMap.coe_mk, hdecomp, circlePartialSum_linear_comb,
    integral_im_fourier_haar, mul_zero, add_zero]
  split_ifs
  · let z := AddCircle.fourier (T := 2 * Real.pi) (k : ℤ) θ
    have hsub := Complex.sub_conj z
    push_cast at hsub
    rw [AddCircle.fourier_neg]
    have hlin : -(Complex.I / 2) * z + Complex.I / 2 * starRingEnd ℂ z = ((z.im : ℝ) : ℂ) := by
      calc -(Complex.I / 2) * z + Complex.I / 2 * starRingEnd ℂ z
          = -(Complex.I / 2) * (z - starRingEnd ℂ z) := by ring
        _ = -(Complex.I / 2) * (2 * (z.im : ℂ) * Complex.I) := by rw [hsub]
        _ = (z.im : ℂ) := by
            have hI : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination -(z.im : ℂ) * hI
    rw [hlin, Complex.ofReal_re]
  · simp

private lemma berman_eq_partialMean_on_scaled_fourier
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)) (n : ℕ)
    (hRange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ n, L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (hFix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (c : ℂ) (k : ℤ) (θ : AddCircle (2 * Real.pi)) :
    let g : C(AddCircle (2 * Real.pi), ℝ) := ⟨fun x ↦ (c * AddCircle.fourier k x).re, by fun_prop⟩
    bermanOperator L g θ = partialMeanTarget n g θ := by
  intro g
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩ <;> rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hg : g = c.re • (1 : C(AddCircle (2 * Real.pi), ℝ)) := by ext x; simp [g]
    rw [hg, (bermanOperator L).map_smul, smul_apply, smul_eq_mul,
      partialMeanTarget_smul, bermanOperator_one L n hFix θ, partialMeanTarget_one]
  · let fR : C(AddCircle (2 * Real.pi), ℝ) :=
      ⟨fun y ↦ (AddCircle.fourier (m : ℤ) y).re, by fun_prop⟩
    let fI : C(AddCircle (2 * Real.pi), ℝ) :=
        ⟨fun y ↦ (AddCircle.fourier (m : ℤ) y).im, by fun_prop⟩
    have hg : g = c.re • fR + (-c.im) • fI := by
      ext x; simp [g, fR, fI, Complex.mul_re]; ring
    rw [hg, (bermanOperator L).map_add, (bermanOperator L).map_smul,
      (bermanOperator L).map_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, partialMeanTarget_add,
      partialMeanTarget_smul, partialMeanTarget_smul,
      bermanOperator_re_fourier_of_pos L n hRange hFix hm θ,
      bermanOperator_im_fourier_of_pos L n hRange hFix hm θ,
      partialMeanTarget_re_fourier_of_pos n hm θ, partialMeanTarget_im_fourier_of_pos n m θ]
  · have hg : g = c.re • (1 : C(AddCircle (2 * Real.pi), ℝ)) := by ext x; simp [g]
    rw [hg, (bermanOperator L).map_smul, smul_apply, smul_eq_mul,
      partialMeanTarget_smul, bermanOperator_one L n hFix θ, partialMeanTarget_one]
  · let fR : C(AddCircle (2 * Real.pi), ℝ) :=
      ⟨fun y ↦ (AddCircle.fourier (m : ℤ) y).re, by fun_prop⟩
    let fI : C(AddCircle (2 * Real.pi), ℝ) :=
        ⟨fun y ↦ (AddCircle.fourier (m : ℤ) y).im, by fun_prop⟩
    have hg : g = c.re • fR + c.im • fI := by
      ext x
      simp only [g, fR, fI, ContinuousMap.coe_mk, add_apply,
        smul_apply, smul_eq_mul]
      rw [AddCircle.fourier_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hg, (bermanOperator L).map_add, (bermanOperator L).map_smul,
      (bermanOperator L).map_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, partialMeanTarget_add,
      partialMeanTarget_smul, partialMeanTarget_smul,
      bermanOperator_re_fourier_of_pos L n hRange hFix hm θ,
      bermanOperator_im_fourier_of_pos L n hRange hFix hm θ,
      partialMeanTarget_re_fourier_of_pos n hm θ, partialMeanTarget_im_fourier_of_pos n m θ]

private lemma norm_partialMeanTarget_le (n : ℕ) (f : C(AddCircle (2 * Real.pi), ℝ))
    (θ : AddCircle (2 * Real.pi)) :
    |partialMeanTarget n f θ| ≤ ((n : ℝ) + 1) * ‖f‖ := by
  have hcoeff (k : ℤ) :
      ‖AddCircle.fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) k‖ ≤ ‖f‖ := by
    rw [AddCircle.fourierCoeff]
    calc ‖∫ t : AddCircle (2 * Real.pi),
            AddCircle.fourier (-k) t • (f t : ℂ) ∂AddCircle.haarAddCircle‖
        ≤ ∫ t : AddCircle (2 * Real.pi),
            ‖AddCircle.fourier (-k) t • (f t : ℂ)‖ ∂AddCircle.haarAddCircle :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : AddCircle (2 * Real.pi), ‖f‖ ∂AddCircle.haarAddCircle := by
          refine integral_mono (Continuous.integrable_of_hasCompactSupport
            (by fun_prop) (.of_compactSpace _)) (integrable_const _) fun t ↦ ?_
          rw [smul_eq_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul,
              Complex.norm_real]
          exact ContinuousMap.norm_coe_le_norm f t
      _ = ‖f‖ := by simp
  have hps : ‖AddCircle.circlePartialSum n
        (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) θ‖ ≤ (2 * (n : ℝ) + 1) * ‖f‖ := by
    rw [AddCircle.circlePartialSum_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ‖AddCircle.fourier k θ • AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) k‖ ≤
        ∑ _k ∈ Finset.Icc (-(n : ℤ)) n, ‖f‖ :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [smul_eq_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]; exact
            hcoeff k
    refine hterm.trans_eq ?_
    simp only [Finset.sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul,
      show ((n : ℤ) + 1 + n).toNat = 2 * n + 1 by omega]
    push_cast; ring
  have hint : |∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle| ≤ ‖f‖ := by
    change ‖∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle‖ ≤ ‖f‖
    calc ‖∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle‖
        ≤ ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ∂AddCircle.haarAddCircle :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : AddCircle (2 * Real.pi), ‖f‖ ∂AddCircle.haarAddCircle :=
          integral_mono (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).norm
            (integrable_const _) fun x ↦ ContinuousMap.norm_coe_le_norm f x
      _ = ‖f‖ := by simp
  have hps_re : |(AddCircle.circlePartialSum n
        (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) θ).re| ≤ (2 * (n : ℝ) + 1) * ‖f‖ :=
    (Complex.abs_re_le_norm _).trans hps
  rw [partialMeanTarget]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- **Berman's symmetrization identity**: for every continuous linear projection `L` onto
`Polynomial.degreeLE ℝ n` on `[-1, 1]` and every `f ∈ C(AddCircle (2 * Real.pi), ℝ)`,
`(bermanOperator L f) θ = 1 / 2 * (circlePartialSum n (fun x ↦ (f x : ℂ)) θ).re +
1 / 2 * ∫ x, f x ∂haarAddCircle`. -/
theorem bermanOperator_eq (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (n : ℕ)
    (hRange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ n, L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (hFix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (f : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    bermanOperator L f θ =
      (1 / 2 : ℝ) * (AddCircle.circlePartialSum n (fun x ↦ (f x : ℂ)) θ).re +
        (1 / 2 : ℝ) * ∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle := by
  change bermanOperator L f θ = partialMeanTarget n f θ
  let fc : C(AddCircle (2 * Real.pi), ℂ) := ⟨fun x ↦ (f x : ℂ), by fun_prop⟩
  let g : ℕ → C(AddCircle (2 * Real.pi), ℝ) := fun N ↦
    ⟨fun x ↦ (AddCircle.circleCesaroMean N fc x).re,
      Complex.continuous_re.comp (AddCircle.continuous_circleCesaroMean N fc)⟩
  have hg_tendsto : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (AddCircle.tendsto_norm_circleCesaroMeanContinuousMap_sub fc)
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
    rw [sub_apply, Real.norm_eq_abs,
      show g N x - f x = (AddCircle.circleCesaroMeanContinuousMap N fc x - fc x).re by
        simp [g, fc, AddCircle.coe_circleCesaroMeanContinuousMap]]
    exact (Complex.abs_re_le_norm _).trans
      (ContinuousMap.norm_coe_le_norm (AddCircle.circleCesaroMeanContinuousMap N fc - fc) x)
  have hg_eq : ∀ N : ℕ, bermanOperator L (g N) θ = partialMeanTarget n (g N) θ := fun N ↦ by
    let term : ℤ → C(AddCircle (2 * Real.pi), ℝ) := fun k ↦
      ⟨fun x ↦ (((1 - |(k : ℝ)| / N : ℝ) : ℂ) * AddCircle.fourierCoeff fc k * AddCircle.fourier k
          x).re,
        by fun_prop⟩
    have hgN : g N = ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, term k := by
      ext x
      simp only [g, ContinuousMap.coe_mk, AddCircle.circleCesaroMean_eq_sum, smul_eq_mul,
        Complex.re_sum, FunLike.coe_sum, Finset.sum_apply, term]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring
    rw [hgN, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hpart_sum : ∀ s : Finset ℤ,
        partialMeanTarget n (∑ k ∈ s, term k) θ = ∑ k ∈ s, partialMeanTarget n (term k) θ := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        rw [show (0 : C(AddCircle (2 * Real.pi), ℝ)) = (0 : ℝ) • 1 by simp,
          partialMeanTarget_smul, zero_mul]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, partialMeanTarget_add, ih]
    rw [hpart_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      berman_eq_partialMean_on_scaled_fourier L n hRange hFix _ k θ
  have hLHS : Tendsto (fun N ↦ bermanOperator L (g N) θ) atTop (𝓝 (bermanOperator L f θ)) :=
    ((ContinuousMap.evalCLM ℝ θ).comp (bermanOperator L)).continuous.tendsto f |>.comp hg_tendsto
  have hRHS :
      Tendsto (fun N ↦ partialMeanTarget n (g N) θ) atTop (𝓝 (partialMeanTarget n f θ)) := by
    rw [Metric.tendsto_atTop] at hg_tendsto ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hg_tendsto (ε / ((n : ℝ) + 1)) (div_pos hε (by positivity))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff : partialMeanTarget n (g N) θ - partialMeanTarget n f θ =
        partialMeanTarget n (g N - f) θ := by
      have h2 := partialMeanTarget_add n (g N - f) f θ
      rw [sub_add_cancel] at h2; linarith
    rw [hdiff]
    calc |partialMeanTarget n (g N - f) θ|
        ≤ ((n : ℝ) + 1) * ‖g N - f‖ := norm_partialMeanTarget_le n (g N - f) θ
      _ < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := by
          gcongr; simpa [dist_eq_norm] using hN₀ N hN
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact tendsto_nhds_unique hLHS (hRHS.congr fun N ↦ (hg_eq N).symm)

/-- **Uniform partial-sum bound** deduced from Berman's identity: if `L` is a continuous linear
polynomial projection onto `Polynomial.degreeLE ℝ n` on `[-1, 1]`, then for every
`f ∈ C(AddCircle (2 * Real.pi), ℝ)` and `θ ∈ AddCircle (2 * Real.pi)`,
`|(circlePartialSum n (fun x ↦ (f x : ℂ)) θ).re| ≤ (2 * ‖L‖ + 1) * ‖f‖`. -/
theorem abs_re_circlePartialSum_le
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)) (n : ℕ)
    (hRange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ n, L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (hFix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (f : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    |(AddCircle.circlePartialSum n (fun x ↦ (f x : ℂ)) θ).re| ≤ (2 * ‖L‖ + 1) * ‖f‖ := by
  have hB := bermanOperator_eq L n hRange hFix f θ
  have hS : (AddCircle.circlePartialSum n (fun x ↦ (f x : ℂ)) θ).re =
      2 * bermanOperator L f θ - ∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle := by
    linarith
  have hB_le0 : |bermanOperator L f θ| ≤ ‖bermanOperator L f‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (bermanOperator L f) θ
  have hB_le : |bermanOperator L f θ| ≤ ‖L‖ * ‖f‖ :=
    hB_le0.trans (norm_bermanOperator_apply_le L f)
  have hint_le : |∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle| ≤ ‖f‖ := by
    change ‖∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle‖ ≤ ‖f‖
    calc ‖∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle‖
        ≤ ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ∂AddCircle.haarAddCircle :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : AddCircle (2 * Real.pi), ‖f‖ ∂AddCircle.haarAddCircle :=
          integral_mono (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).norm
            (integrable_const _) fun x ↦ ContinuousMap.norm_coe_le_norm f x
      _ = ‖f‖ := by simp
  rw [hS]
  calc |2 * bermanOperator L f θ -
          ∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle|
      ≤ |2 * bermanOperator L f θ| +
          |∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle| := abs_sub _ _
    _ = 2 * |bermanOperator L f θ| +
          |∫ x : AddCircle (2 * Real.pi), f x ∂AddCircle.haarAddCircle| := by
        rw [abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (‖L‖ * ‖f‖) + ‖f‖ := add_le_add (mul_le_mul_of_nonneg_left hB_le two_pos.le) hint_le
    _ = (2 * ‖L‖ + 1) * ‖f‖ := by ring

end Berman

/-! ### 3. The Kharshiladze–Lozinski Lower Bound on `[-1, 1]` and `[a, b]` -/

section KharshiladzeLozinski

private lemma sq_div_sqrt_add_sq_ge {u ε : ℝ} (hε : 0 < ε) :
    |u| - ε ≤ u ^ 2 / Real.sqrt (u ^ 2 + ε ^ 2) := by
  have hden_pos : 0 < Real.sqrt (u ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : |u| ≤ Real.sqrt (u ^ 2 + ε ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq_eq_abs u]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have h2 : ε ≤ Real.sqrt (u ^ 2 + ε ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
  have h3 : ε ^ 2 / Real.sqrt (u ^ 2 + ε ^ 2) ≤ ε := by
    rw [div_le_iff₀ hden_pos]; nlinarith
  have hid : u ^ 2 / Real.sqrt (u ^ 2 + ε ^ 2) =
      Real.sqrt (u ^ 2 + ε ^ 2) - ε ^ 2 / Real.sqrt (u ^ 2 + ε ^ 2) := by
    have hsq : Real.sqrt (u ^ 2 + ε ^ 2) * Real.sqrt (u ^ 2 + ε ^ 2) = u ^ 2 + ε ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    field_simp [hden_pos.ne']; linarith
  linarith

/-- **Kharshiladze–Lozinski lower bound on `[-1, 1]`** ($\log(n + 1)$ form): every continuous
linear projection `L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)` onto
`Polynomial.degreeLE ℝ n` satisfies `2 / Real.pi ^ 2 * Real.log ((n : ℝ) + 1) - 1 / 2 ≤ ‖L‖`. -/
theorem kharshiladze_lozinski_Icc_neg_one_one_add_one (n : ℕ)
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hRange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ n, L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (hFix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) :
    2 / Real.pi ^ 2 * Real.log ((n : ℝ) + 1) - 1 / 2 ≤ ‖L‖ := by
  have hdir_le : ∫ θ : AddCircle (2 * Real.pi),
        |(AddCircle.circleDirichletKernel (T := 2 * Real.pi) n θ).re| ∂AddCircle.haarAddCircle ≤
      2 * ‖L‖ + 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let fε : C(AddCircle (2 * Real.pi), ℝ) :=
      { toFun := fun x ↦
          (AddCircle.circleDirichletKernel (T := 2 * Real.pi) n (-x)).re /
            Real.sqrt ((AddCircle.circleDirichletKernel (T := 2 * Real.pi) n (-x)).re ^ 2 + ε ^ 2)
        continuous_toFun := by
          refine Continuous.div ?_ (Real.continuous_sqrt.comp (by fun_prop))
            fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
          exact Complex.continuous_re.comp
            ((AddCircle.continuous_circleDirichletKernel n).comp continuous_neg) }
    have hfε_norm : ‖fε‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
      rw [Real.norm_eq_abs]
      set u : ℝ := (AddCircle.circleDirichletKernel (T := 2 * Real.pi) n (-x)).re
      have hden_pos : 0 < Real.sqrt (u ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hle : |u| ≤ Real.sqrt (u ^ 2 + ε ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq_eq_abs u]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      change |u / Real.sqrt (u ^ 2 + ε ^ 2)| ≤ 1
      rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
      exact hle
    have hps_bd : |(AddCircle.circlePartialSum n (fun x ↦ (fε x : ℂ)) 0).re| ≤ 2 * ‖L‖ + 1 :=
      (abs_re_circlePartialSum_le L n hRange hFix fε 0).trans
        (mul_le_of_le_one_right (by linarith [norm_nonneg L]) hfε_norm)
    have hfc_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦ (fε x : ℂ))
        AddCircle.haarAddCircle :=
      (Complex.continuous_ofReal.comp fε.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hconv : AddCircle.circlePartialSum n (fun x ↦ (fε x : ℂ)) 0 =
        ∫ y : AddCircle (2 * Real.pi),
          AddCircle.circleDirichletKernel (T := 2 * Real.pi) n y * (fε (-y) : ℂ)
          ∂AddCircle.haarAddCircle := by
      rw [AddCircle.circlePartialSum_eq_circleConv n hfc_int 0, AddCircle.circleConv_apply]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [zero_sub, smul_eq_mul]
    have hre_conv : (AddCircle.circlePartialSum n (fun x ↦ (fε x : ℂ)) 0).re =
        ∫ y : AddCircle (2 * Real.pi),
          (AddCircle.circleDirichletKernel (T := 2 * Real.pi) n y).re ^ 2 /
            Real.sqrt ((AddCircle.circleDirichletKernel (T := 2 * Real.pi) n y).re ^ 2 + ε ^ 2)
          ∂AddCircle.haarAddCircle := by
      rw [hconv]
      have hint_prod : Integrable (fun y : AddCircle (2 * Real.pi) ↦
            AddCircle.circleDirichletKernel (T := 2 * Real.pi) n y * (fε (-y) : ℂ))
          AddCircle.haarAddCircle :=
        Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
      have hc := Complex.reCLM.integral_comp_comm hint_prod
      rw [Complex.reCLM_apply] at hc
      rw [← hc]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, fε, ContinuousMap.coe_mk, neg_neg]
      ring
    have hdir_int : Integrable (fun y : AddCircle (2 * Real.pi) ↦
          |(AddCircle.circleDirichletKernel (T := 2 * Real.pi) n y).re|)
        AddCircle.haarAddCircle :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    have hsq_int : Integrable (fun y : AddCircle (2 * Real.pi) ↦
          (AddCircle.circleDirichletKernel (T := 2 * Real.pi) n y).re ^ 2 /
            Real.sqrt ((AddCircle.circleDirichletKernel (T := 2 * Real.pi) n y).re ^ 2 + ε ^ 2))
        AddCircle.haarAddCircle :=
      Continuous.integrable_of_hasCompactSupport
        (Continuous.div (by fun_prop) (Real.continuous_sqrt.comp (by fun_prop))
          fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
        (.of_compactSpace _)
    have hconst : ∫ _ : AddCircle (2 * Real.pi), ε ∂AddCircle.haarAddCircle = ε := by simp
    have hint_mono :
        (∫ y : AddCircle (2 * Real.pi),
          |(AddCircle.circleDirichletKernel (T := 2 * Real.pi) n y).re| ∂AddCircle.haarAddCircle) -
          ε ≤
        (AddCircle.circlePartialSum n (fun x ↦ (fε x : ℂ)) 0).re := by
      rw [hre_conv]
      conv_lhs => rw [← hconst]
      rw [← integral_sub hdir_int (integrable_const ε)]
      exact integral_mono (hdir_int.sub (integrable_const ε)) hsq_int fun y ↦
        sq_div_sqrt_add_sq_ge hε
    linarith [(le_abs_self _).trans hps_bd]
  have hlog := AddCircle.integral_abs_re_circleDirichletKernel_ge_log_add_one n
  have h42 : 4 / Real.pi ^ 2 * Real.log ((n : ℝ) + 1) =
      2 * (2 / Real.pi ^ 2 * Real.log ((n : ℝ) + 1)) := by ring
  linarith

/-- **Kharshiladze–Lozinski lower bound on `[-1, 1]`** ($\log n$ form): every continuous linear
projection `L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)` onto
`Polynomial.degreeLE ℝ n` satisfies `2 / Real.pi ^ 2 * Real.log n - 1 / 2 ≤ ‖L‖`. -/
theorem kharshiladze_lozinski_Icc_neg_one_one (n : ℕ)
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hRange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ n, L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (hFix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) :
    2 / Real.pi ^ 2 * Real.log (n : ℝ) - 1 / 2 ≤ ‖L‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.log_zero, mul_zero, zero_sub]
    linarith [norm_nonneg L]
  · have hle : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (Nat.cast_pos.mpr hn) (by linarith)
    have hmul : 2 / Real.pi ^ 2 * Real.log (n : ℝ) ≤
        2 / Real.pi ^ 2 * Real.log ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith [kharshiladze_lozinski_Icc_neg_one_one_add_one n L hRange hFix]

private lemma mem_degreeLE_comp_affine {p : ℝ[X]} {n : ℕ} (hp : p ∈ Polynomial.degreeLE ℝ n)
    (a b : ℝ) :
    p.comp (Polynomial.C a + Polynomial.C b * Polynomial.X) ∈ Polynomial.degreeLE ℝ n := by
  rw [Polynomial.mem_degreeLE] at hp ⊢
  refine Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_)
  have hdeg_lin : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  exact Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul (Polynomial.natDegree_le_of_degree_le hp) hdeg_lin).trans_eq (mul_one n))

/-- **Kharshiladze–Lozinski lower bound on `[a, b]`** ($\log(n + 1)$ form): for `a < b`, every
continuous linear projection `L : C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ)` onto
`Polynomial.degreeLE ℝ n` satisfies `2 / Real.pi ^ 2 * Real.log ((n : ℝ) + 1) - 1 / 2 ≤ ‖L‖`. -/
theorem kharshiladze_lozinski_Icc_add_one {a b : ℝ} (hab : a < b) (n : ℕ)
    (L : C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ))
    (hRange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ n, L f = p.toContinuousMapOn (Set.Icc a b))
    (hFix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L (p.toContinuousMapOn (Set.Icc a b)) = p.toContinuousMapOn (Set.Icc a b)) :
    2 / Real.pi ^ 2 * Real.log ((n : ℝ) + 1) - 1 / 2 ≤ ‖L‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let τ₁ : C(Set.Icc (-1 : ℝ) 1, Set.Icc a b) :=
    { toFun := fun x ↦ ⟨((a + b) + (b - a) * x.val) / 2,
        ⟨by nlinarith [x.property.1, x.property.2], by nlinarith [x.property.1, x.property.2]⟩⟩
      continuous_toFun := by fun_prop }
  let τ₂ : C(Set.Icc a b, Set.Icc (-1 : ℝ) 1) :=
    { toFun := fun t ↦ ⟨(2 * t.val - (a + b)) / (b - a),
        ⟨by rw [le_div_iff₀ hba]; linarith [t.property.1, t.property.2],
         by rw [div_le_one hba]; linarith [t.property.1, t.property.2]⟩⟩
      continuous_toFun := by fun_prop }
  let Φ : C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ g.comp τ₁
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun g ↦ by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦
          ContinuousMap.norm_coe_le_norm g (τ₁ x)
  let Ψ : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f.comp τ₂
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t ↦
          ContinuousMap.norm_coe_le_norm f (τ₂ t)
  let L' : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) := (Φ.comp L).comp Ψ
  have hΦ_norm : ‖Φ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hΨ_norm : ‖Ψ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hL'_norm : ‖L'‖ ≤ ‖L‖ := by
    calc ‖L'‖ ≤ ‖Φ.comp L‖ * ‖Ψ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖Φ‖ * ‖L‖) * ‖Ψ‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖L‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hΦ_norm (norm_nonneg L)) hΨ_norm
            (norm_nonneg _) (by positivity)
      _ = ‖L‖ := by ring
  have hL'_range : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ n,
      L' f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    intro f
    obtain ⟨q, hq, hLq⟩ := hRange (Ψ f)
    refine ⟨q.comp (Polynomial.C ((a + b) / 2) + Polynomial.C ((b - a) / 2) * Polynomial.X),
      mem_degreeLE_comp_affine hq _ _, ?_⟩
    apply ContinuousMap.ext
    intro x
    change L (Ψ f) (τ₁ x) = _
    rw [hLq]
    simp only [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, τ₁, ContinuousMap.coe_mk]
    congr 1; ring
  have hL'_fix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L' (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
        p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    intro p hp
    let r : ℝ[X] :=
      p.comp (Polynomial.C (-(a + b) / (b - a)) + Polynomial.C (2 / (b - a)) * Polynomial.X)
    have hr : r ∈ Polynomial.degreeLE ℝ n := mem_degreeLE_comp_affine hp _ _
    have hΨp :
        Ψ (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = r.toContinuousMapOn (Set.Icc a b) := by
      apply ContinuousMap.ext
      intro t
      change p.eval (τ₂ t).val = r.eval t.val
      simp only [r, τ₂, ContinuousMap.coe_mk, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      congr 1; field_simp [hba.ne']; ring
    apply ContinuousMap.ext
    intro x
    change L (Ψ (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) (τ₁ x) =
      (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) x
    rw [hΨp, hFix r hr]
    simp only [r, τ₁, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      ContinuousMap.coe_mk, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    congr 1; field_simp [hba.ne']; ring
  exact (kharshiladze_lozinski_Icc_neg_one_one_add_one n L' hL'_range hL'_fix).trans hL'_norm

/-- **Kharshiladze–Lozinski lower bound on `[a, b]`**: for `a < b`, every continuous linear
projection `L : C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ)` onto `Polynomial.degreeLE ℝ n`
satisfies `2 / Real.pi ^ 2 * Real.log n - 1 / 2 ≤ ‖L‖`. -/
theorem kharshiladze_lozinski_Icc {a b : ℝ} (hab : a < b) (n : ℕ)
    (L : C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ))
    (hRange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ n, L f = p.toContinuousMapOn (Set.Icc a b))
    (hFix : ∀ p ∈ Polynomial.degreeLE ℝ n,
      L (p.toContinuousMapOn (Set.Icc a b)) = p.toContinuousMapOn (Set.Icc a b)) :
    2 / Real.pi ^ 2 * Real.log (n : ℝ) - 1 / 2 ≤ ‖L‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.log_zero, mul_zero, zero_sub]
    linarith [norm_nonneg L]
  · have hle : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (Nat.cast_pos.mpr hn) (by linarith)
    have hmul : 2 / Real.pi ^ 2 * Real.log (n : ℝ) ≤
        2 / Real.pi ^ 2 * Real.log ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith [kharshiladze_lozinski_Icc_add_one hab n L hRange hFix]

end KharshiladzeLozinski

/-! ### 4. Non-Vacuity and Essentialness Witnesses -/

section Witnesses

/-- Constant-midpoint degree-`0` projection `f ↦ (x ↦ f 0)` on `C(Set.Icc (-1 : ℝ) 1, ℝ)`. -/
def constMidpointProjector : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  (ContinuousMap.evalCLM ℝ ⟨0, by norm_num⟩).smulRight (ContinuousMap.const (Set.Icc (-1 : ℝ) 1) 1)

/-- Definitional formula for `Approximation.constMidpointProjector`. -/
theorem constMidpointProjector_def :
    constMidpointProjector =
      (ContinuousMap.evalCLM ℝ ⟨0, by norm_num⟩).smulRight
        (ContinuousMap.const (Set.Icc (-1 : ℝ) 1) 1) := rfl

/-- Pointwise evaluation formula for `Approximation.constMidpointProjector`. -/
@[simp, grind =]
theorem constMidpointProjector_apply (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (x : Set.Icc (-1 : ℝ) 1) :
    constMidpointProjector f x = f ⟨0, by norm_num⟩ := by
  simp [constMidpointProjector]

/-- **Non-vacuity witness at `n = 0`**: `Approximation.constMidpointProjector` maps into
`Polynomial.degreeLE ℝ 0`, fixes every polynomial in `Polynomial.degreeLE ℝ 0`, has norm `1`,
and strictly exceeds the Kharshiladze–Lozinski lower bound `-1 / 2`. -/
theorem constMidpointProjector_witness :
    (∀ f, ∃ p ∈ Polynomial.degreeLE ℝ 0,
        constMidpointProjector f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ∧
      (∀ p ∈ Polynomial.degreeLE ℝ 0,
        constMidpointProjector (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
          p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ∧
      ‖constMidpointProjector‖ = 1 ∧
      2 / Real.pi ^ 2 * Real.log ((0 : ℕ) + 1 : ℝ) - 1 / 2 < ‖constMidpointProjector‖ := by
  have hrange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ 0,
      constMidpointProjector f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := fun f ↦
    ⟨Polynomial.C (f ⟨0, by norm_num⟩), Polynomial.mem_degreeLE.mpr Polynomial.degree_C_le,
      by ext x; simp⟩
  have hfix : ∀ p ∈ Polynomial.degreeLE ℝ 0,
      constMidpointProjector (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
        p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    intro p hp
    have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hp)
    rw [hpC]
    apply ContinuousMap.ext
    intro x
    simp
  have hnorm : ‖constMidpointProjector‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
      rw [constMidpointProjector_apply, Real.norm_eq_abs]
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨0, by norm_num⟩
    · have h1 : ‖(1 : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ = 1 := by
        refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp) ?_
        simpa [Real.norm_eq_abs] using
          ContinuousMap.norm_coe_le_norm (1 : C(Set.Icc (-1 : ℝ) 1, ℝ)) ⟨0, by norm_num⟩
      have hL1 : ‖constMidpointProjector (1 : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ = 1 := by
        rw [show constMidpointProjector (1 : C(Set.Icc (-1 : ℝ) 1, ℝ)) = 1 by ext x; simp, h1]
      calc (1 : ℝ) = ‖constMidpointProjector (1 : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ := hL1.symm
        _ ≤ ‖constMidpointProjector‖ * ‖(1 : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ :=
            constMidpointProjector.le_opNorm _
        _ = ‖constMidpointProjector‖ := by rw [h1, mul_one]
  refine ⟨hrange, hfix, hnorm, ?_⟩
  rw [hnorm]; norm_num

/-- **Essentialness of the projection hypothesis**: the zero operator
`0 : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)` maps every function into
`Polynomial.degreeLE ℝ 15`, fails to fix `Polynomial.degreeLE ℝ 15`, and violates the
Kharshiladze–Lozinski lower bound at `n = 15`: `‖0‖ = 0 < 2 / Real.pi ^ 2 * Real.log 15 - 1 / 2`. -/
theorem zero_operator_non_projection_witness :
    let Z : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) := 0
    (∀ f, ∃ p ∈ Polynomial.degreeLE ℝ 15, Z f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ∧
      ¬ (∀ p ∈ Polynomial.degreeLE ℝ 15,
          Z (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
            p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ∧
      ‖Z‖ < 2 / Real.pi ^ 2 * Real.log ((15 : ℕ) : ℝ) - 1 / 2 := by
  intro Z
  have hrange : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ 15,
      Z f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := fun _ ↦
    ⟨0, Submodule.zero_mem _, by apply ContinuousMap.ext; intro x; simp [Z]⟩
  have hnfix : ¬ (∀ p ∈ Polynomial.degreeLE ℝ 15,
      Z (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
        p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
    intro hfix
    have h1mem : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 15 := by
      rw [Polynomial.mem_degreeLE, Polynomial.degree_one]
      exact Nat.cast_le.mpr (Nat.zero_le 15)
    have h01 := congrArg (fun g : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ g ⟨0, by norm_num⟩) (hfix 1 h1mem)
    simp [Z] at h01
  have hexp5 : Real.exp 5 < (15 : ℝ) ^ 2 := by
    have he1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hlog15 : (5 / 2 : ℝ) < Real.log (15 : ℝ) := by
    have hlog_lt : (5 : ℝ) < Real.log ((15 : ℝ) ^ 2) := by
      rw [← Real.log_exp 5]
      exact Real.log_lt_log (Real.exp_pos 5) hexp5
    rw [Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    linarith
  have hpi2 : Real.pi ^ 2 < 10 := by
    have hpi_pos := Real.pi_pos
    have hpi_lt := Real.pi_lt_d2
    nlinarith
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hbound : 0 < 2 / Real.pi ^ 2 * Real.log ((15 : ℕ) : ℝ) - 1 / 2 := by
    have h1 : (1 / 5 : ℝ) < 2 / Real.pi ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num) hpi2_pos]; linarith
    have h3 : (1 / 5 : ℝ) * (5 / 2 : ℝ) < (2 / Real.pi ^ 2) * Real.log ((15 : ℕ) : ℝ) :=
      mul_lt_mul' h1.le hlog15 (by norm_num) (by positivity)
    norm_num at h3 ⊢
    linarith
  refine ⟨hrange, hnfix, ?_⟩
  simpa [Z] using hbound

end Witnesses

end Approximation

end
