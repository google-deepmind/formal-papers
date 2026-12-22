module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.LFunctions.DirichletMeanValue
import PaperLib.NumberTheory.LFunctions.DirichletSquareApprox
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Fixed-Modulus Fourth Moment of Dirichlet $L$-Functions

This module establishes the unconditional fixed-modulus fourth-moment upper bound on the critical
line $\mathrm{Re}(s) = 1 / 2$ for Dirichlet $L$-functions:
\[
  \sum_{\chi \bmod q} \int_{-T}^T \bigl\|L(1/2 + i t, \chi)\bigr\|^4 \, \mathrm{d}t
  \le C(\varepsilon) \, (q T)^{1 + \varepsilon}
\]
for every $\varepsilon > 0$, modulus $q \ge 1$, and height $T \ge 1$, first over primitive
characters modulo $q$ and then over all characters modulo $q$ by conductor decomposition and
deleted Euler-factor comparison.

## Main declarations

* `DirichletCharacter.exists_sum_primitive_integral_norm_LFunction_fourth_le`: fixed-modulus
  fourth-moment estimate over primitive Dirichlet characters modulo $q \ge 1$.
* `DirichletCharacter.exists_sum_integral_norm_LFunction_fourth_le`: fixed-modulus fourth-moment
  estimate over all Dirichlet characters modulo $q \ge 1$.

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology Interval

namespace DirichletCharacter

private lemma criticalLine_ne_one (t : ℝ) :
    (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp at hre

private lemma continuous_norm_LFunction_critical_pow_four {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ ↦ ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) :=
  ((continuous_norm.comp (continuous_iff_continuousAt.mpr fun t ↦
    (differentiableAt_LFunction χ _ (Or.inl (criticalLine_ne_one t))).continuousAt.comp
      (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I) (by fun_prop))).pow 4)

private lemma integrable_prod_exp_neg_abs_mul_divisorDirichletPoly {q : ℕ}
    (ψ : DirichletCharacter ℂ q) (M : ℕ) (σ T a b : ℝ) (hT : 0 ≤ T) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-|p.2|) *
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      ((volume.restrict (Set.uIoc (-T) T)).prod volume) := by
  set B_dp : ℝ := ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) * max 1 ((n : ℝ) ^ (-σ))
  have hB_nn : 0 ≤ B_dp := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hlin : Continuous (fun p : ℝ × ℝ ↦
      (σ : ℂ) + ((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I) :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd))).mul continuous_const)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-|p.2|) *
      ‖divisorDirichletPoly ψ M
        ((σ : ℂ) + ((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I)‖ ^ 2) :=
    (Real.continuous_exp.comp (continuous_abs.comp continuous_snd).neg).mul
      (((continuous_divisorDirichletPoly ψ M).comp hlin).norm.pow 2)
  have hmeas1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.uIoc (-T) T)) := by
    rw [Set.uIoc_of_le (by linarith : -T ≤ T)]
    exact integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (B_dp ^ 2 * Real.exp (-|p.2|)))
      ((volume.restrict (Set.uIoc (-T) T)).prod volume) :=
    hmeas1.mul_prod (Real.integrable_exp_neg_abs.const_mul (B_dp ^ 2))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  have hbd : ‖divisorDirichletPoly ψ M
      ((σ : ℂ) + ((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I)‖ ≤ B_dp :=
    norm_divisorDirichletPoly_le_const ψ M (a := σ) (by simp)
  rw [Real.norm_of_nonneg (by positivity), one_mul, mul_comm (B_dp ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (Real.exp_pos _).le

private lemma intervalIntegrable_integral_exp_neg_abs_divisorDirichletPoly {q : ℕ}
    (ψ : DirichletCharacter ℂ q) (M : ℕ) (σ T a b : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ ↦ ∫ v : ℝ, Real.exp (-|v|) *
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((a * t + b * v : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      volume (-T) T := by
  have hint :=
    (integrable_prod_exp_neg_abs_mul_divisorDirichletPoly ψ M σ T a b hT).integral_prod_left
  rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at hint
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -T ≤ T)).mpr hint

private lemma integrable_exp_neg_abs_mul_integral_divisorDirichletPoly_sq {q : ℕ}
    (ψ : DirichletCharacter ℂ q) (M : ℕ) (σ T : ℝ) (hT : 1 ≤ T) :
    Integrable (fun v : ℝ ↦ Real.exp (-|v|) *
      ∫ u in (-(T + |v|))..(T + |v|),
        ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) volume := by
  have hcont_u : Continuous (fun u : ℝ ↦
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) :=
    ((continuous_divisorDirichletPoly ψ M).comp (by fun_prop)).norm.pow 2
  set B_dp : ℝ := ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) * max 1 ((n : ℝ) ^ (-σ))
  have hB_nn : 0 ≤ B_dp := Finset.sum_nonneg fun _ _ ↦ by positivity
  let G : ℝ → ℝ := fun x ↦
    ∫ u in (0 : ℝ)..x, ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b ↦ hcont_u.intervalIntegrable a b) 0
  have hcont_rhs : Continuous (fun v : ℝ ↦ Real.exp (-|v|) *
      ∫ u in (-(T + |v|))..(T + |v|),
        ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) := by
    have heq : (fun v : ℝ ↦ Real.exp (-|v|) *
        ∫ u in (-(T + |v|))..(T + |v|),
          ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) =
        fun v : ℝ ↦ Real.exp (-|v|) * (G (T + |v|) - G (-(T + |v|))) := by
      ext v
      congr 1
      exact (intervalIntegral.integral_interval_sub_left
        (hcont_u.intervalIntegrable 0 (T + |v|))
        (hcont_u.intervalIntegrable 0 (-(T + |v|)))).symm
    rw [heq]
    exact (Real.continuous_exp.comp continuous_abs.neg).mul
      ((hG_cont.comp (continuous_const.add continuous_abs)).sub
        (hG_cont.comp (continuous_const.add continuous_abs).neg))
  have hdom : Integrable (fun v : ℝ ↦
      (2 * T * B_dp ^ 2) * Real.exp (-|v|) + (2 * B_dp ^ 2) * (|v| * Real.exp (-|v|))) volume :=
    (Real.integrable_exp_neg_abs.const_mul _).add
      (Real.integrable_abs_mul_exp_neg_abs.const_mul _)
  refine hdom.mono' hcont_rhs.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  have hle_int : (∫ u in (-(T + |v|))..(T + |v|),
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) ≤
      2 * (T + |v|) * B_dp ^ 2 := by
    have h1 : (∫ u in (-(T + |v|))..(T + |v|),
        ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) ≤
        ∫ _u in (-(T + |v|))..(T + |v|), B_dp ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith [abs_nonneg v] : -(T + |v|) ≤ T + |v|)
        (hcont_u.intervalIntegrable _ _) intervalIntegrable_const fun u _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_divisorDirichletPoly_le_const ψ M (a := σ) (by simp)) 2
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hnn_int : 0 ≤ ∫ u in (-(T + |v|))..(T + |v|),
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [abs_nonneg v]) fun _ _ ↦ by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn_int)]
  calc Real.exp (-|v|) * ∫ u in (-(T + |v|))..(T + |v|),
        ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
      ≤ Real.exp (-|v|) * (2 * (T + |v|) * B_dp ^ 2) :=
        mul_le_mul_of_nonneg_left hle_int (Real.exp_pos _).le
    _ = (2 * T * B_dp ^ 2) * Real.exp (-|v|) + (2 * B_dp ^ 2) * (|v| * Real.exp (-|v|)) := by
        ring

private lemma intervalIntegral_divisorDirichletPoly_sq_bound_plus {q : ℕ}
    (ψ : DirichletCharacter ℂ q) (M : ℕ) (σ T : ℝ) (hT : 1 ≤ T) :
    (∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      ∫ v : ℝ, Real.exp (-|v|) *
        ∫ u in (-(T + |v|))..(T + |v|),
          ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
  have hprod := integrable_prod_exp_neg_abs_mul_divisorDirichletPoly ψ M σ T 1 1 (by linarith)
  have hprod' : Integrable (Function.uncurry fun t v : ℝ ↦ Real.exp (-|v|) *
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      ((volume.restrict (Set.uIoc (-T) T)).prod volume) := by
    simpa only [Function.uncurry_def, one_mul] using hprod
  have hswap := MeasureTheory.intervalIntegral_integral_swap (a := -T) (b := T) (μ := volume)
    (f := fun t v : ℝ ↦ Real.exp (-|v|) *
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) hprod'
  rw [hswap]
  have hint_lhs : Integrable (fun v : ℝ ↦ ∫ t in (-T)..T, Real.exp (-|v|) *
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) volume :=
    hprod'.integral_prod_right.congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
        Set.uIoc_of_le (by linarith : -T ≤ T)]
      rfl)
  have hint_rhs := integrable_exp_neg_abs_mul_integral_divisorDirichletPoly_sq ψ M σ T hT
  have hcont_u : Continuous (fun u : ℝ ↦
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) :=
    ((continuous_divisorDirichletPoly ψ M).comp (by fun_prop)).norm.pow 2
  refine MeasureTheory.integral_mono hint_lhs hint_rhs fun v ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [intervalIntegral.integral_comp_add_right v
    (f := fun u : ℝ ↦ ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2)]
  exact intervalIntegral.integral_mono_interval (by linarith [neg_le_abs v]) (by linarith)
    (by linarith [le_abs_self v]) (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (hcont_u.intervalIntegrable _ _)

private lemma intervalIntegral_divisorDirichletPoly_sq_bound_minus {q : ℕ}
    (ψ : DirichletCharacter ℂ q) (M : ℕ) (σ T : ℝ) (hT : 1 ≤ T) :
    (∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      ∫ v : ℝ, Real.exp (-|v|) *
        ∫ u in (-(T + |v|))..(T + |v|),
          ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
  have hprod := integrable_prod_exp_neg_abs_mul_divisorDirichletPoly ψ M σ T (-1) (-1) (by linarith)
  have hprod' : Integrable (Function.uncurry fun t v : ℝ ↦ Real.exp (-|v|) *
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      ((volume.restrict (Set.uIoc (-T) T)).prod volume) := by
    refine hprod.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry_def]
    congr 3; ring
  have hswap := MeasureTheory.intervalIntegral_integral_swap (a := -T) (b := T) (μ := volume)
    (f := fun t v : ℝ ↦ Real.exp (-|v|) *
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2) hprod'
  rw [hswap]
  have hint_lhs : Integrable (fun v : ℝ ↦ ∫ t in (-T)..T, Real.exp (-|v|) *
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2) volume :=
    hprod'.integral_prod_right.congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
        Set.uIoc_of_le (by linarith : -T ≤ T)]
      rfl)
  have hint_rhs := integrable_exp_neg_abs_mul_integral_divisorDirichletPoly_sq ψ M σ T hT
  have hcont_u : Continuous (fun u : ℝ ↦
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) :=
    ((continuous_divisorDirichletPoly ψ M).comp (by fun_prop)).norm.pow 2
  refine MeasureTheory.integral_mono hint_lhs hint_rhs fun v ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hsub : (∫ t in (-T)..T,
      ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      ∫ t in (-T)..T,
        ‖divisorDirichletPoly ψ M ((σ : ℂ) + ((((-v) - t : ℝ) : ℂ) * Complex.I))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 3; ring
  rw [hsub, intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ ↦ ‖divisorDirichletPoly ψ M ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) (-v)]
  exact intervalIntegral.integral_mono_interval
    (by linarith [le_abs_self v, neg_le_abs v]) (by linarith)
    (by linarith [le_abs_self v, neg_le_abs v])
    (Filter.Eventually.of_forall fun _ ↦ by positivity) (hcont_u.intervalIntegrable _ _)

private lemma exists_isPrimitive_changeLevel_eq {q q₀ : ℕ}
    (hq₀ : q₀ ∣ q) {χ : DirichletCharacter ℂ q} (h : χ.conductor = q₀) :
    ∃ ψ : DirichletCharacter ℂ q₀, ψ.IsPrimitive ∧ changeLevel hq₀ ψ = χ := by
  subst h
  exact ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩

/-- **Fixed-modulus fourth-moment bound for primitive Dirichlet $L$-functions**: for every
$\varepsilon > 0$, there exists a constant $C > 0$ depending only on $\varepsilon$ such that for
every modulus $q \ge 1$ and height $T \ge 1$,
$\sum_{\chi \bmod q}^{\ast} \int_{-T}^T \|L(1/2 + i t, \chi)\|^4\,dt \le C (q T)^{1 + \varepsilon}$.
-/
theorem exists_sum_primitive_integral_norm_LFunction_fourth_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      [DecidablePred (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive)] (T : ℝ), 1 ≤ T →
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 ≤
          C * ((q : ℝ) * T) ^ (1 + ε) := by
  set η : ℝ := ε / 2
  have hη : 0 < η := by positivity
  obtain ⟨C₀, hC₀, hfourth⟩ := exists_norm_LFunction_fourth_le_integral_divisorDirichletPoly hη
  set C_log : ℝ := (16 / ε) ^ 8 * (10 : ℝ) ^ (ε / 2)
  have hC_log_pos : 0 < C_log := by positivity
  set C_sum : ℝ := 2 + 8 * Real.pi ^ 2 * (2 + η) ^ 4 * (1 + (5 : ℝ) ^ (1 + η))
  have hC_sum_pos : 0 < C_sum := by positivity
  refine ⟨C₀ * C_log * C_sum, by positivity, fun q _ _ T hT ↦ ?_⟩
  set X : ℝ := (q : ℝ) * (T + 4)
  set M : ℕ := ⌊X ^ (1 + η)⌋₊
  set δ : ℝ := (Real.log (2 * X))⁻¹
  have hq_ge1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqT_ge1 : (1 : ℝ) ≤ (q : ℝ) * T := by nlinarith
  have hX_ge5 : 5 ≤ X := by dsimp [X]; nlinarith
  have hX_le : X ≤ 5 * ((q : ℝ) * T) := by dsimp [X]; nlinarith
  have h2X_le : 2 * X ≤ 10 * ((q : ℝ) * T) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (2 * X) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hXpow_ge5 : 5 ≤ X ^ (1 + η) :=
    (Real.rpow_one 5).symm.le.trans
      ((Real.rpow_le_rpow (by norm_num) hX_ge5 zero_le_one).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
  have hM_ge1 : 1 ≤ M := by
    have : 5 ≤ M := Nat.le_floor hXpow_ge5
    omega
  have hM_le : (M : ℝ) ≤ 5 ^ (1 + η) * ((q : ℝ) * T) ^ (1 + η) := by
    calc (M : ℝ) ≤ X ^ (1 + η) := Nat.floor_le (by positivity)
      _ ≤ (5 * ((q : ℝ) * T)) ^ (1 + η) :=
          Real.rpow_le_rpow (by positivity) hX_le (by positivity)
      _ = 5 ^ (1 + η) * ((q : ℝ) * T) ^ (1 + η) :=
          Real.mul_rpow (by norm_num) (by positivity)
  have hlogM_le : Real.log (M : ℝ) + 1 ≤ (2 + η) * Real.log (2 * X) := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_ge1
    have hM_2X : (M : ℝ) ≤ (2 * X) ^ (1 + η) :=
      (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
    have h1 : Real.log (M : ℝ) ≤ Real.log ((2 * X) ^ (1 + η)) := Real.log_le_log hM_pos hM_2X
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  have hlogM4 : (Real.log (M : ℝ) + 1) ^ 4 ≤ (2 + η) ^ 4 * (Real.log (2 * X)) ^ 4 := by
    have h1 : 0 ≤ Real.log (M : ℝ) + 1 := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_ge1)
      linarith
    exact (pow_le_pow_left₀ h1 hlogM_le 4).trans_eq (by rw [mul_pow])
  set prim : Finset (DirichletCharacter ℂ q) :=
    Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive)
  have hpt_int : ∀ χ ∈ prim,
      (∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) ≤
        C₀ * (Real.log (2 * X)) ^ 4 *
          ((2 * T) +
            (∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
              ‖divisorDirichletPoly χ M
                (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
            (∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
              ‖divisorDirichletPoly χ⁻¹ M
                (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2)) := by
    intro χ hχ_mem
    have hχ : χ.IsPrimitive := (Finset.mem_filter.mp hχ_mem).2
    have hiL : IntervalIntegrable
        (fun t : ℝ ↦ ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) volume (-T) T :=
      (continuous_norm_LFunction_critical_pow_four χ).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ ∫ v : ℝ, Real.exp (-|v|) *
        ‖divisorDirichletPoly χ M
          (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) volume (-T) T := by
      simpa only [one_mul] using
        intervalIntegrable_integral_exp_neg_abs_divisorDirichletPoly χ M (1 / 2 + δ) T 1 1
          (by linarith)
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ ∫ v : ℝ, Real.exp (-|v|) *
        ‖divisorDirichletPoly χ⁻¹ M
          (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2) volume (-T) T := by
      have heq : (fun t : ℝ ↦ ∫ v : ℝ, Real.exp (-|v|) *
          ‖divisorDirichletPoly χ⁻¹ M
            (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
          fun t : ℝ ↦ ∫ v : ℝ, Real.exp (-|v|) *
            ‖divisorDirichletPoly χ⁻¹ M
              (((1 / 2 + δ : ℝ) : ℂ) + ((-1 * t + -1 * v : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
        ext t
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
        dsimp only
        rw [show -(t + v) = -1 * t + -1 * v by ring]
      rw [heq]
      exact intervalIntegrable_integral_exp_neg_abs_divisorDirichletPoly
        χ⁻¹ M (1 / 2 + δ) T (-1) (-1) (by linarith)
    have hi_one : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-T) T :=
      intervalIntegrable_const
    have hi_rhs : IntervalIntegrable (fun t : ℝ ↦ C₀ * (Real.log (2 * X)) ^ 4 *
        (1 +
          (∫ v : ℝ, Real.exp (-|v|) *
            ‖divisorDirichletPoly χ M
              (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
          (∫ v : ℝ, Real.exp (-|v|) *
            ‖divisorDirichletPoly χ⁻¹ M
              (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2)))
        volume (-T) T :=
      ((hi_one.add hi1).add hi2).const_mul _
    have hmono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hiL hi_rhs
      fun t ht ↦ hfourth χ hχ hT (abs_le.mpr ht)
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi_one.add hi1) hi2,
      intervalIntegral.integral_add hi_one hi1, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, show T - -T = 2 * T by ring]
  have hsum_prim :
      (∑ χ ∈ prim, ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) ≤
        C₀ * (Real.log (2 * X)) ^ 4 *
          ((prim.card : ℝ) * (2 * T) +
            (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
              ‖divisorDirichletPoly χ M
                (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
            (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
              ‖divisorDirichletPoly χ⁻¹ M
                (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2)) := by
    have hsub1 : (∑ χ ∈ prim, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
        ‖divisorDirichletPoly χ M
          (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
          ‖divisorDirichletPoly χ M
            (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ integral_nonneg fun _ ↦
          by positivity
    have hsub2 : (∑ χ ∈ prim, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
        ‖divisorDirichletPoly χ⁻¹ M
          (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
          ‖divisorDirichletPoly χ⁻¹ M
            (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ integral_nonneg fun _ ↦
          by positivity
    calc (∑ χ ∈ prim, ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4)
        ≤ ∑ χ ∈ prim, C₀ * (Real.log (2 * X)) ^ 4 * ((2 * T) +
            (∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
              ‖divisorDirichletPoly χ M
                (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
            (∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
              ‖divisorDirichletPoly χ⁻¹ M
                (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2)) :=
          Finset.sum_le_sum hpt_int
      _ = C₀ * (Real.log (2 * X)) ^ 4 * ((prim.card : ℝ) * (2 * T) +
            (∑ χ ∈ prim, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
              ‖divisorDirichletPoly χ M
                (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
            (∑ χ ∈ prim, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
              ‖divisorDirichletPoly χ⁻¹ M
                (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2)) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by gcongr
  have hprim_card : (prim.card : ℝ) * (2 * T) ≤ 2 * ((q : ℝ) * T) := by
    have hcard : prim.card ≤ q := by
      calc prim.card ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card :=
            Finset.card_filter_le _ _
        _ = Fintype.card (DirichletCharacter ℂ q) := Finset.card_univ
        _ = Nat.card (DirichletCharacter ℂ q) := (Nat.card_eq_fintype_card).symm
        _ = q.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
        _ ≤ q := Nat.totient_le q
    have hcard_r : (prim.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard
    nlinarith
  have hfull_bound :
      (∑ ψ : DirichletCharacter ℂ q, ∫ v : ℝ, Real.exp (-|v|) *
        ∫ u in (-(T + |v|))..(T + |v|),
          ‖divisorDirichletPoly ψ M
            (((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) ≤
        4 * Real.pi ^ 2 * (2 + η) ^ 4 * (1 + 5 ^ (1 + η)) *
          (Real.log (2 * X)) ^ 4 * ((q : ℝ) * T) ^ (1 + η) := by
    have hint_all : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        Integrable (fun v : ℝ ↦ Real.exp (-|v|) *
          ∫ u in (-(T + |v|))..(T + |v|),
            ‖divisorDirichletPoly ψ M
              (((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) volume :=
      fun ψ _ ↦ integrable_exp_neg_abs_mul_integral_divisorDirichletPoly_sq ψ M (1 / 2 + δ) T hT
    rw [← MeasureTheory.integral_finsetSum _ hint_all]
    have hpt_v : ∀ v : ℝ,
        (∑ ψ : DirichletCharacter ℂ q, Real.exp (-|v|) *
          ∫ u in (-(T + |v|))..(T + |v|),
            ‖divisorDirichletPoly ψ M
              (((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) ≤
          (Real.pi ^ 2 * (2 + η) ^ 4 * (Real.log (2 * X)) ^ 4) *
            (((q : ℝ) * T + M) * Real.exp (-|v|) + (q : ℝ) * (|v| * Real.exp (-|v|))) := by
      intro v
      rw [← Finset.mul_sum]
      have hmv := sum_integral_norm_divisor_dirichletPoly_sq_le (q := q)
        (T := T + |v|) (M := M) (S := Finset.Icc 1 M) (1 / 2 + δ)
        (by linarith [abs_nonneg v]) Finset.Subset.rfl
      have hrew : (∑ ψ : DirichletCharacter ℂ q, ∫ u in (-(T + |v|))..(T + |v|),
          ‖divisorDirichletPoly ψ M (((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) =
          ∑ ψ : DirichletCharacter ℂ q, ∫ u in (-(T + |v|))..(T + |v|),
            ‖∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) : ℂ) * ψ n *
              (n : ℂ) ^ (-(((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ψ _ ↦ intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [divisorDirichletPoly_def]
      rw [hrew]
      have hdiv_sum : (∑ n ∈ Finset.Icc 1 M,
            (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (2 * (1 / 2 + δ))) ≤
          (2 + η) ^ 4 * (Real.log (2 * X)) ^ 4 := by
        calc (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (2 * (1 / 2 + δ)))
            ≤ ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
              have hnpow : (n : ℝ) ≤ (n : ℝ) ^ (2 * (1 / 2 + δ)) := by
                have h_exp : (1 : ℝ) ≤ 2 * (1 / 2 + δ) := by linarith
                simpa only [Real.rpow_one] using
                  Real.rpow_le_rpow_of_exponent_le hn1_r h_exp
              exact div_le_div_of_nonneg_left (sq_nonneg _) (by exact_mod_cast hn1) hnpow
          _ ≤ (Real.log (M : ℝ) + 1) ^ (2 ^ 2) :=
              Nat.sum_Icc_card_divisors_pow_div_le hM_ge1 2
          _ ≤ (2 + η) ^ 4 * (Real.log (2 * X)) ^ 4 := hlogM4
      calc Real.exp (-|v|) * ∑ ψ : DirichletCharacter ℂ q, ∫ u in (-(T + |v|))..(T + |v|),
            ‖∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) : ℂ) * ψ n *
              (n : ℂ) ^ (-(((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2
          ≤ Real.exp (-|v|) * (Real.pi ^ 2 * ((q : ℝ) * (T + |v|) + M) *
              ((2 + η) ^ 4 * (Real.log (2 * X)) ^ 4)) := by
            refine mul_le_mul_of_nonneg_left (hmv.trans ?_) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hdiv_sum (by positivity)
        _ = (Real.pi ^ 2 * (2 + η) ^ 4 * (Real.log (2 * X)) ^ 4) *
              (((q : ℝ) * T + M) * Real.exp (-|v|) + (q : ℝ) * (|v| * Real.exp (-|v|))) := by
            ring
    have hint_sum_lhs : Integrable (fun v : ℝ ↦ ∑ ψ : DirichletCharacter ℂ q, Real.exp (-|v|) *
        ∫ u in (-(T + |v|))..(T + |v|),
          ‖divisorDirichletPoly ψ M
            (((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) volume :=
      MeasureTheory.integrable_finsetSum _ hint_all
    have hint_dom_rhs : Integrable (fun v : ℝ ↦
        (Real.pi ^ 2 * (2 + η) ^ 4 * (Real.log (2 * X)) ^ 4) *
          (((q : ℝ) * T + M) * Real.exp (-|v|) +
            (q : ℝ) * (|v| * Real.exp (-|v|)))) volume :=
      ((Real.integrable_exp_neg_abs.const_mul _).add
        (Real.integrable_abs_mul_exp_neg_abs.const_mul _)).const_mul _
    have hmon := MeasureTheory.integral_mono hint_sum_lhs hint_dom_rhs hpt_v
    have hval_rhs : (∫ v : ℝ,
        (Real.pi ^ 2 * (2 + η) ^ 4 * (Real.log (2 * X)) ^ 4) *
          (((q : ℝ) * T + M) * Real.exp (-|v|) + (q : ℝ) * (|v| * Real.exp (-|v|)))) ≤
        4 * Real.pi ^ 2 * (2 + η) ^ 4 * (1 + 5 ^ (1 + η)) *
          (Real.log (2 * X)) ^ 4 * ((q : ℝ) * T) ^ (1 + η) := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (Real.integrable_exp_neg_abs.const_mul _)
          (Real.integrable_abs_mul_exp_neg_abs.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have h1 : ((q : ℝ) * T + M) * (∫ v : ℝ, Real.exp (-|v|)) +
          (q : ℝ) * (∫ v : ℝ, |v| * Real.exp (-|v|)) ≤ 4 * ((q : ℝ) * T + M) := by
        have hqT_le_sum : (q : ℝ) ≤ (q : ℝ) * T + M := by nlinarith
        nlinarith [Real.integral_exp_neg_abs_le, Real.integral_abs_mul_exp_neg_abs_le]
      have h2 : (q : ℝ) * T + M ≤ (1 + 5 ^ (1 + η)) * ((q : ℝ) * T) ^ (1 + η) := by
        have hqT_rpow : (q : ℝ) * T ≤ ((q : ℝ) * T) ^ (1 + η) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (x := (q : ℝ) * T) (y := 1) (z := 1 + η)
              hqT_ge1 (by linarith)
        linarith
      calc (Real.pi ^ 2 * (2 + η) ^ 4 * (Real.log (2 * X)) ^ 4) *
            (((q : ℝ) * T + M) * (∫ v : ℝ, Real.exp (-|v|)) +
              (q : ℝ) * (∫ v : ℝ, |v| * Real.exp (-|v|)))
          ≤ (Real.pi ^ 2 * (2 + η) ^ 4 * (Real.log (2 * X)) ^ 4) * (4 * ((q : ℝ) * T + M)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (Real.pi ^ 2 * (2 + η) ^ 4 * (Real.log (2 * X)) ^ 4) *
              (4 * ((1 + 5 ^ (1 + η)) * ((q : ℝ) * T) ^ (1 + η))) := by
            gcongr
        _ = 4 * Real.pi ^ 2 * (2 + η) ^ 4 * (1 + 5 ^ (1 + η)) *
              (Real.log (2 * X)) ^ 4 * ((q : ℝ) * T) ^ (1 + η) := by ring
    exact hmon.trans hval_rhs
  have hsum1 : (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
      ‖divisorDirichletPoly χ M
        (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      4 * Real.pi ^ 2 * (2 + η) ^ 4 * (1 + 5 ^ (1 + η)) *
        (Real.log (2 * X)) ^ 4 * ((q : ℝ) * T) ^ (1 + η) :=
    (Finset.sum_le_sum fun χ _ ↦
      intervalIntegral_divisorDirichletPoly_sq_bound_plus χ M (1 / 2 + δ) T hT).trans hfull_bound
  have hsum2 : (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
      ‖divisorDirichletPoly χ⁻¹ M
        (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      4 * Real.pi ^ 2 * (2 + η) ^ 4 * (1 + 5 ^ (1 + η)) *
        (Real.log (2 * X)) ^ 4 * ((q : ℝ) * T) ^ (1 + η) := by
    have hbij : (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
        ‖divisorDirichletPoly χ⁻¹ M
          (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
        ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
          ‖divisorDirichletPoly χ M
            (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
      Finset.sum_bijective (·⁻¹) inv_involutive.bijective (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    rw [hbij]
    exact (Finset.sum_le_sum fun χ _ ↦
      intervalIntegral_divisorDirichletPoly_sq_bound_minus χ M (1 / 2 + δ) T hT).trans hfull_bound
  have hlog8_bound : (Real.log (2 * X)) ^ 8 ≤ C_log * ((q : ℝ) * T) ^ (ε / 2) := by
    have hlog_le : Real.log (2 * X) ≤ (16 / ε) * (10 * ((q : ℝ) * T)) ^ (ε / 16) := by
      have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * X) (by positivity : 0 < ε / 16)
      refine h.trans ?_
      rw [div_eq_mul_inv, show (ε / 16)⁻¹ = 16 / ε by ring, mul_comm]
      gcongr
    have hlog_nn : 0 ≤ Real.log (2 * X) := by linarith
    calc (Real.log (2 * X)) ^ 8
        ≤ ((16 / ε) * (10 * ((q : ℝ) * T)) ^ (ε / 16)) ^ 8 := pow_le_pow_left₀ hlog_nn hlog_le 8
      _ = (16 / ε) ^ 8 * ((10 * ((q : ℝ) * T)) ^ (ε / 16)) ^ (8 : ℕ) := by rw [mul_pow]
      _ = (16 / ε) ^ 8 * (10 * ((q : ℝ) * T)) ^ (ε / 2) := by
          rw [← Real.rpow_natCast ((10 * ((q : ℝ) * T)) ^ (ε / 16)) 8,
            ← Real.rpow_mul (by positivity)]
          congr 2; ring
      _ = C_log * ((q : ℝ) * T) ^ (ε / 2) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          dsimp [C_log]; ring
  have hqT_rpow : (q : ℝ) * T ≤ ((q : ℝ) * T) ^ (1 + η) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (x := (q : ℝ) * T) (y := 1) (z := 1 + η)
        hqT_ge1 (by linarith)
  have hlog4_le : (Real.log (2 * X)) ^ 4 ≤ (Real.log (2 * X)) ^ 8 :=
    pow_le_pow_right₀ hlog_ge1 (by omega)
  have h2_le_2log : 2 * ((q : ℝ) * T) ≤
      2 * (Real.log (2 * X)) ^ 4 * ((q : ℝ) * T) ^ (1 + η) := by
    have hlog4_ge1 : 1 ≤ (Real.log (2 * X)) ^ 4 := one_le_pow₀ hlog_ge1
    have hpow_nn : 0 ≤ ((q : ℝ) * T) ^ (1 + η) := Real.rpow_nonneg (by positivity) _
    calc 2 * ((q : ℝ) * T) ≤ 2 * ((q : ℝ) * T) ^ (1 + η) := by linarith
      _ ≤ 2 * (Real.log (2 * X)) ^ 4 * ((q : ℝ) * T) ^ (1 + η) := by nlinarith
  refine hsum_prim.trans ?_
  calc C₀ * (Real.log (2 * X)) ^ 4 *
        ((prim.card : ℝ) * (2 * T) +
          (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
            ‖divisorDirichletPoly χ M
              (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
          (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
            ‖divisorDirichletPoly χ⁻¹ M
              (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2))
      ≤ C₀ * (Real.log (2 * X)) ^ 4 *
          (C_sum * (Real.log (2 * X)) ^ 4 * ((q : ℝ) * T) ^ (1 + η)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_add : (prim.card : ℝ) * (2 * T) +
            (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
              ‖divisorDirichletPoly χ M
                (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
            (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ∫ v : ℝ, Real.exp (-|v|) *
              ‖divisorDirichletPoly χ⁻¹ M
                (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
            2 * (Real.log (2 * X)) ^ 4 * ((q : ℝ) * T) ^ (1 + η) +
              2 * (4 * Real.pi ^ 2 * (2 + η) ^ 4 * (1 + 5 ^ (1 + η)) *
                (Real.log (2 * X)) ^ 4 * ((q : ℝ) * T) ^ (1 + η)) := by
          have := hprim_card.trans h2_le_2log
          linarith
        refine hsum_add.trans_eq ?_
        dsimp [C_sum]; ring
    _ = C₀ * C_sum * (Real.log (2 * X)) ^ 8 * ((q : ℝ) * T) ^ (1 + η) := by ring
    _ ≤ C₀ * C_sum * (C_log * ((q : ℝ) * T) ^ (ε / 2)) * ((q : ℝ) * T) ^ (1 + η) := by
        gcongr
    _ = C₀ * C_log * C_sum * (((q : ℝ) * T) ^ (1 + η) * ((q : ℝ) * T) ^ (ε / 2)) := by ring
    _ = C₀ * C_log * C_sum * ((q : ℝ) * T) ^ (1 + ε) := by
        rw [← Real.rpow_add (by linarith)]; congr 2; dsimp [η]; ring

/-- **Fixed-modulus fourth-moment bound for all Dirichlet $L$-functions**: for every
$\varepsilon > 0$, there exists a constant $C > 0$ depending only on $\varepsilon$ such that for
every modulus $q \ge 1$ and height $T \ge 1$,
$\sum_{\chi \bmod q} \int_{-T}^T \|L(1/2 + i t, \chi)\|^4\,dt \le C (q T)^{1 + \varepsilon}$. -/
theorem exists_sum_integral_norm_LFunction_fourth_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      ∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 ≤
          C * ((q : ℝ) * T) ^ (1 + ε) := by
  classical
  obtain ⟨C_prim, hC_prim, hprim⟩ :=
    exists_sum_primitive_integral_norm_LFunction_fourth_le (ε := ε / 4) (by positivity)
  obtain ⟨A, hA, hchg⟩ :=
    exists_norm_LFunction_changeLevel_le_rpow (δ := 1 / 2) (ε := ε / 16)
      (by norm_num) (by positivity)
  set C_div : ℝ := Nat.divisorRpowBoundConst (ε / 4)
  have hC_div : 0 < C_div := Nat.divisorRpowBoundConst_pos (by positivity)
  refine ⟨C_div * A ^ 4 * C_prim, by positivity, fun q _ T hT ↦ ?_⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_ge1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq_pos
  have hqT_ge1 : (1 : ℝ) ≤ (q : ℝ) * T := by nlinarith
  have hfiber : (∑ χ : DirichletCharacter ℂ q,
      ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) =
      ∑ q₀ ∈ q.divisors, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ ↦ χ.conductor = q₀),
        ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun χ _ ↦ Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩) _
  rw [hfiber]
  have hq₀_bound : ∀ q₀ ∈ q.divisors,
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor = q₀),
        ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) ≤
        A ^ 4 * (q : ℝ) ^ (ε / 4) * C_prim * ((q : ℝ) * T) ^ (1 + ε / 4) := by
    intro q₀ hq₀
    have hq₀_dvd : q₀ ∣ q := Nat.dvd_of_mem_divisors hq₀
    have hq₀_ne : q₀ ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) hq₀_dvd
    have : NeZero q₀ := ⟨hq₀_ne⟩
    set S₀ : Finset (DirichletCharacter ℂ q₀) :=
      Finset.univ.filter (fun ψ : DirichletCharacter ℂ q₀ ↦ ψ.IsPrimitive)
    set T₀ : Finset (DirichletCharacter ℂ q) :=
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.conductor = q₀)
    have hT₀_sub : T₀ ⊆ S₀.image (changeLevel hq₀_dvd) := fun χ hχ ↦ by
      obtain ⟨ψ, hψ_prim, hψ_eq⟩ :=
        exists_isPrimitive_changeLevel_eq hq₀_dvd (Finset.mem_filter.mp hχ).2
      exact Finset.mem_image.mpr ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ_prim⟩, hψ_eq⟩
    have hstep1 : (∑ χ ∈ T₀, ∫ t in (-T)..T,
        ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) ≤
        ∑ ψ ∈ S₀, ∫ t in (-T)..T,
          ‖(changeLevel hq₀_dvd ψ).LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hT₀_sub fun χ _ _ ↦
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity).trans_eq ?_
      exact Finset.sum_image fun _ _ _ _ h ↦ changeLevel_injective hq₀_dvd h
    have hstep2 : (∑ ψ ∈ S₀, ∫ t in (-T)..T,
        ‖(changeLevel hq₀_dvd ψ).LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) ≤
        A ^ 4 * (q : ℝ) ^ (ε / 4) *
          ∑ ψ ∈ S₀, ∫ t in (-T)..T, ‖ψ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ψ _ ↦ ?_
      have hi1 : IntervalIntegrable (fun t : ℝ ↦
          ‖(changeLevel hq₀_dvd ψ).LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4)
          volume (-T) T :=
        (continuous_norm_LFunction_critical_pow_four
          (changeLevel hq₀_dvd ψ)).intervalIntegrable (-T) T
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ A ^ 4 * (q : ℝ) ^ (ε / 4) *
          ‖ψ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) volume (-T) T :=
        ((continuous_norm_LFunction_critical_pow_four ψ).intervalIntegrable (-T) T).const_mul
          (A ^ 4 * (q : ℝ) ^ (ε / 4))
      have hpt : ∀ t ∈ Set.Icc (-T) T,
          ‖(changeLevel hq₀_dvd ψ).LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 ≤
            A ^ 4 * (q : ℝ) ^ (ε / 4) *
              ‖ψ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := fun t _ ↦ by
        have hb := (hchg q₀ q ψ hq₀_dvd ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp)
          (Or.inr (criticalLine_ne_one t))).1
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hb 4
        refine hpow.trans_eq ?_
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (ε / 16)) 4,
          ← Real.rpow_mul (by positivity)]
        congr 2; ring
      exact (intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hi1 hi2 hpt).trans_eq
        (intervalIntegral.integral_const_mul _ _)
    have hq₀_le : (q₀ : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq_pos hq₀_dvd
    have hprim_q₀ := hprim q₀ T hT
    have hq₀T_le : ((q₀ : ℝ) * T) ^ (1 + ε / 4) ≤ ((q : ℝ) * T) ^ (1 + ε / 4) :=
      Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
    have hpref_nn : 0 ≤ A ^ 4 * (q : ℝ) ^ (ε / 4) * C_prim := by positivity
    calc (∑ χ ∈ T₀, ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4)
        ≤ A ^ 4 * (q : ℝ) ^ (ε / 4) *
            ∑ ψ ∈ S₀, ∫ t in (-T)..T, ‖ψ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 :=
          hstep1.trans hstep2
      _ ≤ A ^ 4 * (q : ℝ) ^ (ε / 4) * (C_prim * ((q₀ : ℝ) * T) ^ (1 + ε / 4)) :=
          mul_le_mul_of_nonneg_left hprim_q₀ (by positivity)
      _ ≤ A ^ 4 * (q : ℝ) ^ (ε / 4) * C_prim * ((q : ℝ) * T) ^ (1 + ε / 4) := by
          nlinarith
  calc (∑ q₀ ∈ q.divisors, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ ↦ χ.conductor = q₀),
          ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4)
      ≤ ∑ _q₀ ∈ q.divisors, (A ^ 4 * (q : ℝ) ^ (ε / 4) * C_prim * ((q : ℝ) * T) ^ (1 + ε / 4)) :=
        Finset.sum_le_sum hq₀_bound
    _ = (q.divisors.card : ℝ) *
          (A ^ 4 * (q : ℝ) ^ (ε / 4) * C_prim * ((q : ℝ) * T) ^ (1 + ε / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_div * (q : ℝ) ^ (ε / 4)) *
          (A ^ 4 * (q : ℝ) ^ (ε / 4) * C_prim * ((q : ℝ) * T) ^ (1 + ε / 4)) := by
        gcongr
        exact Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by positivity) q
    _ ≤ (C_div * ((q : ℝ) * T) ^ (ε / 4)) *
          (A ^ 4 * ((q : ℝ) * T) ^ (ε / 4) * C_prim * ((q : ℝ) * T) ^ (1 + ε / 4)) := by
        have hq_le_qT : (q : ℝ) ≤ (q : ℝ) * T := le_mul_of_one_le_right (by positivity) hT
        have hpow_le : (q : ℝ) ^ (ε / 4) ≤ ((q : ℝ) * T) ^ (ε / 4) :=
          Real.rpow_le_rpow (by positivity) hq_le_qT (by positivity)
        gcongr
    _ = C_div * A ^ 4 * C_prim *
          (((q : ℝ) * T) ^ (ε / 4) * ((q : ℝ) * T) ^ (ε / 4) * ((q : ℝ) * T) ^ (1 + ε / 4)) := by
        ring
    _ = C_div * A ^ 4 * C_prim * ((q : ℝ) * T) ^ (1 + 3 * ε / 4) := by
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
        congr 2; ring
    _ ≤ C_div * A ^ 4 * C_prim * ((q : ℝ) * T) ^ (1 + ε) := by
        gcongr
        linarith

end DirichletCharacter
