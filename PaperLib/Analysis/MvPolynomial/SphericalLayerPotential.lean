module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.MvPolynomial.FunkHecke
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-!
# Concentric Spherical Layer Potentials and Modal $2 \times 2$ Block Operators on $L_0^2(S^2)$

On $S^2 \subset \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) with surface measure `volume.toSphere`:
1. Exact Legendre radial integrals on $[-1, 1]$ (`|r| < 1`) and the $r \to 1^-$ singular limit.
2. Dimensionless layer-potential kernels (`sphereDoubleLayerKernel`, `concentricInnerOuterKernel`,
   `concentricOuterInnerKernel`), bounded $L^2(S^2)$ operators (`TauCeti.integralOperatorLp`), and
   their exact spherical-harmonic eigenvalues.
3. The mean-zero subspace `sphereMeanZeroLp`, pure-degree `HilbertBasis`, modal multiplier
   `modalMeanZeroOp`, restricted operators, and `modalBlockContinuousLinearEquiv` with exact modal
   inverse action, operator-norm bound, and concrete witness.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

namespace MvPolynomial

/-! ### Section 1: Legendre generating function and radial kernel integrals on $[-1, 1]$ -/

section LegendreRadialIntegrals

private lemma radialDenom_pos {r t : ℝ} (hr : |r| < 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < 1 - 2 * r * t + r ^ 2 := by
  have h : r * t ≤ |r| := (le_abs_self _).trans <| by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) (abs_le.mpr ht)
  nlinarith [sq_abs r, sq_nonneg (1 - |r|)]

private lemma shiftedRadial_pos {r u : ℝ} (hr : |r| < 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (1 - r) ^ 2 + 4 * r * u := by
  have := radialDenom_pos hr (t := 1 - 2 * u) ⟨by linarith [hu.2], by linarith [hu.1]⟩; linarith

private lemma intervalIntegrable_radial_rpow {g : ℝ → ℝ} (hg : Continuous g)
    {r : ℝ} (hr : |r| < 1) :
    IntervalIntegrable (fun t : ℝ ↦ g t / (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2))
      volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (hg.continuousOn.div (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
    Or.inl (radialDenom_pos hr ht).ne')
    fun t ht ↦ (Real.rpow_pos_of_pos (radialDenom_pos hr ht) _).ne').integrableOn_Icc

private lemma intervalIntegrable_radial_sqrt {g : ℝ → ℝ} (hg : Continuous g)
    {r : ℝ} (hr : |r| < 1) :
    IntervalIntegrable (fun t : ℝ ↦ g t / √(1 - 2 * r * t + r ^ 2)) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (hg.continuousOn.div (by fun_prop)
    fun t ht ↦ (Real.sqrt_pos.mpr (radialDenom_pos hr ht)).ne').integrableOn_Icc

private lemma dvd_iter_deriv_X_one_sub :
    ∀ (m a b : ℕ), m ≤ a → m ≤ b →
      (Polynomial.X ^ (a - m) * (1 - Polynomial.X) ^ (b - m) : Polynomial ℝ) ∣
        Polynomial.derivative^[m] (Polynomial.X ^ a * (1 - Polynomial.X) ^ b)
  | 0, _, _, _, _ => by simp
  | m + 1, a, b, ha, hb => by
    obtain ⟨R, hR⟩ := dvd_iter_deriv_X_one_sub m a b (by omega) (by omega)
    rw [Function.iterate_succ_apply', hR]; set p := a - m; set q := b - m
    rw [show a - (m + 1) = p - 1 by omega, show b - (m + 1) = q - 1 by omega,
      Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, mul_neg_one]
    refine ⟨Polynomial.C (p : ℝ) * (1 - Polynomial.X) * R - Polynomial.C (q : ℝ) *
      Polynomial.X * R + Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative R, ?_⟩
    have hX : (Polynomial.X : Polynomial ℝ) ^ p = Polynomial.X ^ (p - 1) * Polynomial.X := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ]
    have hY : (1 - Polynomial.X : Polynomial ℝ) ^ q =
        (1 - Polynomial.X) ^ (q - 1) * (1 - Polynomial.X) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), pow_succ]
    rw [hX, hY]; ring

private lemma integral_rodrigues_ibp (n : ℕ) {r : ℝ} (hr : |r| < 1) :
    ∀ k ≤ n,
      ∫ u in (0 : ℝ)..1, (Polynomial.derivative^[n] ((Polynomial.X : Polynomial ℝ) ^ n *
          (1 - Polynomial.X) ^ n)).eval u * ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ)) =
      (2 * r) ^ k * (∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1)) *
        ∫ u in (0 : ℝ)..1, (Polynomial.derivative^[n - k] ((Polynomial.X : Polynomial ℝ) ^ n *
          (1 - Polynomial.X) ^ n)).eval u *
          ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ) - (k : ℝ))
  | 0, _ => by simp
  | k + 1, hkn => by
    rw [integral_rodrigues_ibp n hr k (by omega)]
    set Q : Polynomial ℝ := (Polynomial.X : Polynomial ℝ) ^ n * (1 - Polynomial.X) ^ n
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun u : ℝ ↦ ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ) - (k : ℝ)))
      (v := fun u : ℝ ↦ (Polynomial.derivative^[n - (k + 1)] Q).eval u)
      (u' := fun u : ℝ ↦ (-(2 * (k : ℝ) + 1) * (2 * r)) *
        ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ)))
      (v' := fun u : ℝ ↦ (Polynomial.derivative^[n - k] Q).eval u) (a := (0 : ℝ)) (b := 1)
      (fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu
        have hb : HasDerivAt (fun x : ℝ ↦ (1 - r) ^ 2 + 4 * r * x) (4 * r) u :=
          ((hasDerivAt_const u ((1 - r) ^ 2)).add
            ((hasDerivAt_id u).const_mul (4 * r))).congr_deriv (by ring)
        refine (hb.rpow_const (p := -(1 / 2 : ℝ) - (k : ℝ))
          (Or.inl (shiftedRadial_pos hr hu).ne')).congr_deriv ?_
        rw [show -(1 / 2 : ℝ) - (k : ℝ) - 1 = -(1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ) by
          push_cast; ring]; ring)
      (fun u _ ↦ by
        rw [show n - k = (n - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
        exact (Polynomial.derivative^[_] Q).hasDerivAt u)
      (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
          exact (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop)
            fun u hu ↦ Or.inl (shiftedRadial_pos hr hu).ne')).integrableOn_Icc)
      ((Polynomial.derivative^[n - k] Q).continuous.intervalIntegrable _ _)
    obtain ⟨R, hR⟩ := dvd_iter_deriv_X_one_sub (n - (k + 1)) n n (by omega) (by omega)
    have hbd (t : ℝ) (ht : t = 0 ∨ t = 1) : (Polynomial.derivative^[n - (k + 1)] Q).eval t = 0 := by
      rcases ht with rfl | rfl <;>
        simp [Q, hR, zero_pow (show n - (n - (k + 1)) ≠ 0 by omega)]
    rw [hbd 0 (Or.inl rfl), hbd 1 (Or.inr rfl), mul_zero, mul_zero, sub_zero] at hibp
    rw [intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _, hibp,
      show (fun u : ℝ ↦ (-(2 * (k : ℝ) + 1) * (2 * r)) *
          ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ)) *
          (Polynomial.derivative^[n - (k + 1)] Q).eval u) =
        fun u ↦ (-(2 * (k : ℝ) + 1) * (2 * r)) *
          ((Polynomial.derivative^[n - (k + 1)] Q).eval u *
            ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ))) by ext u; ring,
      intervalIntegral.integral_const_mul, Finset.prod_range_succ, pow_succ]; ring

private lemma prod_odd_mul_integral_one_sub_sq_pow :
    ∀ n : ℕ, (∏ j ∈ Finset.range n, (2 * (j : ℝ) + 1)) * (2 * (n : ℝ) + 1) *
        (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ n) = 2 * (2 : ℝ) ^ n * (n.factorial : ℝ)
  | 0 => by simp; ring
  | n + 1 => by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun y : ℝ ↦ (1 - y ^ 2) ^ (n + 1)) (v := id)
      (u' := fun y : ℝ ↦ -2 * ((n : ℝ) + 1) * y * (1 - y ^ 2) ^ n) (v' := fun _ ↦ (1 : ℝ))
      (a := (-1 : ℝ)) (b := 1)
      (fun y _ ↦ ((hasDerivAt_pow (n + 1) (1 - y ^ 2)).comp y
        ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y))).congr_deriv (by push_cast; ring))
      (fun y _ ↦ hasDerivAt_id y) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intervalIntegrable_const
    simp only [id_eq, mul_one, one_pow, neg_sq, sub_self, zero_pow (Nat.succ_ne_zero n),
      zero_mul] at hibp
    have hsplit : ∫ y in (-1 : ℝ)..1, -2 * ((n : ℝ) + 1) * y * (1 - y ^ 2) ^ n * y =
        -(2 * ((n : ℝ) + 1)) * ((∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ n) -
          ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ (n + 1)) := by
      rw [show (fun y : ℝ ↦ -2 * ((n : ℝ) + 1) * y * (1 - y ^ 2) ^ n * y) = fun y ↦
          -(2 * ((n : ℝ) + 1)) * ((1 - y ^ 2) ^ n - (1 - y ^ 2) ^ (n + 1)) by
          ext y; rw [pow_succ]; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hrec : (2 * ((n : ℝ) + 1) + 1) * (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ (n + 1)) =
        2 * ((n : ℝ) + 1) * (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ n) := by linarith
    rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ]; push_cast
    linear_combination (∏ j ∈ Finset.range n, (2 * (j : ℝ) + 1)) * (2 * (n : ℝ) + 1) * hrec +
      2 * ((n : ℝ) + 1) * prod_odd_mul_integral_one_sub_sq_pow n

private lemma integral_beta_radial_eq_one_sub_sq (n : ℕ) {r : ℝ} (hr : |r| < 1) (hr0 : r ≠ 0) :
    ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ n *
        ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ) - (n : ℝ)) =
      (1 / (2 * 4 ^ n)) * ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ n := by
  have h1mr : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
  have h1pr : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  have hs_pos : ∀ s ∈ uIcc (1 - r) (1 + r), 0 < s := fun s hs ↦
    lt_of_lt_of_le (lt_min h1mr h1pr) hs.1
  let u_fn (s : ℝ) : ℝ := (s ^ 2 - (1 - r) ^ 2) / (4 * r)
  let y_fn (s : ℝ) : ℝ := (s - (1 - r ^ 2) / s) / (2 * r)
  have hy_cont : ContinuousOn (fun s ↦ (1 - y_fn s ^ 2) ^ n) (uIcc (1 - r) (1 + r)) :=
    (continuousOn_const.sub (((continuousOn_id.sub (continuousOn_const.div continuousOn_id
      fun s hs ↦ (hs_pos s hs).ne')).div_const (2 * r)).pow 2)).pow n
  have hdiv_cont : ContinuousOn (fun s ↦ (1 - r ^ 2) / s ^ 2) (uIcc (1 - r) (1 + r)) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun s hs ↦ pow_ne_zero 2 (hs_pos s hs).ne'
  have hsub1 : ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ n *
        ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ) - (n : ℝ)) =
      (1 / (2 * r * 4 ^ n)) * ∫ s in (1 - r)..(1 + r), (1 - y_fn s ^ 2) ^ n := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := 1 - r) (b := 1 + r)
      (f := u_fn) (f' := fun s ↦ s / (2 * r))
      (g := fun u ↦ u ^ n * (1 - u) ^ n * ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ) - (n : ℝ)))
      (fun s _ ↦ (((hasDerivAt_pow 2 s).sub (hasDerivAt_const s _)).div_const _).congr_deriv
        (by simp; ring))
      (by fun_prop : Continuous _).continuousOn
      (ContinuousOn.mono ((by fun_prop : Continuous fun u : ℝ ↦ u ^ n * (1 - u) ^ n
        ).continuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
          Or.inl (shiftedRadial_pos hr hu).ne')) fun _ ⟨s, hs, hEq⟩ ↦ by
        subst hEq; have hlo := pow_le_pow_left₀ (le_min h1mr.le h1pr.le) hs.1 2
        have hhi := pow_le_pow_left₀ (hs_pos s hs).le hs.2 2
        rcases lt_or_gt_of_ne hr0 with hneg | hpos
        · rw [min_eq_right (by linarith)] at hlo; rw [max_eq_left (by linarith)] at hhi
          exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
            (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
        · rw [min_eq_left (by linarith)] at hlo; rw [max_eq_right (by linarith)] at hhi
          exact ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩)
    rw [show u_fn (1 - r) = 0 by dsimp [u_fn]; ring,
      show u_fn (1 + r) = 1 by dsimp [u_fn]; field_simp [hr0]; ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    dsimp only [Function.comp_apply]; have hs0 := hs_pos s hs
    have hrad : (1 - r) ^ 2 + 4 * r * u_fn s = s ^ 2 := by dsimp [u_fn]; field_simp [hr0]; ring
    have hrpow : (s ^ 2) ^ (-(1 / 2 : ℝ) - (n : ℝ)) = s⁻¹ * ((s ^ 2) ^ n)⁻¹ := by
      conv_lhs =>
        rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le,
          show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ) - (n : ℝ)) = -1 + -((2 * n : ℕ) : ℝ) by
            push_cast; ring,
          Real.rpow_add hs0, Real.rpow_neg_one, Real.rpow_neg hs0.le, Real.rpow_natCast, pow_mul]
    have hfac : u_fn s * (1 - u_fn s) / s ^ 2 = (1 - y_fn s ^ 2) / 4 := by
      dsimp only [u_fn, y_fn]; field_simp [hr0, hs0.ne']; ring
    have halg : u_fn s ^ n * (1 - u_fn s) ^ n * (s⁻¹ * ((s ^ 2) ^ n)⁻¹) * (s / (2 * r)) =
        (1 / (2 * r)) * ((u_fn s * (1 - u_fn s) / s ^ 2) ^ n) * (s⁻¹ * s) := by
      generalize u_fn s = a; rw [div_pow, mul_pow, div_eq_mul_inv]; ring
    rw [hrad, hrpow, halg, inv_mul_cancel₀ hs0.ne', mul_one, hfac, div_pow]; ring
  have hinv : ∫ s in (1 - r)..(1 + r), (1 - y_fn s ^ 2) ^ n * ((1 - r ^ 2) / s ^ 2) =
      ∫ s in (1 - r)..(1 + r), (1 - y_fn s ^ 2) ^ n := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := 1 - r) (b := 1 + r)
      (f := fun s ↦ (1 - r ^ 2) / s) (f' := fun s ↦ -((1 - r ^ 2) / s ^ 2))
      (g := fun s ↦ (1 - y_fn s ^ 2) ^ n)
      (fun s hs ↦ ((hasDerivAt_const s _).div (hasDerivAt_id s) (hs_pos s hs).ne').congr_deriv
        (by dsimp only [id_eq]; ring)) hdiv_cont.neg
      (hy_cont.mono fun _ ⟨s, hs, hEq⟩ ↦ by
        subst hEq; have hs0 := hs_pos s hs; have h12 : 0 ≤ 1 - r ^ 2 := by nlinarith
        rcases le_total (1 - r) (1 + r) with hle | hle
        · rw [uIcc_of_le hle] at hs ⊢
          exact ⟨(div_le_div_of_nonneg_left h12 hs0 hs.2).trans_eq'
              (by field_simp [h1pr.ne']; ring),
            (div_le_div_of_nonneg_left h12 h1mr hs.1).trans_eq (by field_simp [h1mr.ne']; ring)⟩
        · rw [uIcc_of_ge hle] at hs ⊢
          exact ⟨(div_le_div_of_nonneg_left h12 hs0 hs.2).trans_eq'
              (by field_simp [h1mr.ne']; ring),
            (div_le_div_of_nonneg_left h12 h1pr hs.1).trans_eq (by field_simp [h1pr.ne']; ring)⟩)
    rw [show (1 - r ^ 2) / (1 - r) = 1 + r by field_simp [h1mr.ne']; ring,
      show (1 - r ^ 2) / (1 + r) = 1 - r by field_simp [h1pr.ne']; ring,
      intervalIntegral.integral_symm (1 - r) (1 + r)] at hcomp
    dsimp only [Function.comp_apply] at hcomp
    have hneg : ∫ s in (1 - r)..(1 + r),
        (1 - y_fn ((1 - r ^ 2) / s) ^ 2) ^ n * -((1 - r ^ 2) / s ^ 2) =
        -∫ s in (1 - r)..(1 + r), (1 - y_fn s ^ 2) ^ n * ((1 - r ^ 2) / s ^ 2) := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hy : y_fn ((1 - r ^ 2) / s) = -y_fn s := by
        dsimp only [y_fn]
        field_simp [hr0, (hs_pos s hs).ne', (by nlinarith : 1 - r ^ 2 ≠ 0)]; ring
      rw [hy, neg_sq]; ring
    linarith
  have hsub2 : ∫ s in (1 - r)..(1 + r), (1 - y_fn s ^ 2) ^ n =
      r * ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ n := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := 1 - r) (b := 1 + r) (f := y_fn)
      (f' := fun s ↦ (1 + (1 - r ^ 2) / s ^ 2) / (2 * r)) (g := fun y ↦ (1 - y ^ 2) ^ n)
      (fun s hs ↦ (((hasDerivAt_id s).sub ((hasDerivAt_const s _).div (hasDerivAt_id s)
        (hs_pos s hs).ne')).div_const _).congr_deriv (by dsimp only [id_eq]; ring))
      ((continuousOn_const.add hdiv_cont).div_const _) (by fun_prop : Continuous _).continuousOn
    rw [show y_fn (1 - r) = -1 by dsimp [y_fn]; field_simp [hr0, h1mr.ne']; ring,
      show y_fn (1 + r) = 1 by dsimp [y_fn]; field_simp [hr0, h1pr.ne']; ring] at hcomp
    dsimp only [Function.comp_apply] at hcomp
    have hadd : ∫ s in (1 - r)..(1 + r),
        (1 - y_fn s ^ 2) ^ n * ((1 + (1 - r ^ 2) / s ^ 2) / (2 * r)) =
        (1 / (2 * r)) * (2 * ∫ s in (1 - r)..(1 + r), (1 - y_fn s ^ 2) ^ n) := by
      have hmul_int : IntervalIntegrable
          (fun s ↦ (1 - y_fn s ^ 2) ^ n * ((1 - r ^ 2) / s ^ 2)) volume (1 - r) (1 + r) :=
        (hy_cont.mul hdiv_cont).intervalIntegrable
      rw [show (fun s ↦ (1 - y_fn s ^ 2) ^ n * ((1 + (1 - r ^ 2) / s ^ 2) / (2 * r))) =
          fun s ↦ (1 / (2 * r)) * ((1 - y_fn s ^ 2) ^ n +
            (1 - y_fn s ^ 2) ^ n * ((1 - r ^ 2) / s ^ 2)) by ext s; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hy_cont.intervalIntegrable hmul_int, hinv]; ring
    rw [hadd] at hcomp; field_simp [hr0] at hcomp; linarith
  rw [hsub1, hsub2]; field_simp [hr0]

/-- **Legendre generating-function radial integral**: for $n \in \mathbb{N}$ and $|r| < 1$,
$\int_{-1}^1 P_n(t) / \sqrt{1 - 2rt + r^2}\,dt = 2 r^n / (2n + 1)$. -/
theorem integral_legendre_inv_sqrt_gen (n : ℕ) {r : ℝ} (hr : |r| < 1) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t / √(1 - 2 * r * t + r ^ 2) =
      2 * r ^ n / (2 * (n : ℝ) + 1) := by
  have hchg : ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t / √(1 - 2 * r * t + r ^ 2) =
      2 * ∫ u in (0 : ℝ)..1, ((Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)).eval u *
          ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ)) := by
    have hsub := intervalIntegral.integral_comp_sub_mul
      (f := fun t : ℝ ↦ (Polynomial.legendre n).eval t / √(1 - 2 * r * t + r ^ 2))
      (a := (0 : ℝ)) (b := 1) (d := 1) (c := 2) (by norm_num)
    simp only [mul_zero, sub_zero, mul_one, show (1 : ℝ) - 2 = -1 by norm_num, smul_eq_mul] at hsub
    rw [show ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t / √(1 - 2 * r * t + r ^ 2) =
      2 * ∫ u in (0 : ℝ)..1,
        (Polynomial.legendre n).eval (1 - 2 * u) / √(1 - 2 * r * (1 - 2 * u) + r ^ 2) by linarith]
    congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [Polynomial.legendre_eval, show (1 - (1 - 2 * u)) / 2 = u by ring, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map,
      show 1 - 2 * r * (1 - 2 * u) + r ^ 2 = (1 - r) ^ 2 + 4 * r * u by ring,
      Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (shiftedRadial_pos hr hu).le]
  have hrod (u : ℝ) : ((Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)).eval u =
      ((n.factorial : ℝ)⁻¹) * (Polynomial.derivative^[n]
        ((Polynomial.X : Polynomial ℝ) ^ n * (1 - Polynomial.X) ^ n)).eval u := by
    have hmap := congr_arg (Polynomial.map (algebraMap ℤ ℝ))
      (Polynomial.factorial_mul_shiftedLegendre_eq n)
    rw [Polynomial.map_mul, Polynomial.map_natCast, ← Polynomial.iterate_derivative_map] at hmap
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X] at hmap
    have hev := congr_arg (Polynomial.eval u) hmap
    simp only [Polynomial.eval_mul, Polynomial.eval_natCast] at hev
    rw [← hev, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  rw [hchg, intervalIntegral.integral_congr fun u _ ↦ by rw [hrod u, mul_assoc],
    intervalIntegral.integral_const_mul, integral_rodrigues_ibp n hr n le_rfl, Nat.sub_self,
    Function.iterate_zero_apply,
    intervalIntegral.integral_congr (g := fun u ↦ u ^ n * (1 - u) ^ n *
      ((1 - r) ^ 2 + 4 * r * u) ^ (-(1 / 2 : ℝ) - (n : ℝ))) fun u _ ↦ by simp]
  by_cases hr0 : r = 0
  · rcases n with _ | m <;> [ (subst hr0; simp); (subst hr0; simp [zero_pow (Nat.succ_ne_zero m)]) ]
  · rw [integral_beta_radial_eq_one_sub_sq n hr hr0, mul_pow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), show (4 : ℝ) ^ n ≠ 0 by positivity,
      show (2 * (n : ℝ) + 1) ≠ 0 by positivity]
    rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    linear_combination (2 : ℝ) ^ n * prod_odd_mul_integral_one_sub_sq_pow n

private lemma hasDerivAt_integral_legendre_inv_sqrt (n : ℕ) {r : ℝ} (hr : |r| < 1) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t / √(1 - 2 * x * t + x ^ 2))
      (∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * (t - r) / (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2)) r := by
  let ε : ℝ := (1 - |r|) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hball (x : ℝ) (hx : x ∈ closedBall r ε) : |x| < 1 := by
    have hd : |x - r| ≤ (1 - |r|) / 2 := by simpa [Real.dist_eq, ε] using mem_closedBall.mp hx
    linarith [abs_sub_abs_le_abs_sub x r]
  let F (x t : ℝ) := (Polynomial.legendre n).eval t / √(1 - 2 * x * t + x ^ 2)
  let F' (x t : ℝ) :=
    (Polynomial.legendre n).eval t * (t - x) / (1 - 2 * x * t + x ^ 2) ^ ((3 : ℝ) / 2)
  have hF : ContinuousOn (Function.uncurry F) (closedBall r ε ×ˢ Icc (-1 : ℝ) 1) :=
    ((Polynomial.legendre n).continuous.comp continuous_snd).continuousOn.div (by fun_prop)
      fun p hp ↦ (Real.sqrt_pos.mpr (radialDenom_pos (hball p.1 hp.1) hp.2)).ne'
  have hF' : ContinuousOn (Function.uncurry F') (closedBall r ε ×ˢ Icc (-1 : ℝ) 1) :=
    (((Polynomial.legendre n).continuous.comp continuous_snd).mul
      (continuous_snd.sub continuous_fst)).continuousOn.div
      (ContinuousOn.rpow_const (by fun_prop) fun p hp ↦
        Or.inl (radialDenom_pos (hball p.1 hp.1) hp.2).ne')
      fun p hp ↦ (Real.rpow_pos_of_pos (radialDenom_pos (hball p.1 hp.1) hp.2) _).ne'
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r ε).prod isCompact_Icc).exists_bound_of_continuousOn hF'
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (-1 : ℝ)) (b := 1) (x₀ := r) (s := closedBall r ε) (bound := fun _ ↦ C)
    (closedBall_mem_nhds r hε)
    (by filter_upwards [closedBall_mem_nhds r hε] with x hx
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact ((hF.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx, ht⟩).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (intervalIntegrable_radial_sqrt (Polynomial.legendre n).continuous hr)
    (by rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact ((hF'.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨mem_closedBall_self hε.le, ht⟩).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_of_all _ fun t ht x hx ↦ by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      exact hC (x, t) ⟨hx, Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t ht x hx ↦ by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have htIcc := Ioc_subset_Icc_self ht; have hx1 := hball x hx
      have hpos := radialDenom_pos hx1 htIcc
      have hbase : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y * t + y ^ 2) (2 * x - 2 * t) x :=
        (((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).const_mul 2).mul_const t)).add
          (hasDerivAt_pow 2 x)).congr_deriv (by simp; ring)
      have hnhds : (fun y : ℝ ↦ (√(1 - 2 * y * t + y ^ 2))⁻¹) =ᶠ[𝓝 x]
          fun y ↦ (1 - 2 * y * t + y ^ 2) ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds (abs_lt.mp hx1).1 (abs_lt.mp hx1).2] with y hy
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (radialDenom_pos (abs_lt.mpr hy) htIcc).le]
      have hinv := ((hbase.rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl hpos.ne')).congr_of_eventuallyEq hnhds).congr_deriv (by
          rw [show -(1 / 2 : ℝ) - 1 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hpos.le])
      exact ((hinv.const_mul ((Polynomial.legendre n).eval t)).congr_deriv
        (by dsimp only [F']; ring)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp only [Function.comp_apply, Function.uncurry, id_eq, F]; ring))).2

/-- **Inner-outer radial Legendre integral** for all $n \in \mathbb{N}$ and $|r| < 1$. -/
theorem integral_legendre_inner_outer_kernel (n : ℕ) {r : ℝ} (hr : |r| < 1) :
    ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * (r - t) / (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2) =
      if n = 0 then 0 else -(2 * (n : ℝ) * r ^ (n - 1) / (2 * (n : ℝ) + 1)) := by
  have hnhds : (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..1,
      (Polynomial.legendre n).eval t / √(1 - 2 * x * t + x ^ 2)) =ᶠ[𝓝 r]
      fun x ↦ 2 * x ^ n / (2 * (n : ℝ) + 1) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hr).1 (abs_lt.mp hr).2] with x hx
    exact integral_legendre_inv_sqrt_gen n (abs_lt.mpr hx)
  have heq := ((hasDerivAt_integral_legendre_inv_sqrt n hr).congr_of_eventuallyEq
    hnhds.symm).unique (((hasDerivAt_pow n r).const_mul 2).div_const (2 * (n : ℝ) + 1))
  rw [show (fun t : ℝ ↦ (Polynomial.legendre n).eval t * (r - t) /
      (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2)) = fun t ↦
      -((Polynomial.legendre n).eval t * (t - r) /
        (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2)) by ext t; ring,
    intervalIntegral.integral_neg, heq]
  split_ifs with hn <;> [ (subst hn; simp); ring ]

private lemma integral_radial_rpow_linear_comb (n : ℕ) {r α β : ℝ} (hr : |r| < 1)
    {g₁ g₂ : ℝ → ℝ} (hg₂ : Continuous g₂)
    (h : ∀ t, g₁ t = α * g₂ t + β * (1 - 2 * r * t + r ^ 2)) :
    ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * g₁ t / (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2) =
      α * (∫ t in (-1 : ℝ)..1,
          (Polynomial.legendre n).eval t * g₂ t / (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2)) +
        β * (2 * r ^ n / (2 * (n : ℝ) + 1)) := by
  have hmul_cont : Continuous (fun t : ℝ ↦ (Polynomial.legendre n).eval t * g₂ t) :=
    (Polynomial.legendre n).continuous.mul hg₂
  rw [← integral_legendre_inv_sqrt_gen n hr, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((intervalIntegrable_radial_rpow hmul_cont hr).const_mul _)
      ((intervalIntegrable_radial_sqrt (Polynomial.legendre n).continuous hr).const_mul _)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  set D : ℝ := 1 - 2 * r * t + r ^ 2; have hpos : 0 < D := radialDenom_pos hr ht
  rw [show D ^ ((3 : ℝ) / 2) = D * √D by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]]
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']; rw [h t]; ring

/-- **Poisson radial Legendre integral** for all $n \in \mathbb{N}$ and $|r| < 1$. -/
theorem integral_legendre_poisson_kernel (n : ℕ) {r : ℝ} (hr : |r| < 1) :
    ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * (1 - r ^ 2) / (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2) =
      2 * r ^ n := by
  rw [integral_radial_rpow_linear_comb n hr (α := -2 * r) (β := 1) (g₂ := fun t ↦ r - t)
      (by fun_prop) (fun t ↦ by ring), integral_legendre_inner_outer_kernel n hr]
  rcases n with _ | m
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [pow_succ r m]; push_cast
    field_simp [show (2 * ((m : ℝ) + 1) + 1) ≠ 0 by positivity]

/-- **Outer-inner radial Legendre integral** for all $n \in \mathbb{N}$ and $|r| < 1$. -/
theorem integral_legendre_outer_inner_kernel (n : ℕ) {r : ℝ} (hr : |r| < 1) :
    ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * (1 - r * t) / (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2) =
      2 * ((n : ℝ) + 1) * r ^ n / (2 * (n : ℝ) + 1) := by
  rw [integral_radial_rpow_linear_comb n hr (α := 1 / 2) (β := 1 / 2) (g₂ := fun _ ↦ 1 - r ^ 2)
      continuous_const (fun t ↦ by ring), integral_legendre_poisson_kernel n hr]
  field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity]; ring

private lemma intervalIntegrable_inv_sqrt_two_sub :
    IntervalIntegrable (fun t : ℝ ↦ (√(2 * (1 - t)))⁻¹) volume (-1) 1 := by
  have h2 : IntervalIntegrable
      (fun t : ℝ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
    have hcomp := (((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul ((2 : ℝ) ^ (-(1 / 2 : ℝ)))
      ).comp_sub_left 1).symm
    rwa [show (1 : ℝ) - 2 = -1 by norm_num, sub_zero] at hcomp
  refine h2.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [ht.2]),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr ht.2)]

/-- Exact degree-$n$ Funk–Hecke eigenvalue of $(2(1 - t))^{-1/2}$ on $[-1, 1]$:
`4 * π / (2 * n + 1)` for all $n \in \mathbb{N}$. -/
theorem funkHeckeEigenvalue_inv_sqrt_two_sub (n : ℕ) :
    funkHeckeEigenvalue n (fun t ↦ (√(2 * (1 - t)))⁻¹) = 4 * Real.pi / (2 * (n : ℝ) + 1) := by
  rw [funkHeckeEigenvalue_def]
  suffices h : ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t * (√(2 * (1 - t)))⁻¹ =
      2 / (2 * (n : ℝ) + 1) by rw [h]; ring
  let rseq (k : ℕ) : ℝ := 1 - ((k : ℝ) + 2)⁻¹
  have hr_ge (k : ℕ) : (1 / 2 : ℝ) ≤ rseq k := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
    dsimp only [rseq]; linarith
  have hr_abs (k : ℕ) : |rseq k| < 1 := abs_lt.mpr ⟨by linarith [hr_ge k],
    by dsimp only [rseq]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 2)]⟩
  have hr_tendsto : Tendsto rseq atTop (𝓝 (1 : ℝ)) := by
    simpa [rseq] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  obtain ⟨CP, hCP⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Polynomial.legendre n).continuous.continuousOn
  have hne1 : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), t ∈ Ioo (-1 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioo
  have hdom : Tendsto (fun k : ℕ ↦ ∫ t in Ioc (-1 : ℝ) 1,
        (Polynomial.legendre n).eval t / √(1 - 2 * rseq k * t + rseq k ^ 2))
      atTop (𝓝 (∫ t in Ioc (-1 : ℝ) 1, (Polynomial.legendre n).eval t * (√(2 * (1 - t)))⁻¹)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun t ↦ max CP 0 * √2 * (√(2 * (1 - t)))⁻¹)
      (fun k ↦ (((Polynomial.legendre n).continuous.continuousOn.div (by fun_prop)
        fun t ht ↦ (Real.sqrt_pos.mpr (radialDenom_pos (hr_abs k) ht)).ne').mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        intervalIntegrable_inv_sqrt_two_sub).const_mul _)
      (fun k ↦ by
        filter_upwards [hne1] with t ht
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
        have hsqrt : √(2 * (1 - t)) ≤ √2 * √(1 - 2 * rseq k * t + rseq k ^ 2) := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by nlinarith [hr_ge k, ht.2, sq_nonneg (1 - rseq k)])
        have hinv : (√(1 - 2 * rseq k * t + rseq k ^ 2))⁻¹ ≤ √2 * (√(2 * (1 - t)))⁻¹ := by
          have h1 := inv_anti₀ (Real.sqrt_pos.mpr (by linarith [ht.2])) hsqrt
          rw [mul_inv] at h1
          have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
          rwa [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', one_mul] at this
        exact (mul_le_mul ((hCP t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) hinv
          (inv_nonneg.mpr (Real.sqrt_nonneg _)) (le_max_right _ _)).trans_eq (by ring))
      (by
        filter_upwards [hne1] with t ht
        have hbase : Tendsto (fun k : ℕ ↦ 1 - 2 * rseq k * t + rseq k ^ 2) atTop
            (𝓝 (2 * (1 - t))) := by
          have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 2 * rseq k * t + rseq k ^ 2) atTop
              (𝓝 ((1 : ℝ) - 2 * 1 * t + 1 ^ 2)) :=
            ((tendsto_const_nhds.sub ((tendsto_const_nhds.mul hr_tendsto).mul
              tendsto_const_nhds)).add (hr_tendsto.pow 2))
          rwa [show (1 : ℝ) - 2 * 1 * t + 1 ^ 2 = 2 * (1 - t) by ring] at h1
        simpa only [div_eq_mul_inv, Function.comp_apply] using
          tendsto_const_nhds.mul (((Real.continuous_sqrt.tendsto _).comp hbase).inv₀
            (Real.sqrt_pos.mpr (by linarith [ht.2])).ne'))
  have hval : Tendsto (fun k : ℕ ↦ ∫ t in Ioc (-1 : ℝ) 1,
        (Polynomial.legendre n).eval t / √(1 - 2 * rseq k * t + rseq k ^ 2))
      atTop (𝓝 (2 / (2 * (n : ℝ) + 1))) := by
    have hfun : (fun k : ℕ ↦ ∫ t in Ioc (-1 : ℝ) 1,
        (Polynomial.legendre n).eval t / √(1 - 2 * rseq k * t + rseq k ^ 2)) =
        fun k ↦ 2 * rseq k ^ n / (2 * (n : ℝ) + 1) := by
      ext k; rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact integral_legendre_inv_sqrt_gen n (hr_abs k)
    rw [hfun]; simpa using ((tendsto_const_nhds.mul (hr_tendsto.pow n)).div_const (2 * (n : ℝ) + 1))
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact tendsto_nhds_unique hdom hval

end LegendreRadialIntegrals

/-! ### Section 2: Concentric spherical layer-potential kernels, $L^2(S^2)$ operators, spectra -/

section LayerPotentialOperators

/-- Dimensionless double-layer potential kernel on $S^2$: `(8π)⁻¹ ‖x - y‖⁻¹`. -/
def sphereDoubleLayerKernel (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  (1 / (8 * Real.pi)) * ‖(x : EuclideanSpace ℝ (Fin 3)) - y‖⁻¹

/-- Definitional unfolding of `MvPolynomial.sphereDoubleLayerKernel`. -/
lemma sphereDoubleLayerKernel_def (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereDoubleLayerKernel x y = (1 / (8 * Real.pi)) * ‖(x : EuclideanSpace ℝ (Fin 3)) - y‖⁻¹ :=
  rfl

/-- Symmetry of `MvPolynomial.sphereDoubleLayerKernel`. -/
theorem sphereDoubleLayerKernel_symm (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereDoubleLayerKernel x y = sphereDoubleLayerKernel y x := by
  simp only [sphereDoubleLayerKernel_def, norm_sub_rev]

/-- Dimensionless concentric inner-to-outer normal-derivative kernel on $S^2$. -/
def concentricInnerOuterKernel (ρ : ℝ) (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  (1 / (4 * Real.pi)) * (ρ - ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫) /
    ‖ρ • (x : EuclideanSpace ℝ (Fin 3)) - y‖ ^ 3

/-- Definitional unfolding of `MvPolynomial.concentricInnerOuterKernel`. -/
lemma concentricInnerOuterKernel_def (ρ : ℝ) (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    concentricInnerOuterKernel ρ x y =
      (1 / (4 * Real.pi)) * (ρ - ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫) /
        ‖ρ • (x : EuclideanSpace ℝ (Fin 3)) - y‖ ^ 3 := rfl

/-- Dimensionless concentric outer-to-inner normal-derivative kernel on $S^2$. -/
def concentricOuterInnerKernel (ρ : ℝ) (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  (1 / (4 * Real.pi)) * (1 - ρ * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫) /
    ‖(x : EuclideanSpace ℝ (Fin 3)) - ρ • (y : EuclideanSpace ℝ (Fin 3))‖ ^ 3

/-- Definitional unfolding of `MvPolynomial.concentricOuterInnerKernel`. -/
lemma concentricOuterInnerKernel_def (ρ : ℝ) (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    concentricOuterInnerKernel ρ x y =
      (1 / (4 * Real.pi)) * (1 - ρ * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫) /
        ‖(x : EuclideanSpace ℝ (Fin 3)) - ρ • (y : EuclideanSpace ℝ (Fin 3))‖ ^ 3 := rfl

private lemma norm_smul_sub_pow_three (ρ : ℝ) (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖ρ • (x : EuclideanSpace ℝ (Fin 3)) - y‖ ^ 3 =
      (1 - 2 * ρ * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫ + ρ ^ 2) ^ ((3 : ℝ) / 2) := by
  have hsq : ‖ρ • (x : EuclideanSpace ℝ (Fin 3)) - y‖ ^ 2 =
      1 - 2 * ρ * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫ + ρ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x,
      norm_eq_of_mem_sphere y, mul_one, sq_abs, real_inner_smul_left]; ring
  rw [← hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num

/-- Symmetry of `MvPolynomial.concentricInnerOuterKernel`. -/
theorem concentricInnerOuterKernel_symm (ρ : ℝ) (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    concentricInnerOuterKernel ρ x y = concentricInnerOuterKernel ρ y x := by
  simp only [concentricInnerOuterKernel_def, norm_smul_sub_pow_three,
    real_inner_comm (y : EuclideanSpace ℝ (Fin 3))]

/-- Symmetry of `MvPolynomial.concentricOuterInnerKernel`. -/
theorem concentricOuterInnerKernel_symm (ρ : ℝ) (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    concentricOuterInnerKernel ρ x y = concentricOuterInnerKernel ρ y x := by
  simp only [concentricOuterInnerKernel_def, norm_sub_rev (x : EuclideanSpace ℝ (Fin 3)),
    norm_sub_rev (y : EuclideanSpace ℝ (Fin 3)), norm_smul_sub_pow_three,
    real_inner_comm (y : EuclideanSpace ℝ (Fin 3))]

/-- Symmetric scalar-kernel $L^2(S^2)$ integral operator via Schur's test. -/
def scalarSphereIntegralOp (k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (hk : Measurable (Function.uncurry k)) (M : ℝ≥0) (hsym : ∀ x y, k x y = k y x)
    (hrow : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∫⁻ y, ENNReal.ofReal |k x y|
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≤ (M : ℝ≥0∞)) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have he (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ ℝ‖ₑ = ENNReal.ofReal |c| := by
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one, mul_one]
  TauCeti.integralOperatorLp (fun x y ↦ k x y • ContinuousLinearMap.id ℝ ℝ) 2
    (hk.smul measurable_const).aestronglyMeasurable (A := M) (B := M)
    (ae_of_all _ fun x ↦ by simp_rw [he]; exact hrow x)
    (ae_of_all _ fun y ↦ by simp_rw [he, hsym _ y]; exact hrow y)

private lemma coeFn_scalarSphereIntegralOp
    {k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    {hk : Measurable (Function.uncurry k)} {M : ℝ≥0} {hsym : ∀ x y, k x y = k y x}
    {hrow : ∀ x, ∫⁻ y, ENNReal.ofReal |k x y|
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≤ M}
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    scalarSphereIntegralOp k hk M hsym hrow u =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere]
      fun x ↦ ∫ y, k x y * u y ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have he (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ ℝ‖ₑ = ENNReal.ofReal |c| := by
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one, mul_one]
  filter_upwards [TauCeti.coeFn_integralOperatorLp
    (K := fun x y ↦ k x y • ContinuousLinearMap.id ℝ ℝ) (p := 2)
    (hK := (hk.smul measurable_const).aestronglyMeasurable) (A := M) (B := M)
    (hA := ae_of_all _ fun x ↦ by simp_rw [he]; exact hrow x)
    (hB := ae_of_all _ fun y ↦ by simp_rw [he, hsym _ y]; exact hrow y) u]
    with x hx
  simpa only [scalarSphereIntegralOp, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    using hx

private lemma lintegral_concentric_of_num_le
    {k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    {ρ : ℝ} (hρ : |ρ| < 1)
    (hbd : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      |k x y| ≤ (1 / (4 * Real.pi)) * (2 / (1 - |ρ|) ^ 3))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫⁻ y, ENNReal.ofReal |k x y| ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≤
      ((2 / (1 - |ρ|) ^ 3).toNNReal : ℝ≥0∞) := by
  have h1ρ : 0 < 1 - |ρ| := by linarith
  refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hbd x y)).trans_eq ?_
  rw [lintegral_const, toSphere_volume_fin_three_univ, ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal _ = ENNReal.ofReal _
  congr 1; field_simp [Real.pi_ne_zero]

private lemma sphere_norm_sub_smul_ge (ρ : ℝ) (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    1 - |ρ| ≤ ‖(x : EuclideanSpace ℝ (Fin 3)) - ρ • (y : EuclideanSpace ℝ (Fin 3))‖ := by
  have htri := norm_sub_norm_le (x : EuclideanSpace ℝ (Fin 3)) (ρ • (y : EuclideanSpace ℝ (Fin 3)))
  rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y,
    mul_one] at htri; linarith

private lemma sphere_abs_inner_le_one (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    |⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫| ≤ 1 := by
  simpa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] using
    abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin 3)) y

/-- Measurability of `MvPolynomial.sphereDoubleLayerKernel`. -/
theorem measurable_sphereDoubleLayerKernel :
    Measurable (Function.uncurry sphereDoubleLayerKernel) :=
  measurable_const.mul (((continuous_subtypeVal.comp continuous_fst).sub
    (continuous_subtypeVal.comp continuous_snd)).norm.measurable.inv)

/-- Exact Schur $L^1$ row bound for `MvPolynomial.sphereDoubleLayerKernel`. -/
theorem lintegral_sphereDoubleLayerKernel (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫⁻ y, ENNReal.ofReal |sphereDoubleLayerKernel x y|
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have hpt (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      ENNReal.ofReal |sphereDoubleLayerKernel x y| = ENNReal.ofReal (1 / (8 * Real.pi)) *
        ENNReal.ofReal ‖(x : EuclideanSpace ℝ (Fin 3)) - y‖⁻¹ := by
    rw [sphereDoubleLayerKernel_def, abs_of_nonneg (by positivity),
      ENNReal.ofReal_mul (by positivity)]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_toSphere_inv_norm_sub x,
    ← ENNReal.ofReal_mul (by positivity),
    show (1 / (8 * Real.pi)) * (4 * Real.pi) = 1 / 2 by field_simp [Real.pi_ne_zero]; ring,
    ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
  exact le_rfl

/-- Bounded double-layer integral operator on $L^2(S^2, \mathrm{volume.toSphere})$. -/
def sphereDoubleLayerOp :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  scalarSphereIntegralOp sphereDoubleLayerKernel measurable_sphereDoubleLayerKernel (1 / 2 : ℝ≥0)
    sphereDoubleLayerKernel_symm lintegral_sphereDoubleLayerKernel

/-- Almost-everywhere integral action of `MvPolynomial.sphereDoubleLayerOp`. -/
theorem coeFn_sphereDoubleLayerOp
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    sphereDoubleLayerOp u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere]
      fun x ↦ ∫ y, sphereDoubleLayerKernel x y * u y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  coeFn_scalarSphereIntegralOp u

/-- Schur's-test operator norm bound `‖sphereDoubleLayerOp‖ ≤ 1 / 2`. -/
theorem norm_sphereDoubleLayerOp_le : ‖sphereDoubleLayerOp‖ ≤ 1 / 2 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact (TauCeti.norm_integralOperatorLp_le_max (p := 2) (A := (1 / 2 : ℝ≥0))
    (B := (1 / 2 : ℝ≥0))).trans_eq (by simp)

/-- Measurability of `MvPolynomial.concentricInnerOuterKernel ρ`. -/
theorem measurable_concentricInnerOuterKernel (ρ : ℝ) :
    Measurable (Function.uncurry (concentricInnerOuterKernel ρ)) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  change Measurable fun p : S × S ↦ (1 / (4 * Real.pi)) *
    (ρ - ⟪(p.1 : EuclideanSpace ℝ (Fin 3)), p.2⟫) / ‖ρ • (p.1 : EuclideanSpace ℝ (Fin 3)) - p.2‖ ^ 3
  fun_prop

/-- Schur $L^1$ row bound for `MvPolynomial.concentricInnerOuterKernel ρ` when `|ρ| < 1`. -/
theorem lintegral_concentricInnerOuterKernel {ρ : ℝ} (hρ : |ρ| < 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫⁻ y, ENNReal.ofReal |concentricInnerOuterKernel ρ x y|
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≤
      ((2 / (1 - |ρ|) ^ 3).toNNReal : ℝ≥0∞) := by
  refine lintegral_concentric_of_num_le hρ (fun x y ↦ ?_) x
  have h1ρ : 0 < 1 - |ρ| := by linarith
  rw [concentricInnerOuterKernel_def, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * Real.pi)), abs_pow, abs_norm, mul_div_assoc]
  have hlow := (sphere_norm_sub_smul_ge ρ y x).trans_eq (norm_sub_rev _ _)
  have hnum : |ρ - ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫| ≤ 2 := by
    linarith [abs_sub ρ ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫, sphere_abs_inner_le_one x y]
  gcongr

/-- Measurability of `MvPolynomial.concentricOuterInnerKernel ρ`. -/
theorem measurable_concentricOuterInnerKernel (ρ : ℝ) :
    Measurable (Function.uncurry (concentricOuterInnerKernel ρ)) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  change Measurable fun p : S × S ↦ (1 / (4 * Real.pi)) *
    (1 - ρ * ⟪(p.1 : EuclideanSpace ℝ (Fin 3)), p.2⟫) /
      ‖(p.1 : EuclideanSpace ℝ (Fin 3)) - ρ • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 3
  fun_prop

/-- Schur $L^1$ row bound for `MvPolynomial.concentricOuterInnerKernel ρ` when `|ρ| < 1`. -/
theorem lintegral_concentricOuterInnerKernel {ρ : ℝ} (hρ : |ρ| < 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫⁻ y, ENNReal.ofReal |concentricOuterInnerKernel ρ x y|
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≤
      ((2 / (1 - |ρ|) ^ 3).toNNReal : ℝ≥0∞) := by
  refine lintegral_concentric_of_num_le hρ (fun x y ↦ ?_) x
  have h1ρ : 0 < 1 - |ρ| := by linarith
  rw [concentricOuterInnerKernel_def, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * Real.pi)), abs_pow, abs_norm, mul_div_assoc]
  have hlow := sphere_norm_sub_smul_ge ρ x y
  have hmul : |ρ * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg ρ, sphere_abs_inner_le_one x y,
      abs_nonneg ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫]
  have hnum : |1 - ρ * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫| ≤ 2 := by
    linarith [abs_sub (1 : ℝ) (ρ * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫), abs_one (α := ℝ)]
  gcongr

/-- Bounded concentric inner-to-outer integral operator on $L^2(S^2)$ (`|ρ| < 1`). -/
def concentricInnerOuterOp (ρ : ℝ) (hρ : |ρ| < 1) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  scalarSphereIntegralOp (concentricInnerOuterKernel ρ) (measurable_concentricInnerOuterKernel ρ)
    (2 / (1 - |ρ|) ^ 3).toNNReal (concentricInnerOuterKernel_symm ρ)
    (lintegral_concentricInnerOuterKernel hρ)

/-- Almost-everywhere integral action of `MvPolynomial.concentricInnerOuterOp`. -/
theorem coeFn_concentricInnerOuterOp (ρ : ℝ) (hρ : |ρ| < 1)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    concentricInnerOuterOp ρ hρ u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere]
      fun x ↦ ∫ y, concentricInnerOuterKernel ρ x y * u y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  coeFn_scalarSphereIntegralOp u

/-- Bounded concentric outer-to-inner integral operator on $L^2(S^2)$ (`|ρ| < 1`). -/
def concentricOuterInnerOp (ρ : ℝ) (hρ : |ρ| < 1) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  scalarSphereIntegralOp (concentricOuterInnerKernel ρ) (measurable_concentricOuterInnerKernel ρ)
    (2 / (1 - |ρ|) ^ 3).toNNReal (concentricOuterInnerKernel_symm ρ)
    (lintegral_concentricOuterInnerKernel hρ)

/-- Almost-everywhere integral action of `MvPolynomial.concentricOuterInnerOp`. -/
theorem coeFn_concentricOuterInnerOp (ρ : ℝ) (hρ : |ρ| < 1)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    concentricOuterInnerOp ρ hρ u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere]
      fun x ↦ ∫ y, concentricOuterInnerKernel ρ x y * u y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  coeFn_scalarSphereIntegralOp u

/-- Pointwise harmonic eigenvalue of `sphereDoubleLayerKernel`: `1 / (2 * (2 * n + 1))`. -/
theorem integral_sphereDoubleLayerKernel_mul_harmonic {n : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Y : sphericalHarmonicSubmodule (Fin 3) n) :
    ∫ y, sphereDoubleLayerKernel x y * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) y
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (1 / (2 * (2 * (n : ℝ) + 1))) *
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) x := by
  simp_rw [show ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphereDoubleLayerKernel x y =
    (1 / (8 * Real.pi)) * (√(2 * (1 - ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫)))⁻¹ from
    fun y ↦ by rw [sphereDoubleLayerKernel_def, norm_sub_eq_sqrt_two_mul_one_sub_inner]]
  rw [integral_toSphere_funkHecke_fin_three x (intervalIntegrable_inv_sqrt_two_sub.const_mul _) Y,
    funkHeckeEigenvalue_const_mul, funkHeckeEigenvalue_inv_sqrt_two_sub n]
  congr 1; field_simp [Real.pi_ne_zero]; ring

private lemma integral_concentric_harmonic_aux {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    {k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    {g : ℝ → ℝ} (hg : Continuous g) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hk : ∀ y, k x y = (1 / (4 * Real.pi)) * g ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫ /
      (1 - 2 * ρ * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫ + ρ ^ 2) ^ ((3 : ℝ) / 2))
    (Y : sphericalHarmonicSubmodule (Fin 3) n) :
    ∫ y, k x y * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) y
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * g t / (1 - 2 * ρ * t + ρ ^ 2) ^ ((3 : ℝ) / 2)) *
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) x := by
  let f (t : ℝ) := (1 / (4 * Real.pi)) * g t / (1 - 2 * ρ * t + ρ ^ 2) ^ ((3 : ℝ) / 2)
  have hint : IntervalIntegrable f volume (-1) 1 :=
    intervalIntegrable_radial_rpow (continuous_const.mul hg) hρ
  simp_rw [hk]
  rw [integral_toSphere_funkHecke_fin_three x hint Y, funkHeckeEigenvalue_def,
    show (fun t : ℝ ↦ (Polynomial.legendre n).eval t * f t) = fun t ↦ (1 / (4 * Real.pi)) *
      ((Polynomial.legendre n).eval t * g t / (1 - 2 * ρ * t + ρ ^ 2) ^ ((3 : ℝ) / 2)) by
      ext t; dsimp only [f]; ring,
    intervalIntegral.integral_const_mul]
  congr 1; field_simp [Real.pi_ne_zero]; ring

/-- Pointwise spherical-harmonic eigenvalue of `concentricInnerOuterKernel ρ` (`|ρ| < 1`). -/
theorem integral_concentricInnerOuterKernel_mul_harmonic {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Y : sphericalHarmonicSubmodule (Fin 3) n) :
    ∫ y, concentricInnerOuterKernel ρ x y * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) y
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (if n = 0 then 0 else -((n : ℝ) / (2 * (n : ℝ) + 1)) * ρ ^ (n - 1)) *
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) x := by
  rw [integral_concentric_harmonic_aux hρ (g := fun t ↦ ρ - t) (by fun_prop) x
      (fun y ↦ by rw [concentricInnerOuterKernel_def, norm_smul_sub_pow_three]) Y,
    integral_legendre_inner_outer_kernel n hρ]
  split_ifs with hn <;> [simp; (congr 1; ring)]

/-- Pointwise spherical-harmonic eigenvalue of `concentricOuterInnerKernel ρ` (`|ρ| < 1`). -/
theorem integral_concentricOuterInnerKernel_mul_harmonic {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Y : sphericalHarmonicSubmodule (Fin 3) n) :
    ∫ y, concentricOuterInnerKernel ρ x y * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) y
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * ρ ^ n) *
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) x := by
  rw [integral_concentric_harmonic_aux hρ (g := fun t ↦ 1 - ρ * t) (by fun_prop) x
      (fun y ↦ by
        rw [concentricOuterInnerKernel_def, norm_sub_rev (x : EuclideanSpace ℝ (Fin 3)),
          norm_smul_sub_pow_three, real_inner_comm (y : EuclideanSpace ℝ (Fin 3))]) Y,
    integral_legendre_outer_inner_kernel n hρ]
  congr 1; ring

private lemma lp_eigenvalue_of_pointwise {n : ℕ} {c : ℝ}
    {T : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    {k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hT : ∀ u, T u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere]
      fun x ↦ ∫ y, k x y * u y ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hk : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (Y : sphericalHarmonicSubmodule (Fin 3) n),
      ∫ y, k x y * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        c * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) x)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n) : T f = c • f := by
  rcases mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hf with ⟨Y, hY, rfl⟩
  refine Lp.ext ?_
  filter_upwards [hT (ContinuousMap.toLp 2 _ ℝ Y),
    Lp.coeFn_smul c (ContinuousMap.toLp 2 _ ℝ Y), Y.coeFn_toAEEqFun _] with x hx hsmul hY_x
  rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, show (ContinuousMap.toLp 2 _ ℝ Y) x = Y x from hY_x]
  have hae : (fun y ↦ k x y * (ContinuousMap.toLp 2
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ℝ Y) y) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere] fun y ↦ k x y * Y y := by
    filter_upwards [Y.coeFn_toAEEqFun _] with y hy; exact congrArg (k x y * ·) hy
  rw [integral_congr_ae hae]; exact hk x ⟨Y, hY⟩

/-- Exact $L^2(S^2)$ eigenvalue of `sphereDoubleLayerOp` on degree-$n$ spherical harmonics. -/
theorem sphereDoubleLayerOp_apply_of_mem_sphericalHarmonic {n : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n) :
    sphereDoubleLayerOp f = (1 / (2 * (2 * (n : ℝ) + 1))) • f :=
  lp_eigenvalue_of_pointwise coeFn_sphereDoubleLayerOp
    integral_sphereDoubleLayerKernel_mul_harmonic hf

/-- Exact $L^2(S^2)$ eigenvalue of `concentricInnerOuterOp ρ hρ` on degree-$n$ harmonics. -/
theorem concentricInnerOuterOp_apply_of_mem_sphericalHarmonic {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n) :
    concentricInnerOuterOp ρ hρ f =
      (if n = 0 then 0 else -((n : ℝ) / (2 * (n : ℝ) + 1)) * ρ ^ (n - 1)) • f :=
  lp_eigenvalue_of_pointwise (coeFn_concentricInnerOuterOp ρ hρ)
    (integral_concentricInnerOuterKernel_mul_harmonic hρ) hf

/-- Exact $L^2(S^2)$ eigenvalue of `concentricOuterInnerOp ρ hρ` on degree-$n$ harmonics. -/
theorem concentricOuterInnerOp_apply_of_mem_sphericalHarmonic {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n) :
    concentricOuterInnerOp ρ hρ f = (((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * ρ ^ n) • f :=
  lp_eigenvalue_of_pointwise (coeFn_concentricOuterInnerOp ρ hρ)
    (integral_concentricOuterInnerKernel_mul_harmonic hρ) hf

end LayerPotentialOperators

/-! ### Section 3: Mean-zero subspace $L_0^2(S^2)$ and modal $2 \times 2$ block inversion -/

section MeanZeroAndModalBlock

/-- Mean-zero Hilbert subspace $L_0^2(S^2) = \mathcal{H}_0(S^2)^\perp$ of $L^2(S^2)$. -/
def sphereMeanZeroLp :
    Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :=
  (sphericalHarmonicToSphereLpSubmodule (Fin 3) 0)ᗮ

/-- Definitional unfolding of `MvPolynomial.sphereMeanZeroLp`. -/
theorem sphereMeanZeroLp_def :
    sphereMeanZeroLp = (sphericalHarmonicToSphereLpSubmodule (Fin 3) 0)ᗮ := rfl

/-- Completeness of `MvPolynomial.sphereMeanZeroLp` as a closed orthogonal complement. -/
instance instCompleteSpaceSphereMeanZeroLp : CompleteSpace sphereMeanZeroLp := by
  rw [sphereMeanZeroLp_def]; infer_instance

/-- An $L^2(S^2)$ function belongs to `sphereMeanZeroLp` iff its surface integral vanishes. -/
theorem mem_sphereMeanZeroLp_iff
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere} :
    f ∈ sphereMeanZeroLp ↔
      ∫ x, f x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
  let oneC : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
    sphereEval (1 : MvPolynomial (Fin 3) ℝ)
  let oneLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    ContinuousMap.toLp 2 _ ℝ oneC
  have hone_mem : oneLp ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) 0 :=
    mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr
      ⟨oneC, sphereEval_one_mem_sphericalHarmonicSubmodule_zero, rfl⟩
  have hinner_one : ⟪oneLp, f⟫ =
      ∫ x, f x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [oneC.coeFn_toAEEqFun _] with x hx
    change f x * oneLp x = f x; rw [show oneLp x = 1 by simpa [oneLp, oneC] using hx, mul_one]
  rw [sphereMeanZeroLp_def, Submodule.mem_orthogonal]
  refine ⟨fun h ↦ by rw [← hinner_one]; exact h oneLp hone_mem, fun hint g hg ↦ ?_⟩
  rcases mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hg with ⟨Y, hY, rfl⟩
  rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, rfl⟩
  have hp0 : p = C (p.coeff 0) := by
    rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_zero_iff_isHomogeneous]
    exact (mem_harmonicSubmodule_iff.mp hp).1
  have hconst : sphereEval p = p.coeff 0 • oneC := by
    ext u; simp only [sphereEval_apply, smul_apply, oneC, map_one,
      one_apply, smul_eq_mul, mul_one]; conv_lhs => rw [hp0]; exact eval_C _
  rw [hconst, map_smul, inner_smul_left, conj_trivial, hinner_one, hint, mul_zero]

/-- Every spherical harmonic of degree `n ≥ 1` belongs to `sphereMeanZeroLp`. -/
theorem mem_sphereMeanZeroLp_of_mem_sphericalHarmonic {n : ℕ} (hn : 1 ≤ n)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n) : f ∈ sphereMeanZeroLp := by
  rw [sphereMeanZeroLp_def, Submodule.mem_orthogonal]
  exact fun g hg ↦ orthogonalFamily_sphericalHarmonicToSphereLpSubmodule (σ := Fin 3)
    (by omega : 0 ≠ n) ⟨g, hg⟩ ⟨f, hf⟩

/-- Index type for the pure-degree orthonormal basis of `sphereMeanZeroLp`. -/
abbrev SphereMeanZeroIndex : Type :=
  {idx : Σ d : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin 3) d)) //
    1 ≤ idx.1}

/-- Complete pure-degree orthonormal `HilbertBasis` of `sphereMeanZeroLp`. -/
def sphereMeanZeroHilbertBasis : HilbertBasis SphereMeanZeroIndex ℝ sphereMeanZeroLp :=
  let v : SphereMeanZeroIndex → sphereMeanZeroLp := fun i ↦
    ⟨sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) i.val,
      mem_sphereMeanZeroLp_of_mem_sphericalHarmonic i.property
        (sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin 3) i.val)⟩
  .mkOfOrthogonalEqBot (v := v)
    (show Orthonormal ℝ v from
      ⟨fun i ↦ (sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).orthonormal.1 i.val,
        fun i j hij ↦ (sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).orthonormal.2
          (Subtype.coe_ne_coe.mpr hij)⟩)
    (by
      rw [Submodule.eq_bot_iff]; intro x hx; rw [Submodule.mem_orthogonal] at hx
      apply Subtype.ext
      refine (sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr.injective ?_
      ext idx
      simp only [HilbertBasis.repr_apply_apply, ZeroMemClass.coe_zero, inner_zero_right]
      by_cases h0 : idx.1 = 0
      · exact (Submodule.mem_orthogonal _ _).mp x.property _ (by
          simpa only [h0] using sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin 3) idx)
      · exact hx _ (Submodule.subset_span ⟨⟨idx, by omega⟩, rfl⟩))

/-- Every element of `sphereMeanZeroHilbertBasis` belongs to its degree subspace (`idx.1.1 ≥ 1`). -/
theorem sphereMeanZeroHilbertBasis_mem (idx : SphereMeanZeroIndex) :
    (sphereMeanZeroHilbertBasis idx :
        Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) ∈
      sphericalHarmonicToSphereLpSubmodule (Fin 3) idx.val.1 := by
  rw [sphereMeanZeroHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin 3) idx.val

/-- Any bounded modal operator on $L^2(S^2)$ maps `sphereMeanZeroLp` into itself. -/
theorem mapsTo_sphereMeanZeroLp_of_modal
    {A : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    {c : ℕ → ℝ}
    (hA : ∀ (n : ℕ), ∀ f ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n, A f = c n • f)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ sphereMeanZeroLp) : A f ∈ sphereMeanZeroLp := by
  rw [sphereMeanZeroLp_def, Submodule.mem_orthogonal]; intro g hg
  let b := sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
  have hsum := ((b.hasSum_repr f).map A A.continuous).map (innerSL ℝ g) (innerSL ℝ g).continuous
  refine hsum.unique (hasSum_zero.congr_fun fun idx ↦ ?_)
  simp only [Function.comp_apply, innerSL_apply_apply, map_smul, HilbertBasis.repr_apply_apply,
    hA idx.1 (b idx) (sphericalHarmonicToSphereHilbertBasis_mem idx)]
  by_cases h0 : idx.1 = 0
  · rw [(Submodule.mem_orthogonal _ _).mp hf (b idx) (by
      simpa only [h0] using sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin 3) idx), zero_smul]
  · have horth : ⟪g, b idx⟫ = 0 :=
      orthogonalFamily_sphericalHarmonicToSphereLpSubmodule (σ := Fin 3) (Ne.symm h0)
        ⟨g, hg⟩ ⟨b idx, sphericalHarmonicToSphereHilbertBasis_mem idx⟩
    rw [horth, smul_zero, smul_zero]

/-- `sphereDoubleLayerOp` maps `sphereMeanZeroLp` into itself. -/
theorem sphereDoubleLayerOp_mem_sphereMeanZeroLp
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ sphereMeanZeroLp) : sphereDoubleLayerOp f ∈ sphereMeanZeroLp :=
  mapsTo_sphereMeanZeroLp_of_modal (fun _ _ ↦ sphereDoubleLayerOp_apply_of_mem_sphericalHarmonic) hf

/-- `concentricInnerOuterOp ρ hρ` maps `sphereMeanZeroLp` into itself. -/
theorem concentricInnerOuterOp_mem_sphereMeanZeroLp {ρ : ℝ} (hρ : |ρ| < 1)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ sphereMeanZeroLp) : concentricInnerOuterOp ρ hρ f ∈ sphereMeanZeroLp :=
  mapsTo_sphereMeanZeroLp_of_modal
    (fun _ _ ↦ concentricInnerOuterOp_apply_of_mem_sphericalHarmonic hρ) hf

/-- `concentricOuterInnerOp ρ hρ` maps `sphereMeanZeroLp` into itself. -/
theorem concentricOuterInnerOp_mem_sphereMeanZeroLp {ρ : ℝ} (hρ : |ρ| < 1)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ sphereMeanZeroLp) : concentricOuterInnerOp ρ hρ f ∈ sphereMeanZeroLp :=
  mapsTo_sphereMeanZeroLp_of_modal
    (fun _ _ ↦ concentricOuterInnerOp_apply_of_mem_sphericalHarmonic hρ) hf

/-- Double-layer integral operator restricted to `sphereMeanZeroLp`. -/
def sphereDoubleLayerMeanZeroOp : sphereMeanZeroLp →L[ℝ] sphereMeanZeroLp :=
  sphereDoubleLayerOp.restrict fun _ ↦ sphereDoubleLayerOp_mem_sphereMeanZeroLp

/-- Concentric inner-to-outer operator restricted to `sphereMeanZeroLp` (`|ρ| < 1`). -/
def concentricInnerOuterMeanZeroOp (ρ : ℝ) (hρ : |ρ| < 1) :
    sphereMeanZeroLp →L[ℝ] sphereMeanZeroLp :=
  (concentricInnerOuterOp ρ hρ).restrict fun _ ↦
    concentricInnerOuterOp_mem_sphereMeanZeroLp hρ

/-- Concentric outer-to-inner operator restricted to `sphereMeanZeroLp` (`|ρ| < 1`). -/
def concentricOuterInnerMeanZeroOp (ρ : ℝ) (hρ : |ρ| < 1) :
    sphereMeanZeroLp →L[ℝ] sphereMeanZeroLp :=
  (concentricOuterInnerOp ρ hρ).restrict fun _ ↦
    concentricOuterInnerOp_mem_sphereMeanZeroLp hρ

/-- Modal eigenvalue of `sphereDoubleLayerMeanZeroOp` on degree-$n$ harmonics (`n ≥ 1`). -/
theorem sphereDoubleLayerMeanZeroOp_apply_of_mem_sphericalHarmonic {n : ℕ} (hn : 1 ≤ n)
    {p : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n) :
    sphereDoubleLayerMeanZeroOp ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
      (1 / (2 * (2 * (n : ℝ) + 1))) • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ :=
  Subtype.ext (sphereDoubleLayerOp_apply_of_mem_sphericalHarmonic hp)

/-- Modal eigenvalue of `concentricInnerOuterMeanZeroOp ρ hρ` on degree-$n$ harmonics (`n ≥ 1`). -/
theorem concentricInnerOuterMeanZeroOp_apply_of_mem_sphericalHarmonic {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : |ρ| < 1) {p : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n) :
    concentricInnerOuterMeanZeroOp ρ hρ ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
      (-((n : ℝ) / (2 * (n : ℝ) + 1)) * ρ ^ (n - 1)) •
        ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ := by
  apply Subtype.ext; have h := concentricInnerOuterOp_apply_of_mem_sphericalHarmonic hρ hp
  rwa [ite_eq_right (by omega : n ≠ 0)] at h

/-- Modal eigenvalue of `concentricOuterInnerMeanZeroOp ρ hρ` on degree-$n$ harmonics (`n ≥ 1`). -/
theorem concentricOuterInnerMeanZeroOp_apply_of_mem_sphericalHarmonic {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : |ρ| < 1) {p : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n) :
    concentricOuterInnerMeanZeroOp ρ hρ ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
      (((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * ρ ^ n) •
        ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ :=
  Subtype.ext (concentricOuterInnerOp_apply_of_mem_sphericalHarmonic hρ hp)

/-- Two bounded linear maps on `sphereMeanZeroLp` agreeing on every harmonic mode `n ≥ 1` agree. -/
theorem eq_of_forall_mem_sphericalHarmonic_eq {S₁ S₂ : sphereMeanZeroLp →L[ℝ] sphereMeanZeroLp}
    (h : ∀ (n : ℕ) (hn : 1 ≤ n)
      (p : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
      S₁ ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
        S₂ ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩) : S₁ = S₂ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  let b := sphereMeanZeroHilbertBasis
  refine ((b.hasSum_repr x).map S₁ S₁.continuous).unique
    (((b.hasSum_repr x).map S₂ S₂.continuous).congr_fun fun idx ↦ ?_)
  simp only [Function.comp_apply, map_smul]; congr 1
  exact h idx.val.1 idx.property _ (sphereMeanZeroHilbertBasis_mem idx)

/-- Bounded modal multiplier operator on `sphereMeanZeroLp` acting by `μ n` on mode `n ≥ 1`. -/
def modalMeanZeroOp (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ n ≥ 1, |μ n| ≤ C) :
    sphereMeanZeroLp →L[ℝ] sphereMeanZeroLp :=
  sphereMeanZeroHilbertBasis.diagonal
    ⟨fun i : SphereMeanZeroIndex ↦ μ i.val.1, memℓp_infty ⟨C, by
      rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using hμ i.val.1 i.property⟩⟩

/-- Operator norm bound `‖modalMeanZeroOp μ hμ‖ ≤ C`. -/
theorem norm_modalMeanZeroOp_le (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ n ≥ 1, |μ n| ≤ C) :
    ‖modalMeanZeroOp μ hμ‖ ≤ C := by
  rw [modalMeanZeroOp, HilbertBasis.norm_diagonal]
  exact lp.norm_le_of_forall_le ((abs_nonneg (μ 1)).trans (hμ 1 le_rfl)) fun i ↦ by
    simpa [Real.norm_eq_abs] using hμ i.val.1 i.property

/-- Exact modal action of `modalMeanZeroOp μ hμ` on degree-$n$ spherical harmonics (`n ≥ 1`). -/
theorem modalMeanZeroOp_apply_of_mem_sphericalHarmonic (μ : ℕ → ℝ) {C : ℝ}
    (hμ : ∀ n ≥ 1, |μ n| ≤ C) {n : ℕ} (hn : 1 ≤ n)
    {p : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n) :
    modalMeanZeroOp μ hμ ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
      μ n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ := by
  refine sphereMeanZeroHilbertBasis.repr.injective ?_
  ext idx
  rw [modalMeanZeroOp, HilbertBasis.repr_diagonal, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  change μ idx.val.1 * _ = _
  by_cases heq : idx.val.1 = n
  · rw [heq]
  · have horth : ⟪sphereMeanZeroHilbertBasis idx,
        ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩⟫ = 0 :=
      orthogonalFamily_sphericalHarmonicToSphereLpSubmodule (σ := Fin 3) heq
        ⟨_, sphereMeanZeroHilbertBasis_mem idx⟩ ⟨p, hp⟩
    rw [HilbertBasis.repr_apply_apply, horth, mul_zero, mul_zero]

private lemma norm_blockOp_le_two_mul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A B C D : H →L[ℝ] H} {K : ℝ} (hK : 0 ≤ K)
    (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K) (hC : ‖C‖ ≤ K) (hD : ‖D‖ ≤ K) :
    ‖ContinuousLinearMap.blockOp A B C D‖ ≤ 2 * K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq_x : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = ‖x‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]
  have hpair (P Q : H →L[ℝ] H) (hP : ‖P‖ ≤ K) (hQ : ‖Q‖ ≤ K) :
      ‖P x.fst + Q x.snd‖ ^ 2 ≤ 2 * K ^ 2 * ‖x‖ ^ 2 := by
    have h1 : ‖P x.fst + Q x.snd‖ ≤ K * ‖x.fst‖ + K * ‖x.snd‖ := (norm_add_le _ _).trans <|
      add_le_add ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _)))
        ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))
    have h2 : (K * ‖x.fst‖ + K * ‖x.snd‖) ^ 2 ≤ 2 * K ^ 2 * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by
      nlinarith [sq_nonneg (K * ‖x.fst‖ - K * ‖x.snd‖)]
    rw [hsq_x] at h2; exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hsq : ‖ContinuousLinearMap.blockOp A B C D x‖ ^ 2 ≤ (2 * K * ‖x‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, ContinuousLinearMap.blockOp_apply]
    change ‖A x.fst + B x.snd‖ ^ 2 + ‖C x.fst + D x.snd‖ ^ 2 ≤ _
    linarith [hpair A B hA hB, hpair C D hC hD,
      show 2 * K ^ 2 * ‖x‖ ^ 2 + 2 * K ^ 2 * ‖x‖ ^ 2 = (2 * K * ‖x‖) ^ 2 by ring]
  nlinarith [norm_nonneg (ContinuousLinearMap.blockOp A B C D x),
    mul_nonneg (show 0 ≤ 2 * K by positivity) (norm_nonneg x)]

private lemma blockOp_modal_inv_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T11 T12 T21 T22 : H →L[ℝ] H} {a b c d : ℝ} (hΔ : a * d - b * c ≠ 0) {p q : H}
    (h11p : T11 p = a • p) (h11q : T11 q = a • q) (h12p : T12 p = b • p) (h12q : T12 q = b • q)
    (h21p : T21 p = c • p) (h21q : T21 q = c • q) (h22p : T22 p = d • p) (h22q : T22 q = d • q) :
    let Ainv : Matrix (Fin 2) (Fin 2) ℝ := (a * d - b * c)⁻¹ • ![![d, -b], ![-c, a]]
    ContinuousLinearMap.blockOp T11 T12 T21 T22
      (WithLp.toLp 2 (Ainv 0 0 • p + Ainv 0 1 • q, Ainv 1 0 • p + Ainv 1 1 • q)) =
      WithLp.toLp 2 (p, q) := by
  intro Ainv
  set Δ := (a * d - b * c)⁻¹
  have h00 : Ainv 0 0 = Δ * d := rfl; have h01 : Ainv 0 1 = Δ * (-b) := rfl
  have h10 : Ainv 1 0 = Δ * (-c) := rfl; have h11 : Ainv 1 1 = Δ * a := rfl
  rw [ContinuousLinearMap.blockOp_apply]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · change T11 (Ainv 0 0 • p + Ainv 0 1 • q) + T12 (Ainv 1 0 • p + Ainv 1 1 • q) = p
    simp only [map_add, map_smul, h11p, h11q, h12p, h12q, smul_smul, h00, h01, h10, h11]
    rw [add_add_add_comm, ← add_smul, ← add_smul,
      show Δ * d * a + Δ * -c * b = 1 by dsimp [Δ]; field_simp [hΔ]; ring,
      show Δ * -b * a + Δ * a * b = 0 by ring, one_smul, zero_smul, add_zero]
  · change T21 (Ainv 0 0 • p + Ainv 0 1 • q) + T22 (Ainv 1 0 • p + Ainv 1 1 • q) = q
    simp only [map_add, map_smul, h21p, h21q, h22p, h22q, smul_smul, h00, h01, h10, h11]
    rw [add_add_add_comm, ← add_smul, ← add_smul,
      show Δ * d * c + Δ * -c * d = 0 by ring,
      show Δ * -b * c + Δ * a * d = 1 by dsimp [Δ]; field_simp [hΔ]; ring,
      zero_smul, one_smul, zero_add]

private lemma blockOp_comp_eq_id {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P Q : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    {A11 A12 A21 A22 B11 B12 B21 B22 : H →L[ℝ] H}
    (hP : P = ContinuousLinearMap.blockOp A11 A12 A21 A22)
    (hQ : Q = ContinuousLinearMap.blockOp B11 B12 B21 B22)
    (h11 : A11 ∘L B11 + A12 ∘L B21 = .id ℝ H) (h12 : A11 ∘L B12 + A12 ∘L B22 = 0)
    (h21 : A21 ∘L B11 + A22 ∘L B21 = 0) (h22 : A21 ∘L B12 + A22 ∘L B22 = .id ℝ H) :
    P ∘L Q = ContinuousLinearMap.id ℝ _ := by
  rw [hP, hQ, ContinuousLinearMap.blockOp_comp_blockOp, h11, h12, h21, h22,
    ContinuousLinearMap.blockOp_id]

private lemma modal_comp_add_comp_eq_smul_id
    {A1 A2 B1 B2 : sphereMeanZeroLp →L[ℝ] sphereMeanZeroLp} {α1 α2 β1 β2 : ℕ → ℝ} {s : ℝ}
    (hA1 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
      A1 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
        α1 n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩)
    (hA2 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
      A2 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
        α2 n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩)
    (hB1 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
      B1 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
        β1 n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩)
    (hB2 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
      B2 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
        β2 n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩)
    (hs : ∀ n ≥ 1, α1 n * β1 n + α2 n * β2 n = s) :
    A1 ∘L B1 + A2 ∘L B2 = s • ContinuousLinearMap.id ℝ sphereMeanZeroLp :=
  eq_of_forall_mem_sphericalHarmonic_eq fun n hn u hu ↦ by
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      hB1 n hn u hu, hB2 n hn u hu, map_smul, hA1 n hn u hu, hA2 n hn u hu, smul_smul, ← add_smul,
      mul_comm (β1 n), mul_comm (β2 n), hs n hn]

section ModalBlock

variable (T : WithLp 2 (sphereMeanZeroLp × sphereMeanZeroLp) →L[ℝ]
    WithLp 2 (sphereMeanZeroLp × sphereMeanZeroLp)) (a b c d : ℕ → ℝ) (M δ : ℝ)
  (h11 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
    T.blockEntry11 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
      a n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩)
  (h12 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
    T.blockEntry12 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
      b n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩)
  (h21 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
    T.blockEntry21 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
      c n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩)
  (h22 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
    T.blockEntry22 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
      d n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩)
  (hbound : ∀ n ≥ 1, |a n| ≤ M ∧ |b n| ≤ M ∧ |c n| ≤ M ∧ |d n| ≤ M)
  (hδ : 0 < δ) (hdet : ∀ n ≥ 1, δ ≤ |a n * d n - b n * c n|)

/-- Explicit bounded modal $2 \times 2$ inverse operator on $L_0^2(S^2) \times L_0^2(S^2)$. -/
def modalBlockInverse :
    WithLp 2 (sphereMeanZeroLp × sphereMeanZeroLp) →L[ℝ]
      WithLp 2 (sphereMeanZeroLp × sphereMeanZeroLp) :=
  let hM : 0 ≤ M := (abs_nonneg (a 1)).trans (hbound 1 le_rfl).1
  let hdiv (f : ℕ → ℝ) (hf : ∀ n ≥ 1, |f n| ≤ M) :
      ∀ n ≥ 1, |f n / (a n * d n - b n * c n)| ≤ M / δ := fun n hn ↦ by
    rw [abs_div]; exact div_le_div₀ hM (hf n hn) hδ (hdet n hn)
  ContinuousLinearMap.blockOp
    (modalMeanZeroOp (fun n ↦ d n / (a n * d n - b n * c n))
      (hdiv d fun n hn ↦ (hbound n hn).2.2.2))
    (modalMeanZeroOp (fun n ↦ -b n / (a n * d n - b n * c n))
      (hdiv (fun n ↦ -b n) fun n hn ↦ by rw [abs_neg]; exact (hbound n hn).2.1))
    (modalMeanZeroOp (fun n ↦ -c n / (a n * d n - b n * c n))
      (hdiv (fun n ↦ -c n) fun n hn ↦ by rw [abs_neg]; exact (hbound n hn).2.2.1))
    (modalMeanZeroOp (fun n ↦ a n / (a n * d n - b n * c n))
      (hdiv a fun n hn ↦ (hbound n hn).1))

/-- Operator norm bound `‖modalBlockInverse ...‖ ≤ 2 * M / δ`. -/
theorem norm_modalBlockInverse_le :
    ‖modalBlockInverse a b c d M δ hbound hδ hdet‖ ≤ 2 * M / δ := by
  have hM : 0 ≤ M := (abs_nonneg (a 1)).trans (hbound 1 le_rfl).1
  exact (norm_blockOp_le_two_mul (div_nonneg hM hδ.le) (norm_modalMeanZeroOp_le _ _)
    (norm_modalMeanZeroOp_le _ _) (norm_modalMeanZeroOp_le _ _)
    (norm_modalMeanZeroOp_le _ _)).trans_eq (by ring)

include h11 h12 h21 h22 in
/-- Right inverse identity `T ∘L modalBlockInverse ... = id`. -/
theorem comp_modalBlockInverse_eq_id :
    T ∘L modalBlockInverse a b c d M δ hbound hδ hdet = ContinuousLinearMap.id ℝ _ := by
  have hΔ (n : ℕ) (hn : 1 ≤ n) : a n * d n - b n * c n ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le hδ (hdet n hn))
  let m μ C hμ n hn p hp := @modalMeanZeroOp_apply_of_mem_sphericalHarmonic μ C hμ n hn p hp
  refine blockOp_comp_eq_id (ContinuousLinearMap.blockOp_blockEntries T).symm rfl ?_ ?_ ?_ ?_
  · exact (modal_comp_add_comp_eq_smul_id h11 h12 (m _ _ _) (m _ _ _)
      fun n hn ↦ by rw [← div_self (hΔ n hn)]; ring).trans (one_smul _ _)
  · exact (modal_comp_add_comp_eq_smul_id h11 h12 (m _ _ _) (m _ _ _)
      fun _ _ ↦ by ring).trans (zero_smul _ _)
  · exact (modal_comp_add_comp_eq_smul_id h21 h22 (m _ _ _) (m _ _ _)
      fun _ _ ↦ by ring).trans (zero_smul _ _)
  · exact (modal_comp_add_comp_eq_smul_id h21 h22 (m _ _ _) (m _ _ _)
      fun n hn ↦ by rw [← div_self (hΔ n hn)]; ring).trans (one_smul _ _)

include h11 h12 h21 h22 in
/-- Left inverse identity `modalBlockInverse ... ∘L T = id`. -/
theorem modalBlockInverse_comp_eq_id :
    modalBlockInverse a b c d M δ hbound hδ hdet ∘L T = ContinuousLinearMap.id ℝ _ := by
  have hΔ (n : ℕ) (hn : 1 ≤ n) : a n * d n - b n * c n ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le hδ (hdet n hn))
  let m μ C hμ n hn p hp := @modalMeanZeroOp_apply_of_mem_sphericalHarmonic μ C hμ n hn p hp
  refine blockOp_comp_eq_id rfl (ContinuousLinearMap.blockOp_blockEntries T).symm ?_ ?_ ?_ ?_
  · exact (modal_comp_add_comp_eq_smul_id (m _ _ _) (m _ _ _) h11 h21
      fun n hn ↦ by rw [← div_self (hΔ n hn)]; ring).trans (one_smul _ _)
  · exact (modal_comp_add_comp_eq_smul_id (m _ _ _) (m _ _ _) h12 h22
      fun _ _ ↦ by ring).trans (zero_smul _ _)
  · exact (modal_comp_add_comp_eq_smul_id (m _ _ _) (m _ _ _) h11 h21
      fun _ _ ↦ by ring).trans (zero_smul _ _)
  · exact (modal_comp_add_comp_eq_smul_id (m _ _ _) (m _ _ _) h12 h22
      fun n hn ↦ by rw [← div_self (hΔ n hn)]; ring).trans (one_smul _ _)

/-- **Modal $2 \times 2$ block invertibility on $L_0^2(S^2) \times L_0^2(S^2)$**: a bounded block
operator acting on every mode `n ≥ 1` by a $2 \times 2$ scalar matrix with uniformly bounded
entries and determinant bounded away from zero promotes to a `ContinuousLinearEquiv`. -/
def modalBlockContinuousLinearEquiv :
    WithLp 2 (sphereMeanZeroLp × sphereMeanZeroLp) ≃L[ℝ]
      WithLp 2 (sphereMeanZeroLp × sphereMeanZeroLp) :=
  ContinuousLinearEquiv.ofContinuousLinearMap T (modalBlockInverse a b c d M δ hbound hδ hdet)
    (comp_modalBlockInverse_eq_id T a b c d M δ h11 h12 h21 h22 hbound hδ hdet)
    (modalBlockInverse_comp_eq_id T a b c d M δ h11 h12 h21 h22 hbound hδ hdet)

/-- The underlying forward map of `modalBlockContinuousLinearEquiv` is `T`. -/
@[simp, grind =]
theorem toContinuousLinearMap_modalBlockContinuousLinearEquiv :
    (modalBlockContinuousLinearEquiv T a b c d M δ h11 h12 h21 h22 hbound hδ hdet
      ).toContinuousLinearMap = T := rfl

/-- The underlying inverse map of `modalBlockContinuousLinearEquiv` is `modalBlockInverse`. -/
@[simp, grind =]
theorem toContinuousLinearMap_modalBlockContinuousLinearEquiv_symm :
    (modalBlockContinuousLinearEquiv T a b c d M δ h11 h12 h21 h22 hbound hδ hdet
      ).symm.toContinuousLinearMap = modalBlockInverse a b c d M δ hbound hδ hdet := rfl

/-- Exact modal action of `(modalBlockContinuousLinearEquiv ...).symm` on degree-$n$ spherical
harmonics (`n ≥ 1`): it acts by `(a n * d n - b n * c n)⁻¹ • ![![d n, -b n], ![-c n, a n]]`. -/
theorem modalBlockContinuousLinearEquiv_symm_apply_of_mem_sphericalHarmonic
    {n : ℕ} (hn : 1 ≤ n)
    {p q : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n)
    (hq : q ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n) :
    let e := modalBlockContinuousLinearEquiv T a b c d M δ h11 h12 h21 h22 hbound hδ hdet
    let Ainv : Matrix (Fin 2) (Fin 2) ℝ :=
      (a n * d n - b n * c n)⁻¹ • ![![d n, -b n], ![-c n, a n]]
    let p₀ : sphereMeanZeroLp := ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩
    let q₀ : sphereMeanZeroLp := ⟨q, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hq⟩
    e.symm (WithLp.toLp 2 (p₀, q₀)) =
      WithLp.toLp 2 (Ainv 0 0 • p₀ + Ainv 0 1 • q₀, Ainv 1 0 • p₀ + Ainv 1 1 • q₀) := by
  intro e Ainv p₀ q₀
  have hΔ : a n * d n - b n * c n ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ (hdet n hn))
  refine e.symm_apply_eq.mpr ?_
  change WithLp.toLp 2 (p₀, q₀) = T _
  rw [← ContinuousLinearMap.blockOp_blockEntries T]
  exact (blockOp_modal_inv_apply hΔ (h11 n hn p hp) (h11 n hn q hq) (h12 n hn p hp)
    (h12 n hn q hq) (h21 n hn p hp) (h21 n hn q hq) (h22 n hn p hp) (h22 n hn q hq)).symm

/-- Quantitative operator norm bound on the inverse of `modalBlockContinuousLinearEquiv`:
`‖e.symm.toContinuousLinearMap‖ ≤ 2 * M / δ`. -/
theorem norm_modalBlockContinuousLinearEquiv_symm_le :
    ‖(modalBlockContinuousLinearEquiv T a b c d M δ h11 h12 h21 h22 hbound hδ hdet
      ).symm.toContinuousLinearMap‖ ≤ 2 * M / δ := by
  rw [toContinuousLinearMap_modalBlockContinuousLinearEquiv_symm]
  exact norm_modalBlockInverse_le a b c d M δ hbound hδ hdet

end ModalBlock

end MeanZeroAndModalBlock

/-! ### Section 4: Non-vacuity witness for concentric modal block inversion -/

section Witness

/-- Concrete non-vacuity witness instantiating `modalBlockContinuousLinearEquiv` at `ρ = 1 / 2`:
`[[I, K_io(1/2)], [K_oi(1/2), I]]` is invertible on $L_0^2(S^2) \times L_0^2(S^2)$ with inverse
norm at most `2`. -/
theorem concentricHalfBlockEquiv_norm_symm_le :
    let hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
    let T : WithLp 2 (sphereMeanZeroLp × sphereMeanZeroLp) →L[ℝ]
        WithLp 2 (sphereMeanZeroLp × sphereMeanZeroLp) :=
      ContinuousLinearMap.blockOp (.id ℝ sphereMeanZeroLp)
        (concentricInnerOuterMeanZeroOp (1 / 2) hρ)
        (concentricOuterInnerMeanZeroOp (1 / 2) hρ) (.id ℝ sphereMeanZeroLp)
    ∃ e : WithLp 2 (sphereMeanZeroLp × sphereMeanZeroLp) ≃L[ℝ]
        WithLp 2 (sphereMeanZeroLp × sphereMeanZeroLp),
      e.toContinuousLinearMap = T ∧ ‖e.symm.toContinuousLinearMap‖ ≤ 2 := by
  intro hρ T
  let a : ℕ → ℝ := fun _ ↦ 1
  let b : ℕ → ℝ := fun n ↦ -((n : ℝ) / (2 * (n : ℝ) + 1)) * (1 / 2 : ℝ) ^ (n - 1)
  let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * (1 / 2 : ℝ) ^ n
  have h11 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
      T.blockEntry11 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
        a n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ :=
    fun _ _ _ _ ↦ by simp [T, a]
  have h12 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
      T.blockEntry12 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
        b n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ := fun _ hn _ hp ↦ by
    simpa [T, b] using concentricInnerOuterMeanZeroOp_apply_of_mem_sphericalHarmonic hn hρ hp
  have h21 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
      T.blockEntry21 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
        c n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ := fun _ hn _ hp ↦ by
    simpa [T, c] using concentricOuterInnerMeanZeroOp_apply_of_mem_sphericalHarmonic hn hρ hp
  have h22 : ∀ n (hn : 1 ≤ n) p (hp : p ∈ sphericalHarmonicToSphereLpSubmodule (Fin 3) n),
      T.blockEntry22 ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ =
        a n • ⟨p, mem_sphereMeanZeroLp_of_mem_sphericalHarmonic hn hp⟩ :=
    fun _ _ _ _ ↦ by simp [T, a]
  have hbound : ∀ n ≥ 1, |a n| ≤ 1 ∧ |b n| ≤ 1 ∧ |c n| ≤ 1 ∧ |a n| ≤ 1 := fun n _ ↦ by
    have hfrac (k : ℝ) (hk : 0 ≤ k) (hle : k ≤ 2 * (n : ℝ) + 1) (m : ℕ) :
        k / (2 * (n : ℝ) + 1) * (1 / 2 : ℝ) ^ m ≤ 1 :=
      (mul_le_mul ((div_le_one (by positivity)).mpr hle)
        (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) zero_le_one).trans_eq (mul_one 1)
    refine ⟨by simp [a], ?_, ?_, by simp [a]⟩
    · dsimp only [b]
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact hfrac n (Nat.cast_nonneg n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (n - 1)
    · dsimp only [c]; rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact hfrac ((n : ℝ) + 1) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) n
  have hdet : ∀ n ≥ 1, (1 : ℝ) ≤ |a n * a n - b n * c n| := fun n _ ↦
    (by dsimp only [a, b, c]
        have : 0 ≤ ((n : ℝ) / (2 * (n : ℝ) + 1)) * (1 / 2 : ℝ) ^ (n - 1) *
            (((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) := by positivity
        linarith : (1 : ℝ) ≤ a n * a n - b n * c n).trans (le_abs_self _)
  refine ⟨modalBlockContinuousLinearEquiv T a b c a 1 1 h11 h12 h21 h22 hbound zero_lt_one hdet,
    rfl, ?_⟩
  simpa using norm_modalBlockContinuousLinearEquiv_symm_le T a b c a 1 1
    h11 h12 h21 h22 hbound zero_lt_one hdet

end Witness

end MvPolynomial
