/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachLocalTheory.SteinhausMoment
public import PaperLib.Analysis.BanachLocalTheory.SteinhausSawaLarge

import PaperLib.Analysis.BanachLocalTheory.SteinhausSawaTail
import PaperLib.Analysis.CompactAbelianProjection.BesselEllOne
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sawa's Sharp $L^1$--$L^2$ Steinhaus Khintchine Inequality

This module completes the proof of Sawa's sharp $L^1$--$L^2$ Steinhaus Khintchine theorem
(`sawa_steinhaus_lower_bound`):
$$\frac{\sqrt{\pi}}{2} \|a\|_{\ell_2} \le \mathcal{S}_1(a) \le \|a\|_{\ell_2}$$
for every finite scalar family $a : \iota \to \mathbb{C}$, proved under standard Lean axioms,
together with asymptotic sharpness (`sawa_steinhaus_sharp_asymptotic`) and optimality of the
constant $S_2 = 2/\sqrt{\pi}$ (`not_forall_sawa_steinhaus_const_lt`).

The dominant-coordinate case ($b_{i_0} \ge 4/5$) is proved in `SteinhausSawaLarge`, and canonical
Taylor, Sonine, and Kluyver bounds are proved in `SteinhausSawaTail`. This module proves the
small-coordinate case ($\forall i,\, b_i \le 4/5$) by Kluyver's formula, weighted AM--GM reduction
to $\int_0^\infty (e^{-p u^2 / 4} - |J_0(u)|^p) u^{-2}\,du \ge 0$ for all $p \ge 25/16$, nine
rational polynomial interval checks on $[25/16, 10]$, and an explicit comparison for $p \ge 10$.

## Main declarations

- `PaperLib.Analysis.BanachLocalTheory.sawa_steinhaus_lower_bound`:
  $\frac{\sqrt{\pi}}{2} \|a\|_{\ell_2} \le \mathcal{S}_1(a)$.
- `PaperLib.Analysis.BanachLocalTheory.norm_toLp_two_le_sawaConst_mul_steinhausMoment_one`:
  $\|a\|_{\ell_2} \le S_2 \, \mathcal{S}_1(a)$.
- `PaperLib.Analysis.BanachLocalTheory.sawa_steinhaus_l1_l2_bounds`: combined two-sided bounds.
- `PaperLib.Analysis.BanachLocalTheory.sawa_steinhaus_sharp_asymptotic`:
  $\lim_{n \to \infty} \mathcal{S}_1(n^{-1/2} \mathbf{1}_n) = \sqrt{\pi} / 2$.
- `PaperLib.Analysis.BanachLocalTheory.not_forall_sawa_steinhaus_const_lt`: no $C < S_2$ holds.

## References

- J. Sawa, *The best constant in the Khintchine inequality for complex Steinhaus variables, the
  case $p = 1$*, Studia Mathematica 81 (1985), 107–126.
- H. König, *On the best constants in the Khintchine inequality for Steinhaus variables*, Israel
  J. Math. 203 (2014), 23–57.
- T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer (2016).
* Nicolás Caro-Montoya, Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, *The sharp constants in
  the real anisotropic Littlewood's $\boldsymbol{4 / 3}$ inequality and applications*,
  arXiv:2407.06804 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology BanachLocalTheory
open scoped BigOperators ENNReal NNReal Real

namespace PaperLib.Analysis.BanachLocalTheory

section Sawa

private lemma besselJ_zero_poly_bounds_four {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    1 - u ^ 2 / 4 + u ^ 4 / 64 - u ^ 6 / 2304 ≤ Real.besselJ 0 u ∧
    Real.besselJ 0 u ≤ 1 - u ^ 2 / 4 + u ^ 4 / 64 - u ^ 6 / 2304 + u ^ 8 / 147456 := by
  have hb := besselJ_zero_poly_bounds 1 hu0 (by norm_num; linarith)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at hb
  norm_num at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma besselJ_one_two_bounds :
    0 ≤ Real.besselJ 1 2 ∧ Real.besselJ 1 2 ≤ 7 / 12 := by
  have h1 := Real.besselJ_natCast_bounds_of_mem_Icc 1 (t := 2) (by constructor <;> norm_num)
  refine ⟨by norm_num at h1; linarith, ?_⟩
  let c : ℕ → ℝ := fun r ↦ 1 / ((r.factorial : ℝ) * ((r + 1).factorial : ℝ))
  have hc_sum : HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r * c r) (Real.besselJ 1 2) := by
    have h := Real.hasSum_besselJ_natCast 1 2
    rw [Nat.cast_one] at h
    refine h.congr_fun fun r ↦ ?_
    simp only [c, show (2 / 2 : ℝ) = 1 by norm_num, one_pow, one_div]
    ring
  have hc_anti : ∀ r : ℕ, c (r + 1) ≤ c r := fun r ↦ by
    dsimp [c]
    gcongr <;> omega
  have hb := (alternating_hasSum_partial_bounds hc_sum hc_anti 1).2
  have hs3 : ∑ r ∈ Finset.range 3, (-1 : ℝ) ^ r * c r = 7 / 12 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c,
      Nat.factorial]
    norm_num
  norm_num at hb
  linarith

private lemma besselJ_zero_sq_le_of_two_le {u : ℝ} (hu : 2 ≤ u) :
    Real.besselJ 0 u ^ 2 ≤ 29 / 72 := by
  have hanti := besselJ_zero_sq_add_one_sq_antitone (by norm_num : (2 : ℝ) ∈ Set.Ici (0 : ℝ))
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ u)) hu
  have hJ0 : Real.besselJ 0 2 ^ 2 ≤ 1 / 16 := by
    have hb := Real.besselJ_zero_bounds_of_abs_le_two (t := 2) (by norm_num)
    have h0 : 0 ≤ Real.besselJ 0 2 := by linarith
    have h4 : Real.besselJ 0 2 ≤ 1 / 4 := by linarith
    nlinarith
  have hJ1 : Real.besselJ 1 2 ^ 2 ≤ 49 / 144 := by
    have hb := besselJ_one_two_bounds
    nlinarith
  linarith [sq_nonneg (Real.besselJ 1 u)]

private def polyAdd (p q : List ℚ) : List ℚ :=
  match p, q with
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private def polyScale (c : ℚ) (p : List ℚ) : List ℚ :=
  p.map (c * ·)

private def polyMul (p q : List ℚ) : List ℚ :=
  match p with
  | [] => []
  | a :: p => polyAdd (polyScale a q) (0 :: polyMul p q)

private def polyPow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

private def polyEval (p : List ℚ) (z : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: p => (a : ℝ) + z * polyEval p z

private def polyInt0R (p : List ℚ) (R : ℚ) (k : ℕ := 0) : ℚ :=
  match p with
  | [] => 0
  | a :: p => a * R ^ (2 * k + 1) / (2 * k + 1) + polyInt0R p R (k + 1)

private lemma polyEval_polyAdd (p q : List ℚ) (z : ℝ) :
    polyEval (polyAdd p q) z = polyEval p z + polyEval q z := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q => simp [polyAdd, polyEval, ih]; ring

private lemma polyEval_polyScale (c : ℚ) (p : List ℚ) (z : ℝ) :
    polyEval (polyScale c p) z = (c : ℝ) * polyEval p z := by
  dsimp [polyScale]
  induction p with
  | nil => simp [polyEval]
  | cons a p ih => simp [polyEval, ih]; ring

private lemma polyEval_polyMul (p q : List ℚ) (z : ℝ) :
    polyEval (polyMul p q) z = polyEval p z * polyEval q z := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a p ih =>
    simp [polyMul, polyEval, polyEval_polyAdd, polyEval_polyScale, ih]; ring

private lemma polyEval_polyPow (p : List ℚ) (n : ℕ) (z : ℝ) :
    polyEval (polyPow p n) z = (polyEval p z) ^ n := by
  induction n with
  | zero => simp [polyPow, polyEval]
  | succ n ih => simp [polyPow, polyEval_polyMul, ih, pow_succ']

private lemma continuous_polyEval (p : List ℚ) : Continuous (fun z : ℝ ↦ polyEval p z) := by
  induction p with
  | nil => simp only [polyEval]; exact continuous_const
  | cons a p ih => simp only [polyEval]; exact continuous_const.add (continuous_id.mul ih)

private lemma integral_pow_mul_polyEval_sq (p : List ℚ) (R : ℚ) (k : ℕ) :
    ∫ u in (0 : ℝ)..(R : ℝ), u ^ (2 * k) * polyEval p (u ^ 2) = (polyInt0R p R k : ℝ) := by
  induction p generalizing k with
  | nil => simp [polyEval, polyInt0R]
  | cons a p ih =>
    have hmul : (fun u : ℝ ↦ u ^ (2 * k) * polyEval (a :: p) (u ^ 2)) =
        fun u : ℝ ↦ (a : ℝ) * u ^ (2 * k) + u ^ (2 * (k + 1)) * polyEval p (u ^ 2) := by
      ext u; simp only [polyEval, pow_add, pow_mul]; ring
    have hcont (m : ℕ) (q : List ℚ) :
        Continuous (fun u : ℝ ↦ u ^ (2 * m) * polyEval q (u ^ 2)) :=
      (continuous_pow (2 * m)).mul ((continuous_polyEval q).comp (continuous_pow 2))
    rw [hmul, intervalIntegral.integral_add
      (((continuous_pow (2 * k)).const_mul (a : ℝ)).intervalIntegrable 0 R)
      ((hcont (k + 1) p).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero (2 * k)),
      sub_zero, ih (k + 1), polyInt0R]
    push_cast; ring

private lemma integral_polyEval_sq (p : List ℚ) (R : ℚ) :
    ∫ u in (0 : ℝ)..(R : ℝ), polyEval p (u ^ 2) = (polyInt0R p R : ℝ) := by
  simpa using integral_pow_mul_polyEval_sq p R 0

private def taylorListAux (c : ℚ) (k : ℕ) (term : ℚ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => term :: taylorListAux c (k + 1) (term * (-c) / (k + 1 : ℚ)) n

private def taylorNegPoly (c : ℚ) (m : ℕ) : List ℚ :=
  taylorListAux c 0 1 (m + 1)

private lemma polyEval_taylorListAux (c : ℚ) (k n : ℕ) (z : ℝ) :
    polyEval (taylorListAux c k ((-c) ^ k / (k.factorial : ℚ)) n) z =
      ∑ j ∈ Finset.range n, ((-c : ℝ) ^ (k + j) / ((k + j).factorial : ℝ)) * z ^ j := by
  induction n generalizing k with
  | zero => simp [taylorListAux, polyEval]
  | succ n ih =>
    have hstep : ((-c) ^ k / (k.factorial : ℚ)) * (-c) / (k + 1 : ℚ) =
        (-c) ^ (k + 1) / ((k + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hfac, hk1]
    rw [taylorListAux, polyEval, hstep, ih (k + 1), Finset.sum_range_succ']
    simp only [pow_zero, mul_one, add_zero, Finset.mul_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show k + 1 + j = k + (j + 1) by ring, pow_succ']
    ring

private lemma polyEval_taylorNegPoly (c : ℚ) (m : ℕ) (z : ℝ) :
    polyEval (taylorNegPoly c m) z = taylorExpNeg m ((c : ℝ) * z) := by
  have h0 := polyEval_taylorListAux c 0 (m + 1) z
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add] at h0
  rw [taylorNegPoly, h0]
  change _ = ∑ k ∈ Finset.range (m + 1), (-((c : ℝ) * z)) ^ k / (k.factorial : ℝ)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_mul_eq_mul_div, ← mul_pow, show -(c : ℝ) * z = -((c : ℝ) * z) by ring]

private lemma integrableOn_one_div_sq {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun u : ℝ ↦ (1 : ℝ) / u ^ 2) (Ioi R) := by
  simpa using integrableOn_exp_neg_div_sq 0 hR le_rfl

private lemma integral_one_div_sq_Ioi {R : ℝ} (hR : 0 < R) :
    ∫ u in Ioi R, (1 : ℝ) / u ^ 2 = R⁻¹ := by
  have hc : ∫ u in Ioi R, (1 : ℝ) / u ^ 2 = ∫ u in Ioi R, u ^ (-2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hR.trans hu).le,
        Real.rpow_natCast, one_div]
  rw [hc, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
  norm_num [Real.rpow_neg_one]

private lemma besselJ_zero_tail_sq_le :
    ∫ t in Ioi (23 / 10 : ℝ), Real.besselJ 0 t ^ 2 / t ^ 2 ≤ 29 / 1250 := by
  let Rq : ℚ := 23 / 10
  let R : ℝ := Rq
  have hR_pos : (0 : ℝ) < R := by norm_num [R, Rq]
  have hint_all : IntegrableOn (fun t : ℝ ↦ (1 - Real.besselJ 0 t ^ 2) / t ^ 2) (Ioi 0) := by
    simpa [sq] using integrableOn_Ioi_one_sub_prod_besselJ_zero_div_sq (fun _ : Fin 2 ↦ (1 : ℂ))
  have hsplit : ∫ t in Ioi (0 : ℝ), (1 - Real.besselJ 0 t ^ 2) / t ^ 2 =
      (∫ t in Ioc (0 : ℝ) R, (1 - Real.besselJ 0 t ^ 2) / t ^ 2) +
      ∫ t in Ioi R, (1 - Real.besselJ 0 t ^ 2) / t ^ 2 := by
    rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hR_pos.le))]
  have htail_sub : ∫ t in Ioi R, (1 - Real.besselJ 0 t ^ 2) / t ^ 2 =
      10 / 23 - ∫ t in Ioi R, Real.besselJ 0 t ^ 2 / t ^ 2 := by
    have hfun : (fun t : ℝ ↦ (1 - Real.besselJ 0 t ^ 2) / t ^ 2) =
        fun t : ℝ ↦ 1 / t ^ 2 - Real.besselJ 0 t ^ 2 / t ^ 2 := funext fun t ↦ sub_div _ _ _
    rw [hfun, integral_sub (integrableOn_one_div_sq hR_pos)
      (integrableOn_besselJ_zero_sq_div_sq hR_pos), integral_one_div_sq_Ioi hR_pos]
    norm_num [R, Rq]
  let P3 : List ℚ := [1, -1 / 4, 1 / 64, -1 / 2304]
  let P3head : List ℚ := (polyAdd [1] (polyScale (-1) (polyPow P3 2))).tail
  have hP3_sq {t : ℝ} (ht : t ≠ 0) :
      (1 - (polyEval P3 (t ^ 2)) ^ 2) / t ^ 2 = polyEval P3head (t ^ 2) := by
    have h0 : polyAdd [1] (polyScale (-1) (polyPow P3 2)) = 0 :: P3head := by
      simp [P3head, P3, polyAdd, polyScale, polyMul, polyPow]
    have h1 : 1 - (polyEval P3 (t ^ 2)) ^ 2 = t ^ 2 * polyEval P3head (t ^ 2) := by
      calc 1 - (polyEval P3 (t ^ 2)) ^ 2
          = polyEval (polyAdd [1] (polyScale (-1) (polyPow P3 2))) (t ^ 2) := by
            simp [polyEval_polyAdd, polyEval_polyScale, polyEval_polyPow, polyEval]; ring
        _ = polyEval (0 :: P3head) (t ^ 2) := by rw [h0]
        _ = t ^ 2 * polyEval P3head (t ^ 2) := by simp [polyEval]
    rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)]
  have hhead_le : ∫ t in Ioc (0 : ℝ) R, (1 - Real.besselJ 0 t ^ 2) / t ^ 2 ≤
      (polyInt0R P3head Rq : ℝ) := by
    rw [← intervalIntegral.integral_of_le hR_pos.le, ← integral_polyEval_sq P3head Rq]
    have hint_P3head : Continuous (fun u : ℝ ↦ polyEval P3head (u ^ 2)) :=
      (continuous_polyEval P3head).comp (continuous_pow 2)
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR_pos.le
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).2
        (hint_all.mono_set Ioc_subset_Ioi_self))
      (hint_P3head.intervalIntegrable 0 R) fun t ht ↦ ?_
    have hJb := besselJ_zero_poly_bounds_four ht.1.le
      (by linarith [ht.2, show R ≤ 4 by norm_num [R, Rq]])
    have hP3_eq : polyEval P3 (t ^ 2) = 1 - t ^ 2 / 4 + t ^ 4 / 64 - t ^ 6 / 2304 := by
      simp [P3, polyEval]; ring
    have hP3_nn : 0 ≤ polyEval P3 (t ^ 2) := by
      rw [hP3_eq]
      have htR : t ≤ 23 / 10 := le_trans ht.2.le (by norm_num [R, Rq])
      have hx_le : t ^ 2 / 4 ≤ 1.33 := by nlinarith [ht.1]
      nlinarith [sq_nonneg (t ^ 2 / 4 - 1), sq_nonneg t]
    have hsq_le : (polyEval P3 (t ^ 2)) ^ 2 ≤ Real.besselJ 0 t ^ 2 := by
      have := hJb.1; rw [← hP3_eq] at this; nlinarith
    rw [← hP3_sq ht.1.ne']
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  have hrat_q : polyInt0R P3head Rq ≤ (861644 / 1000000 : ℚ) := by
    simp only [P3head, P3, Rq, polyInt0R, polyAdd, polyScale, polyMul, polyPow, List.map,
      List.tail]
    norm_num
  have hrat : (polyInt0R P3head Rq : ℝ) ≤ (861644 / 1000000 : ℝ) := by
    have hr := Rat.cast_le (K := ℝ).2 hrat_q; push_cast at hr; exact hr
  have hpi : 4 / 3.1416 ≤ 4 / Real.pi :=
    div_le_div_of_nonneg_left (by norm_num) Real.pi_pos Real.pi_lt_d4.le
  linarith [kluyver_equal_two_eq, hsplit, htail_sub, hhead_le, hrat, hpi]

private def sawaIntegrand (p u : ℝ) : ℝ :=
  (Real.exp (-p * u ^ 2 / 4) - |Real.besselJ 0 u| ^ p) / u ^ 2

private lemma one_add_mul_le_rpow_of_ge_one {s p : ℝ} (hs : -1 ≤ s) (hp : 1 ≤ p) :
    1 + p * s ≤ (1 + s) ^ p := by
  by_cases hneg : 1 + p * s ≤ 0
  · exact hneg.trans (Real.rpow_nonneg (by linarith) p)
  push Not at hneg
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h1 := rpow_one_add_le_one_add_mul_self (s := p * s) (by linarith)
    (by positivity : 0 ≤ p⁻¹) (inv_le_one_of_one_le₀ hp)
  have h2 : ((1 + p * s) ^ p⁻¹) ^ p ≤ (1 + s) ^ p := by
    refine Real.rpow_le_rpow (Real.rpow_nonneg hneg.le _) ?_ hp_pos.le
    simpa [inv_mul_cancel_left₀ hp_pos.ne'] using h1
  rwa [← Real.rpow_mul hneg.le, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at h2

private lemma integrableOn_sawaIntegrand {p : ℝ} (hp : 1 ≤ p) :
    IntegrableOn (sawaIntegrand p) (Ioi 0) := by
  have hmeas : Measurable (sawaIntegrand p) :=
    ((Real.continuous_exp.comp (by fun_prop)).measurable.sub
      ((Real.continuous_besselJ_zero.abs).measurable.pow_const p)).div
      (measurable_id.pow_const 2)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := p / 4)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hJ := Real.besselJ_zero_bounds_of_abs_le_two (t := u)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have hJ_nn : 0 ≤ Real.besselJ 0 u := by nlinarith
    have hexp_ge : 1 - p * u ^ 2 / 4 ≤ Real.exp (-p * u ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (-p * u ^ 2 / 4)]
    have hexp_le : Real.exp (-p * u ^ 2 / 4) ≤ 1 :=
      Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u]) zero_le_four)
    have hJp_ge : 1 - p * u ^ 2 / 4 ≤ |Real.besselJ 0 u| ^ p := by
      have h1 : 1 - p * u ^ 2 / 4 ≤ (1 - u ^ 2 / 4) ^ p := by
        have hmul := one_add_mul_le_rpow_of_ge_one (s := -(u ^ 2 / 4)) (by nlinarith) hp
        convert hmul using 1; ring
      exact h1.trans (Real.rpow_le_rpow (by nlinarith)
        (by rw [abs_of_nonneg hJ_nn]; exact hJ.1) (by positivity))
    have hJp_le : |Real.besselJ 0 u| ^ p ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (Real.abs_besselJ_zero_le_one u) (by positivity)
    rw [Real.norm_eq_abs, sawaIntegrand, abs_div, abs_of_pos (sq_pos_of_pos hu0),
      div_le_iff₀ (sq_pos_of_pos hu0), abs_le]
    exact ⟨by linarith, by linarith⟩
  · refine (integrableOn_one_div_sq one_pos).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hexp_nn : 0 ≤ Real.exp (-p * u ^ 2 / 4) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-p * u ^ 2 / 4) ≤ 1 :=
      Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u]) zero_le_four)
    have hJp_nn : 0 ≤ |Real.besselJ 0 u| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    have hJp_le : |Real.besselJ 0 u| ^ p ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (Real.abs_besselJ_zero_le_one u) (by positivity)
    rw [Real.norm_eq_abs, sawaIntegrand, abs_div, abs_of_pos (sq_pos_of_pos hu0)]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (sq_nonneg u)

private lemma sawaTail_bound_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∫ u in Ioi (23 / 10 : ℝ), |Real.besselJ 0 u| ^ p / u ^ 2 ≤
      (29 / 1250 : ℝ) ^ (p / 2) * (10 / 23 : ℝ) ^ (1 - p / 2) := by
  let R : ℝ := 23 / 10
  let T2 : ℝ := 29 / 1250
  let I2 : ℝ := 10 / 23
  have hR_pos : 0 < R := by norm_num [R]
  have hT2_pos : 0 < T2 := by norm_num [T2]
  have hI2_pos : 0 < I2 := by norm_num [I2]
  rcases eq_or_lt_of_le hp2 with rfl | hp_lt2
  · simp [sq_abs, besselJ_zero_tail_sq_le]
  have hr : 0 < p / 2 := by positivity
  have hs : 0 < 1 - p / 2 := by linarith
  have hrs : p / 2 + (1 - p / 2) = 1 := by ring
  let α : ℝ := I2 / T2
  have hα_pos : 0 < α := div_pos hI2_pos hT2_pos
  have hpt : ∀ u ∈ Ioi R,
      α ^ (p / 2) * (|Real.besselJ 0 u| ^ p / u ^ 2) ≤
        (p / 2) * α * (Real.besselJ 0 u ^ 2 / u ^ 2) + (1 - p / 2) * (1 / u ^ 2) := fun u hu ↦ by
    have hu_pos : 0 < u := hR_pos.trans hu
    have hgeom := Real.geom_mean_le_arith_mean2_weighted hr.le hs.le
      (by positivity : 0 ≤ α * (Real.besselJ 0 u ^ 2 / u ^ 2))
      (by positivity : 0 ≤ 1 / u ^ 2) hrs
    have hgeom' : (α * (Real.besselJ 0 u ^ 2 / u ^ 2)) ^ (p / 2) * (1 / u ^ 2) ^ (1 - p / 2) ≤
        (p / 2) * α * (Real.besselJ 0 u ^ 2 / u ^ 2) + (1 - p / 2) * (1 / u ^ 2) := by
      linarith [hgeom]
    refine le_trans (le_of_eq ?_) hgeom'
    rw [Real.mul_rpow hα_pos.le (by positivity),
      Real.div_rpow (sq_nonneg (Real.besselJ 0 u)) (sq_nonneg u),
      Real.div_rpow zero_le_one (sq_nonneg u), Real.one_rpow,
      ← sq_abs (Real.besselJ 0 u), ← Real.rpow_two |Real.besselJ 0 u|,
      ← Real.rpow_mul (abs_nonneg _), show 2 * (p / 2) = p by ring,
      ← Real.rpow_two u, ← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hu_pos.le,
      mul_assoc, div_mul_div_comm, mul_one, ← Real.rpow_add hu_pos,
      show 2 * (p / 2) + 2 * (1 - p / 2) = (2 : ℝ) by ring, Real.rpow_two]
  have hint_sq := integrableOn_besselJ_zero_sq_div_sq hR_pos
  have hint_inv := integrableOn_one_div_sq hR_pos
  have hint_p := integrableOn_abs_besselJ_zero_rpow_div_sq p hR_pos (by linarith)
  have hmono := setIntegral_mono_on (hint_p.const_mul (α ^ (p / 2)))
    ((hint_sq.const_mul ((p / 2) * α)).add (hint_inv.const_mul (1 - p / 2)))
    measurableSet_Ioi hpt
  rw [integral_const_mul] at hmono
  change α ^ (p / 2) * ∫ u in Ioi R, |Real.besselJ 0 u| ^ p / u ^ 2 ≤
    ∫ u in Ioi R, ((p / 2) * α * (Real.besselJ 0 u ^ 2 / u ^ 2) +
      (1 - p / 2) * (1 / u ^ 2)) at hmono
  rw [integral_add (hint_sq.const_mul ((p / 2) * α)) (hint_inv.const_mul (1 - p / 2)),
    integral_const_mul, integral_const_mul, integral_one_div_sq_Ioi hR_pos] at hmono
  have hsq_le : ∫ u in Ioi R, Real.besselJ 0 u ^ 2 / u ^ 2 ≤ T2 := besselJ_zero_tail_sq_le
  have hrhs_le : (p / 2) * α * (∫ u in Ioi R, Real.besselJ 0 u ^ 2 / u ^ 2) +
      (1 - p / 2) * R⁻¹ ≤ I2 := by
    have hRinv : R⁻¹ = I2 := by norm_num [R, I2]
    have h1 : (p / 2) * α * (∫ u in Ioi R, Real.besselJ 0 u ^ 2 / u ^ 2) ≤ (p / 2) * α * T2 := by
      gcongr
    have h2 : (p / 2) * α * T2 = (p / 2) * I2 := by dsimp [α]; field_simp [hT2_pos.ne']
    rw [hRinv]; linarith
  have hdiv := le_trans hmono hrhs_le
  have hαr_pos : 0 < α ^ (p / 2) := Real.rpow_pos_of_pos hα_pos _
  rw [← le_div_iff₀' hαr_pos] at hdiv
  refine hdiv.trans_eq ?_
  rw [div_eq_mul_inv, ← Real.inv_rpow hα_pos.le, show α⁻¹ = T2 / I2 by dsimp [α]; rw [inv_div],
    Real.div_rpow hT2_pos.le hI2_pos.le]
  calc I2 * (T2 ^ (p / 2) / I2 ^ (p / 2))
      = T2 ^ (p / 2) * (I2 ^ (1 : ℝ) * (I2 ^ (p / 2))⁻¹) := by rw [Real.rpow_one]; ring
    _ = (29 / 1250 : ℝ) ^ (p / 2) * (10 / 23 : ℝ) ^ (1 - p / 2) := by
        rw [← Real.rpow_neg hI2_pos.le, ← Real.rpow_add hI2_pos, ← sub_eq_add_neg]

private lemma sawaTail_bound_two_le {p : ℝ} (hp2 : 2 ≤ p) :
    ∫ u in Ioi (23 / 10 : ℝ), |Real.besselJ 0 u| ^ p / u ^ 2 ≤
      (29 / 1250 : ℝ) * (29 / 72 : ℝ) ^ ((p - 2) / 2) := by
  let R : ℝ := 23 / 10
  have hR_pos : 0 < R := by norm_num [R]
  have hint_sq := integrableOn_besselJ_zero_sq_div_sq hR_pos
  have hint_p := integrableOn_abs_besselJ_zero_rpow_div_sq p hR_pos (by linarith)
  have hpt : ∀ u ∈ Ioi R,
      |Real.besselJ 0 u| ^ p / u ^ 2 ≤
        (29 / 72 : ℝ) ^ ((p - 2) / 2) * (Real.besselJ 0 u ^ 2 / u ^ 2) := fun u hu ↦ by
    have h2 : (2 : ℝ) ≤ u := le_trans (by norm_num [R]) hu.le
    have hJ2 := besselJ_zero_sq_le_of_two_le h2
    have hpow : |Real.besselJ 0 u| ^ p =
        (Real.besselJ 0 u ^ 2) ^ ((p - 2) / 2) * Real.besselJ 0 u ^ 2 := by
      calc |Real.besselJ 0 u| ^ p
          = |Real.besselJ 0 u| ^ ((p - 2) + 2) := by ring_nf
        _ = |Real.besselJ 0 u| ^ (p - 2) * |Real.besselJ 0 u| ^ (2 : ℝ) :=
            Real.rpow_add' (abs_nonneg _) (by linarith)
        _ = (|Real.besselJ 0 u| ^ (2 : ℝ)) ^ ((p - 2) / 2) * Real.besselJ 0 u ^ 2 := by
            rw [← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * ((p - 2) / 2) = p - 2 by ring,
              Real.rpow_two, sq_abs]
        _ = (Real.besselJ 0 u ^ 2) ^ ((p - 2) / 2) * Real.besselJ 0 u ^ 2 := by
            rw [Real.rpow_two, sq_abs]
    rw [hpow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (sq_nonneg _) hJ2 (by linarith : 0 ≤ (p - 2) / 2)) (by positivity)
  have hmono := setIntegral_mono_on hint_p (hint_sq.const_mul ((29 / 72 : ℝ) ^ ((p - 2) / 2)))
    measurableSet_Ioi hpt
  rw [integral_const_mul] at hmono
  calc ∫ u in Ioi R, |Real.besselJ 0 u| ^ p / u ^ 2
      ≤ (29 / 72 : ℝ) ^ ((p - 2) / 2) * ∫ u in Ioi R, Real.besselJ 0 u ^ 2 / u ^ 2 := hmono
    _ ≤ (29 / 72 : ℝ) ^ ((p - 2) / 2) * (29 / 1250 : ℝ) :=
        mul_le_mul_of_nonneg_left besselJ_zero_tail_sq_le (Real.rpow_nonneg (by norm_num) _)
    _ = (29 / 1250 : ℝ) * (29 / 72 : ℝ) ^ ((p - 2) / 2) := mul_comm _ _

private def sawaQPoly : List ℚ := [1, 0, -1 / 64, -1 / 576]

private lemma besselJ_zero_le_exp_mul_qPoly {u : ℝ} (hu0 : 0 ≤ u) (hu23 : u ≤ 23 / 10) :
    Real.besselJ 0 u ≤ Real.exp (-(u ^ 2 / 4)) * polyEval sawaQPoly (u ^ 2) := by
  have hJb := (besselJ_zero_poly_bounds_four hu0 (by linarith)).2
  set x := u ^ 2 / 4
  have hx0 : 0 ≤ x := by positivity
  have hE5 := (taylorExpNeg_bounds 2 hx0).1
  have hQ_eq : polyEval sawaQPoly (u ^ 2) = 1 - x ^ 2 / 4 - x ^ 3 / 9 := by
    simp only [sawaQPoly, polyEval, x]; push_cast; ring
  have hP4_eq : 1 - u ^ 2 / 4 + u ^ 4 / 64 - u ^ 6 / 2304 + u ^ 8 / 147456 =
      1 - x + x ^ 2 / 4 - x ^ 3 / 36 + x ^ 4 / 576 := by simp only [x]; ring
  have hE5_eq : taylorExpNeg (2 * 2 + 1) x =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 := by
    change (∑ k ∈ Finset.range (2 * 2 + 1 + 1), (-x) ^ k / (k.factorial : ℝ)) = _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.factorial]; norm_num; ring
  have hpoly : 1 - x + x ^ 2 / 4 - x ^ 3 / 36 + x ^ 4 / 576 ≤
      (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) * (1 - x ^ 2 / 4 - x ^ 3 / 9) := by
    rw [← sub_nonneg]
    have hid : (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) *
        (1 - x ^ 2 / 4 - x ^ 3 / 9) - (1 - x + x ^ 2 / 4 - x ^ 3 / 36 + x ^ 4 / 576) =
        x ^ 4 * (1 / 1080 * (x ^ 2 - 11 / 8 * x + 1) ^ 2 +
          311 / 69120 * (x - 680 / 311) ^ 2 + 3229 / 895680) := by ring
    rw [hid]; positivity
  have hQ_nn : 0 ≤ polyEval sawaQPoly (u ^ 2) := by
    rw [hQ_eq]; have hx_le : x ≤ (23 / 10) ^ 2 / 4 := by dsimp [x]; nlinarith
    nlinarith [sq_nonneg x]
  rw [hQ_eq] at hQ_nn ⊢
  calc Real.besselJ 0 u
      ≤ 1 - u ^ 2 / 4 + u ^ 4 / 64 - u ^ 6 / 2304 + u ^ 8 / 147456 := hJb
    _ = 1 - x + x ^ 2 / 4 - x ^ 3 / 36 + x ^ 4 / 576 := hP4_eq
    _ ≤ taylorExpNeg (2 * 2 + 1) x * (1 - x ^ 2 / 4 - x ^ 3 / 9) := by rw [hE5_eq]; exact hpoly
    _ ≤ Real.exp (-x) * (1 - x ^ 2 / 4 - x ^ 3 / 9) := mul_le_mul_of_nonneg_right hE5 hQ_nn
    _ = Real.exp (-(u ^ 2 / 4)) * (1 - x ^ 2 / 4 - x ^ 3 / 9) := rfl

private lemma besselJ_zero_nonneg_of_le_23 {u : ℝ} (hu0 : 0 ≤ u) (hu23 : u ≤ 23 / 10) :
    0 ≤ Real.besselJ 0 u := by
  have hJb := (besselJ_zero_poly_bounds_four hu0 (by linarith)).1
  have hx_le : u ^ 2 / 4 ≤ 1.33 := by nlinarith
  have h1 : 0 ≤ 1 - u ^ 2 / 4 + u ^ 4 / 64 - u ^ 6 / 2304 := by
    have heq : 1 - u ^ 2 / 4 + u ^ 4 / 64 - u ^ 6 / 2304 =
        1 - (u ^ 2 / 4) + (u ^ 2 / 4) ^ 2 / 4 - (u ^ 2 / 4) ^ 3 / 36 := by ring
    rw [heq]; nlinarith [sq_nonneg (u ^ 2 / 4 - 1), sq_nonneg u]
  exact h1.trans hJb

private lemma sawaQPoly_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu23 : u ≤ 23 / 10) :
    polyEval sawaQPoly (u ^ 2) ∈ Icc (0 : ℝ) 1 := by
  have hx0 : 0 ≤ u ^ 2 / 4 := by positivity
  have hx_le : u ^ 2 / 4 ≤ (23 / 10) ^ 2 / 4 := by nlinarith
  have hq : polyEval sawaQPoly (u ^ 2) = 1 - (u ^ 2 / 4) ^ 2 / 4 - (u ^ 2 / 4) ^ 3 / 9 := by
    simp only [sawaQPoly, polyEval]; push_cast; ring
  rw [hq]
  exact ⟨by nlinarith [sq_nonneg (u ^ 2 / 4)],
    by nlinarith [sq_nonneg (u ^ 2 / 4), pow_nonneg hx0 3]⟩

private lemma one_sub_rpow_ge_of_one_le_two {a t : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (ht0 : 0 ≤ t) :
    a * (1 - t) - (a - 1) * (1 - t) ^ 2 ≤ 1 - t ^ a := by
  have h1 : t ^ (a - 1) ≤ (2 - a) * 1 + (a - 1) * t := by
    have hr := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 2 - a by linarith)
      (show 0 ≤ a - 1 by linarith) (show (0 : ℝ) ≤ 1 by norm_num) ht0 (by ring)
    simpa [Real.one_rpow] using hr
  have h2 : t ^ a ≤ t * ((2 - a) + (a - 1) * t) := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [show a ≠ 0 by linarith]
    · rw [show t ^ a = t * t ^ (a - 1) by
        rw [← Real.rpow_one_add' ht0 (by linarith : (1 : ℝ) + (a - 1) ≠ 0), add_sub_cancel]]
      exact mul_le_mul_of_nonneg_left (by linarith) ht0
  have hid : t * ((2 - a) + (a - 1) * t) = 1 - (a * (1 - t) - (a - 1) * (1 - t) ^ 2) := by ring
  linarith

private lemma abs_besselJ_rpow_le_exp_mul_qPoly_rpow {p u : ℝ} (hp0 : 0 ≤ p)
    (hu0 : 0 ≤ u) (hu23 : u ≤ 23 / 10) :
    |Real.besselJ 0 u| ^ p ≤ Real.exp (-p * u ^ 2 / 4) * (polyEval sawaQPoly (u ^ 2)) ^ p := by
  have hJ_nn := besselJ_zero_nonneg_of_le_23 hu0 hu23
  have hJ_le := besselJ_zero_le_exp_mul_qPoly hu0 hu23
  have hQ_nn := (sawaQPoly_mem_Icc hu0 hu23).1
  rw [abs_of_nonneg hJ_nn]
  refine (Real.rpow_le_rpow hJ_nn hJ_le hp0).trans_eq ?_
  rw [Real.mul_rpow (Real.exp_pos _).le hQ_nn, ← Real.exp_mul]
  congr 2; ring

private lemma polyPow_sawaQPoly_cons (n : ℕ) : ∃ xs, polyPow sawaQPoly n = 1 :: xs := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨xs, hxs⟩ := ih
    rw [polyPow, hxs]
    simp only [sawaQPoly, polyMul, polyScale, polyAdd, List.map_cons, one_mul, add_zero]
    exact ⟨_, rfl⟩

private def sawaOneSubQPowDivSq (n : ℕ) : List ℚ :=
  (polyAdd [1] (polyScale (-1) (polyPow sawaQPoly n))).tail

private lemma sawaIntegrand_ge_poly_le_two {a b : ℚ} {p u : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (hap : (a : ℝ) ≤ p) (hpb : p ≤ b) (hu0 : 0 < u) (hu23 : u ≤ 23 / 10) (m : ℕ) :
    polyEval (polyMul (taylorNegPoly (b / 4) (2 * m + 1))
      [0, a / 64, a / 576, -(a - 1) / 4096, -(a - 1) / 18432, -(a - 1) / 331776]) (u ^ 2) ≤
      sawaIntegrand p u := by
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have ha2' : (a : ℝ) ≤ 2 := by exact_mod_cast ha2
  have hb0 : (0 : ℝ) ≤ b := by linarith
  have hQ := sawaQPoly_mem_Icc hu0.le hu23
  set q := polyEval sawaQPoly (u ^ 2)
  have hqp : q ^ p ≤ q ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hQ.1 hQ.2 (by linarith) hap
  have h1q : (a : ℝ) * (1 - q) - ((a : ℝ) - 1) * (1 - q) ^ 2 ≤ 1 - q ^ p :=
    (one_sub_rpow_ge_of_one_le_two ha1' ha2' hQ.1).trans (by linarith)
  have hpoly_f : polyEval [0, a / 64, a / 576, -(a - 1) / 4096, -(a - 1) / 18432,
      -(a - 1) / 331776] (u ^ 2) =
      ((a : ℝ) * (1 - q) - ((a : ℝ) - 1) * (1 - q) ^ 2) / u ^ 2 := by
    have hq_eq : 1 - q = u ^ 4 / 64 + u ^ 6 / 576 := by
      simp only [q, sawaQPoly, polyEval]; push_cast; ring
    simp only [polyEval]; push_cast; rw [hq_eq]; field_simp [hu0.ne']; ring
  have hf_nn : 0 ≤ ((a : ℝ) * (1 - q) - ((a : ℝ) - 1) * (1 - q) ^ 2) / u ^ 2 := by
    have hy0 : 0 ≤ 1 - q := sub_nonneg.2 hQ.2
    have hy1 : 1 - q ≤ 1 := by linarith [hQ.1]
    have hnum : 0 ≤ (a : ℝ) * (1 - q) - ((a : ℝ) - 1) * (1 - q) ^ 2 := by nlinarith
    exact div_nonneg hnum (sq_nonneg u)
  have hexp_le : taylorExpNeg (2 * m + 1) (((b : ℝ) / 4) * u ^ 2) ≤ Real.exp (-p * u ^ 2 / 4) := by
    have hE := (taylorExpNeg_bounds m (by positivity : 0 ≤ ((b : ℝ) / 4) * u ^ 2)).1
    have hmono : Real.exp (-(((b : ℝ) / 4) * u ^ 2)) ≤ Real.exp (-p * u ^ 2 / 4) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg u])
    exact hE.trans hmono
  rw [polyEval_polyMul, polyEval_taylorNegPoly, hpoly_f]
  push_cast
  calc taylorExpNeg (2 * m + 1) ((b : ℝ) / 4 * u ^ 2) *
        (((a : ℝ) * (1 - q) - ((a : ℝ) - 1) * (1 - q) ^ 2) / u ^ 2)
      ≤ Real.exp (-p * u ^ 2 / 4) *
          (((a : ℝ) * (1 - q) - ((a : ℝ) - 1) * (1 - q) ^ 2) / u ^ 2) :=
        mul_le_mul_of_nonneg_right hexp_le hf_nn
    _ ≤ Real.exp (-p * u ^ 2 / 4) * ((1 - q ^ p) / u ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1q (sq_nonneg u))
          (Real.exp_pos _).le
    _ = (Real.exp (-p * u ^ 2 / 4) - Real.exp (-p * u ^ 2 / 4) * q ^ p) / u ^ 2 := by ring
    _ ≤ sawaIntegrand p u := by
        rw [sawaIntegrand]
        exact div_le_div_of_nonneg_right
          (sub_le_sub_left (abs_besselJ_rpow_le_exp_mul_qPoly_rpow (by linarith) hu0.le hu23) _)
          (sq_nonneg u)

private lemma sawaIntegrand_ge_poly_ge_two {n : ℕ} (hn : 1 ≤ n) {b : ℚ} {p u : ℝ}
    (hnp : (n : ℝ) ≤ p) (hpb : p ≤ b) (hu0 : 0 < u) (hu23 : u ≤ 23 / 10) (m : ℕ) :
    polyEval (polyMul (taylorNegPoly (b / 4) (2 * m + 1)) (sawaOneSubQPowDivSq n)) (u ^ 2) ≤
      sawaIntegrand p u := by
  have hp0 : 0 ≤ p := le_trans (by positivity) hnp
  have hb0 : (0 : ℝ) ≤ b := le_trans hp0 hpb
  have hQ := sawaQPoly_mem_Icc hu0.le hu23
  set q := polyEval sawaQPoly (u ^ 2)
  have hqp : q ^ p ≤ q ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hQ.1 hQ.2 (by positivity) hnp
  rw [Real.rpow_natCast] at hqp
  have h0 : polyAdd [1] (polyScale (-1) (polyPow sawaQPoly n)) = 0 :: sawaOneSubQPowDivSq n := by
    obtain ⟨xs, hxs⟩ := polyPow_sawaQPoly_cons n
    simp [sawaOneSubQPowDivSq, hxs, polyScale, polyAdd]
  have hpoly_f : polyEval (sawaOneSubQPowDivSq n) (u ^ 2) = (1 - q ^ n) / u ^ 2 := by
    have h1 : 1 - q ^ n = u ^ 2 * polyEval (sawaOneSubQPowDivSq n) (u ^ 2) := by
      calc 1 - q ^ n
          = polyEval (polyAdd [1] (polyScale (-1) (polyPow sawaQPoly n))) (u ^ 2) := by
            simp [q, polyEval_polyAdd, polyEval_polyScale, polyEval_polyPow, polyEval]; ring
        _ = polyEval (0 :: sawaOneSubQPowDivSq n) (u ^ 2) := by rw [h0]
        _ = u ^ 2 * polyEval (sawaOneSubQPowDivSq n) (u ^ 2) := by simp [polyEval]
    rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hu0.ne')]
  have hf_nn : 0 ≤ (1 - q ^ n) / u ^ 2 :=
    div_nonneg (sub_nonneg.2 (pow_le_one₀ hQ.1 hQ.2)) (sq_nonneg u)
  have hexp_le : taylorExpNeg (2 * m + 1) (((b : ℝ) / 4) * u ^ 2) ≤ Real.exp (-p * u ^ 2 / 4) := by
    have hE := (taylorExpNeg_bounds m (by positivity : 0 ≤ ((b : ℝ) / 4) * u ^ 2)).1
    have hmono : Real.exp (-(((b : ℝ) / 4) * u ^ 2)) ≤ Real.exp (-p * u ^ 2 / 4) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg u])
    exact hE.trans hmono
  rw [polyEval_polyMul, polyEval_taylorNegPoly, hpoly_f]
  push_cast
  calc taylorExpNeg (2 * m + 1) ((b : ℝ) / 4 * u ^ 2) * ((1 - q ^ n) / u ^ 2)
      ≤ Real.exp (-p * u ^ 2 / 4) * ((1 - q ^ n) / u ^ 2) :=
        mul_le_mul_of_nonneg_right hexp_le hf_nn
    _ ≤ Real.exp (-p * u ^ 2 / 4) * ((1 - q ^ p) / u ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg u))
          (Real.exp_pos _).le
    _ = (Real.exp (-p * u ^ 2 / 4) - Real.exp (-p * u ^ 2 / 4) * q ^ p) / u ^ 2 := by ring
    _ ≤ sawaIntegrand p u := by
        rw [sawaIntegrand]
        exact div_le_div_of_nonneg_right
          (sub_le_sub_left (abs_besselJ_rpow_le_exp_mul_qPoly_rpow hp0 hu0.le hu23) _)
          (sq_nonneg u)

private def polyEvalQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: p, z => a + z * polyEvalQ p z

private def sawaExpTailSumAux (P : List ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => sawaExpTailSumAux P k + (1 / 10 : ℚ) *
      max 0 (polyEvalQ P ((23 / 10 + (k + 1 : ℚ) / 10) ^ 2)) /
        (23 / 10 + (k + 1 : ℚ) / 10) ^ 2

private def sawaExpTailSum (b : ℚ) : ℚ :=
  sawaExpTailSumAux (taylorListAux (b / 4) 0 1 14) 7

private lemma polyEvalQ_eq (p : List ℚ) (x : ℚ) :
    (polyEvalQ p x : ℝ) = polyEval p (x : ℝ) := by
  induction p with
  | nil => simp [polyEvalQ, polyEval]
  | cons a p ih =>
    simp only [polyEvalQ, polyEval, Rat.cast_add, Rat.cast_mul]
    rw [ih]

private lemma sawaExpTailSumAux_eq_sum (P : List ℚ) (n : ℕ) :
    sawaExpTailSumAux P n =
      ∑ k ∈ Finset.range n, (1 / 10 : ℚ) *
        max 0 (polyEvalQ P ((23 / 10 + (k + 1 : ℚ) / 10) ^ 2)) /
          (23 / 10 + (k + 1 : ℚ) / 10) ^ 2 := by
  induction n with
  | zero => simp [sawaExpTailSumAux]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, sawaExpTailSumAux]

private lemma integral_sawaExpTailSum {b : ℚ} {p : ℝ} (hp0 : 0 ≤ p) (hpb : p ≤ b) :
    (sawaExpTailSum b : ℝ) ≤
      ∫ u in Ioc (23 / 10 : ℝ) 3, Real.exp (-p * u ^ 2 / 4) / u ^ 2 := by
  let x : ℕ → ℝ := fun k ↦ 23 / 10 + (k : ℝ) / 10
  have hx0 : x 0 = 23 / 10 := by simp [x]
  have hx7 : x 7 = 3 := by norm_num [x]
  have hb0 : (0 : ℝ) ≤ b := le_trans hp0 hpb
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (-p * u ^ 2 / 4) / u ^ 2)
      (Icc (23 / 10 : ℝ) 3) :=
    ContinuousOn.div (Real.continuous_exp.comp (by fun_prop)).continuousOn
      (continuousOn_pow 2) fun u hu ↦ pow_ne_zero 2 (by linarith [hu.1])
  have hint : ∀ k < 7,
      IntegrableOn (fun u : ℝ ↦ Real.exp (-p * u ^ 2 / 4) / u ^ 2) (Ioc (x k) (x (k + 1))) :=
    fun k hk ↦ (hcont.mono (Icc_subset_Icc
      (by dsimp [x]; linarith [show (0 : ℝ) ≤ (k : ℝ) / 10 by positivity])
      (by dsimp [x]; rw [Nat.cast_succ]
          have hk' : (k : ℝ) + 1 ≤ 7 := by exact_mod_cast hk
          linarith))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsum_int :
      ∑ k ∈ Finset.range 7,
        ∫ u in Ioc (x k) (x (k + 1)), Real.exp (-p * u ^ 2 / 4) / u ^ 2 =
      ∫ u in Ioc (23 / 10 : ℝ) 3, Real.exp (-p * u ^ 2 / 4) / u ^ 2 := by
    have hpart (n : ℕ) (hn : n ≤ 7) :
        ∑ k ∈ Finset.range n,
          ∫ u in Ioc (x k) (x (k + 1)), Real.exp (-p * u ^ 2 / 4) / u ^ 2 =
        ∫ u in Ioc (x 0) (x n), Real.exp (-p * u ^ 2 / 4) / u ^ 2 := by
      induction n with
      | zero => simp [x]
      | succ n ih =>
        have hn' : (n : ℝ) + 1 ≤ 7 := by exact_mod_cast hn
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn), ← setIntegral_union
          (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hcont.mono (Icc_subset_Icc (by dsimp [x]; linarith)
            (by dsimp [x]; linarith))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (hint n (by omega)), Set.Ioc_union_Ioc_eq_Ioc
          (by dsimp [x]; linarith [show (0 : ℝ) ≤ (n : ℝ) / 10 by positivity])
          (by dsimp [x]; rw [Nat.cast_succ]; linarith)]
    simpa [hx0, hx7] using hpart 7 le_rfl
  have htaylor : taylorListAux (b / 4) 0 1 14 = taylorNegPoly (b / 4) 13 := rfl
  rw [← hsum_int, sawaExpTailSum, htaylor, sawaExpTailSumAux_eq_sum]
  push_cast
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk7 : k < 7 := Finset.mem_range.1 hk
  have hpt : ∀ u ∈ Ioc (x k) (x (k + 1)),
      (1 / 10 : ℝ) * max 0 (polyEval (taylorNegPoly (b / 4) 13) (x (k + 1) ^ 2)) /
          x (k + 1) ^ 2 * 10 ≤
        Real.exp (-p * u ^ 2 / 4) / u ^ 2 := fun u hu ↦ by
    have hu0 : 0 < u := by
      dsimp [x] at hu; linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) / 10 by positivity]
    have hx_pos : 0 < x (k + 1) := by dsimp [x]; positivity
    have hE := (taylorExpNeg_bounds 6 (by positivity : 0 ≤ (b : ℝ) / 4 * x (k + 1) ^ 2)).1
    have hpoly : polyEval (taylorNegPoly (b / 4) 13) (x (k + 1) ^ 2) =
        taylorExpNeg 13 ((b : ℝ) / 4 * x (k + 1) ^ 2) := by
      simp [polyEval_taylorNegPoly]
    have hmono : Real.exp (-((b : ℝ) / 4 * x (k + 1) ^ 2)) ≤ Real.exp (-p * u ^ 2 / 4) := by
      refine Real.exp_le_exp.2 ?_
      have hu2 : u ^ 2 ≤ x (k + 1) ^ 2 := by nlinarith [hu.1, hu.2]
      nlinarith
    have hmax_le : max 0 (polyEval (taylorNegPoly (b / 4) 13) (x (k + 1) ^ 2)) ≤
        Real.exp (-p * u ^ 2 / 4) :=
      max_le (Real.exp_pos _).le (by rw [hpoly]; exact hE.trans hmono)
    have hdiv : max 0 (polyEval (taylorNegPoly (b / 4) 13) (x (k + 1) ^ 2)) / x (k + 1) ^ 2 ≤
        Real.exp (-p * u ^ 2 / 4) / u ^ 2 := by
      have hden : u ^ 2 ≤ x (k + 1) ^ 2 := by nlinarith [hu.1, hu.2]
      exact (div_le_div_of_nonneg_right hmax_le (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hu0) hden)
    calc (1 / 10 : ℝ) * max 0 (polyEval (taylorNegPoly (b / 4) 13) (x (k + 1) ^ 2)) /
          x (k + 1) ^ 2 * 10
        = max 0 (polyEval (taylorNegPoly (b / 4) 13) (x (k + 1) ^ 2)) / x (k + 1) ^ 2 := by ring
      _ ≤ Real.exp (-p * u ^ 2 / 4) / u ^ 2 := hdiv
  have hmono_int := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hint k hk7) measurableSet_Ioc hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    show x (k + 1) - x k = 1 / 10 from by dsimp [x]; push_cast; ring,
    ENNReal.toReal_ofReal (by norm_num)] at hmono_int
  have hx' : x (k + 1) = 23 / 10 + ((k : ℝ) + 1) / 10 := by dsimp [x]; push_cast; ring
  have hq : max (0 : ℝ) (polyEvalQ (taylorNegPoly (b / 4) 13)
      ((23 / 10 + ((k : ℚ) + 1) / 10) ^ 2) : ℝ) =
      max 0 (polyEval (taylorNegPoly (b / 4) 13) (x (k + 1) ^ 2)) := by
    rw [polyEvalQ_eq]; push_cast; rw [← hx']
  rw [hq, ← hx']
  linarith

private lemma sawaIntegrand_nonneg_of_le_23 {p u : ℝ} (hp0 : 0 ≤ p)
    (hu0 : 0 ≤ u) (hu23 : u ≤ 23 / 10) : 0 ≤ sawaIntegrand p u := by
  have hJb := abs_besselJ_rpow_le_exp_mul_qPoly_rpow hp0 hu0 hu23
  have hQ := sawaQPoly_mem_Icc hu0 hu23
  have hqp1 : (polyEval sawaQPoly (u ^ 2)) ^ p ≤ 1 := Real.rpow_le_one hQ.1 hQ.2 hp0
  have hmul := mul_le_of_le_one_right (Real.exp_pos (-p * u ^ 2 / 4)).le hqp1
  rw [sawaIntegrand]
  exact div_nonneg (by linarith) (sq_nonneg u)

private lemma integral_sawaIntegrand_head_split {p : ℝ} (hp : 1 ≤ p) {R : ℝ}
    (hR0 : 0 < R) (hR23 : R ≤ 23 / 10) :
    (∫ u in Ioc (0 : ℝ) R, sawaIntegrand p u) +
      (∫ u in Ioc (23 / 10 : ℝ) 3, Real.exp (-p * u ^ 2 / 4) / u ^ 2) -
      (∫ u in Ioi (23 / 10 : ℝ), |Real.besselJ 0 u| ^ p / u ^ 2) ≤
    ∫ u in Ioi (0 : ℝ), sawaIntegrand p u := by
  have hint_all := integrableOn_sawaIntegrand hp
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hsplit1 : ∫ u in Ioi (0 : ℝ), sawaIntegrand p u =
      (∫ u in Ioc (0 : ℝ) R, sawaIntegrand p u) +
      (∫ u in Ioc R (23 / 10 : ℝ), sawaIntegrand p u) +
      ∫ u in Ioi (23 / 10 : ℝ), sawaIntegrand p u := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 23 / 10),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi (by norm_num))),
      ← Ioc_union_Ioc_eq_Ioc hR0.le hR23,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_all.mono_set Ioc_subset_Ioi_self)
        (hint_all.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hR0.le)))]
  have hmid_nn : 0 ≤ ∫ u in Ioc R (23 / 10 : ℝ), sawaIntegrand p u :=
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      sawaIntegrand_nonneg_of_le_23 hp0 (hR0.trans hu.1).le hu.2
  have hint_exp := integrableOn_exp_neg_div_sq (R := 23 / 10) p (by norm_num) hp0
  have hint_J := integrableOn_abs_besselJ_zero_rpow_div_sq (R := 23 / 10) p (by norm_num) hp0
  have htail_eq : ∫ u in Ioi (23 / 10 : ℝ), sawaIntegrand p u =
      (∫ u in Ioi (23 / 10 : ℝ), Real.exp (-p * u ^ 2 / 4) / u ^ 2) -
      ∫ u in Ioi (23 / 10 : ℝ), |Real.besselJ 0 u| ^ p / u ^ 2 := by
    have hfun : sawaIntegrand p = fun u : ℝ ↦
        Real.exp (-p * u ^ 2 / 4) / u ^ 2 - |Real.besselJ 0 u| ^ p / u ^ 2 :=
      funext fun u ↦ sub_div _ _ _
    rw [hfun, integral_sub hint_exp hint_J]
  have hexp_sub : ∫ u in Ioc (23 / 10 : ℝ) 3, Real.exp (-p * u ^ 2 / 4) / u ^ 2 ≤
      ∫ u in Ioi (23 / 10 : ℝ), Real.exp (-p * u ^ 2 / 4) / u ^ 2 :=
    setIntegral_mono_set hint_exp (Eventually.of_forall fun u ↦ div_nonneg
      (Real.exp_pos _).le (sq_nonneg u)) Ioc_subset_Ioi_self.eventuallySubset
  rw [htail_eq] at hsplit1
  linarith

private lemma integral_sawaIntegrand_nonneg_le_two_cert (a b T_hi : ℚ) (num den : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb2 : b ≤ 2) (hT : 0 ≤ T_hi) (hden : 0 < den)
    (hfrac : (a : ℝ) / 2 = (num : ℝ) / den)
    (hpow : (267 / 5000 : ℚ) ^ num ≤ (T_hi * (23 / 10)) ^ den)
    (hsum : T_hi ≤ polyInt0R (polyMul (taylorNegPoly (b / 4) 13)
      [0, a / 64, a / 576, -(a - 1) / 4096, -(a - 1) / 18432, -(a - 1) / 331776]) (23 / 10) +
      sawaExpTailSum b)
    {p : ℝ} (hap : (a : ℝ) ≤ p) (hpb : p ≤ b) :
    0 ≤ ∫ u in Ioi (0 : ℝ), sawaIntegrand p u := by
  have hp1 : 1 ≤ p := le_trans (by exact_mod_cast ha1) hap
  have hp2 : p ≤ 2 := le_trans hpb (by exact_mod_cast hb2)
  have hT_r : (0 : ℝ) ≤ T_hi := by exact_mod_cast hT
  let P : List ℚ := polyMul (taylorNegPoly (b / 4) (2 * 6 + 1))
    [0, a / 64, a / 576, -(a - 1) / 4096, -(a - 1) / 18432, -(a - 1) / 331776]
  have hhead_le : (polyInt0R P (23 / 10) : ℝ) ≤
      ∫ u in Ioc (0 : ℝ) (23 / 10), sawaIntegrand p u := by
    rw [← integral_polyEval_sq P (23 / 10), intervalIntegral.integral_of_le (by norm_num)]
    push_cast
    have hcontP : Continuous (fun u : ℝ ↦ polyEval P (u ^ 2)) :=
      (continuous_polyEval P).comp (continuous_pow 2)
    refine setIntegral_mono_on hcontP.integrableOn_Ioc
      ((integrableOn_sawaIntegrand hp1).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun u hu ↦ ?_
    exact sawaIntegrand_ge_poly_le_two ha1 ha2 hap hpb hu.1 hu.2 6
  have hexp_le : (sawaExpTailSum b : ℝ) ≤
      ∫ u in Ioc (23 / 10 : ℝ) 3, Real.exp (-p * u ^ 2 / 4) / u ^ 2 :=
    integral_sawaExpTailSum (by positivity) hpb
  have htail_le : ∫ u in Ioi (23 / 10 : ℝ), |Real.besselJ 0 u| ^ p / u ^ 2 ≤ (T_hi : ℝ) := by
    refine (sawaTail_bound_le_two hp1 hp2).trans ?_
    have hrewrite : (29 / 1250 : ℝ) ^ (p / 2) * (10 / 23 : ℝ) ^ (1 - p / 2) =
        (10 / 23 : ℝ) * ((29 / 1250 : ℝ) * (23 / 10 : ℝ)) ^ (p / 2) := by
      have h10 : (10 / 23 : ℝ) ^ (1 - p / 2) = (10 / 23 : ℝ) * ((23 / 10 : ℝ) ^ (p / 2)) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_eq_mul_inv,
          ← Real.inv_rpow (by norm_num), inv_div]
      rw [h10, mul_left_comm, ← Real.mul_rpow (by norm_num) (by norm_num)]
    have hx_le : ((29 / 1250 : ℝ) * (23 / 10 : ℝ)) ^ (p / 2) ≤
        (267 / 5000 : ℝ) ^ ((a : ℝ) / 2) := by
      have hap2 : (a : ℝ) / 2 ≤ p / 2 := by linarith
      calc ((29 / 1250 : ℝ) * (23 / 10 : ℝ)) ^ (p / 2)
          ≤ ((29 / 1250 : ℝ) * (23 / 10 : ℝ)) ^ ((a : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hap2
        _ ≤ (267 / 5000 : ℝ) ^ ((a : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
    have hrpow_T : (267 / 5000 : ℝ) ^ ((a : ℝ) / 2) ≤ (T_hi : ℝ) * (23 / 10) := by
      have hpow_r := Rat.cast_le (K := ℝ).2 hpow
      push_cast at hpow_r
      have hden_pos : (0 : ℝ) < den := Nat.cast_pos.2 hden
      have hexp : (a : ℝ) / 2 = (num : ℝ) * (den : ℝ)⁻¹ := by rw [hfrac, div_eq_mul_inv]
      calc (267 / 5000 : ℝ) ^ ((a : ℝ) / 2)
          = ((267 / 5000 : ℝ) ^ (num : ℝ)) ^ ((den : ℝ)⁻¹) := by
            rw [hexp, Real.rpow_mul (by positivity)]
        _ = ((267 / 5000 : ℝ) ^ num) ^ ((den : ℝ)⁻¹) := by rw [Real.rpow_natCast]
        _ ≤ (((T_hi : ℝ) * (23 / 10)) ^ den) ^ ((den : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hpow_r (by positivity)
        _ = (T_hi : ℝ) * (23 / 10) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ hden_pos.ne', Real.rpow_one]
    rw [hrewrite]
    calc (10 / 23 : ℝ) * ((29 / 1250 : ℝ) * (23 / 10 : ℝ)) ^ (p / 2)
        ≤ (10 / 23 : ℝ) * (267 / 5000 : ℝ) ^ ((a : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hx_le (by norm_num)
      _ ≤ (10 / 23 : ℝ) * ((T_hi : ℝ) * (23 / 10)) :=
          mul_le_mul_of_nonneg_left hrpow_T (by norm_num)
      _ = (T_hi : ℝ) := by ring
  have hsum_r := Rat.cast_le (K := ℝ).2 hsum
  push_cast at hsum_r
  have hsplit := integral_sawaIntegrand_head_split hp1 (by norm_num : (0 : ℝ) < 23 / 10) le_rfl
  linarith

private lemma integral_sawaIntegrand_nonneg_ge_two_cert (n m : ℕ) (a b R T_hi : ℚ)
    (num den : ℕ) (hn : 2 ≤ n) (han : (n : ℚ) ≤ a) (ha2 : 2 ≤ a) (hT : 0 ≤ T_hi)
    (hR0 : 0 < R) (hR23 : R ≤ 23 / 10) (hden : 0 < den)
    (hfrac : ((a : ℝ) - 2) / 2 = (num : ℝ) / den)
    (hpow : (29 / 72 : ℚ) ^ num ≤ (T_hi / (29 / 1250)) ^ den)
    (hsum : T_hi ≤ polyInt0R (polyMul (taylorNegPoly (b / 4) (2 * m + 1))
      (sawaOneSubQPowDivSq n)) R)
    {p : ℝ} (hap : (a : ℝ) ≤ p) (hpb : p ≤ b) :
    0 ≤ ∫ u in Ioi (0 : ℝ), sawaIntegrand p u := by
  have hp2 : 2 ≤ p := le_trans (by exact_mod_cast ha2) hap
  have hp1 : 1 ≤ p := by linarith
  have hnp : (n : ℝ) ≤ p := le_trans (by exact_mod_cast han) hap
  have hT_r : (0 : ℝ) ≤ T_hi := by exact_mod_cast hT
  have hR0' : (0 : ℝ) < R := by exact_mod_cast hR0
  have hR23' : (R : ℝ) ≤ 23 / 10 := by
    have h := Rat.cast_le (K := ℝ).2 hR23; push_cast at h; exact h
  let P : List ℚ := polyMul (taylorNegPoly (b / 4) (2 * m + 1)) (sawaOneSubQPowDivSq n)
  have hhead_le : (polyInt0R P R : ℝ) ≤ ∫ u in Ioc (0 : ℝ) (R : ℝ), sawaIntegrand p u := by
    rw [← integral_polyEval_sq P R, intervalIntegral.integral_of_le hR0'.le]
    have hcontP : Continuous (fun u : ℝ ↦ polyEval P (u ^ 2)) :=
      (continuous_polyEval P).comp (continuous_pow 2)
    refine setIntegral_mono_on hcontP.integrableOn_Ioc
      ((integrableOn_sawaIntegrand hp1).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun u hu ↦ ?_
    exact sawaIntegrand_ge_poly_ge_two (by omega) hnp hpb hu.1 (le_trans hu.2 hR23') m
  have hexp_le : (0 : ℝ) ≤
      ∫ u in Ioc (23 / 10 : ℝ) 3, Real.exp (-p * u ^ 2 / 4) / u ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun u _ ↦ div_nonneg (Real.exp_pos _).le (sq_nonneg u)
  have htail_le : ∫ u in Ioi (23 / 10 : ℝ), |Real.besselJ 0 u| ^ p / u ^ 2 ≤ (T_hi : ℝ) := by
    refine (sawaTail_bound_two_le hp2).trans ?_
    have hexp_mono : (29 / 72 : ℝ) ^ ((p - 2) / 2) ≤ (29 / 72 : ℝ) ^ (((a : ℝ) - 2) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hpow_T : (29 / 72 : ℝ) ^ (((a : ℝ) - 2) / 2) ≤ (T_hi : ℝ) / (29 / 1250) := by
      have hpow_r := Rat.cast_le (K := ℝ).2 hpow
      push_cast at hpow_r
      have hden_pos : (0 : ℝ) < den := Nat.cast_pos.2 hden
      have hexp : ((a : ℝ) - 2) / 2 = (num : ℝ) * (den : ℝ)⁻¹ := by rw [hfrac, div_eq_mul_inv]
      calc (29 / 72 : ℝ) ^ (((a : ℝ) - 2) / 2)
          = ((29 / 72 : ℝ) ^ (num : ℝ)) ^ ((den : ℝ)⁻¹) := by
            rw [hexp, Real.rpow_mul (by positivity)]
        _ = ((29 / 72 : ℝ) ^ num) ^ ((den : ℝ)⁻¹) := by rw [Real.rpow_natCast]
        _ ≤ (((T_hi : ℝ) / (29 / 1250)) ^ den) ^ ((den : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hpow_r (by positivity)
        _ = (T_hi : ℝ) / (29 / 1250) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ hden_pos.ne', Real.rpow_one]
    calc (29 / 1250 : ℝ) * (29 / 72 : ℝ) ^ ((p - 2) / 2)
        ≤ (29 / 1250 : ℝ) * (29 / 72 : ℝ) ^ (((a : ℝ) - 2) / 2) :=
          mul_le_mul_of_nonneg_left hexp_mono (by norm_num)
      _ ≤ (29 / 1250 : ℝ) * ((T_hi : ℝ) / (29 / 1250)) :=
          mul_le_mul_of_nonneg_left hpow_T (by norm_num)
      _ = (T_hi : ℝ) := by ring
  have hsum_r := Rat.cast_le (K := ℝ).2 hsum
  have hsplit := integral_sawaIntegrand_head_split hp1 hR0' hR23'
  linarith

private lemma integral_sawaIntegrand_nonneg_of_ten_le {p : ℝ} (hp10 : 10 ≤ p) :
    0 ≤ ∫ u in Ioi (0 : ℝ), sawaIntegrand p u := by
  have hp1 : 1 ≤ p := by linarith
  have hp2 : 2 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  let u₀ : ℝ := 2 / √p
  have hu₀_pos : 0 < u₀ := by positivity
  have hu₀_le23 : u₀ ≤ 23 / 10 := by
    have h4 : (2 : ℝ) ^ 2 < p := by linarith
    have hu1 : u₀ < 1 := by
      dsimp [u₀]; rw [div_lt_one (Real.sqrt_pos.2 hp_pos)]
      exact Real.lt_sqrt_of_sq_lt h4
    linarith
  have hint_all := integrableOn_sawaIntegrand hp1
  have hsplit : ∫ u in Ioi (0 : ℝ), sawaIntegrand p u =
      (∫ u in Ioc (0 : ℝ) u₀, sawaIntegrand p u) +
      (∫ u in Ioc u₀ (23 / 10 : ℝ), sawaIntegrand p u) +
      (∫ u in Ioi (23 / 10 : ℝ), sawaIntegrand p u) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 23 / 10),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi (by norm_num))),
      ← Ioc_union_Ioc_eq_Ioc hu₀_pos.le hu₀_le23,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_all.mono_set Ioc_subset_Ioi_self)
        (hint_all.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hu₀_pos.le)))]
  have hmid_nn : 0 ≤ ∫ u in Ioc u₀ (23 / 10 : ℝ), sawaIntegrand p u :=
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      sawaIntegrand_nonneg_of_le_23 hp_pos.le (hu₀_pos.trans hu.1).le hu.2
  have hhead_ge : 13 / (960 * √p) ≤ ∫ u in Ioc (0 : ℝ) u₀, sawaIntegrand p u := by
    have hpt : ∀ u ∈ Ioc (0 : ℝ) u₀, (13 / 2560 : ℝ) * p * u ^ 2 ≤ sawaIntegrand p u := by
      intro u hu
      have hu23 : u ≤ 23 / 10 := hu.2.trans hu₀_le23
      have hQ := sawaQPoly_mem_Icc hu.1.le hu23
      set q := polyEval sawaQPoly (u ^ 2)
      have hq_le_exp : q ≤ Real.exp (-(u ^ 4 / 64)) := by
        have hq_le : q ≤ 1 - u ^ 4 / 64 := by
          have hq_eq : q = 1 - u ^ 4 / 64 - u ^ 6 / 576 := by
            simp only [q, sawaQPoly, polyEval]; push_cast; ring
          rw [hq_eq]
          linarith [pow_nonneg hu.1.le 6]
        exact hq_le.trans (by linarith [Real.add_one_le_exp (-(u ^ 4 / 64))])
      have hqp_le : q ^ p ≤ Real.exp (-p * u ^ 4 / 64) := by
        have h1 := Real.rpow_le_rpow hQ.1 hq_le_exp hp_pos.le
        rwa [← Real.exp_mul, show -(u ^ 4 / 64) * p = -p * u ^ 4 / 64 by ring] at h1
      have hexp_t : 1 - Real.exp (-p * u ^ 4 / 64) ≥ (39 / 40 : ℝ) * (p * u ^ 4 / 64) := by
        have ht0 : 0 ≤ p * u ^ 4 / 64 := by positivity
        have ht_le : p * u ^ 4 / 64 ≤ 1 / 40 := by
          have hu4 : u ^ 4 ≤ u₀ ^ 4 := pow_le_pow_left₀ hu.1.le hu.2 4
          have hu₀4 : u₀ ^ 4 = 16 / p ^ 2 := by
            dsimp [u₀]; rw [div_pow, show (2 : ℝ) ^ 4 = 16 by norm_num,
              show √p ^ 4 = (√p ^ 2) ^ 2 by ring, Real.sq_sqrt hp_pos.le]
          have hp_u4 : p * u ^ 4 ≤ 16 / p := by
            calc p * u ^ 4 ≤ p * (16 / p ^ 2) :=
                  mul_le_mul_of_nonneg_left (hu4.trans_eq hu₀4) hp_pos.le
              _ = 16 / p := by field_simp [hp_pos.ne']
          have h16p : 16 / p ≤ 16 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp10
          linarith
        have hE2 := (taylorExpNeg_bounds 1 ht0).2
        change Real.exp (-(p * u ^ 4 / 64)) ≤
          ∑ k ∈ Finset.range 3, (-(p * u ^ 4 / 64)) ^ k / (k.factorial : ℝ) at hE2
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, Nat.factorial] at hE2
        norm_num at hE2
        have h39 : (39 / 40 : ℝ) ≤ 1 - (p * u ^ 4 / 64) / 2 := by linarith
        have hm : (39 / 40 : ℝ) * (p * u ^ 4 / 64) ≤
            (p * u ^ 4 / 64) - (p * u ^ 4 / 64) ^ 2 / 2 := by
          have h1 := mul_le_mul_of_nonneg_right h39 ht0
          linarith [show (1 - (p * u ^ 4 / 64) / 2) * (p * u ^ 4 / 64) =
            (p * u ^ 4 / 64) - (p * u ^ 4 / 64) ^ 2 / 2 by ring]
        rw [show -p * u ^ 4 / 64 = -(p * u ^ 4 / 64) by ring]
        linarith
      have hexp_u : (1 / 3 : ℝ) ≤ Real.exp (-p * u ^ 2 / 4) := by
        have hpu2 : p * u ^ 2 / 4 ≤ 1 := by
          have hu2 : u ^ 2 ≤ u₀ ^ 2 := pow_le_pow_left₀ hu.1.le hu.2 2
          have hu₀2 : u₀ ^ 2 = 4 / p := by
            dsimp [u₀]; rw [div_pow, Real.sq_sqrt hp_pos.le]; norm_num
          have hpu : p * u ^ 2 ≤ 4 := by
            calc p * u ^ 2 ≤ p * (4 / p) := mul_le_mul_of_nonneg_left (hu2.trans_eq hu₀2) hp_pos.le
              _ = 4 := mul_div_cancel₀ 4 hp_pos.ne'
          linarith
        have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
          linarith [Real.exp_one_lt_d9]
        exact he1.trans (Real.exp_le_exp.2 (by linarith))
      have hJb := abs_besselJ_rpow_le_exp_mul_qPoly_rpow hp_pos.le hu.1.le hu23
      calc (13 / 2560 : ℝ) * p * u ^ 2
          = ((1 / 3 : ℝ) * ((39 / 40 : ℝ) * (p * u ^ 4 / 64))) / u ^ 2 := by
            field_simp [hu.1.ne']; ring
        _ ≤ (Real.exp (-p * u ^ 2 / 4) * (1 - Real.exp (-p * u ^ 4 / 64))) / u ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul hexp_u hexp_t (by positivity) (Real.exp_pos _).le) (sq_nonneg u)
        _ ≤ (Real.exp (-p * u ^ 2 / 4) * (1 - q ^ p)) / u ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
              (sq_nonneg u)
        _ = (Real.exp (-p * u ^ 2 / 4) - Real.exp (-p * u ^ 2 / 4) * q ^ p) / u ^ 2 := by ring
        _ ≤ sawaIntegrand p u := by
            rw [sawaIntegrand]
            exact div_le_div_of_nonneg_right (sub_le_sub_left hJb _) (sq_nonneg u)
    have hmono := setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
      (hint_all.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hpt
    have hval : ∫ u in Ioc (0 : ℝ) u₀, (13 / 2560 : ℝ) * p * u ^ 2 = 13 / (960 * √p) := by
      rw [← intervalIntegral.integral_of_le hu₀_pos.le, intervalIntegral.integral_const_mul,
        integral_pow, zero_pow (by norm_num), sub_zero]
      have hu₀3 : u₀ ^ 3 = 8 / (p * √p) := by
        dsimp [u₀]
        rw [div_pow, show √p ^ 3 = √p ^ 2 * √p by ring, Real.sq_sqrt hp_pos.le]; norm_num
      rw [hu₀3]; field_simp [hp_pos.ne', (Real.sqrt_pos.2 hp_pos).ne']; ring
    linarith
  have htail_ge : -((29 / 1250 : ℝ) * (29 / 72 : ℝ) ^ ((p - 2) / 2)) ≤
      ∫ u in Ioi (23 / 10 : ℝ), sawaIntegrand p u := by
    have hsplit_tail :=
      integral_sawaIntegrand_head_split hp1 (by norm_num : (0 : ℝ) < 23 / 10) le_rfl
    have htb := sawaTail_bound_two_le hp2
    have hint_exp := integrableOn_exp_neg_div_sq (R := 23 / 10) p (by norm_num) hp_pos.le
    have hint_J :=
      integrableOn_abs_besselJ_zero_rpow_div_sq (R := 23 / 10) p (by norm_num) hp_pos.le
    have htail_eq : ∫ u in Ioi (23 / 10 : ℝ), sawaIntegrand p u =
        (∫ u in Ioi (23 / 10 : ℝ), Real.exp (-p * u ^ 2 / 4) / u ^ 2) -
        ∫ u in Ioi (23 / 10 : ℝ), |Real.besselJ 0 u| ^ p / u ^ 2 := by
      have hfun : sawaIntegrand p = fun u : ℝ ↦
          Real.exp (-p * u ^ 2 / 4) / u ^ 2 - |Real.besselJ 0 u| ^ p / u ^ 2 :=
        funext fun u ↦ sub_div _ _ _
      rw [hfun, integral_sub hint_exp hint_J]
    have hexp_nn : 0 ≤ ∫ u in Ioi (23 / 10 : ℝ), Real.exp (-p * u ^ 2 / 4) / u ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun u _ ↦ div_nonneg (Real.exp_pos _).le (sq_nonneg u)
    have hexp3_nn : 0 ≤ ∫ u in Ioc (23 / 10 : ℝ) 3, Real.exp (-p * u ^ 2 / 4) / u ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun u _ ↦ div_nonneg (Real.exp_pos _).le (sq_nonneg u)
    linarith
  have hsqrt_le : √p ≤ √10 * Real.exp ((p - 10) / 20) := by
    have hp_exp : p ≤ 10 * Real.exp ((p - 10) / 10) := by
      have h1 := Real.add_one_le_exp ((p - 10) / 10); linarith
    have hsq := Real.sqrt_le_sqrt hp_exp
    refine hsq.trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1; ring
  have hexp_dom : Real.exp ((p - 10) / 20) * (29 / 72 : ℝ) ^ ((p - 10) / 2) ≤ 1 := by
    have h10 : Real.exp (1 / 10 : ℝ) ≤ 72 / 29 := by
      have h3 : Real.exp 1 ≤ (72 / 29 : ℝ) ^ 10 := by
        have h2 : (3 : ℝ) ≤ (72 / 29 : ℝ) ^ 10 := by norm_num
        linarith [Real.exp_one_lt_d9]
      calc Real.exp (1 / 10 : ℝ) = (Real.exp 1) ^ ((1 : ℝ) / 10) := by
            rw [← Real.exp_mul, one_mul]
        _ ≤ ((72 / 29 : ℝ) ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) :=
            Real.rpow_le_rpow (Real.exp_pos _).le (by exact_mod_cast h3) (by positivity)
        _ = 72 / 29 := by rw [← Real.rpow_mul (by positivity)]; norm_num
    have hexp_r : Real.exp ((p - 10) / 20) = (Real.exp (1 / 10 : ℝ)) ^ ((p - 10) / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hexp_r, ← Real.mul_rpow (Real.exp_pos _).le (by positivity)]
    refine Real.rpow_le_one (by positivity) ?_ (by linarith)
    nlinarith [h10]
  have hdom : (29 / 1250 : ℝ) * (29 / 72 : ℝ) ^ ((p - 2) / 2) ≤ 13 / (960 * √p) := by
    rw [show (13 : ℝ) / (960 * √p) = (13 / 960) / √p by ring,
      le_div_iff₀ (Real.sqrt_pos.2 hp_pos)]
    have hpow_split : (29 / 72 : ℝ) ^ ((p - 2) / 2) =
        (29 / 72 : ℝ) ^ (4 : ℝ) * (29 / 72 : ℝ) ^ ((p - 10) / 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hsqrt10 : √(10 : ℝ) ≤ 16 / 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc (29 / 1250 : ℝ) * (29 / 72 : ℝ) ^ ((p - 2) / 2) * √p
        ≤ (29 / 1250 : ℝ) * ((29 / 72 : ℝ) ^ (4 : ℝ) * (29 / 72 : ℝ) ^ ((p - 10) / 2)) *
            (√10 * Real.exp ((p - 10) / 20)) := by
          rw [hpow_split]; gcongr
      _ = (29 / 1250 : ℝ) * (29 / 72 : ℝ) ^ (4 : ℝ) * √10 *
            (Real.exp ((p - 10) / 20) * (29 / 72 : ℝ) ^ ((p - 10) / 2)) := by ring
      _ ≤ (29 / 1250 : ℝ) * (29 / 72 : ℝ) ^ (4 : ℝ) * (16 / 5 : ℝ) * 1 := by
          gcongr
      _ ≤ 13 / 960 := by norm_num
  linarith

private lemma polyMul_one_list (p : List ℚ) : polyMul p [1] = p := by
  induction p with
  | nil => simp [polyMul]
  | cons a p ih =>
    simp only [polyMul, polyScale, List.map_cons, List.map_nil, mul_one, ih]
    cases p <;> simp [polyAdd]

private lemma polyPow_sawaQPoly_two :
    polyPow sawaQPoly 2 = [1, 0, -1 / 32, -1 / 288, 1 / 4096, 1 / 18432, 1 / 331776] := by
  have h1 : polyPow sawaQPoly 1 = sawaQPoly := by rw [polyPow, polyPow, polyMul_one_list]
  rw [polyPow, h1]
  simp only [sawaQPoly, polyMul, polyScale, polyAdd, List.map]; norm_num

private lemma polyPow_sawaQPoly_three :
    polyPow sawaQPoly 3 = [1, 0, -3 / 64, -1 / 192, 3 / 4096, 1 / 6144, 37 / 7077888,
      -1 / 786432, -1 / 7077888, -1 / 191102976] := by
  rw [polyPow, polyPow_sawaQPoly_two]
  simp only [sawaQPoly, polyMul, polyScale, polyAdd, List.map]; norm_num

private lemma polyPow_sawaQPoly_four :
    polyPow sawaQPoly 4 = [1, 0, -1 / 16, -1 / 144, 3 / 2048, 1 / 3072, 5 / 1769472,
      -1 / 196608, -229 / 452984832, 17 / 3057647616, 1 / 226492416, 1 / 3057647616,
      1 / 110075314176] := by
  rw [polyPow, polyPow_sawaQPoly_three]
  simp only [sawaQPoly, polyMul, polyScale, polyAdd, List.map]; norm_num

private lemma polyPow_sawaQPoly_six :
    polyPow sawaQPoly 6 =
      [1, 0, -3 / 32, -1 / 96, 15 / 4096, 5 / 6144, -55 / 1769472, -5 / 196608,
        -875 / 452984832, 895 / 3057647616, 293 / 4831838208, 235 / 130459631616,
        -81013 / 150289495621632, -559 / 8349416423424, -235 / 150289495621632,
        103 / 338151365148672, 5 / 150289495621632, 1 / 676302730297344,
        1 / 36520347436056576] := by
  have h5 : polyPow sawaQPoly 5 = [1, 0, -5 / 64, -5 / 576, 5 / 2048, 5 / 9216, -85 / 10616832,
      -5 / 393216, -505 / 452984832, 245 / 3057647616, 613 / 28991029248, 875 / 782757789696,
      -245 / 3522410053632, -5 / 391378894848, -5 / 7044820107264, -1 / 63403380965376] := by
    rw [polyPow, polyPow_sawaQPoly_four]
    simp only [sawaQPoly, polyMul, polyScale, polyAdd, List.map]; norm_num
  rw [polyPow, h5]
  simp only [sawaQPoly, polyMul, polyScale, polyAdd, List.map]; norm_num

private lemma sawaTail_le_8_5 : (603 / 100000 : ℚ) ≤ sawaExpTailSum (8 / 5) := by
  simp only [sawaExpTailSum, sawaExpTailSumAux, polyEvalQ, taylorListAux]; norm_num

private lemma sawaTail_le_17_10 : (508 / 100000 : ℚ) ≤ sawaExpTailSum (17 / 10) := by
  simp only [sawaExpTailSum, sawaExpTailSumAux, polyEvalQ, taylorListAux]; norm_num

private lemma sawaTail_le_37_20 : (389 / 100000 : ℚ) ≤ sawaExpTailSum (37 / 20) := by
  simp only [sawaExpTailSum, sawaExpTailSumAux, polyEvalQ, taylorListAux]; norm_num

private lemma sawaTail_le_2 : (287 / 100000 : ℚ) ≤ sawaExpTailSum 2 := by
  simp only [sawaExpTailSum, sawaExpTailSumAux, polyEvalQ, taylorListAux]; norm_num

private lemma sawaHead_le_1 :
    (3842 / 100000 : ℚ) ≤ polyInt0R (polyMul (taylorNegPoly (8 / 5 / 4) 13)
      [0, (25 / 16) / 64, (25 / 16) / 576, -((25 / 16) - 1) / 4096,
        -((25 / 16) - 1) / 18432, -((25 / 16) - 1) / 331776]) (23 / 10) := by
  simp only [taylorNegPoly, taylorListAux, polyInt0R, polyMul, polyAdd, polyScale, List.map]
  norm_num

private lemma sawaHead_le_2 :
    (3692 / 100000 : ℚ) ≤ polyInt0R (polyMul (taylorNegPoly (17 / 10 / 4) 13)
      [0, (8 / 5) / 64, (8 / 5) / 576, -((8 / 5) - 1) / 4096,
        -((8 / 5) - 1) / 18432, -((8 / 5) - 1) / 331776]) (23 / 10) := by
  simp only [taylorNegPoly, taylorListAux, polyInt0R, polyMul, polyAdd, polyScale, List.map]
  norm_num

private lemma sawaHead_le_3 :
    (3565 / 100000 : ℚ) ≤ polyInt0R (polyMul (taylorNegPoly (37 / 20 / 4) 13)
      [0, (17 / 10) / 64, (17 / 10) / 576, -((17 / 10) - 1) / 4096,
        -((17 / 10) - 1) / 18432, -((17 / 10) - 1) / 331776]) (23 / 10) := by
  simp only [taylorNegPoly, taylorListAux, polyInt0R, polyMul, polyAdd, polyScale, List.map]
  norm_num

private lemma sawaHead_le_4 :
    (3531 / 100000 : ℚ) ≤ polyInt0R (polyMul (taylorNegPoly (2 / 4) 13)
      [0, (37 / 20) / 64, (37 / 20) / 576, -((37 / 20) - 1) / 4096,
        -((37 / 20) - 1) / 18432, -((37 / 20) - 1) / 331776]) (23 / 10) := by
  simp only [taylorNegPoly, taylorListAux, polyInt0R, polyMul, polyAdd, polyScale, List.map]
  norm_num

private lemma integral_sawaIntegrand_nonneg {p : ℝ} (hp : 25 / 16 ≤ p) :
    0 ≤ ∫ u in Ioi (0 : ℝ), sawaIntegrand p u := by
  rcases le_or_gt 10 p with hp10 | hp10
  · exact integral_sawaIntegrand_nonneg_of_ten_le hp10
  · rcases le_or_gt p (8 / 5) with h1 | h1
    · exact integral_sawaIntegrand_nonneg_le_two_cert (25 / 16) (8 / 5) (221 / 5000) 25 32
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by linarith [sawaHead_le_1, sawaTail_le_8_5])
        (by norm_num; exact hp) (by norm_num; exact h1)
    rcases le_or_gt p (17 / 10) with h2 | h2
    · exact integral_sawaIntegrand_nonneg_le_two_cert (8 / 5) (17 / 10) (419 / 10000) 4 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by linarith [sawaHead_le_2, sawaTail_le_17_10])
        (by norm_num; exact h1.le) (by norm_num; exact h2)
    rcases le_or_gt p (37 / 20) with h3 | h3
    · exact integral_sawaIntegrand_nonneg_le_two_cert (17 / 10) (37 / 20) (37 / 1000) 17 20
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by linarith [sawaHead_le_3, sawaTail_le_37_20])
        (by norm_num; exact h2.le) (by norm_num; exact h3)
    rcases le_or_gt p 2 with h4 | h4
    · exact integral_sawaIntegrand_nonneg_le_two_cert (37 / 20) 2 (3 / 100) 37 40
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by linarith [sawaHead_le_4, sawaTail_le_2])
        (by norm_num; exact h3.le) (by norm_num; exact h4)
    rcases le_or_gt p (5 / 2) with h5 | h5
    · exact integral_sawaIntegrand_nonneg_ge_two_cert 2 6 2 (5 / 2) 2 (232 / 10000) 0 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by
          simp only [sawaOneSubQPowDivSq, polyPow_sawaQPoly_two, taylorNegPoly, taylorListAux,
            polyInt0R, polyMul, polyAdd, polyScale, List.map, List.tail]; norm_num)
        (by norm_num; exact h4.le) (by norm_num; exact h5)
    rcases le_or_gt p (16 / 5) with h6 | h6
    · exact integral_sawaIntegrand_nonneg_ge_two_cert 2 6 (5 / 2) (16 / 5) 2 (186 / 10000) 1 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by
          simp only [sawaOneSubQPowDivSq, polyPow_sawaQPoly_two, taylorNegPoly, taylorListAux,
            polyInt0R, polyMul, polyAdd, polyScale, List.map, List.tail]; norm_num)
        (by norm_num; exact h5.le) (by norm_num; exact h6)
    rcases le_or_gt p (9 / 2) with h7 | h7
    · exact integral_sawaIntegrand_nonneg_ge_two_cert 3 6 (16 / 5) (9 / 2) (19 / 10)
        (136 / 10000) 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
          simp only [sawaOneSubQPowDivSq, polyPow_sawaQPoly_three, taylorNegPoly, taylorListAux,
            polyInt0R, polyMul, polyAdd, polyScale, List.map, List.tail]; norm_num)
        (by norm_num; exact h6.le) (by norm_num; exact h7)
    rcases le_or_gt p (13 / 2) with h8 | h8
    · exact integral_sawaIntegrand_nonneg_ge_two_cert 4 6 (9 / 2) (13 / 2) (17 / 10)
        (76 / 10000) 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
          simp only [sawaOneSubQPowDivSq, polyPow_sawaQPoly_four, taylorNegPoly, taylorListAux,
            polyInt0R, polyMul, polyAdd, polyScale, List.map, List.tail]; norm_num)
        (by norm_num; exact h7.le) (by norm_num; exact h8)
    exact integral_sawaIntegrand_nonneg_ge_two_cert 6 6 (13 / 2) 10 (14 / 10) (31 / 10000) 9 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by
        simp only [sawaOneSubQPowDivSq, polyPow_sawaQPoly_six, taylorNegPoly, taylorListAux,
          polyInt0R, polyMul, polyAdd, polyScale, List.map, List.tail]; norm_num)
      (by norm_num; exact h8.le) (by norm_num; exact hp10.le)

private lemma sawa_small_coords {ι : Type*} [Fintype ι] (b : ι → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (hb_sq : ∑ i, b i ^ 2 = 1) (hb_le : ∀ i, b i ≤ 4 / 5) :
    √Real.pi / 2 ≤ steinhausMoment 1 (fun i ↦ ((b i : ℝ) : ℂ)) := by
  classical
  let a : ι → ℂ := fun i ↦ ((b i : ℝ) : ℂ)
  have hnorm_a (i : ι) : ‖a i‖ = b i := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb0 i)]
  rw [kluyver_steinhausMoment_one, ← Real.integral_one_sub_exp_neg_sq_div_four_div_sq_Ioi]
  simp_rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb0 _)]
  have hint_gauss : IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t ^ 2 / 4)) / t ^ 2) (Ioi 0) := by
    have hmeas : Measurable (fun t : ℝ ↦ (1 - Real.exp (-t ^ 2 / 4)) / t ^ 2) :=
      ((measurable_const.sub (Real.continuous_exp.comp (by fun_prop)).measurable).div
        (measurable_id.pow_const 2))
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ) / 4)).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hle1 : Real.exp (-t ^ 2 / 4) ≤ 1 :=
        Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg t)) zero_le_four)
      have hge : 1 - t ^ 2 / 4 ≤ Real.exp (-t ^ 2 / 4) := by
        linarith [Real.add_one_le_exp (-t ^ 2 / 4)]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht.1),
        div_le_iff₀ (sq_pos_of_pos ht.1), abs_of_nonneg (sub_nonneg.2 hle1)]
      linarith
    · refine (integrableOn_one_div_sq one_pos).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hle1 : Real.exp (-t ^ 2 / 4) ≤ 1 :=
        Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg t)) zero_le_four)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (zero_lt_one.trans ht)),
        abs_of_nonneg (sub_nonneg.2 hle1)]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-t ^ 2 / 4)]) (sq_nonneg t)
  have hint_kluy : IntegrableOn (fun t : ℝ ↦ (1 - ∏ i : ι, Real.besselJ 0 (b i * t)) / t ^ 2)
      (Ioi 0) := by
    simpa [hnorm_a] using integrableOn_Ioi_one_sub_prod_besselJ_zero_div_sq a
  rw [← sub_nonneg, ← integral_sub hint_kluy hint_gauss]
  let S : Finset ι := Finset.univ.filter fun i ↦ 0 < b i
  have hS_sum : ∑ i ∈ S, b i ^ 2 = 1 := by
    rw [← hb_sq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ 0 < b i) (fun i ↦ b i ^ 2)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬0 < b i), b i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hbi : b i = 0 := le_antisymm (not_lt.1 (Finset.mem_filter.1 hi).2) (hb0 i)
        simp [hbi]
    rw [h0, add_zero]
  have hprod_S (t : ℝ) : ∏ i : ι, Real.besselJ 0 (b i * t) = ∏ i ∈ S, Real.besselJ 0 (b i * t) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ 0 < b i)
      (fun i ↦ Real.besselJ 0 (b i * t))]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬0 < b i), Real.besselJ 0 (b i * t) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hbi : b i = 0 := le_antisymm (not_lt.1 (Finset.mem_filter.1 hi).2) (hb0 i)
        simp [hbi]
    rw [h1, mul_one]
  let f : ι → ℝ → ℝ := fun i t ↦
    b i ^ 2 * ((Real.exp (-t ^ 2 / 4) - |Real.besselJ 0 (b i * t)| ^ (b i ^ 2)⁻¹) / t ^ 2)
  have hf_int (i : ι) (hi : i ∈ S) : IntegrableOn (f i) (Ioi 0) := by
    have hbi_pos : 0 < b i := (Finset.mem_filter.1 hi).2
    have hp1 : 1 ≤ (b i ^ 2)⁻¹ := by
      have hbi_sq : b i ^ 2 ≤ 16 / 25 := by nlinarith [hb_le i]
      rw [one_le_inv₀ (sq_pos_of_pos hbi_pos)]; linarith
    have hint_s : IntegrableOn (fun t : ℝ ↦ sawaIntegrand (b i ^ 2)⁻¹ (b i * t)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (sawaIntegrand (b i ^ 2)⁻¹) 0 hbi_pos).2
        (by simpa [zero_mul] using integrableOn_sawaIntegrand hp1)
    have heq : f i = fun t : ℝ ↦ b i ^ 4 * sawaIntegrand (b i ^ 2)⁻¹ (b i * t) := funext fun t ↦ by
      dsimp [f]; rw [sawaIntegrand]
      have hpow : -(b i ^ 2)⁻¹ * (b i * t) ^ 2 / 4 = -t ^ 2 / 4 := by
        field_simp [hbi_pos.ne']
      rw [hpow]; field_simp [hbi_pos.ne']
    rw [heq]
    exact hint_s.const_mul (b i ^ 4)
  have hf_sum_int : IntegrableOn (fun t : ℝ ↦ ∑ i ∈ S, f i t) (Ioi 0) :=
    integrable_finsetSum S fun i hi ↦ hf_int i hi
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ∑ i ∈ S, f i t ≤
        (1 - ∏ i : ι, Real.besselJ 0 (b i * t)) / t ^ 2 - (1 - Real.exp (-t ^ 2 / 4)) / t ^ 2 := by
    intro t ht
    have hdiff_eq : (1 - ∏ i : ι, Real.besselJ 0 (b i * t)) / t ^ 2 -
        (1 - Real.exp (-t ^ 2 / 4)) / t ^ 2 =
        (Real.exp (-t ^ 2 / 4) - ∏ i ∈ S, Real.besselJ 0 (b i * t)) / t ^ 2 := by
      rw [hprod_S]; ring
    rw [hdiff_eq]
    have hprod_le : ∏ i ∈ S, Real.besselJ 0 (b i * t) ≤
        ∑ i ∈ S, b i ^ 2 * |Real.besselJ 0 (b i * t)| ^ (b i ^ 2)⁻¹ := by
      calc ∏ i ∈ S, Real.besselJ 0 (b i * t)
          ≤ |∏ i ∈ S, Real.besselJ 0 (b i * t)| := le_abs_self _
        _ = ∏ i ∈ S, |Real.besselJ 0 (b i * t)| := Finset.abs_prod _ _
        _ = ∏ i ∈ S, (|Real.besselJ 0 (b i * t)| ^ (b i ^ 2)⁻¹) ^ (b i ^ 2) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hbi_pos : 0 < b i := (Finset.mem_filter.1 hi).2
            rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ (pow_ne_zero 2 hbi_pos.ne'),
              Real.rpow_one]
        _ ≤ ∑ i ∈ S, b i ^ 2 * |Real.besselJ 0 (b i * t)| ^ (b i ^ 2)⁻¹ :=
            Real.geom_mean_le_arith_mean_weighted S (fun i ↦ b i ^ 2)
              (fun i ↦ |Real.besselJ 0 (b i * t)| ^ (b i ^ 2)⁻¹)
              (fun _ _ ↦ sq_nonneg _) hS_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hsum_eq : ∑ i ∈ S, f i t =
        (Real.exp (-t ^ 2 / 4) - ∑ i ∈ S, b i ^ 2 * |Real.besselJ 0 (b i * t)| ^ (b i ^ 2)⁻¹) /
          t ^ 2 := by
      dsimp [f]
      simp_rw [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hS_sum, one_mul]
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  have hmono := setIntegral_mono_on hf_sum_int (hint_kluy.sub hint_gauss) measurableSet_Ioi hpt
  have hsum_nn : 0 ≤ ∑ i ∈ S, ∫ t in Ioi (0 : ℝ), f i t := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hbi_pos : 0 < b i := (Finset.mem_filter.1 hi).2
    have hp25 : 25 / 16 ≤ (b i ^ 2)⁻¹ := by
      have hbi_sq : b i ^ 2 ≤ 16 / 25 := by nlinarith [hb_le i]
      rw [inv_eq_one_div, le_div_iff₀ (sq_pos_of_pos hbi_pos)]
      linarith
    have heq : ∫ t in Ioi (0 : ℝ), f i t =
        b i ^ 3 * ∫ u in Ioi (0 : ℝ), sawaIntegrand (b i ^ 2)⁻¹ u := by
      have hfun : f i = fun t : ℝ ↦ b i ^ 4 * sawaIntegrand (b i ^ 2)⁻¹ (b i * t) :=
        funext fun t ↦ by
          dsimp [f]; rw [sawaIntegrand]
          have hpow : -(b i ^ 2)⁻¹ * (b i * t) ^ 2 / 4 = -t ^ 2 / 4 := by
            field_simp [hbi_pos.ne']
          rw [hpow]; field_simp [hbi_pos.ne']
      rw [hfun, integral_const_mul, integral_comp_mul_left_Ioi _ 0 hbi_pos, mul_zero, smul_eq_mul]
      field_simp [hbi_pos.ne']
    rw [heq]
    exact mul_nonneg (pow_nonneg hbi_pos.le 3) (integral_sawaIntegrand_nonneg hp25)
  rw [integral_finsetSum S fun i hi ↦ hf_int i hi] at hmono
  simpa only [Pi.sub_apply] using hsum_nn.trans hmono

/-- **Sawa's sharp $L^1$--$L^2$ Steinhaus Khintchine lower bound**:
for every finite scalar family `a : ι → ℂ`,
$\frac{\sqrt{\pi}}{2} \|a\|_{\ell_2} \le \mathcal{S}_1(a)$. -/
theorem sawa_steinhaus_lower_bound {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    √Real.pi / 2 * ‖WithLp.toLp 2 a‖ ≤ steinhausMoment 1 a := by
  set N := ‖WithLp.toLp 2 a‖
  have hN_nn : 0 ≤ N := norm_nonneg _
  rcases eq_or_lt_of_le hN_nn with hN0 | hN_pos
  · rw [← hN0, mul_zero]; exact steinhausMoment_nonneg 1 a
  let b : ι → ℝ := fun i ↦ ‖a i‖ / N
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ div_nonneg (norm_nonneg _) hN_nn
  have hb_sq : ∑ i : ι, b i ^ 2 = 1 := by
    have h2 : ∑ i : ι, ‖a i‖ ^ 2 = N ^ 2 := by simpa [N, Real.norm_eq_abs, sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℂ) (WithLp.toLp 2 a)).symm
    simp_rw [b, div_pow, ← Finset.sum_div, h2, div_self (pow_ne_zero 2 hN_pos.ne')]
  have hscale : steinhausMoment 1 a = N * steinhausMoment 1 (fun i ↦ ((b i : ℝ) : ℂ)) := by
    rw [← steinhausMoment_scalar_abs 1 a]
    have ha_eq : (fun i : ι ↦ ((‖a i‖ : ℝ) : ℂ)) = fun i ↦ (N : ℂ) • ((b i : ℝ) : ℂ) := by
      ext i; simp only [b, smul_eq_mul]; push_cast
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hN_pos.ne')]
    rw [ha_eq, steinhausMoment_smul zero_lt_one, Complex.norm_real, Real.norm_of_nonneg hN_nn]
  rw [hscale, mul_comm (√Real.pi / 2) N]
  refine mul_le_mul_of_nonneg_left ?_ hN_nn
  by_cases hbig : ∃ i₀ : ι, 4 / 5 ≤ b i₀
  · obtain ⟨i₀, hi₀⟩ := hbig
    exact sawa_large_coord b hb0 hb_sq hi₀
  · push Not at hbig
    exact sawa_small_coords b hb0 hb_sq fun i ↦ (hbig i).le

/-- Dual form of Sawa's sharp $L^1$--$L^2$ Steinhaus Khintchine inequality:
$\|a\|_{\ell_2} \le S_2\,\mathcal{S}_1(a)$ where $S_2 = 2 / \sqrt{\pi}$. -/
theorem norm_toLp_two_le_sawaConst_mul_steinhausMoment_one {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    ‖WithLp.toLp 2 a‖ ≤ sawaConst * steinhausMoment 1 a := by
  rw [sawaConst_def, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]
  have h := sawa_steinhaus_lower_bound a
  linarith

/-- Two-sided sharp $L^1$--$L^2$ Steinhaus Khintchine bounds:
$\frac{\sqrt{\pi}}{2} \|a\|_{\ell_2} \le \mathcal{S}_1(a) \le \|a\|_{\ell_2}$. -/
theorem sawa_steinhaus_l1_l2_bounds {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    √Real.pi / 2 * ‖WithLp.toLp 2 a‖ ≤ steinhausMoment 1 a ∧
      steinhausMoment 1 a ≤ ‖WithLp.toLp 2 a‖ :=
  ⟨sawa_steinhaus_lower_bound a, steinhausMoment_one_le_norm_toLp_two a⟩

/-- **Asymptotic sharpness of Sawa's $L^1$--$L^2$ Steinhaus constant**:
$\lim_{n \to \infty} \mathbb{E}_{z \in \mathbb{T}^n} |\frac{1}{\sqrt{n}} \sum_{j=1}^n z_j| =
\frac{\sqrt{\pi}}{2}$. -/
theorem sawa_steinhaus_sharp_asymptotic :
    Tendsto (fun n : ℕ ↦
        steinhausMoment 1 (fun _ : Fin n ↦ ((1 / √(n : ℝ) : ℝ) : ℂ)))
      atTop (𝓝 (√Real.pi / 2)) := by
  refine Real.tendsto_integral_one_sub_besselJ_zero_pow_div_sq_div_sqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have h1 : (fun _ : Fin n ↦ ((1 / √(n : ℝ) : ℝ) : ℂ)) =
      fun _ : Fin n ↦ ((1 / √(n : ℝ) : ℝ) : ℂ) • (1 : ℂ) := funext fun _ ↦ by simp
  rw [h1, steinhausMoment_smul zero_lt_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    steinhausMoment_fin_eq, inv_one, Real.rpow_one]
  have heq : (∫ z : Fin n → Circle, ‖∑ i : Fin n, (z i : ℂ) • (1 : ℂ)‖ ^ (1 : ℝ)
      ∂TauCeti.haarProb (Fin n → Circle)) =
      ∫ t in Ioi (0 : ℝ), (1 - Real.besselJ 0 t ^ n) / t ^ 2 := by
    rw [← Circle.integral_norm_sum_coe_eq_integral_besselJ_zero_pow n]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [smul_eq_mul, mul_one, Real.rpow_one]
  rw [heq]
  ring

/-- Optimality of Sawa's constant: no `C < sawaConst` satisfies
`‖WithLp.toLp 2 a‖ ≤ C * steinhausMoment 1 a` for all `n` and `a : Fin n → ℂ`. -/
theorem not_forall_sawa_steinhaus_const_lt {C : ℝ} (hC : C < sawaConst) :
    ¬ ∀ (n : ℕ) (a : Fin n → ℂ), ‖WithLp.toLp 2 a‖ ≤ C * steinhausMoment 1 a := by
  intro hforall
  have hpi : 0 < √Real.pi / 2 := by positivity
  have hnorm_flat (n : ℕ) (hn : 1 ≤ n) :
      ‖WithLp.toLp 2 (fun _ : Fin n ↦ ((1 / √(n : ℝ) : ℝ) : ℂ))‖ = 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin n ↦ ((1 / √(n : ℝ) : ℝ) : ℂ))‖ ^ 2 = 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs, div_pow, Real.sq_sqrt hn_pos.le,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_one_div,
        mul_inv_cancel₀ hn_pos.ne'] using
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℂ)
          (WithLp.toLp 2 (fun _ : Fin n ↦ ((1 / √(n : ℝ) : ℝ) : ℂ)))
    have hnn : 0 ≤ ‖WithLp.toLp 2 (fun _ : Fin n ↦ ((1 / √(n : ℝ) : ℝ) : ℂ))‖ := norm_nonneg _
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith)
  have hlim_le : 1 ≤ C * (√Real.pi / 2) := by
    have htend : Tendsto (fun n : ℕ ↦
        C * steinhausMoment 1 (fun _ : Fin n ↦ ((1 / √(n : ℝ) : ℝ) : ℂ)))
        atTop (𝓝 (C * (√Real.pi / 2))) :=
      tendsto_const_nhds.mul sawa_steinhaus_sharp_asymptotic
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hle := hforall n (fun _ : Fin n ↦ ((1 / √(n : ℝ) : ℝ) : ℂ))
    rwa [hnorm_flat n hn] at hle
  have hS2 : sawaConst ≤ C := by
    rw [sawaConst_def, div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]; linarith
  linarith

end Sawa

end PaperLib.Analysis.BanachLocalTheory

end
