module

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Weighted Jacobi Sobolev Endpoint Trace Inequalities

Establishes the sharp weighted $L^1([-1, 1])$ Sobolev endpoint trace inequalities for functions in
`MemWeightedSobolev (jacobiWeight α β) 1 r` (`α, β : ℝ`, `r ≥ 1`) under the exact threshold
conditions `2 * α + 2 ≤ r` (at the right endpoint `+1`) and `2 * β + 2 ≤ r` (at the left
endpoint `-1`).

## Main declarations

* `Polynomial.exists_pos_endpoint_right_bound_of_memWeightedSobolev`: local interval endpoint
  trace inequality at `+1` on `[a, 1]` for `-1 + c₀ ≤ a < 1` whenever `2 * α + 2 ≤ r`.
* `Polynomial.exists_pos_endpoint_left_bound_of_memWeightedSobolev`: symmetric local interval
  endpoint trace inequality at `-1` on `[-1, b]` for `-1 < b ≤ 1 - c₀` whenever `2 * β + 2 ≤ r`.
* `Polynomial.exists_pos_endpoint_right_weightedL1Norm_bound_of_memWeightedSobolev`,
  `Polynomial.exists_pos_endpoint_left_weightedL1Norm_bound_of_memWeightedSobolev`: global
  `weightedL1Norm` corollaries on `[-1, 1]`.
* `Polynomial.endpoint_right_bound_witness_sq`: concrete non-degenerate witness at
  `α = 0, β = 0, r = 2, g(t) = t², a = 1 / 2`.

## References

* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* G. Mastroianni and M. G. Russo, *Weighted Marcinkiewicz inequalities and boundedness of the
  Lagrange operator*, Constr. Approx. **32** (2010), 217–246.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Polynomial

/-! ### Auxiliary subinterval, Lagrange, and Taylor remainder estimates -/

private def subintervalLeft (a h : ℝ) (r : ℕ) (j : Fin r) : ℝ :=
  a + (j : ℝ) * (h / (2 * (r : ℝ)))

private def subintervalRight (a h : ℝ) (r : ℕ) (j : Fin r) : ℝ :=
  a + ((j : ℝ) + 1 / 2) * (h / (2 * (r : ℝ)))

private lemma subintervalLeft_lt_subintervalRight (a h : ℝ) (hh : 0 < h) {r : ℕ} (hr : 1 ≤ r)
    (j : Fin r) :
    subintervalLeft a h r j < subintervalRight a h r j := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hstep : 0 < h / (2 * (r : ℝ)) := by positivity
  dsimp [subintervalLeft, subintervalRight]
  nlinarith

private lemma a_le_subintervalLeft (a h : ℝ) (hh : 0 < h) {r : ℕ} (hr : 1 ≤ r) (j : Fin r) :
    a ≤ subintervalLeft a h r j := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hstep : 0 ≤ h / (2 * (r : ℝ)) := by positivity
  dsimp [subintervalLeft]
  nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]

private lemma subintervalRight_le_half (a h : ℝ) (hh : 0 < h) {r : ℕ} (hr : 1 ≤ r) (j : Fin r) :
    subintervalRight a h r j ≤ a + h / 2 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hj_le : (j : ℝ) + 1 / 2 ≤ (r : ℝ) := by
    have hj : (j : ℕ) + 1 ≤ r := j.isLt
    have hjr : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hj
    linarith
  have hstep : 0 < h / (2 * (r : ℝ)) := by positivity
  dsimp [subintervalRight]
  calc a + ((j : ℝ) + 1 / 2) * (h / (2 * (r : ℝ)))
      ≤ a + (r : ℝ) * (h / (2 * (r : ℝ))) := by gcongr
    _ = a + h / 2 := by field_simp [hr_pos.ne']

private lemma subinterval_gap (a h : ℝ) (hh : 0 < h) {r : ℕ} (hr : 1 ≤ r) {i j : Fin r}
    (hij : i < j) :
    subintervalRight a h r i + h / (4 * (r : ℝ)) ≤ subintervalLeft a h r j := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (hij : (i : ℕ) + 1 ≤ (j : ℕ))
  have hstep : 0 < h / (2 * (r : ℝ)) := by positivity
  dsimp [subintervalLeft, subintervalRight]
  have h1 : a + ((i : ℝ) + 1 / 2) * (h / (2 * (r : ℝ))) + h / (4 * (r : ℝ)) =
      a + ((i : ℝ) + 1) * (h / (2 * (r : ℝ))) := by ring
  rw [h1]
  gcongr

private lemma jacobiWeight_lower_on_half_interval {α β c₀ a t : ℝ} (hc₀ : 0 < c₀)
    (ha_lo : -1 + c₀ ≤ a) (ha_lt : a < 1) (ht_lo : a ≤ t) (ht_hi : t ≤ a + (1 - a) / 2) :
    min ((1 / 2 : ℝ) ^ α) 1 * min (c₀ ^ β) (2 ^ β) * (1 - a) ^ α ≤ jacobiWeight α β t := by
  set h : ℝ := 1 - a
  have hh_pos : 0 < h := sub_pos.mpr ha_lt
  have h1t_lo : h / 2 ≤ 1 - t := by dsimp [h]; linarith
  have h1t_hi : 1 - t ≤ h := by dsimp [h]; linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have h1pt_lo : c₀ ≤ 1 + t := by linarith
  have h1pt_hi : 1 + t ≤ 2 := by linarith
  have h1pt_pos : 0 < 1 + t := by linarith
  have hα_bd : min ((1 / 2 : ℝ) ^ α) 1 * h ^ α ≤ (1 - t) ^ α := by
    by_cases hα0 : 0 ≤ α
    · calc min ((1 / 2 : ℝ) ^ α) 1 * h ^ α
          ≤ (1 / 2 : ℝ) ^ α * h ^ α := mul_le_mul_of_nonneg_right (min_le_left _ _)
            (Real.rpow_nonneg hh_pos.le _)
        _ = (h / 2) ^ α := by
            rw [← Real.mul_rpow (by norm_num) hh_pos.le]; ring_nf
        _ ≤ (1 - t) ^ α := Real.rpow_le_rpow (by positivity) h1t_lo hα0
    · have hα_neg : α ≤ 0 := le_of_not_ge hα0
      calc min ((1 / 2 : ℝ) ^ α) 1 * h ^ α
          ≤ 1 * h ^ α := mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg hh_pos.le _)
        _ = h ^ α := one_mul _
        _ ≤ (1 - t) ^ α := Real.rpow_le_rpow_of_nonpos h1t_pos h1t_hi hα_neg
  have hβ_bd : min (c₀ ^ β) (2 ^ β) ≤ (1 + t) ^ β := by
    by_cases hβ0 : 0 ≤ β
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow hc₀.le h1pt_lo hβ0)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos h1pt_pos h1pt_hi (le_of_not_ge hβ0))
  rw [jacobiWeight_def, mul_assoc]
  have h1_nn : 0 ≤ min ((1 / 2 : ℝ) ^ α) 1 := le_min (by positivity) zero_le_one
  have h2_nn : 0 ≤ min (c₀ ^ β) (2 ^ β) := le_min (by positivity) (by positivity)
  calc min ((1 / 2 : ℝ) ^ α) 1 * (min (c₀ ^ β) (2 ^ β) * h ^ α)
      = (min ((1 / 2 : ℝ) ^ α) 1 * h ^ α) * min (c₀ ^ β) (2 ^ β) := by ring
    _ ≤ (1 - t) ^ α * (1 + t) ^ β := mul_le_mul hα_bd hβ_bd h2_nn (by positivity)

private lemma rpow_sub_r_half_bound {α β : ℝ} {r : ℕ} (hr : 1 ≤ r) (hrα : 2 * α + 2 ≤ (r : ℝ))
    {c₀ a s : ℝ} (hc₀ : 0 < c₀) (ha_lo : -1 + c₀ ≤ a) (ha_s : a ≤ s) (hs_lt : s < 1) :
    (1 - a) ^ (α + 1) * (1 - s) ^ (r - 1) ≤
      (min (c₀ ^ (β + (r : ℝ) / 2)) (2 ^ (β + (r : ℝ) / 2)))⁻¹ *
        (1 - a) ^ ((r : ℝ) / 2) * (jacobiPhi s ^ r * jacobiWeight α β s) := by
  set h : ℝ := 1 - a
  have hh_pos : 0 < h := sub_pos.mpr (ha_s.trans_lt hs_lt)
  have h1ms_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  have h1ms_le : 1 - s ≤ h := by dsimp [h]; linarith
  have h1ps_lo : c₀ ≤ 1 + s := by linarith
  have h1ps_hi : 1 + s ≤ 2 := by linarith
  have h1ps_pos : 0 < 1 + s := by linarith
  have hs_Ioo : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hs_lt⟩
  have hδ_nn : 0 ≤ (r : ℝ) / 2 - α - 1 := by linarith
  have hdiv_le : (1 - s) / h ≤ 1 := (div_le_one hh_pos).mpr h1ms_le
  have hpow_le : (1 - s) ^ ((r : ℝ) / 2 - α - 1) ≤ h ^ ((r : ℝ) / 2 - α - 1) := by
    have h1 : ((1 - s) / h) ^ ((r : ℝ) / 2 - α - 1) ≤ 1 :=
      Real.rpow_le_one (by positivity) hdiv_le hδ_nn
    rw [Real.div_rpow h1ms_pos.le hh_pos.le, div_le_one (Real.rpow_pos_of_pos hh_pos _)] at h1
    exact h1
  have hpow_split : (1 - s) ^ (r - 1) =
      (1 - s) ^ ((r : ℝ) / 2 - α - 1) * (1 - s) ^ (α + (r : ℝ) / 2) := by
    rw [← Real.rpow_natCast (1 - s) (r - 1), ← Real.rpow_add h1ms_pos]
    congr 1
    rw [Nat.cast_sub hr, Nat.cast_one]
    ring
  have hpow_h : h ^ (α + 1) * h ^ ((r : ℝ) / 2 - α - 1) = h ^ ((r : ℝ) / 2) := by
    rw [← Real.rpow_add hh_pos]
    congr 1; ring
  have hβ_bd : min (c₀ ^ (β + (r : ℝ) / 2)) (2 ^ (β + (r : ℝ) / 2)) ≤
      (1 + s) ^ (β + (r : ℝ) / 2) := by
    by_cases hbr0 : 0 ≤ β + (r : ℝ) / 2
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow hc₀.le h1ps_lo hbr0)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos h1ps_pos h1ps_hi (le_of_not_ge hbr0))
  set c_βr : ℝ := min (c₀ ^ (β + (r : ℝ) / 2)) (2 ^ (β + (r : ℝ) / 2))
  have hc_pos : 0 < c_βr := lt_min (by positivity) (by positivity)
  have h1ps_inv : (1 - s) ^ (α + (r : ℝ) / 2) ≤
      c_βr⁻¹ * (jacobiPhi s ^ r * jacobiWeight α β s) := by
    rw [jacobiPhi_pow_mul_jacobiWeight α β r hs_Ioo, jacobiWeight_def]
    have hmul : c_βr * (1 - s) ^ (α + (r : ℝ) / 2) ≤
        (1 - s) ^ (α + (r : ℝ) / 2) * (1 + s) ^ (β + (r : ℝ) / 2) := by
      rw [mul_comm c_βr _]
      exact mul_le_mul_of_nonneg_left hβ_bd (Real.rpow_nonneg h1ms_pos.le _)
    exact (le_inv_mul_iff₀ hc_pos).mpr hmul
  calc h ^ (α + 1) * (1 - s) ^ (r - 1)
      = h ^ (α + 1) * ((1 - s) ^ ((r : ℝ) / 2 - α - 1) * (1 - s) ^ (α + (r : ℝ) / 2)) := by
        rw [hpow_split]
    _ ≤ h ^ (α + 1) * (h ^ ((r : ℝ) / 2 - α - 1) * (1 - s) ^ (α + (r : ℝ) / 2)) := by
        gcongr
    _ = h ^ ((r : ℝ) / 2) * (1 - s) ^ (α + (r : ℝ) / 2) := by rw [← mul_assoc, hpow_h]
    _ ≤ h ^ ((r : ℝ) / 2) * (c_βr⁻¹ * (jacobiPhi s ^ r * jacobiWeight α β s)) := by gcongr
    _ = c_βr⁻¹ * h ^ ((r : ℝ) / 2) * (jacobiPhi s ^ r * jacobiWeight α β s) := by ring

private lemma abs_lagrange_basis_le {a b : ℝ} {r : ℕ} (hr : 1 ≤ r) {x : Fin r → ℝ}
    (hx_lo : ∀ i : Fin r, a ≤ x i) (hx_lt : ∀ i : Fin r, x i < b) (hb_le : b ≤ 1)
    (hx_gap : ∀ i j : Fin r, i ≠ j → (1 - a) / (4 * (r : ℝ)) ≤ |x j - x i|)
    (j : Fin r) :
    |(Lagrange.basis Finset.univ x j).eval b| ≤ (4 * (r : ℝ)) ^ (r - 1) := by
  set h : ℝ := 1 - a
  have hh_pos : 0 < h := by linarith [hx_lo ⟨0, hr⟩, hx_lt ⟨0, hr⟩]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [Lagrange.basis, eval_prod, Finset.abs_prod]
  have hterm : ∀ i ∈ Finset.univ.erase j,
      |(Lagrange.basisDivisor (x j) (x i)).eval b| ≤ 4 * (r : ℝ) := fun i hi ↦ by
    have hij : j ≠ i := (Finset.mem_erase.mp hi).1.symm
    have hgap : h / (4 * (r : ℝ)) ≤ |x j - x i| := hx_gap i j hij.symm
    have hgap_pos : 0 < |x j - x i| := lt_of_lt_of_le (by positivity) hgap
    have hnum : |b - x i| ≤ h := by
      have hpos : 0 < b - x i := sub_pos.mpr (hx_lt i)
      rw [abs_of_pos hpos]
      dsimp [h]
      linarith [hx_lo i]
    rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, abs_mul, abs_inv]
    calc |x j - x i|⁻¹ * |b - x i|
        ≤ (h / (4 * (r : ℝ)))⁻¹ * h :=
          mul_le_mul (inv_anti₀ (by positivity) hgap) hnum (abs_nonneg _) (by positivity)
      _ = 4 * (r : ℝ) := by field_simp [hh_pos.ne', hr_pos.ne']
  have hprod := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm
  have hcard : (Finset.univ.erase j : Finset (Fin r)).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  simpa [hcard] using hprod

private lemma taylor_remainder_bound_on_subinterval {α β : ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hrα : 2 * α + 2 ≤ (r : ℝ)) {c₀ a b y x₀ : ℝ}
    (hc₀ : 0 < c₀) (ha_lo : -1 + c₀ ≤ a) (ha_x₀ : a ≤ x₀) (hx₀_y : x₀ ≤ y) (hy_b : y ≤ b)
    (hb_lt : b < 1) {g : ℝ → ℝ} (hg : MemWeightedSobolev (jacobiWeight α β) 1 r g) :
    let P : ℝ[X] :=
      ∑ k ∈ Finset.range r, C (iteratedDeriv k g x₀ / (k ! : ℝ)) * (X - C x₀) ^ k
    (1 - a) ^ (α + 1) * |g y - P.eval y| ≤
      (((r - 1)! : ℝ) * min (c₀ ^ (β + (r : ℝ) / 2)) (2 ^ (β + (r : ℝ) / 2)))⁻¹ *
        (1 - a) ^ ((r : ℝ) / 2) *
        ∫ t in a..1, |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)| := by
  intro P
  set c_βr : ℝ := min (c₀ ^ (β + (r : ℝ) / 2)) (2 ^ (β + (r : ℝ) / 2))
  have hc_pos : 0 < c_βr := lt_min (by positivity) (by positivity)
  have hD_int : IntervalIntegrable
      (fun t ↦ |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)|) volume (-1) 1 :=
    ((memWeightedL1_iff_memWeightedLp_one _ _).mpr
      hg.memWeightedLp_iteratedDeriv).intervalIntegrable_abs
  have ha_ge_m1 : -1 ≤ a := by linarith
  have hD_int_a1 : IntervalIntegrable
      (fun t ↦ |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)|) volume a 1 :=
    hD_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha_ge_m1, by linarith⟩)
      (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by norm_num, le_rfl⟩))
  rcases eq_or_lt_of_le hx₀_y with rfl | hxy
  · have hPx₀ : P.eval x₀ = g x₀ := by
      dsimp [P]
      rw [eval_finsetSum, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        simp [hk0]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hr))
    rw [hPx₀, sub_self, abs_zero, mul_zero]
    refine mul_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg (by positivity) hc_pos.le))
      (Real.rpow_nonneg (by linarith) _)) ?_
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  · have h_sub_Ioo : Set.Icc x₀ y ⊆ Set.Ioo (-1 : ℝ) 1 := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hx₀_Ioo : x₀ ∈ Set.Ioo (-1 : ℝ) 1 := h_sub_Ioo (left_mem_Icc.mpr hxy.le)
    have hcont_cd : ContDiffOn ℝ (r - 1) g (Set.uIcc x₀ y) := by
      rw [Set.uIcc_of_le hxy.le]
      exact hg.contDiffOn.mono h_sub_Ioo
    have h_eq_prev : ∀ s ∈ Set.Icc x₀ y,
        iteratedDerivWithin (r - 1) g (Set.Icc x₀ y) s = iteratedDeriv (r - 1) g s :=
      fun s hs ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hxy)
        (hg.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (h_sub_Ioo hs))) hs
    have hAC_within : AbsolutelyContinuousOnInterval
        (iteratedDerivWithin (r - 1) g (Set.uIcc x₀ y)) x₀ y := by
      have hAC := hg.acOnOpenUnitInterval x₀ y hx₀_Ioo.1 hxy.le
        (h_sub_Ioo (right_mem_Icc.mpr hxy.le)).2
      refine hAC.congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hxy.le] at hs ⊢
      exact (h_eq_prev s hs).symm
    have hT := taylor_integral_remainder_of_absolutelyContinuous hcont_cd hAC_within
    have hT_eq_P : taylorWithinEval g (r - 1) (Set.uIcc x₀ y) x₀ y = P.eval y := by
      rw [taylor_within_apply, Nat.sub_add_cancel hr, Set.uIcc_of_le hxy.le]
      dsimp [P]
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk_le : k ≤ r - 1 := by omega
      have hid := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hxy)
        ((hg.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds hx₀_Ioo)).of_le
          (Nat.cast_le.mpr hk_le : (k : WithTop ℕ∞) ≤ ((r - 1 : ℕ) : WithTop ℕ∞)))
        (left_mem_Icc.mpr hxy.le)
      rw [hid, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C]
      ring
    have hderiv_uIoo : ∀ s ∈ Set.uIoo x₀ y,
        ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDerivWithin (r - 1 + 1) g (Set.uIcc x₀ y) s =
          ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s := by
      intro s hs
      rw [Set.uIoo_of_le hxy.le] at hs
      have h_nhds : Set.Ioo x₀ y ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
      have h_Icc_nhds : Set.Icc x₀ y ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have h_ev : iteratedDerivWithin (r - 1) g (Set.Icc x₀ y) =ᶠ[𝓝 s] iteratedDeriv (r - 1) g :=
        Filter.eventually_of_mem h_nhds fun t ht ↦ h_eq_prev t (Ioo_subset_Icc_self ht)
      rw [Set.uIcc_of_le hxy.le, iteratedDerivWithin_succ, derivWithin_of_mem_nhds h_Icc_nhds,
        h_ev.deriv_eq, ← iteratedDeriv_succ, Nat.sub_add_cancel hr]
    rw [hT_eq_P] at hT
    rw [hT, intervalIntegral.integral_congr_uIoo hderiv_uIoo]
    have hw_cont : ContinuousOn
        (fun s : ℝ ↦ ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) *
          (jacobiPhi s ^ r * jacobiWeight α β s)⁻¹) (Set.Icc x₀ y) := by
      have h1 : ContinuousOn (fun s : ℝ ↦ (y - s) ^ (r - 1) / ((r - 1)! : ℝ)) (Set.Icc x₀ y) :=
        (((continuous_const.sub continuous_id).pow (r - 1)).div_const _).continuousOn
      have h2 : ContinuousOn (fun s : ℝ ↦ (jacobiPhi s ^ r * jacobiWeight α β s)) (Set.Icc x₀ y) :=
        (continuous_jacobiPhi.pow r).continuousOn.mul
          ((continuousOn_jacobiWeight α β).mono h_sub_Ioo)
      have hne : ∀ s ∈ Set.Icc x₀ y, jacobiPhi s ^ r * jacobiWeight α β s ≠ 0 := fun s hs ↦
        (mul_pos (pow_pos (jacobiPhi_pos (h_sub_Ioo hs)) r)
          (jacobiWeight_pos α β (h_sub_Ioo hs))).ne'
      exact h1.mul (h2.inv₀ hne)
    have hD_int_xy : IntervalIntegrable
        (fun s ↦ iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s)) volume x₀ y := by
      have hD_raw := (memWeightedL1_iff_memWeightedLp_one _ _).mpr hg.memWeightedLp_iteratedDeriv
      exact hD_raw.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩)
        (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩))
    have hint_rem : IntervalIntegrable
        (fun s ↦ ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s) volume x₀ y := by
      have heq : (fun s ↦ (((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) *
          (jacobiPhi s ^ r * jacobiWeight α β s)⁻¹) *
          (iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s))) =ᵐ[
          volume.restrict (Set.uIoc x₀ y)]
          fun s ↦ ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hxy.le]
        refine Eventually.of_forall fun s hs ↦ ?_
        have hs_Icc : s ∈ Set.Icc x₀ y := Ioc_subset_Icc_self hs
        have hphi_ne : jacobiPhi s ≠ 0 := (jacobiPhi_pos (h_sub_Ioo hs_Icc)).ne'
        have hw_ne : jacobiWeight α β s ≠ 0 := (jacobiWeight_pos α β (h_sub_Ioo hs_Icc)).ne'
        have hfac : ((r - 1)! : ℝ) ≠ 0 := by positivity
        field_simp [hphi_ne, hw_ne, hfac]
      rw [← Set.uIcc_of_le hxy.le] at hw_cont
      exact (hD_int_xy.continuousOn_mul hw_cont).congr_ae (by
        filter_upwards [heq] with s hs
        simpa [mul_comm] using hs)
    have h_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hxy.le
      (f := fun s ↦ ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s)
    have hD_int_xy_abs : IntervalIntegrable
        (fun s ↦ |iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s)|) volume x₀ y :=
      hD_int_xy.abs
    have h_mono1 : ∫ s in x₀..y,
        (1 - a) ^ (α + 1) * |((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s| ≤
        ∫ s in x₀..y,
          (((r - 1)! : ℝ) * c_βr)⁻¹ * (1 - a) ^ ((r : ℝ) / 2) *
            |iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s)| := by
      refine intervalIntegral.integral_mono_on hxy.le (hint_rem.abs.const_mul _)
        (hD_int_xy_abs.const_mul _) fun s hs ↦ ?_
      have hys_nn : 0 ≤ y - s := sub_nonneg.mpr hs.2
      have hys_le : y - s ≤ 1 - s := by linarith
      have hpow_ys : (y - s) ^ (r - 1) ≤ (1 - s) ^ (r - 1) :=
        pow_le_pow_left₀ hys_nn hys_le _
      have hfac_pos : (0 : ℝ) < ((r - 1)! : ℝ) := by positivity
      have hbd := rpow_sub_r_half_bound (β := β) hr hrα hc₀ ha_lo (ha_x₀.trans hs.1)
        (by linarith [hs.2])
      have hs_Ioo := h_sub_Ioo hs
      have hweight_pos : 0 < jacobiPhi s ^ r * jacobiWeight α β s :=
        mul_pos (pow_pos (jacobiPhi_pos hs_Ioo) r) (jacobiWeight_pos α β hs_Ioo)
      rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hys_nn _), abs_of_pos hfac_pos,
        abs_mul, abs_of_pos hweight_pos]
      calc (1 - a) ^ (α + 1) * (((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * |iteratedDeriv r g s|)
          ≤ (1 - a) ^ (α + 1) * (((1 - s) ^ (r - 1) / ((r - 1)! : ℝ)) * |iteratedDeriv r g s|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hpow_ys hfac_pos.le) (abs_nonneg _))
              (Real.rpow_nonneg (by linarith) _)
        _ = ((r - 1)! : ℝ)⁻¹ * ((1 - a) ^ (α + 1) * (1 - s) ^ (r - 1)) * |iteratedDeriv r g s| := by
            ring
        _ ≤ ((r - 1)! : ℝ)⁻¹ * (c_βr⁻¹ * (1 - a) ^ ((r : ℝ) / 2) *
              (jacobiPhi s ^ r * jacobiWeight α β s)) * |iteratedDeriv r g s| := by
            gcongr
        _ = (((r - 1)! : ℝ) * c_βr)⁻¹ * (1 - a) ^ ((r : ℝ) / 2) *
              (|iteratedDeriv r g s| * (jacobiPhi s ^ r * jacobiWeight α β s)) := by
            rw [mul_inv_rev]; ring
    have hae_nn : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc a 1)),
        0 ≤ |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)| :=
      Eventually.of_forall fun _ ↦ abs_nonneg _
    have h_mono2 : ∫ s in x₀..y, |iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s)| ≤
        ∫ s in a..1, |iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s)| :=
      intervalIntegral.integral_mono_interval ha_x₀ hxy.le (by linarith) hae_nn hD_int_a1
    calc (1 - a) ^ (α + 1) *
          |∫ s in x₀..y, ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s|
        ≤ (1 - a) ^ (α + 1) * ∫ s in x₀..y,
            |((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s| :=
          mul_le_mul_of_nonneg_left h_abs (Real.rpow_nonneg (by linarith) _)
      _ = ∫ s in x₀..y,
            (1 - a) ^ (α + 1) * |((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s| :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ s in x₀..y,
            (((r - 1)! : ℝ) * c_βr)⁻¹ * (1 - a) ^ ((r : ℝ) / 2) *
              |iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s)| := h_mono1
      _ = (((r - 1)! : ℝ) * c_βr)⁻¹ * (1 - a) ^ ((r : ℝ) / 2) *
            ∫ s in x₀..y, |iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s)| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (((r - 1)! : ℝ) * c_βr)⁻¹ * (1 - a) ^ ((r : ℝ) / 2) *
            ∫ s in a..1, |iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s)| :=
          mul_le_mul_of_nonneg_left h_mono2
            (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))

private lemma memWeightedSobolev_comp_neg {α β : ℝ} {r : ℕ} {g : ℝ → ℝ}
    (hg : MemWeightedSobolev (jacobiWeight α β) 1 r g) :
    MemWeightedSobolev (jacobiWeight β α) 1 r (fun t ↦ g (-t)) := by
  have hjac : ∀ t : ℝ, jacobiWeight β α t = jacobiWeight α β (-t) := fun t ↦ by
    rw [jacobiWeight_def, jacobiWeight_def, show 1 - -t = 1 + t by ring,
      show 1 + -t = 1 - t by ring, mul_comm]
  have hL1_rev : MemWeightedL1 (jacobiWeight β α) (fun t ↦ g (-t)) := by
    rw [memWeightedL1_iff]
    have h0 : IntervalIntegrable (fun t ↦ g t * jacobiWeight α β t) volume (-1) 1 :=
      (memWeightedL1_iff _ _).mp hg.memWeightedL1
    have h1 : IntervalIntegrable (fun t ↦ g (-t) * jacobiWeight α β (-t)) volume (-1) 1 := by
      simpa only [neg_neg] using ((IntervalIntegrable.iff_comp_neg).mp h0).symm
    refine h1.congr fun t _ ↦ ?_
    simp [hjac]
  have hcont_rev : ContDiffOn ℝ (r - 1) (fun t ↦ g (-t)) (Set.Ioo (-1 : ℝ) 1) :=
    hg.contDiffOn.comp contDiff_neg.contDiffOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hAC_rev : ACOnOpenUnitInterval (iteratedDeriv (r - 1) (fun t ↦ g (-t))) := by
    have heq : iteratedDeriv (r - 1) (fun t ↦ g (-t)) =
        ((-1 : ℝ) ^ (r - 1)) • fun t ↦ iteratedDeriv (r - 1) g (-t) := by
      ext t
      rw [iteratedDeriv_comp_neg, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact hg.acOnOpenUnitInterval.comp_neg.smul ((-1 : ℝ) ^ (r - 1))
  have hD_rev : MemWeightedL1 (fun t ↦ jacobiPhi t ^ r * jacobiWeight β α t)
      (iteratedDeriv r (fun t ↦ g (-t))) := by
    rw [memWeightedL1_iff]
    have h0 : IntervalIntegrable
        (fun t ↦ iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)) volume (-1) 1 :=
      (memWeightedL1_iff _ _).mp
        ((memWeightedL1_iff_memWeightedLp_one _ _).mpr hg.memWeightedLp_iteratedDeriv)
    have h1 : IntervalIntegrable
        (fun t ↦ iteratedDeriv r g (-t) * (jacobiPhi (-t) ^ r * jacobiWeight α β (-t)))
        volume (-1) 1 := by
      simpa only [neg_neg] using ((IntervalIntegrable.iff_comp_neg).mp h0).symm
    have h2 : IntervalIntegrable
        (fun t ↦ ((-1 : ℝ) ^ r) * (iteratedDeriv r g (-t) *
          (jacobiPhi (-t) ^ r * jacobiWeight α β (-t)))) volume (-1) 1 :=
      h1.const_mul ((-1 : ℝ) ^ r)
    refine h2.congr fun t _ ↦ ?_
    rw [iteratedDeriv_comp_neg, smul_eq_mul, jacobiPhi_neg, hjac]
    ring
  exact ⟨hg.one_le, hL1_rev.memWeightedLp_one, hcont_rev, hAC_rev, hD_rev.memWeightedLp_one⟩

/-! ### Main weighted Jacobi Sobolev endpoint trace theorems -/

/-- **Right-endpoint weighted Jacobi Sobolev trace inequality**: for `α, β : ℝ`,
`1 ≤ r`, `2 * α + 2 ≤ r`, and `0 < c₀`, there exists `C > 0` depending only on `α, β, r, c₀`
such that for every `a ∈ [-1 + c₀, 1)` and every `g ∈ W_r^1(w^{α,β})` continuous on `[a, 1]`,
`(1 - a)^{α + 1} |g(1)| ≤ C (∫_a^1 |g w^{α,β}| + (1 - a)^{r/2} ∫_a^1 |g^{(r)} φ^r w^{α,β}|)`. -/
theorem exists_pos_endpoint_right_bound_of_memWeightedSobolev
    {α β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hrα : 2 * α + 2 ≤ (r : ℝ)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ {a : ℝ}, -1 + c₀ ≤ a → a < 1 →
      ∀ {g : ℝ → ℝ}, MemWeightedSobolev (jacobiWeight α β) 1 r g →
        ContinuousOn g (Set.Icc a 1) →
        (1 - a) ^ (α + 1) * |g 1| ≤
          C * ((∫ t in a..1, |g t * jacobiWeight α β t|) +
            (1 - a) ^ ((r : ℝ) / 2) *
              ∫ t in a..1, |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)|) := by
  set c_w : ℝ := min ((1 / 2 : ℝ) ^ α) 1 * min (c₀ ^ β) (2 ^ β)
  have hc_w : 0 < c_w := mul_pos (lt_min (by positivity) zero_lt_one)
    (lt_min (by positivity) (by positivity))
  set c_βr : ℝ := min (c₀ ^ (β + (r : ℝ) / 2)) (2 ^ (β + (r : ℝ) / 2))
  have hc_βr : 0 < c_βr := lt_min (by positivity) (by positivity)
  set C₁ : ℝ := (r : ℝ) * (4 * (r : ℝ)) ^ (r - 1) * (4 * (r : ℝ) / c_w)
  set C₂ : ℝ := (1 + (r : ℝ) * (4 * (r : ℝ)) ^ (r - 1)) * (((r - 1)! : ℝ) * c_βr)⁻¹
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun {a} ha_lo ha_lt {g} hg hg_cont ↦ ?_⟩
  set h : ℝ := 1 - a
  have hh_pos : 0 < h := sub_pos.mpr ha_lt
  set I₁ : ℝ := ∫ t in a..1, |g t * jacobiWeight α β t|
  set I₂ : ℝ := ∫ t in a..1, |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)|
  set rhs : ℝ := max C₁ C₂ * (I₁ + h ^ ((r : ℝ) / 2) * I₂)
  have hb_bound : ∀ b ∈ Set.Ioo ((a + 1) / 2) 1, h ^ (α + 1) * |g b| ≤ rhs := by
    intro b hb
    have hhalf_lt : a + h / 2 < b := by
      have : a + h / 2 = (a + 1) / 2 := by dsimp [h]; ring
      linarith [hb.1]
    have hx_exists : ∀ j : Fin r, ∃ x_j ∈ Set.Icc (subintervalLeft a h r j)
        (subintervalRight a h r j),
        IsMinOn (fun t ↦ |g t|) (Set.Icc (subintervalLeft a h r j) (subintervalRight a h r j))
          x_j := by
      intro j
      have hle := (subintervalLeft_lt_subintervalRight a h hh_pos hr j).le
      have hsub : Set.Icc (subintervalLeft a h r j) (subintervalRight a h r j) ⊆ Set.Icc a 1 :=
        fun t ht ↦ ⟨(a_le_subintervalLeft a h hh_pos hr j).trans ht.1,
          ht.2.trans ((subintervalRight_le_half a h hh_pos hr j).trans (by linarith))⟩
      exact isCompact_Icc.exists_isMinOn ⟨_, Set.left_mem_Icc.mpr hle⟩
        ((hg_cont.abs).mono hsub)
    choose x hx_mem hx_min using hx_exists
    have hx_lo : ∀ j : Fin r, a ≤ x j := fun j ↦
      (a_le_subintervalLeft a h hh_pos hr j).trans (hx_mem j).1
    have hx_half : ∀ j : Fin r, x j ≤ a + h / 2 := fun j ↦
      (hx_mem j).2.trans (subintervalRight_le_half a h hh_pos hr j)
    have hx_lt_b : ∀ j : Fin r, x j < b := fun j ↦ (hx_half j).trans_lt hhalf_lt
    have hx_gap : ∀ i j : Fin r, i ≠ j → h / (4 * (r : ℝ)) ≤ |x j - x i| := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hpos : h / (4 * (r : ℝ)) ≤ x j - x i := by
          linarith [(hx_mem i).2, (hx_mem j).1, subinterval_gap a h hh_pos hr hlt]
        exact hpos.trans (le_abs_self _)
      · have hpos : h / (4 * (r : ℝ)) ≤ x i - x j := by
          linarith [(hx_mem j).2, (hx_mem i).1, subinterval_gap a h hh_pos hr hgt]
        rw [abs_sub_comm]
        exact hpos.trans (le_abs_self _)
    have hx_inj : Function.Injective x := fun i j hij ↦ by
      by_contra hne
      have := hx_gap i j hne
      rw [hij, sub_self, abs_zero] at this
      linarith [show (0 : ℝ) < h / (4 * (r : ℝ)) by positivity]
    have hx0_le : ∀ j : Fin r, x ⟨0, hr⟩ ≤ x j := fun j ↦ by
      rcases eq_or_ne (⟨0, hr⟩ : Fin r) j with rfl | hne
      · exact le_rfl
      · have h0j : (⟨0, hr⟩ : Fin r) < j := Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0.symm))
        linarith [(hx_mem ⟨0, hr⟩).2, (hx_mem j).1, subinterval_gap a h hh_pos hr h0j,
          show (0 : ℝ) < h / (4 * (r : ℝ)) by positivity]
    have hg_int : IntervalIntegrable (fun t ↦ |g t * jacobiWeight α β t|) volume (-1) 1 :=
      hg.memWeightedL1.intervalIntegrable_abs
    have ha_m1 : -1 ≤ a := by linarith
    have hg_int_a1 : IntervalIntegrable (fun t ↦ |g t * jacobiWeight α β t|) volume a 1 :=
      hg_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha_m1, ha_lt.le⟩)
        (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by norm_num, le_rfl⟩))
    have hgx_bound : ∀ j : Fin r, h ^ (α + 1) * |g (x j)| ≤ (4 * (r : ℝ) / c_w) * I₁ := fun j ↦ by
      set lj := subintervalLeft a h r j
      set uj := subintervalRight a h r j
      have hl_u : lj ≤ uj := (subintervalLeft_lt_subintervalRight a h hh_pos hr j).le
      have hlen : uj - lj = h / (4 * (r : ℝ)) := by
        dsimp [lj, uj, subintervalLeft, subintervalRight]; ring
      have hsub_a1 : Set.Icc lj uj ⊆ Set.Icc a 1 := fun t ht ↦
        ⟨(a_le_subintervalLeft a h hh_pos hr j).trans ht.1,
          ht.2.trans ((subintervalRight_le_half a h hh_pos hr j).trans (by linarith))⟩
      have hcont_g : ContinuousOn (fun t ↦ |g t|) (Set.Icc lj uj) := hg_cont.abs.mono hsub_a1
      have h_int_g : IntervalIntegrable (fun t ↦ |g t|) volume lj uj :=
        (by rw [← Set.uIcc_of_le hl_u] at hcont_g; exact hcont_g.intervalIntegrable)
      have h_int_gw : IntervalIntegrable (fun t ↦ |g t * jacobiWeight α β t|) volume lj uj :=
        hg_int_a1.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le ha_lt.le]; exact hsub_a1 (left_mem_Icc.mpr hl_u))
          (by rw [Set.uIcc_of_le ha_lt.le]; exact hsub_a1 (right_mem_Icc.mpr hl_u)))
      have hmin_le : (h / (4 * (r : ℝ))) * |g (x j)| ≤ ∫ t in lj..uj, |g t| := by
        have hc : ∫ t in lj..uj, |g (x j)| = (h / (4 * (r : ℝ))) * |g (x j)| := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
        rw [← hc]
        exact intervalIntegral.integral_mono_on hl_u intervalIntegrable_const h_int_g
          fun t ht ↦ hx_min j ht
      have hweight_le : ∫ t in lj..uj, |g t| ≤
          (c_w * h ^ α)⁻¹ * ∫ t in lj..uj, |g t * jacobiWeight α β t| := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hl_u h_int_g (h_int_gw.const_mul _) fun t ht ↦ ?_
        have hw_lo : c_w * h ^ α ≤ jacobiWeight α β t :=
          jacobiWeight_lower_on_half_interval hc₀ ha_lo ha_lt
            ((a_le_subintervalLeft a h hh_pos hr j).trans ht.1)
            (ht.2.trans (subintervalRight_le_half a h hh_pos hr j))
        have hcwh_pos : 0 < c_w * h ^ α := mul_pos hc_w (Real.rpow_pos_of_pos hh_pos _)
        have hw_pos : 0 < jacobiWeight α β t := lt_of_lt_of_le hcwh_pos hw_lo
        rw [abs_mul, abs_of_pos hw_pos, ← mul_assoc, mul_comm (c_w * h ^ α)⁻¹ _, mul_assoc]
        calc |g t| = |g t| * 1 := (mul_one _).symm
          _ ≤ |g t| * ((c_w * h ^ α)⁻¹ * jacobiWeight α β t) :=
              mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hcwh_pos).mpr (by simpa using hw_lo))
                (abs_nonneg _)
      have hae_nn : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc a 1)),
          0 ≤ |g t * jacobiWeight α β t| := Eventually.of_forall fun _ ↦ abs_nonneg _
      have hmono_a1 : ∫ t in lj..uj, |g t * jacobiWeight α β t| ≤ I₁ :=
        intervalIntegral.integral_mono_interval (a_le_subintervalLeft a h hh_pos hr j) hl_u
          ((subintervalRight_le_half a h hh_pos hr j).trans (by linarith)) hae_nn hg_int_a1
      have h_pow : h ^ (α + 1) * ((h / (4 * (r : ℝ)))⁻¹ * (c_w * h ^ α)⁻¹) =
          4 * (r : ℝ) / c_w := by
        rw [Real.rpow_add hh_pos, Real.rpow_one]
        have hha_ne : h ^ α ≠ 0 := (Real.rpow_pos_of_pos hh_pos _).ne'
        field_simp [hh_pos.ne', hr_pos.ne', hc_w.ne', hha_ne]
      have h1 : |g (x j)| ≤ (h / (4 * (r : ℝ)))⁻¹ * ∫ t in lj..uj, |g t| :=
        (le_inv_mul_iff₀ (by positivity : 0 < h / (4 * (r : ℝ)))).mpr hmin_le
      calc h ^ (α + 1) * |g (x j)|
          ≤ h ^ (α + 1) * ((h / (4 * (r : ℝ)))⁻¹ *
              ((c_w * h ^ α)⁻¹ * ∫ t in lj..uj, |g t * jacobiWeight α β t|)) := by
            gcongr; exact h1.trans (mul_le_mul_of_nonneg_left hweight_le (by positivity))
        _ = (h ^ (α + 1) * ((h / (4 * (r : ℝ)))⁻¹ * (c_w * h ^ α)⁻¹)) *
              ∫ t in lj..uj, |g t * jacobiWeight α β t| := by ring
        _ = (4 * (r : ℝ) / c_w) * ∫ t in lj..uj, |g t * jacobiWeight α β t| := by rw [h_pow]
        _ ≤ (4 * (r : ℝ) / c_w) * I₁ := by gcongr
    set x₀ : ℝ := x ⟨0, hr⟩
    set P : ℝ[X] := ∑ k ∈ Finset.range r, C (iteratedDeriv k g x₀ / (k ! : ℝ)) * (X - C x₀) ^ k
    have hP_deg : P.degree < ((Finset.univ : Finset (Fin r)).card : ℕ) := by
      rw [Finset.card_fin]
      refine (degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).2 fun k hk ↦ ?_)
      rw [Finset.mem_range] at hk
      refine (degree_mul_le _ _).trans_lt ?_
      have hc : (C (iteratedDeriv k g x₀ / (k ! : ℝ))).degree ≤ 0 := degree_C_le
      have hp : ((X - C x₀) ^ k).degree ≤ (k : WithBot ℕ) := by
        calc ((X - C x₀) ^ k).degree ≤ k • (X - C x₀ : ℝ[X]).degree := degree_pow_le _ k
          _ = (k : WithBot ℕ) := by simp [degree_X_sub_C]
      have hsum : (C (iteratedDeriv k g x₀ / (k ! : ℝ))).degree + ((X - C x₀) ^ k).degree ≤
          (k : WithBot ℕ) := (add_le_add hc hp).trans (by simp)
      exact hsum.trans_lt (Nat.cast_lt.mpr hk)
    have hP_interp : P.eval b =
        ∑ j : Fin r, P.eval (x j) * (Lagrange.basis Finset.univ x j).eval b := by
      have hP_eq := Lagrange.eq_interpolate hx_inj.injOn hP_deg
      conv_lhs => rw [hP_eq]
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul, eval_C]
    have h_gb_eq : g b =
        (∑ j : Fin r, g (x j) * (Lagrange.basis Finset.univ x j).eval b) +
          (g b - P.eval b) -
          ∑ j : Fin r, (g (x j) - P.eval (x j)) * (Lagrange.basis Finset.univ x j).eval b := by
      rw [hP_interp]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    have h_basis_bd : ∀ j : Fin r,
        |(Lagrange.basis Finset.univ x j).eval b| ≤ (4 * (r : ℝ)) ^ (r - 1) :=
      abs_lagrange_basis_le hr hx_lo hx_lt_b hb.2.le hx_gap
    have h_rem_b : h ^ (α + 1) * |g b - P.eval b| ≤
        (((r - 1)! : ℝ) * c_βr)⁻¹ * h ^ ((r : ℝ) / 2) * I₂ :=
      taylor_remainder_bound_on_subinterval hr hrα hc₀ ha_lo (hx_lo ⟨0, hr⟩)
        (hx_lt_b ⟨0, hr⟩).le le_rfl hb.2 hg
    have h_rem_x : ∀ j : Fin r, h ^ (α + 1) * |g (x j) - P.eval (x j)| ≤
        (((r - 1)! : ℝ) * c_βr)⁻¹ * h ^ ((r : ℝ) / 2) * I₂ := fun j ↦
      taylor_remainder_bound_on_subinterval hr hrα hc₀ ha_lo (hx_lo ⟨0, hr⟩) (hx0_le j)
        (hx_lt_b j).le hb.2 hg
    have h_abs_gb : h ^ (α + 1) * |g b| ≤
        (∑ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| * (h ^ (α + 1) * |g (x j)|)) +
          h ^ (α + 1) * |g b - P.eval b| +
          ∑ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| *
            (h ^ (α + 1) * |g (x j) - P.eval (x j)|) := by
      have htri1 : |g b| ≤
          |∑ j : Fin r, g (x j) * (Lagrange.basis Finset.univ x j).eval b| +
            |g b - P.eval b| +
            |∑ j : Fin r, (g (x j) - P.eval (x j)) * (Lagrange.basis Finset.univ x j).eval b| := by
        conv_lhs => rw [h_gb_eq]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hsum1 : |∑ j : Fin r, g (x j) * (Lagrange.basis Finset.univ x j).eval b| ≤
          ∑ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| * |g (x j)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, mul_comm]
      have hsum2 : |∑ j : Fin r, (g (x j) - P.eval (x j)) *
            (Lagrange.basis Finset.univ x j).eval b| ≤
          ∑ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| * |g (x j) - P.eval (x j)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, mul_comm]
      have hmul := mul_le_mul_of_nonneg_left
        (htri1.trans (add_le_add (add_le_add hsum1 le_rfl) hsum2))
        (Real.rpow_nonneg hh_pos.le (α + 1))
      refine hmul.trans_eq ?_
      simp only [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h_s1 : ∑ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| *
        (h ^ (α + 1) * |g (x j)|) ≤ C₁ * I₁ := by
      have hterm : ∀ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| *
          (h ^ (α + 1) * |g (x j)|) ≤
          (4 * (r : ℝ)) ^ (r - 1) * ((4 * (r : ℝ) / c_w) * I₁) := fun j ↦
        mul_le_mul (h_basis_bd j) (hgx_bound j) (mul_nonneg (Real.rpow_nonneg hh_pos.le _)
          (abs_nonneg _)) (by positivity)
      calc ∑ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| * (h ^ (α + 1) * |g (x j)|)
          ≤ ∑ _j : Fin r, (4 * (r : ℝ)) ^ (r - 1) * ((4 * (r : ℝ) / c_w) * I₁) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = C₁ * I₁ := by simp [C₁]; ring
    have h_s2 : h ^ (α + 1) * |g b - P.eval b| +
        ∑ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| *
          (h ^ (α + 1) * |g (x j) - P.eval (x j)|) ≤ C₂ * (h ^ ((r : ℝ) / 2) * I₂) := by
      have hterm : ∀ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| *
          (h ^ (α + 1) * |g (x j) - P.eval (x j)|) ≤
          (4 * (r : ℝ)) ^ (r - 1) * ((((r - 1)! : ℝ) * c_βr)⁻¹ * h ^ ((r : ℝ) / 2) * I₂) :=
        fun j ↦ mul_le_mul (h_basis_bd j) (h_rem_x j)
          (mul_nonneg (Real.rpow_nonneg hh_pos.le _) (abs_nonneg _)) (by positivity)
      have hsum : ∑ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| *
            (h ^ (α + 1) * |g (x j) - P.eval (x j)|) ≤
          (r : ℝ) * (4 * (r : ℝ)) ^ (r - 1) *
            ((((r - 1)! : ℝ) * c_βr)⁻¹ * h ^ ((r : ℝ) / 2) * I₂) := by
        calc ∑ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| *
              (h ^ (α + 1) * |g (x j) - P.eval (x j)|)
            ≤ ∑ _j : Fin r, (4 * (r : ℝ)) ^ (r - 1) *
                ((((r - 1)! : ℝ) * c_βr)⁻¹ * h ^ ((r : ℝ) / 2) * I₂) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (r : ℝ) * (4 * (r : ℝ)) ^ (r - 1) *
                ((((r - 1)! : ℝ) * c_βr)⁻¹ * h ^ ((r : ℝ) / 2) * I₂) := by
              simp; ring
      calc h ^ (α + 1) * |g b - P.eval b| +
            ∑ j : Fin r, |(Lagrange.basis Finset.univ x j).eval b| *
              (h ^ (α + 1) * |g (x j) - P.eval (x j)|)
          ≤ (((r - 1)! : ℝ) * c_βr)⁻¹ * h ^ ((r : ℝ) / 2) * I₂ +
              (r : ℝ) * (4 * (r : ℝ)) ^ (r - 1) *
                ((((r - 1)! : ℝ) * c_βr)⁻¹ * h ^ ((r : ℝ) / 2) * I₂) := add_le_add h_rem_b hsum
        _ = C₂ * (h ^ ((r : ℝ) / 2) * I₂) := by dsimp [C₂]; ring
    have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg ha_lt.le fun _ _ ↦ abs_nonneg _
    have hI₂_nn : 0 ≤ I₂ := intervalIntegral.integral_nonneg ha_lt.le fun _ _ ↦ abs_nonneg _
    calc h ^ (α + 1) * |g b|
        ≤ C₁ * I₁ + C₂ * (h ^ ((r : ℝ) / 2) * I₂) := by linarith
      _ ≤ max C₁ C₂ * I₁ + max C₁ C₂ * (h ^ ((r : ℝ) / 2) * I₂) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hI₁_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg (Real.rpow_nonneg hh_pos.le _) hI₂_nn))
      _ = rhs := by dsimp [rhs]; ring
  have h1_mem : (1 : ℝ) ∈ Set.Ioi ((a + 1) / 2) := by
    rw [Set.mem_Ioi]; linarith [ha_lt]
  have hmem_nhdsLT : Set.Ioo ((a + 1) / 2) 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h1_mem)) self_mem_nhdsWithin
  have hIcc_nhdsLT : Set.Icc a 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_of_superset hmem_nhdsLT fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
  have h_tendsto : Tendsto (fun b : ℝ ↦ h ^ (α + 1) * |g b|) (𝓝[<] (1 : ℝ))
      (𝓝 (h ^ (α + 1) * |g 1|)) := by
    have hg_cont_at : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) :=
      (hg_cont 1 ⟨ha_lt.le, le_rfl⟩).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr hIcc_nhdsLT))
    exact (hg_cont_at.abs).const_mul (h ^ (α + 1))
  exact le_of_tendsto h_tendsto (eventually_of_mem hmem_nhdsLT hb_bound)

/-- **Left-endpoint weighted Jacobi Sobolev trace inequality**: for `α, β : ℝ`,
`1 ≤ r`, `2 * β + 2 ≤ r`, and `0 < c₀`, there exists `C > 0` depending only on `α, β, r, c₀`
such that for every `b ∈ (-1, 1 - c₀]` and every `g ∈ W_r^1(w^{α,β})` continuous on `[-1, b]`,
`(1 + b)^{β + 1} |g(-1)| ≤ C (∫_{-1}^b |g w^{α,β}| + (1 + b)^{r/2} ∫_{-1}^b |g^{(r)} φ^r w^{α,β}|)`.
-/
theorem exists_pos_endpoint_left_bound_of_memWeightedSobolev
    {α β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hrβ : 2 * β + 2 ≤ (r : ℝ)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ {b : ℝ}, -1 < b → b ≤ 1 - c₀ →
      ∀ {g : ℝ → ℝ}, MemWeightedSobolev (jacobiWeight α β) 1 r g →
        ContinuousOn g (Set.Icc (-1) b) →
        (1 + b) ^ (β + 1) * |g (-1)| ≤
          C * ((∫ t in (-1)..b, |g t * jacobiWeight α β t|) +
            (1 + b) ^ ((r : ℝ) / 2) *
              ∫ t in (-1)..b, |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)|) := by
  obtain ⟨C, hC, hbd⟩ := exists_pos_endpoint_right_bound_of_memWeightedSobolev
    (α := β) (β := α) hr hrβ hc₀
  refine ⟨C, hC, fun {b} hb_gt hb_le {g} hg hg_cont ↦ ?_⟩
  let g_rev : ℝ → ℝ := fun t ↦ g (-t)
  have hg_rev_sob : MemWeightedSobolev (jacobiWeight β α) 1 r g_rev :=
    memWeightedSobolev_comp_neg hg
  have hg_rev_cont : ContinuousOn g_rev (Set.Icc (-b) 1) :=
    hg_cont.comp continuous_neg.continuousOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h_app := hbd (by linarith : -1 + c₀ ≤ -b) (by linarith : -b < 1) hg_rev_sob hg_rev_cont
  have hjac : ∀ t : ℝ, jacobiWeight β α t = jacobiWeight α β (-t) := fun t ↦ by
    rw [jacobiWeight_def, jacobiWeight_def, show 1 - -t = 1 + t by ring,
      show 1 + -t = 1 - t by ring, mul_comm]
  have hI1 : ∫ t in (-b)..1, |g_rev t * jacobiWeight β α t| =
      ∫ t in (-1)..b, |g t * jacobiWeight α β t| := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -b) (b := 1)
      (fun t ↦ |g t * jacobiWeight α β t|)
    simp only [neg_neg] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [g_rev, hjac]
  have hI2 : ∫ t in (-b)..1,
        |iteratedDeriv r g_rev t * (jacobiPhi t ^ r * jacobiWeight β α t)| =
      ∫ t in (-1)..b, |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)| := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -b) (b := 1)
      (fun t ↦ |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)|)
    simp only [neg_neg] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show iteratedDeriv r g_rev t = (-1 : ℝ) ^ r * iteratedDeriv r g (-t) from by
      simpa [smul_eq_mul] using iteratedDeriv_comp_neg r g t]
    rw [jacobiPhi_neg, hjac, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [hI1, hI2, sub_neg_eq_add] at h_app
  dsimp [g_rev] at h_app
  exact h_app

/-! ### Global `weightedL1Norm` endpoint trace corollaries -/

/-- Global `weightedL1Norm` right-endpoint trace inequality on `[-1, 1]` for `α, β : ℝ`,
`1 ≤ r`, `2 * α + 2 ≤ r`, and `0 < c₀`. -/
theorem exists_pos_endpoint_right_weightedL1Norm_bound_of_memWeightedSobolev
    {α β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hrα : 2 * α + 2 ≤ (r : ℝ)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ {a : ℝ}, -1 + c₀ ≤ a → a < 1 →
      ∀ {g : ℝ → ℝ}, MemWeightedSobolev (jacobiWeight α β) 1 r g →
        ContinuousOn g (Set.Icc a 1) →
        (1 - a) ^ (α + 1) * |g 1| ≤
          C * (weightedL1Norm (jacobiWeight α β) g +
            (1 - a) ^ ((r : ℝ) / 2) *
              weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
                (iteratedDeriv r g)) := by
  obtain ⟨C, hC, hbd⟩ := exists_pos_endpoint_right_bound_of_memWeightedSobolev
    (β := β) hr hrα hc₀
  refine ⟨C, hC, fun {a} ha_lo ha_lt {g} hg hg_cont ↦ ?_⟩
  have h1 : ∫ t in a..1, |g t * jacobiWeight α β t| ≤ weightedL1Norm (jacobiWeight α β) g := by
    rw [weightedL1Norm_def]
    exact intervalIntegral.integral_mono_interval (by linarith) ha_lt.le le_rfl
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hg.memWeightedL1.intervalIntegrable_abs
  have h2 : ∫ t in a..1, |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)| ≤
      weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) (iteratedDeriv r g) := by
    rw [weightedL1Norm_def]
    exact intervalIntegral.integral_mono_interval (by linarith) ha_lt.le le_rfl
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((memWeightedL1_iff_memWeightedLp_one _ _).mpr
        hg.memWeightedLp_iteratedDeriv).intervalIntegrable_abs
  have hpow_nn : 0 ≤ (1 - a) ^ ((r : ℝ) / 2) := Real.rpow_nonneg (sub_nonneg.mpr ha_lt.le) _
  exact (hbd ha_lo ha_lt hg hg_cont).trans (mul_le_mul_of_nonneg_left
    (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hpow_nn)) hC.le)

/-- Global `weightedL1Norm` left-endpoint trace inequality on `[-1, 1]` for `α, β : ℝ`,
`1 ≤ r`, `2 * β + 2 ≤ r`, and `0 < c₀`. -/
theorem exists_pos_endpoint_left_weightedL1Norm_bound_of_memWeightedSobolev
    {α β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hrβ : 2 * β + 2 ≤ (r : ℝ)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ {b : ℝ}, -1 < b → b ≤ 1 - c₀ →
      ∀ {g : ℝ → ℝ}, MemWeightedSobolev (jacobiWeight α β) 1 r g →
        ContinuousOn g (Set.Icc (-1) b) →
        (1 + b) ^ (β + 1) * |g (-1)| ≤
          C * (weightedL1Norm (jacobiWeight α β) g +
            (1 + b) ^ ((r : ℝ) / 2) *
              weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
                (iteratedDeriv r g)) := by
  obtain ⟨C, hC, hbd⟩ := exists_pos_endpoint_left_bound_of_memWeightedSobolev
    (α := α) hr hrβ hc₀
  refine ⟨C, hC, fun {b} hb_gt hb_le {g} hg hg_cont ↦ ?_⟩
  have h1 : ∫ t in (-1)..b, |g t * jacobiWeight α β t| ≤ weightedL1Norm (jacobiWeight α β) g := by
    rw [weightedL1Norm_def]
    exact intervalIntegral.integral_mono_interval le_rfl hb_gt.le (by linarith)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hg.memWeightedL1.intervalIntegrable_abs
  have h2 : ∫ t in (-1)..b, |iteratedDeriv r g t * (jacobiPhi t ^ r * jacobiWeight α β t)| ≤
      weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) (iteratedDeriv r g) := by
    rw [weightedL1Norm_def]
    exact intervalIntegral.integral_mono_interval le_rfl hb_gt.le (by linarith)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((memWeightedL1_iff_memWeightedLp_one _ _).mpr
        hg.memWeightedLp_iteratedDeriv).intervalIntegrable_abs
  have hpow_nn : 0 ≤ (1 + b) ^ ((r : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  exact (hbd hb_gt hb_le hg hg_cont).trans (mul_le_mul_of_nonneg_left
    (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hpow_nn)) hC.le)

/-! ### Non-degenerate concrete witness -/

/-- Non-degenerate concrete witness of the right-endpoint trace setting at `α = 0, β = 0, r = 2`,
`g(t) = t²`, and `a = 1 / 2`. -/
theorem endpoint_right_bound_witness_sq :
    let g : ℝ → ℝ := fun t ↦ t ^ 2
    MemWeightedSobolev (jacobiWeight 0 0) 1 2 g ∧
    ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) ∧
    (1 - (1 / 2 : ℝ)) ^ ((0 : ℝ) + 1) * |g 1| = 1 / 2 ∧
    (∫ t in (1 / 2 : ℝ)..1, |g t * jacobiWeight 0 0 t|) = 7 / 24 ∧
    (∫ t in (1 / 2 : ℝ)..1, |iteratedDeriv 2 g t * (jacobiPhi t ^ 2 * jacobiWeight 0 0 t)|) =
      5 / 12 := by
  intro g
  have hg_poly : g = fun t : ℝ ↦ (X ^ 2 : ℝ[X]).eval t := by ext t; simp [g]
  have hmem : MemWeightedSobolev (jacobiWeight 0 0) 1 2 g := by
    rw [hg_poly]
    exact MemWeightedSobolev.poly (by norm_num) (by norm_num) (by norm_num) (X ^ 2)
  have hcont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) := (continuous_id.pow 2).continuousOn
  have hlhs : (1 - (1 / 2 : ℝ)) ^ ((0 : ℝ) + 1) * |g 1| = 1 / 2 := by
    norm_num [g]
  have hint1 : ∫ t in (1 / 2 : ℝ)..1, |g t * jacobiWeight 0 0 t| = 7 / 24 := by
    have heq : ∫ t in (1 / 2 : ℝ)..1, |g t * jacobiWeight 0 0 t| =
        ∫ t in (1 / 2 : ℝ)..1, t ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
      simp [g, abs_of_nonneg (sq_nonneg t)]
    rw [heq, integral_pow]
    norm_num
  have hd2 : iteratedDeriv 2 g = fun _ : ℝ ↦ (2 : ℝ) := by
    have h1 : deriv g = fun t : ℝ ↦ 2 * t := by ext t; simp [g]
    have h2 : deriv (fun t : ℝ ↦ 2 * t) = fun _ : ℝ ↦ (2 : ℝ) := by ext t; simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
  have hint2 : ∫ t in (1 / 2 : ℝ)..1,
      |iteratedDeriv 2 g t * (jacobiPhi t ^ 2 * jacobiWeight 0 0 t)| = 5 / 12 := by
    have heq1 : ∫ t in (1 / 2 : ℝ)..1,
        |iteratedDeriv 2 g t * (jacobiPhi t ^ 2 * jacobiWeight 0 0 t)| =
        ∫ t in (1 / 2 : ℝ)..1, (2 - 2 * t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      rw [hd2, jacobiPhi_sq ht_Icc, jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one,
        mul_one]
      have hnn : 0 ≤ (2 : ℝ) * (1 - t ^ 2) := by nlinarith [ht.1, ht.2]
      rw [abs_of_nonneg hnn]
      ring
    have hi : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 2) volume (1 / 2) 1 :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
    rw [heq1, intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow]
    norm_num
  exact ⟨hmem, hcont, hlhs, hint1, hint2⟩

end Polynomial
end
