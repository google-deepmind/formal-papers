/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TorusHeatKernel

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import TauCeti.Analysis.Fourier.Monomial

/-!
# Strict Monotonicity of the 1D Periodic Heat Kernel

Establishes the real cosine Fourier expansion, the analytic Jacobi triple product factorization,
and strict spatial monotonicity (antitonicity on `[0, 1 / 2]` and `[0, π]`) of the 1D periodic
heat kernel `UnitAddTorus.torusHeatKernel 1`, its `2π`-periodic rescaling `periodicHeatKernel2Pi`,
and the `2π`-periodic Gaussian lattice sum `gaussianLatticeSum2Pi`.

## Main declarations

* `UnitAddTorus.torusHeatKernel_one_eq_tsum_cos`: cosine Fourier expansion of `torusHeatKernel 1 t`
  for `t > 0`.
* `UnitAddTorus.torusHeatKernel_one_eq_jacobi_tprod`: Jacobi triple product factorization of
  `torusHeatKernel 1 t` for `t > 0`.
* `UnitAddTorus.strictAntiOn_torusHeatKernel_one`,
  `UnitAddTorus.strictAntiOn_torusHeatKernel_one_Ioo`: strict antitonicity on `[0, 1 / 2]` and
  `(0, 1 / 2)` for `t > 0`.
* `UnitAddTorus.periodicHeatKernel2Pi`, `UnitAddTorus.periodicHeatKernel2Pi_def`,
  `UnitAddTorus.periodicHeatKernel2Pi_neg`, `UnitAddTorus.periodicHeatKernel2Pi_periodic`,
  `UnitAddTorus.periodicHeatKernel2Pi_pos`,
  `UnitAddTorus.periodicHeatKernel2Pi_eq_torusHeatKernel`,
  `UnitAddTorus.strictAntiOn_periodicHeatKernel2Pi`,
  `UnitAddTorus.strictAntiOn_periodicHeatKernel2Pi_Ioo`: `2π`-periodic heat kernel API and strict
  antitonicity on `[0, π]` and `(0, π)`.
* `UnitAddTorus.gaussianLatticeSum2Pi`, `UnitAddTorus.gaussianLatticeSum2Pi_def`,
  `UnitAddTorus.gaussianLatticeSum2Pi_neg`, `UnitAddTorus.gaussianLatticeSum2Pi_periodic`,
  `UnitAddTorus.gaussianLatticeSum2Pi_pos`,
  `UnitAddTorus.gaussianLatticeSum2Pi_eq_periodicHeatKernel2Pi`,
  `UnitAddTorus.gaussianLatticeSum2Pi_eq_torusHeatKernel`,
  `UnitAddTorus.strictAntiOn_gaussianLatticeSum2Pi`,
  `UnitAddTorus.strictAntiOn_gaussianLatticeSum2Pi_Ioo`: `2π`-periodic Gaussian lattice sum API
  and strict antitonicity on `[0, π]` and `(0, π)`.
* Non-vacuity and sharpness witnesses: `UnitAddTorus.torusHeatKernel_one_quarter_lt_zero`,
  `UnitAddTorus.periodicHeatKernel2Pi_one_one_lt_zero`,
  `UnitAddTorus.gaussianLatticeSum2Pi_one_one_lt_zero`,
  `UnitAddTorus.not_antitoneOn_periodicHeatKernel2Pi_Ioo`,
  `UnitAddTorus.not_monotoneOn_periodicHeatKernel2Pi_Ioo`,
  `UnitAddTorus.not_antitoneOn_gaussianLatticeSum2Pi_Ioo`,
  `UnitAddTorus.not_antitoneOn_torusHeatKernel_one_Ioo`.

## References

* Xavier Cabre, Gyula Csató, Albert Mas, *Existence and symmetry of periodic nonlocal-CMC
  surfaces via variational methods*, arXiv:2210.15590 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Real Set Topology WithLp

namespace UnitAddTorus

/-! ### 1. Cosine Fourier Series and Jacobi Triple Product Factorization -/

private lemma hasSum_torusHeatKernel_one_complex {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasSum
      (fun k : ℤ ↦
        (Real.exp (-4 * π ^ 2 * t * (k : ℝ) ^ 2) : ℂ) * Complex.exp (2 * π * I * k * z))
      (torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle)) : ℂ) := by
  let x₀ : UnitAddTorus (Fin 1) := fun _ ↦ (z : UnitAddCircle)
  have hC := (hasSum_torusHeatKernel_mFourier (n := 1) ht).map
    (ContinuousMap.evalCLM ℂ x₀) (ContinuousMap.evalCLM ℂ x₀).continuous
  have hZ := (Equiv.funUnique (Fin 1) ℤ).symm.hasSum_iff.2 hC
  refine hZ.congr_fun fun k ↦ ?_
  simp only [Function.comp_def, ContinuousMap.evalCLM_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Equiv.funUnique_symm_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, TauCeti.UnitAddTorus.mFourier_coe_apply, x₀]
  dsimp [uniqueElim]
  congr 2; ring

/-- For `t > 0` and `z : ℝ`, the 1D periodic heat kernel has the real cosine Fourier series
`∑' k : ℤ, exp (-4π² t k²) cos (2π k z)`. -/
theorem torusHeatKernel_one_eq_tsum_cos {t : ℝ} (ht : 0 < t) (z : ℝ) :
    torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle)) =
      ∑' k : ℤ, Real.exp (-4 * π ^ 2 * t * (k : ℝ) ^ 2) * Real.cos (2 * π * (k : ℝ) * z) := by
  have hR := (hasSum_torusHeatKernel_one_complex ht z).map Complex.reCLM Complex.reCLM.continuous
  refine (hR.congr_fun fun k ↦ ?_).tsum_eq.symm
  have hexp : (2 * π * I * (k : ℂ) * (z : ℂ)) = ((2 * π * (k : ℝ) * z : ℝ) : ℂ) * I := by
    push_cast; ring
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hexp, Complex.exp_ofReal_mul_I_re]

private def jacobiCosFactor (r z : ℝ) (m : ℕ) : ℝ :=
  1 + 2 * r ^ (2 * m + 1) * Real.cos (2 * π * z) + r ^ (4 * m + 2)

private lemma multipliable_jacobiCosFactor {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℝ) :
    Multipliable (jacobiCosFactor r z) := by
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hsum_geom : Summable fun m : ℕ ↦ (2 * r + r ^ 2) * (r ^ 2) ^ m :=
    (summable_geometric_of_lt_one (sq_nonneg r) hr2_lt).mul_left _
  have hsum_norm :
      Summable fun m : ℕ ↦ ‖2 * r ^ (2 * m + 1) * Real.cos (2 * π * z) + r ^ (4 * m + 2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_geom
    have hcos : |Real.cos (2 * π * z)| ≤ 1 := Real.abs_cos_le_one _
    have hpow4 : r ^ (4 * m + 2) ≤ r ^ 2 * (r ^ 2) ^ m := by
      rw [show 4 * m + 2 = 2 * (2 * m) + 2 by ring, pow_add, pow_mul, mul_comm _ (r ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sq_nonneg r) hr2_lt.le (by omega))
        (sq_nonneg r)
    have hpow2 : r ^ (2 * m + 1) = r * (r ^ 2) ^ m := by
      rw [pow_add, pow_one, pow_mul]; ring
    calc ‖2 * r ^ (2 * m + 1) * Real.cos (2 * π * z) + r ^ (4 * m + 2)‖
        ≤ ‖2 * r ^ (2 * m + 1) * Real.cos (2 * π * z)‖ + ‖r ^ (4 * m + 2)‖ := norm_add_le _ _
      _ = 2 * r ^ (2 * m + 1) * |Real.cos (2 * π * z)| + r ^ (4 * m + 2) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (pow_nonneg hr0.le _), Real.norm_of_nonneg (pow_nonneg hr0.le _)]
      _ ≤ 2 * r ^ (2 * m + 1) * 1 + r ^ 2 * (r ^ 2) ^ m := by gcongr
      _ = (2 * r + r ^ 2) * (r ^ 2) ^ m := by rw [hpow2]; ring
  exact (multipliable_one_add_of_summable hsum_norm).congr fun m ↦ by
    dsimp only [jacobiCosFactor]; ring

private lemma multipliable_one_add_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    Multipliable fun m : ℕ ↦ 1 + w * q ^ m := by
  refine multipliable_one_add_of_summable ?_
  simpa only [norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖w‖

/-- **Jacobi triple product factorization of the 1D periodic heat kernel**: for `t > 0` and
`z : ℝ`, writing `r = Real.exp (-4 * π ^ 2 * t)`,
`torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle))` equals
`(∏' m : ℕ, (1 - r ^ (2 * m + 2))) *
  ∏' m : ℕ, (1 + 2 * r ^ (2 * m + 1) * Real.cos (2 * π * z) + r ^ (4 * m + 2))`. -/
theorem torusHeatKernel_one_eq_jacobi_tprod {t : ℝ} (ht : 0 < t) (z : ℝ) :
    torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle)) =
      (∏' m : ℕ, (1 - Real.exp (-4 * π ^ 2 * t) ^ (2 * m + 2))) *
        ∏' m : ℕ,
          (1 + 2 * Real.exp (-4 * π ^ 2 * t) ^ (2 * m + 1) * Real.cos (2 * π * z) +
            Real.exp (-4 * π ^ 2 * t) ^ (4 * m + 2)) := by
  set r : ℝ := Real.exp (-4 * π ^ 2 * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith [sq_pos_of_pos Real.pi_pos])
  set q : ℂ := (r ^ 2 : ℂ)
  set z₀ : ℂ := (r : ℂ) * Complex.exp (2 * π * I * z)
  have hq : ‖q‖ < 1 := by
    dsimp only [q]
    rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
    nlinarith
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq hz₀
  have hLHS :
      (∑' k : ℤ, q ^ (k * (k - 1) / 2) * z₀ ^ k) =
        (torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle)) : ℂ) := by
    rw [← (hasSum_torusHeatKernel_one_complex ht z).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hk2 : 2 * (k * (k - 1) / 2) + k = k ^ 2 := by
      obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd
      rw [show k * (k - 1) / 2 = m by omega]; linarith
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hpow_r : (r : ℂ) ^ (2 * (k * (k - 1) / 2) + k) =
        (Real.exp (-4 * π ^ 2 * t * (k : ℝ) ^ 2) : ℂ) := by
      rw [hk2, ← Complex.ofReal_zpow, ← Real.rpow_intCast r (k ^ 2),
        Real.rpow_def_of_pos hr_pos, Real.log_exp]
      push_cast; ring_nf
    have hpow_exp : (Complex.exp (2 * π * I * z)) ^ k = Complex.exp (2 * π * I * k * z) := by
      rw [← Complex.exp_intCast_mul]; congr 1; ring
    dsimp only [q, z₀]
    rw [mul_zpow, ← zpow_natCast (r : ℂ) 2, ← zpow_mul, Nat.cast_ofNat, ← mul_assoc,
      ← zpow_add₀ hrC, hpow_r, hpow_exp]
  have hq_tprod :
      TauCeti.qPochhammerInf q q =
        ((∏' m : ℕ, (1 - r ^ (2 * m + 2)) : ℝ) : ℂ) := by
    rw [QSeries.qPochhammerInf_self_eq_tprod hq]
    have hmR : Multipliable fun m : ℕ ↦ 1 - r ^ (2 * m + 2) := by
      have h := TauCeti.multipliable_one_sub_pow_mul (q := r ^ 2) (by
        rw [Real.norm_of_nonneg (sq_nonneg r)]; nlinarith) (1 : ℝ)
      exact h.congr fun m ↦ by rw [mul_one, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring]
    have hmap :
        HasProd (fun m : ℕ ↦ ((1 - r ^ (2 * m + 2) : ℝ) : ℂ))
          ((∏' m : ℕ, (1 - r ^ (2 * m + 2)) : ℝ) : ℂ) :=
      hmR.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
    rw [← hmap.tprod_eq]
    refine tprod_congr fun m ↦ ?_
    simp [q, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring]
  have hcos_tprod :
      TauCeti.qPochhammerInf (-z₀) q * TauCeti.qPochhammerInf (-q / z₀) q =
        ((∏' m : ℕ, jacobiCosFactor r z m : ℝ) : ℂ) := by
    rw [QSeries.qPochhammerInf_eq_tprod (-z₀) hq, QSeries.qPochhammerInf_eq_tprod (-q / z₀) hq]
    have hM1 : Multipliable fun m : ℕ ↦ 1 - (-z₀) * q ^ m := by
      simpa only [sub_neg_eq_add, neg_mul] using multipliable_one_add_mul_pow hq z₀
    have hM2 : Multipliable fun m : ℕ ↦ 1 - (-q / z₀) * q ^ m := by
      simpa only [neg_div, neg_mul, sub_neg_eq_add] using multipliable_one_add_mul_pow hq (q / z₀)
    rw [← hM1.tprod_mul hM2]
    have hmR := multipliable_jacobiCosFactor hr_pos hr_lt z
    have hmap :
        HasProd (fun m : ℕ ↦ (jacobiCosFactor r z m : ℂ))
          ((∏' m : ℕ, jacobiCosFactor r z m : ℝ) : ℂ) :=
      hmR.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
    rw [← hmap.tprod_eq]
    refine tprod_congr fun m ↦ ?_
    have hqz : q / z₀ = (r : ℂ) * Complex.exp (-(2 * π * I * z)) := by
      dsimp only [q, z₀]
      rw [Complex.exp_neg, sq]
      field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', Complex.exp_ne_zero _]
    have hsum_exp : Complex.exp (2 * π * I * z) + Complex.exp (-(2 * π * I * z)) =
        (2 * Real.cos (2 * π * z) : ℂ) := by
      have h1 : 2 * π * I * (z : ℂ) = ((2 * π * z : ℝ) : ℂ) * I := by push_cast; ring
      have h2 : (2 * Real.cos (2 * π * z) : ℂ) = ((2 * Real.cos (2 * π * z) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [h1, ← neg_mul, ← Complex.ofReal_neg, h2]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.ofReal_re]
        ring
      · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.ofReal_im]
        ring
    have hpow1 : (r : ℂ) * (r ^ 2 : ℂ) ^ m = (r ^ (2 * m + 1) : ℂ) := by
      rw [← pow_mul, ← pow_succ']
    have hpow2 : (r ^ 2 : ℂ) * ((r ^ 2 : ℂ) ^ m) ^ 2 = (r ^ (4 * m + 2) : ℂ) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, show 2 + 2 * (m * 2) = 4 * m + 2 by ring]
    calc (1 - (-z₀) * q ^ m) * (1 - (-q / z₀) * q ^ m)
        = 1 + (z₀ + q / z₀) * q ^ m + (z₀ * (q / z₀)) * (q ^ m) ^ 2 := by ring
      _ = 1 + (r : ℂ) * (Complex.exp (2 * π * I * z) + Complex.exp (-(2 * π * I * z))) *
            (r ^ 2 : ℂ) ^ m + (r ^ 2 : ℂ) * ((r ^ 2 : ℂ) ^ m) ^ 2 := by
          rw [hqz]; dsimp only [z₀, q]
          have hprod : (r : ℂ) * Complex.exp (2 * π * I * z) *
              ((r : ℂ) * Complex.exp (-(2 * π * I * z))) = (r ^ 2 : ℂ) := by
            rw [mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, sq]
          rw [hprod]; ring
      _ = (jacobiCosFactor r z m : ℂ) := by
          rw [hsum_exp, mul_assoc (r : ℂ) _ ((r ^ 2 : ℂ) ^ m),
            mul_comm (2 * (Real.cos (2 * π * z) : ℂ)), ← mul_assoc (r : ℂ), hpow1, hpow2]
          dsimp only [jacobiCosFactor]
          push_cast; ring
  have hC : (torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle)) : ℂ) =
      (((∏' m : ℕ, (1 - r ^ (2 * m + 2))) * ∏' m : ℕ, jacobiCosFactor r z m : ℝ) : ℂ) := by
    rw [← hLHS, hjtp, mul_assoc, hq_tprod, hcos_tprod, ← Complex.ofReal_mul]
  exact Complex.ofReal_injective hC

/-! ### 2. Strict Monotonicity on `[0, 1 / 2]` -/

private lemma tprod_one_sub_even_pow_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < ∏' m : ℕ, (1 - r ^ (2 * m + 2)) := by
  have hnonneg : 0 ≤ ∏' m : ℕ, (1 - r ^ (2 * m + 2)) := by
    refine tprod_nonneg fun m ↦ ?_
    have : r ^ (2 * m + 2) ≤ 1 := pow_le_one₀ hr0.le hr1.le
    linarith
  have hne : (∏' m : ℕ, (1 - r ^ (2 * m + 2))) ≠ 0 := by
    have hr2 : ‖r ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (sq_nonneg r)]; nlinarith
    have h0 := TauCeti.tprod_one_sub_pow_ne_zero hr2
    refine fun h ↦ h0 ?_
    rw [← h]
    refine tprod_congr fun m ↦ ?_
    rw [← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring]
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma jacobiCosFactor_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℝ) (m : ℕ) :
    0 < jacobiCosFactor r z m := by
  have hcos : -1 ≤ Real.cos (2 * π * z) := Real.neg_one_le_cos _
  have hrm : r ^ (2 * m + 1) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hsq : r ^ (4 * m + 2) = (r ^ (2 * m + 1)) ^ 2 := by
    rw [← pow_mul, show (2 * m + 1) * 2 = 4 * m + 2 by ring]
  have hlb : (1 - r ^ (2 * m + 1)) ^ 2 ≤ jacobiCosFactor r z m := by
    dsimp only [jacobiCosFactor]
    rw [hsq]
    nlinarith [pow_nonneg hr0.le (2 * m + 1)]
  exact lt_of_lt_of_le (sq_pos_of_pos (sub_pos.2 hrm)) hlb

private lemma summable_jacobiCosFactor_shift_sub_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℝ) :
    Summable fun m : ℕ ↦
      ‖2 * r ^ (2 * (m + 1) + 1) * Real.cos (2 * π * z) + r ^ (4 * (m + 1) + 2)‖ := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (2 * r + r ^ 2))
  have hcos_le : |Real.cos (2 * π * z)| ≤ 1 := Real.abs_cos_le_one _
  have hpow4 : r ^ (4 * (m + 1) + 2) ≤ r ^ 2 * (r ^ 2) ^ m := by
    rw [show 4 * (m + 1) + 2 = 2 + (4 * m + 4) by ring, pow_add, ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) (sq_nonneg r)
  have hpow2 : r ^ (2 * (m + 1) + 1) ≤ r * (r ^ 2) ^ m := by
    rw [show 2 * (m + 1) + 1 = 1 + (2 * m + 2) by ring, pow_add, pow_one, ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) hr0.le
  calc ‖2 * r ^ (2 * (m + 1) + 1) * Real.cos (2 * π * z) + r ^ (4 * (m + 1) + 2)‖
      ≤ 2 * r ^ (2 * (m + 1) + 1) * |Real.cos (2 * π * z)| + r ^ (4 * (m + 1) + 2) := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (pow_nonneg hr0.le _), Real.norm_of_nonneg (pow_nonneg hr0.le _)]
    _ ≤ 2 * (r * (r ^ 2) ^ m) * 1 + r ^ 2 * (r ^ 2) ^ m := by
        refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity))
          hcos_le (abs_nonneg _) (by positivity)) hpow4
    _ = (2 * r + r ^ 2) * (r ^ 2) ^ m := by ring

private lemma multipliable_jacobiCosFactor_shift {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℝ) :
    Multipliable fun m : ℕ ↦ jacobiCosFactor r z (m + 1) :=
  (multipliable_one_add_of_summable (summable_jacobiCosFactor_shift_sub_one hr0 hr1 z)).congr
    fun m ↦ by dsimp only [jacobiCosFactor]; ring

private lemma tprod_jacobiCosFactor_shift_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℝ) :
    0 < ∏' m : ℕ, jacobiCosFactor r z (m + 1) := by
  have hnn : 0 ≤ ∏' m : ℕ, jacobiCosFactor r z (m + 1) :=
    tprod_nonneg fun m ↦ (jacobiCosFactor_pos hr0 hr1 z (m + 1)).le
  have hne1 : ∀ m : ℕ,
      1 + (2 * r ^ (2 * (m + 1) + 1) * Real.cos (2 * π * z) + r ^ (4 * (m + 1) + 2)) ≠ 0 :=
    fun m ↦ by
      have hpos := jacobiCosFactor_pos hr0 hr1 z (m + 1)
      dsimp only [jacobiCosFactor] at hpos; linarith
  have hne : (∏' m : ℕ, jacobiCosFactor r z (m + 1)) ≠ 0 := by
    simpa only [jacobiCosFactor, add_assoc] using
      tprod_one_add_ne_zero_of_summable hne1 (summable_jacobiCosFactor_shift_sub_one hr0 hr1 z)
  exact lt_of_le_of_ne hnn hne.symm

private lemma tprod_jacobiCosFactor_lt_tprod {r z₁ z₂ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcos : Real.cos (2 * π * z₂) < Real.cos (2 * π * z₁)) :
    ∏' m : ℕ, jacobiCosFactor r z₂ m < ∏' m : ℕ, jacobiCosFactor r z₁ m := by
  have hle : ∀ m : ℕ, jacobiCosFactor r z₂ m ≤ jacobiCosFactor r z₁ m := fun m ↦ by
    dsimp only [jacobiCosFactor]
    have hmul := mul_le_mul_of_nonneg_left hcos.le (show 0 ≤ 2 * r ^ (2 * m + 1) by positivity)
    linarith
  have h0_lt : jacobiCosFactor r z₂ 0 < jacobiCosFactor r z₁ 0 := by
    dsimp only [jacobiCosFactor]
    have hmul := mul_lt_mul_of_pos_left hcos (show 0 < 2 * r ^ (2 * 0 + 1) by positivity)
    linarith
  have hm_shift₁ := multipliable_jacobiCosFactor_shift hr0 hr1 z₁
  have hm_shift₂ := multipliable_jacobiCosFactor_shift hr0 hr1 z₂
  have hsplit₁ : (∏' m : ℕ, jacobiCosFactor r z₁ m) =
      jacobiCosFactor r z₁ 0 * ∏' m : ℕ, jacobiCosFactor r z₁ (m + 1) :=
    tprod_eq_zero_mul' hm_shift₁
  have hsplit₂ : (∏' m : ℕ, jacobiCosFactor r z₂ m) =
      jacobiCosFactor r z₂ 0 * ∏' m : ℕ, jacobiCosFactor r z₂ (m + 1) :=
    tprod_eq_zero_mul' hm_shift₂
  have htail_le : (∏' m : ℕ, jacobiCosFactor r z₂ (m + 1)) ≤
      ∏' m : ℕ, jacobiCosFactor r z₁ (m + 1) :=
    le_of_tendsto_of_tendsto hm_shift₂.hasProd hm_shift₁.hasProd
      (Eventually.of_forall fun s ↦ Finset.prod_le_prod₀
        (fun m _ ↦ (jacobiCosFactor_pos hr0 hr1 z₂ (m + 1)).le)
        (fun m _ ↦ hle (m + 1)))
  have htail_pos : 0 < ∏' m : ℕ, jacobiCosFactor r z₂ (m + 1) :=
    tprod_jacobiCosFactor_shift_pos hr0 hr1 z₂
  have h1_pos : 0 < jacobiCosFactor r z₁ 0 := jacobiCosFactor_pos hr0 hr1 z₁ 0
  rw [hsplit₁, hsplit₂]
  calc jacobiCosFactor r z₂ 0 * ∏' m : ℕ, jacobiCosFactor r z₂ (m + 1)
      < jacobiCosFactor r z₁ 0 * ∏' m : ℕ, jacobiCosFactor r z₂ (m + 1) :=
        mul_lt_mul_of_pos_right h0_lt htail_pos
    _ ≤ jacobiCosFactor r z₁ 0 * ∏' m : ℕ, jacobiCosFactor r z₁ (m + 1) :=
        mul_le_mul_of_nonneg_left htail_le h1_pos.le

/-- For `t > 0`, the 1D periodic heat kernel `z ↦ torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle))`
is strictly antitone on `[0, 1 / 2]`. -/
theorem strictAntiOn_torusHeatKernel_one {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (fun z : ℝ ↦ torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle)))
      (Set.Icc 0 (1 / 2)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  set r : ℝ := Real.exp (-4 * π ^ 2 * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith [sq_pos_of_pos Real.pi_pos])
  dsimp only
  rw [torusHeatKernel_one_eq_jacobi_tprod ht z₁, torusHeatKernel_one_eq_jacobi_tprod ht z₂]
  refine mul_lt_mul_of_pos_left ?_ (tprod_one_sub_even_pow_pos hr_pos hr_lt)
  refine tprod_jacobiCosFactor_lt_tprod hr_pos hr_lt ?_
  refine Real.strictAntiOn_cos ?_ ?_ (mul_lt_mul_of_pos_left hlt (by positivity))
  · exact ⟨mul_nonneg (by positivity) hz₁.1,
      (mul_le_mul_of_nonneg_left hz₁.2 (by positivity)).trans_eq (by ring)⟩
  · exact ⟨mul_nonneg (by positivity) hz₂.1,
      (mul_le_mul_of_nonneg_left hz₂.2 (by positivity)).trans_eq (by ring)⟩

/-- For `t > 0`, the 1D periodic heat kernel `z ↦ torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle))`
is strictly antitone on `(0, 1 / 2)`. -/
theorem strictAntiOn_torusHeatKernel_one_Ioo {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (fun z : ℝ ↦ torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle)))
      (Set.Ioo 0 (1 / 2)) :=
  (strictAntiOn_torusHeatKernel_one ht).mono Set.Ioo_subset_Icc_self

/-! ### 3. `2π`-Periodic Heat Kernel and Gaussian Lattice Sum -/

/-- The `2π`-periodic heat kernel on `ℝ` at time `t > 0`:
`(4πt)^(-1/2) ∑' k : ℤ, exp (-(z + 2πk)² / (4t))`. -/
def periodicHeatKernel2Pi (t z : ℝ) : ℝ :=
  (4 * π * t) ^ (-(1 / 2 : ℝ)) * ∑' k : ℤ, Real.exp (-(z + 2 * π * k) ^ 2 / (4 * t))

/-- Unfolding formula for `periodicHeatKernel2Pi`. -/
theorem periodicHeatKernel2Pi_def (t z : ℝ) :
    periodicHeatKernel2Pi t z =
      (4 * π * t) ^ (-(1 / 2 : ℝ)) * ∑' k : ℤ, Real.exp (-(z + 2 * π * k) ^ 2 / (4 * t)) :=
  rfl

/-- `periodicHeatKernel2Pi` is even in `z`. -/
@[simp]
theorem periodicHeatKernel2Pi_neg (t z : ℝ) :
    periodicHeatKernel2Pi t (-z) = periodicHeatKernel2Pi t z := by
  simp only [periodicHeatKernel2Pi_def]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq fun k ↦ Real.exp (-(z + 2 * π * k) ^ 2 / (4 * t))]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  congr 2; ring

/-- `periodicHeatKernel2Pi t` is `2π`-periodic in `z`. -/
theorem periodicHeatKernel2Pi_periodic (t : ℝ) :
    Function.Periodic (periodicHeatKernel2Pi t) (2 * π) := fun z ↦ by
  simp only [periodicHeatKernel2Pi_def]
  congr 1
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun k ↦ Real.exp (-(z + 2 * π * k) ^ 2 / (4 * t))]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  congr 2; ring

/-- Scaling relation between `periodicHeatKernel2Pi` and `UnitAddTorus.torusHeatKernel 1` for
`t > 0`. -/
theorem periodicHeatKernel2Pi_eq_torusHeatKernel {t : ℝ} (ht : 0 < t) (z : ℝ) :
    periodicHeatKernel2Pi t z =
      (2 * π)⁻¹ *
        torusHeatKernel 1 (t / (4 * π ^ 2)) (fun _ ↦ ((z / (2 * π) : ℝ) : UnitAddCircle)) := by
  have hs : 0 < t / (4 * π ^ 2) := by positivity
  rw [torusHeatKernel_coe (t / (4 * π ^ 2)) (toLp 2 (fun _ : Fin 1 ↦ z / (2 * π)))]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hsum :
      (∑' m : Fin 1 → ℤ,
          TauCeti.heatKernel (t / (4 * π ^ 2))
            (toLp 2 (fun _ : Fin 1 ↦ z / (2 * π)) + toLp 2 (fun i : Fin 1 ↦ (m i : ℝ)))) =
        (4 * π * (t / (4 * π ^ 2))) ^ (-(1 / 2 : ℝ)) *
          ∑' k : ℤ, Real.exp (-(z + 2 * π * k) ^ 2 / (4 * t)) := by
    rw [← tsum_mul_left, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [TauCeti.heatKernel_apply, hfin]
    have hnorm :
        ‖toLp 2 (fun _ : Fin 1 ↦ z / (2 * π)) +
            toLp 2 (fun i : Fin 1 ↦ ((Equiv.funUnique (Fin 1) ℤ).symm k i : ℝ))‖ ^ 2 =
          (z / (2 * π) + k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Equiv.funUnique_symm_apply]
    rw [hnorm, Nat.cast_one, neg_div, one_div]
    congr 2
    field_simp [Real.pi_ne_zero, ht.ne']
    ring
  rw [hsum, periodicHeatKernel2Pi_def, ← mul_assoc]
  congr 1
  have hpre : (2 * π)⁻¹ * (4 * π * (t / (4 * π ^ 2))) ^ (-(1 / 2 : ℝ)) =
      (4 * π * t) ^ (-(1 / 2 : ℝ)) := by
    have h4π : 4 * π * (t / (4 * π ^ 2)) = (2 * π)⁻¹ ^ (2 : ℝ) * (4 * π * t) := by
      rw [Real.rpow_two]; field_simp [Real.pi_ne_zero]; ring
    rw [h4π, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, inv_inv, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  exact hpre.symm

/-- For `t > 0`, `periodicHeatKernel2Pi t z` is strictly positive. -/
theorem periodicHeatKernel2Pi_pos {t : ℝ} (ht : 0 < t) (z : ℝ) :
    0 < periodicHeatKernel2Pi t z := by
  rw [periodicHeatKernel2Pi_eq_torusHeatKernel ht z]
  exact mul_pos (by positivity) (torusHeatKernel_pos (by positivity) _)

/-- For `t > 0`, `periodicHeatKernel2Pi t` is strictly antitone on `[0, π]`. -/
theorem strictAntiOn_periodicHeatKernel2Pi {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (periodicHeatKernel2Pi t) (Set.Icc 0 π) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [periodicHeatKernel2Pi_eq_torusHeatKernel ht z₁,
    periodicHeatKernel2Pi_eq_torusHeatKernel ht z₂]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hs : 0 < t / (4 * π ^ 2) := by positivity
  refine strictAntiOn_torusHeatKernel_one hs ?_ ?_ (div_lt_div_of_pos_right hlt (by positivity))
  · exact ⟨div_nonneg hz₁.1 (by positivity),
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)).2 (by linarith [hz₁.2])⟩
  · exact ⟨div_nonneg hz₂.1 (by positivity),
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)).2 (by linarith [hz₂.2])⟩

/-- For `t > 0`, `periodicHeatKernel2Pi t` is strictly antitone on `(0, π)`. -/
theorem strictAntiOn_periodicHeatKernel2Pi_Ioo {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (periodicHeatKernel2Pi t) (Set.Ioo 0 π) :=
  (strictAntiOn_periodicHeatKernel2Pi ht).mono Set.Ioo_subset_Icc_self

/-- The `2π`-periodic Gaussian lattice sum `∑' k : ℤ, exp (-(z + 2πk)² t)`. -/
def gaussianLatticeSum2Pi (t z : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-(z + 2 * π * k) ^ 2 * t)

/-- Unfolding formula for `gaussianLatticeSum2Pi`. -/
theorem gaussianLatticeSum2Pi_def (t z : ℝ) :
    gaussianLatticeSum2Pi t z = ∑' k : ℤ, Real.exp (-(z + 2 * π * k) ^ 2 * t) := rfl

/-- `gaussianLatticeSum2Pi` is even in `z`. -/
@[simp]
theorem gaussianLatticeSum2Pi_neg (t z : ℝ) :
    gaussianLatticeSum2Pi t (-z) = gaussianLatticeSum2Pi t z := by
  simp only [gaussianLatticeSum2Pi_def]
  rw [← (Equiv.neg ℤ).tsum_eq fun k ↦ Real.exp (-(z + 2 * π * k) ^ 2 * t)]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  congr 2; ring

/-- `gaussianLatticeSum2Pi t` is `2π`-periodic in `z`. -/
theorem gaussianLatticeSum2Pi_periodic (t : ℝ) :
    Function.Periodic (gaussianLatticeSum2Pi t) (2 * π) := fun z ↦ by
  simp only [gaussianLatticeSum2Pi_def]
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun k ↦ Real.exp (-(z + 2 * π * k) ^ 2 * t)]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  congr 2; ring

/-- Relation between `gaussianLatticeSum2Pi` and `periodicHeatKernel2Pi` for `t > 0`. -/
theorem gaussianLatticeSum2Pi_eq_periodicHeatKernel2Pi {t : ℝ} (ht : 0 < t) (z : ℝ) :
    gaussianLatticeSum2Pi t z = (π / t) ^ (1 / 2 : ℝ) * periodicHeatKernel2Pi (1 / (4 * t)) z := by
  rw [gaussianLatticeSum2Pi_def, periodicHeatKernel2Pi_def, ← mul_assoc]
  have hpre : 4 * π * (1 / (4 * t)) = π / t := by field_simp [ht.ne']
  rw [hpre, ← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by ring,
    Real.rpow_zero, one_mul]
  refine tsum_congr fun k ↦ ?_
  congr 1; field_simp [ht.ne']

/-- Relation between `gaussianLatticeSum2Pi` and `UnitAddTorus.torusHeatKernel 1` for `t > 0`. -/
theorem gaussianLatticeSum2Pi_eq_torusHeatKernel {t : ℝ} (ht : 0 < t) (z : ℝ) :
    gaussianLatticeSum2Pi t z =
      (4 * π * t) ^ (-(1 / 2 : ℝ)) *
        torusHeatKernel 1 (1 / (16 * π ^ 2 * t)) (fun _ ↦ ((z / (2 * π) : ℝ) : UnitAddCircle)) := by
  rw [gaussianLatticeSum2Pi_eq_periodicHeatKernel2Pi ht,
    periodicHeatKernel2Pi_eq_torusHeatKernel (by positivity : 0 < 1 / (4 * t)) z, ← mul_assoc]
  have heq_time : 1 / (4 * t) / (4 * π ^ 2) = 1 / (16 * π ^ 2 * t) := by
    field_simp [ht.ne', Real.pi_ne_zero]; ring
  rw [heq_time]
  congr 1
  have hpi : (π / t) ^ (1 / 2 : ℝ) = (t / π) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  have h2pi : (2 * π)⁻¹ = ((2 * π) ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring,
      Real.rpow_neg_one]
  rw [hpi, h2pi, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [Real.rpow_two]; field_simp [Real.pi_ne_zero]; ring

/-- For `t > 0`, `gaussianLatticeSum2Pi t z` is strictly positive. -/
theorem gaussianLatticeSum2Pi_pos {t : ℝ} (ht : 0 < t) (z : ℝ) :
    0 < gaussianLatticeSum2Pi t z := by
  rw [gaussianLatticeSum2Pi_eq_periodicHeatKernel2Pi ht]
  exact mul_pos (by positivity) (periodicHeatKernel2Pi_pos (by positivity) z)

/-- For `t > 0`, `gaussianLatticeSum2Pi t` is strictly antitone on `[0, π]`. -/
theorem strictAntiOn_gaussianLatticeSum2Pi {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (gaussianLatticeSum2Pi t) (Set.Icc 0 π) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [gaussianLatticeSum2Pi_eq_periodicHeatKernel2Pi ht z₁,
    gaussianLatticeSum2Pi_eq_periodicHeatKernel2Pi ht z₂]
  exact mul_lt_mul_of_pos_left
    (strictAntiOn_periodicHeatKernel2Pi (by positivity) hz₁ hz₂ hlt) (by positivity)

/-- For `t > 0`, `gaussianLatticeSum2Pi t` is strictly antitone on `(0, π)`. -/
theorem strictAntiOn_gaussianLatticeSum2Pi_Ioo {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (gaussianLatticeSum2Pi t) (Set.Ioo 0 π) :=
  (strictAntiOn_gaussianLatticeSum2Pi ht).mono Set.Ioo_subset_Icc_self

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: `torusHeatKernel 1 1 (1 / 4) < torusHeatKernel 1 1 0`. -/
theorem torusHeatKernel_one_quarter_lt_zero :
    torusHeatKernel 1 1 (fun _ ↦ ((1 / 4 : ℝ) : UnitAddCircle)) < torusHeatKernel 1 1 0 := by
  have h0 : (0 : UnitAddTorus (Fin 1)) = fun _ ↦ ((0 : ℝ) : UnitAddCircle) := by
    ext _; simp
  rw [h0]
  exact strictAntiOn_torusHeatKernel_one one_pos ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)

/-- Non-vacuity witness: `periodicHeatKernel2Pi 1 1 < periodicHeatKernel2Pi 1 0`. -/
theorem periodicHeatKernel2Pi_one_one_lt_zero :
    periodicHeatKernel2Pi 1 1 < periodicHeatKernel2Pi 1 0 :=
  strictAntiOn_periodicHeatKernel2Pi one_pos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ one_pos

/-- Non-vacuity witness: `gaussianLatticeSum2Pi 1 1 < gaussianLatticeSum2Pi 1 0`. -/
theorem gaussianLatticeSum2Pi_one_one_lt_zero :
    gaussianLatticeSum2Pi 1 1 < gaussianLatticeSum2Pi 1 0 :=
  strictAntiOn_gaussianLatticeSum2Pi one_pos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ one_pos

/-- Sharpness witness: for every `t > 0`, `periodicHeatKernel2Pi t` is not antitone on `(0, 2π)`. -/
theorem not_antitoneOn_periodicHeatKernel2Pi_Ioo {t : ℝ} (ht : 0 < t) :
    ¬ AntitoneOn (periodicHeatKernel2Pi t) (Set.Ioo 0 (2 * π)) := by
  intro hanti
  have hle : periodicHeatKernel2Pi t (3 * π / 2) ≤ periodicHeatKernel2Pi t π :=
    hanti ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hper : periodicHeatKernel2Pi t (3 * π / 2) = periodicHeatKernel2Pi t (π / 2) := by
    have h1 := periodicHeatKernel2Pi_periodic t (-(π / 2))
    rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, periodicHeatKernel2Pi_neg] at h1
    exact h1
  have hlt : periodicHeatKernel2Pi t π < periodicHeatKernel2Pi t (π / 2) :=
    strictAntiOn_periodicHeatKernel2Pi ht ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (by linarith [Real.pi_pos])
  linarith

/-- Sharpness witness: for every `t > 0`, `periodicHeatKernel2Pi t` is not monotone on `(0, 2π)`. -/
theorem not_monotoneOn_periodicHeatKernel2Pi_Ioo {t : ℝ} (ht : 0 < t) :
    ¬ MonotoneOn (periodicHeatKernel2Pi t) (Set.Ioo 0 (2 * π)) := by
  intro hmono
  have hle : periodicHeatKernel2Pi t (π / 2) ≤ periodicHeatKernel2Pi t π :=
    hmono ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hlt : periodicHeatKernel2Pi t π < periodicHeatKernel2Pi t (π / 2) :=
    strictAntiOn_periodicHeatKernel2Pi ht ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (by linarith [Real.pi_pos])
  linarith

/-- Sharpness witness: for every `t > 0`, `gaussianLatticeSum2Pi t` is not antitone on `(0, 2π)`. -/
theorem not_antitoneOn_gaussianLatticeSum2Pi_Ioo {t : ℝ} (ht : 0 < t) :
    ¬ AntitoneOn (gaussianLatticeSum2Pi t) (Set.Ioo 0 (2 * π)) := by
  intro hanti
  have hle : gaussianLatticeSum2Pi t (3 * π / 2) ≤ gaussianLatticeSum2Pi t π :=
    hanti ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hper : gaussianLatticeSum2Pi t (3 * π / 2) = gaussianLatticeSum2Pi t (π / 2) := by
    have h1 := gaussianLatticeSum2Pi_periodic t (-(π / 2))
    rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, gaussianLatticeSum2Pi_neg] at h1
    exact h1
  have hlt : gaussianLatticeSum2Pi t π < gaussianLatticeSum2Pi t (π / 2) :=
    strictAntiOn_gaussianLatticeSum2Pi ht ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (by linarith [Real.pi_pos])
  linarith

/-- Sharpness witness: for every `t > 0`, `z ↦ torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle))`
is not antitone on `(0, 1)`. -/
theorem not_antitoneOn_torusHeatKernel_one_Ioo {t : ℝ} (ht : 0 < t) :
    ¬ AntitoneOn (fun z : ℝ ↦ torusHeatKernel 1 t (fun _ ↦ (z : UnitAddCircle))) (Set.Ioo 0 1) := by
  intro hanti
  have hle : torusHeatKernel 1 t (fun _ ↦ ((3 / 4 : ℝ) : UnitAddCircle)) ≤
      torusHeatKernel 1 t (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)) :=
    hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hper : torusHeatKernel 1 t (fun _ ↦ ((3 / 4 : ℝ) : UnitAddCircle)) =
      torusHeatKernel 1 t (fun _ ↦ ((1 / 4 : ℝ) : UnitAddCircle)) := by
    have h1 : (fun _ : Fin 1 ↦ ((3 / 4 : ℝ) : UnitAddCircle)) =
        -(fun _ : Fin 1 ↦ ((1 / 4 : ℝ) : UnitAddCircle)) := by
      ext _
      rw [Pi.neg_apply, ← AddCircle.coe_neg, ← sub_eq_zero, ← AddCircle.coe_sub,
        AddCircle.coe_eq_zero_iff]
      exact ⟨1, by norm_num⟩
    rw [h1, torusHeatKernel_neg]
  have hlt : torusHeatKernel 1 t (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)) <
      torusHeatKernel 1 t (fun _ ↦ ((1 / 4 : ℝ) : UnitAddCircle)) :=
    strictAntiOn_torusHeatKernel_one ht ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  linarith

end UnitAddTorus

end
