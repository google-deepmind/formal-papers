/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Algebra.Polynomial

/-!
# Continuous Endpoint Traces and Extensions in Weighted Jacobi $L^1$ Sobolev Spaces

Establishes existence of finite one-sided boundary limits and unique continuous extensions to
$[-1, 1]$ for functions in `Polynomial.MemWeightedSobolev (jacobiWeight α β) 1 r` (`1 ≤ r`) under
the sharp trace exponent conditions `2 * α + 2 ≤ r` (at `+1`) and `2 * β + 2 ≤ r` (at `-1`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Polynomial.MemWeightedSobolev.congr_Ioo`: invariance of `MemWeightedSobolev w p r` under
  equality on the open interval `(-1, 1)`.
* `Polynomial.exists_tendsto_right_of_memWeightedSobolev`: existence of a finite left-hand limit
  at `+1` for every `g ∈ MemWeightedSobolev (jacobiWeight α β) 1 r` when `1 ≤ r` and
  `2 * α + 2 ≤ r`.
* `Polynomial.exists_tendsto_left_of_memWeightedSobolev`: symmetric existence of a finite
  right-hand limit at `-1` when `1 ≤ r` and `2 * β + 2 ≤ r`.
* `Polynomial.continuousOn_Icc_iff_tendsto_endpoints_of_memWeightedSobolev`: characterization of
  continuity on `[-1, 1]` for functions in `MemWeightedSobolev w p r` via their one-sided limits
  at `-1` and `+1`.
* `Polynomial.exists_continuousOn_Icc_memWeightedSobolev_eqOn_Ioo`,
  `Polynomial.exists_unique_continuousOn_Icc_eqOn_Ioo_of_memWeightedSobolev`: existence and
  uniqueness of a continuous representative on `[-1, 1]` agreeing with `g` on `(-1, 1)` and
  preserving `MemWeightedSobolev`, `weightedL1Norm`, and `iteratedDeriv r` almost everywhere.
* `Polynomial.continuous_trace_witness_rpow`: concrete non-degenerate witness
  `g(t) = (1 - t)^{3/2}` on `(-1, 1)` (and `42` outside) in `W_2^1(w^{0,0})` whose unique
  continuous extension on `[-1, 1]` satisfies `g_ext(1) = 0`, `g_ext(-1) = 2√2`, and is not $C^2$
  on `[-1, 1]`.

## References

* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008, `doi:10.1007/978-3-540-68349-0`.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer, 1993, `doi:10.1007/978-3-662-02888-9`.
* Z. Ditzian and S. Tikhonov, *Ul'yanov and Nikol'skii-type inequalities*, J. Approx. Theory
  (2005), `doi:10.1016/j.jat.2004.12.008`.
* Y. Chow, L. Gatteschi, and R. Wong, *A Bernstein-type inequality for the Jacobi polynomial*,
  Proc. Amer. Math. Soc. (1994), `doi:10.1090/s0002-9939-1994-1209419-x`.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).

## Tags

weighted Sobolev space, Jacobi weight, boundary trace, continuous extension, dominated convergence
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Polynomial

/-! ### Invariance of `MemWeightedSobolev` under agreement on `(-1, 1)` -/

private lemma ae_eq_Ioc_of_eqOn_Ioo {f g : ℝ → ℝ} (hfg : EqOn f g (Ioo (-1 : ℝ) 1)) :
    f =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] g := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun _ ht ↦ hfg ht

private lemma eqOn_iteratedDeriv_Ioo_of_eqOn_Ioo {f g : ℝ → ℝ}
    (hfg : EqOn f g (Ioo (-1 : ℝ) 1)) :
    ∀ k : ℕ, EqOn (iteratedDeriv k f) (iteratedDeriv k g) (Ioo (-1 : ℝ) 1)
  | 0 => fun _ ht ↦ by simpa only [iteratedDeriv_zero] using hfg ht
  | k + 1 => fun t ht ↦ by
      have ih := eqOn_iteratedDeriv_Ioo_of_eqOn_Ioo hfg k
      have hev : iteratedDeriv k f =ᶠ[𝓝 t] iteratedDeriv k g :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦ ih hs
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]

/-- Invariance of `Polynomial.MemWeightedSobolev` under equality on the open unit interval
`(-1, 1)`. -/
theorem MemWeightedSobolev.congr_Ioo {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {f g : ℝ → ℝ}
    (hg : MemWeightedSobolev w p r g) (hfg : EqOn f g (Ioo (-1 : ℝ) 1)) :
    MemWeightedSobolev w p r f := by
  refine ⟨hg.one_le, hg.memWeightedLp.congr_ae (ae_eq_Ioc_of_eqOn_Ioo hfg.symm),
    hg.contDiffOn.congr hfg, ?_, ?_⟩
  · exact hg.acOnOpenUnitInterval.congr_on fun _ ht ↦
      eqOn_iteratedDeriv_Ioo_of_eqOn_Ioo hfg.symm (r - 1) ht
  · exact hg.memWeightedLp_iteratedDeriv.congr_ae
      (ae_eq_Ioc_of_eqOn_Ioo (eqOn_iteratedDeriv_Ioo_of_eqOn_Ioo hfg.symm r))

/-! ### Auxiliary Taylor formula and weight bounds on `(0, 1)` -/

private lemma taylor_integral_at_zero {r : ℕ} (hr : 1 ≤ r) {w : ℝ → ℝ} {p : ℝ} {g : ℝ → ℝ}
    (hg : MemWeightedSobolev w p r g) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    let P : ℝ[X] := ∑ k ∈ Finset.range r, C (iteratedDeriv k g 0 / (k ! : ℝ)) * X ^ k
    g y = P.eval y +
      ∫ s in (0 : ℝ)..y, ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s := by
  intro P
  have h_sub_Ioo : Icc (0 : ℝ) y ⊆ Ioo (-1 : ℝ) 1 := fun _ ht ↦
    ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hy.2⟩
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcont_cd : ContDiffOn ℝ (r - 1) g (uIcc 0 y) := by
    rw [uIcc_of_le hy.1.le]
    exact hg.contDiffOn.mono h_sub_Ioo
  have h_eq_prev : ∀ s ∈ Icc (0 : ℝ) y,
      iteratedDerivWithin (r - 1) g (Icc 0 y) s = iteratedDeriv (r - 1) g s :=
    fun s hs ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hy.1)
      (hg.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (h_sub_Ioo hs))) hs
  have hAC_within : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (r - 1) g (uIcc 0 y)) 0 y := by
    refine (hg.acOnOpenUnitInterval 0 y h0_Ioo.1 hy.1.le hy.2).congr fun s hs ↦ ?_
    rw [uIcc_of_le hy.1.le] at hs ⊢
    exact (h_eq_prev s hs).symm
  have hT := taylor_integral_remainder_of_absolutelyContinuous hcont_cd hAC_within
  have hT_eq_P : taylorWithinEval g (r - 1) (uIcc 0 y) 0 y = P.eval y := by
    rw [taylor_within_apply, Nat.sub_add_cancel hr, uIcc_of_le hy.1.le]
    dsimp [P]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ r - 1 := by omega
    have hid := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hy.1)
      ((hg.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds h0_Ioo)).of_le
        (Nat.cast_le.mpr hk_le : (k : WithTop ℕ∞) ≤ ((r - 1 : ℕ) : WithTop ℕ∞)))
      (left_mem_Icc.mpr hy.1.le)
    rw [hid, eval_mul, eval_C, eval_pow, eval_X, sub_zero]
    ring
  have hderiv_uIoo : ∀ s ∈ uIoo 0 y,
      ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDerivWithin (r - 1 + 1) g (uIcc 0 y) s =
        ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s := by
    intro s hs
    rw [uIoo_of_le hy.1.le] at hs
    have h_ev : iteratedDerivWithin (r - 1) g (Icc 0 y) =ᶠ[𝓝 s] iteratedDeriv (r - 1) g :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs)
        fun t ht ↦ h_eq_prev t (Ioo_subset_Icc_self ht)
    rw [uIcc_of_le hy.1.le, iteratedDerivWithin_succ,
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),
      h_ev.deriv_eq, ← iteratedDeriv_succ, Nat.sub_add_cancel hr]
  rw [hT_eq_P, intervalIntegral.integral_congr_uIoo hderiv_uIoo] at hT
  exact sub_eq_iff_eq_add'.mp hT

private lemma kernel_le_jacobiPhi_weight_on_Ioo {α β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hrα : 2 * α + 2 ≤ (r : ℝ)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1 - s) ^ (r - 1) ≤
      (min 1 ((2 : ℝ) ^ (β + (r : ℝ) / 2)))⁻¹ *
        (jacobiPhi s ^ r * jacobiWeight α β s) := by
  have h1ms_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have h1ps_pos : 0 < 1 + s := by linarith [hs.1]
  have hs_Ioo : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hpow_le : (1 - s) ^ ((r : ℝ) / 2 - α - 1) ≤ 1 :=
    Real.rpow_le_one h1ms_pos.le (by linarith [hs.1]) (by linarith)
  have hpow_split : (1 - s) ^ (r - 1) =
      (1 - s) ^ ((r : ℝ) / 2 - α - 1) * (1 - s) ^ (α + (r : ℝ) / 2) := by
    rw [← Real.rpow_natCast (1 - s) (r - 1), ← Real.rpow_add h1ms_pos]
    congr 1
    rw [Nat.cast_sub hr, Nat.cast_one]
    ring
  set c_βr : ℝ := min 1 ((2 : ℝ) ^ (β + (r : ℝ) / 2))
  have hc_pos : 0 < c_βr := lt_min zero_lt_one (by positivity)
  have hβ_bd : c_βr ≤ (1 + s) ^ (β + (r : ℝ) / 2) := by
    by_cases hbr0 : 0 ≤ β + (r : ℝ) / 2
    · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith [hs.1]) hbr0)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos h1ps_pos (by linarith [hs.2]) (le_of_not_ge hbr0))
  have h1ps_inv : (1 - s) ^ (α + (r : ℝ) / 2) ≤
      c_βr⁻¹ * (jacobiPhi s ^ r * jacobiWeight α β s) := by
    rw [jacobiPhi_pow_mul_jacobiWeight α β r hs_Ioo, jacobiWeight_def]
    have hmul : c_βr * (1 - s) ^ (α + (r : ℝ) / 2) ≤
        (1 - s) ^ (α + (r : ℝ) / 2) * (1 + s) ^ (β + (r : ℝ) / 2) := by
      rw [mul_comm c_βr _]
      exact mul_le_mul_of_nonneg_left hβ_bd (Real.rpow_nonneg h1ms_pos.le _)
    exact (le_inv_mul_iff₀ hc_pos).mpr hmul
  calc (1 - s) ^ (r - 1)
      = (1 - s) ^ ((r : ℝ) / 2 - α - 1) * (1 - s) ^ (α + (r : ℝ) / 2) := hpow_split
    _ ≤ 1 * (1 - s) ^ (α + (r : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg h1ms_pos.le _)
    _ = (1 - s) ^ (α + (r : ℝ) / 2) := one_mul _
    _ ≤ c_βr⁻¹ * (jacobiPhi s ^ r * jacobiWeight α β s) := h1ps_inv

private lemma integrableOn_iteratedDeriv_weight_Ioo_zero_one {α β : ℝ} {r : ℕ} {g : ℝ → ℝ}
    (hg : MemWeightedSobolev (jacobiWeight α β) 1 r g) :
    IntegrableOn
      (fun s ↦ iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s))
      (Ioo (0 : ℝ) 1) volume :=
  ((memWeightedL1_iff_integrableOn_Ioo _ _).mp
    ((memWeightedL1_iff_memWeightedLp_one _ _).mpr hg.memWeightedLp_iteratedDeriv)).mono_set
      (Ioo_subset_Ioo_left (by norm_num))

private lemma aestronglyMeasurable_iteratedDeriv_Ioo_zero_one {α β : ℝ} {r : ℕ} {g : ℝ → ℝ}
    (hg : MemWeightedSobolev (jacobiWeight α β) 1 r g) :
    AEStronglyMeasurable (iteratedDeriv r g) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hD_int := integrableOn_iteratedDeriv_weight_Ioo_zero_one hg
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left (by norm_num)
  have hw_cont : ContinuousOn (fun s ↦ jacobiPhi s ^ r * jacobiWeight α β s) (Ioo (0 : ℝ) 1) :=
    (continuous_jacobiPhi.pow r).continuousOn.mul ((continuousOn_jacobiWeight α β).mono hsub)
  have hw_inv : ContinuousOn (fun s ↦ (jacobiPhi s ^ r * jacobiWeight α β s)⁻¹)
      (Ioo (0 : ℝ) 1) := hw_cont.inv₀ fun s hs ↦
    (mul_pos (pow_pos (jacobiPhi_pos (hsub hs)) r) (jacobiWeight_pos α β (hsub hs))).ne'
  refine (hD_int.aestronglyMeasurable.mul
    (hw_inv.aestronglyMeasurable measurableSet_Ioo)).congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun s hs ↦ ?_
  have hs_Ioo : s ∈ Ioo (-1 : ℝ) 1 := hsub hs
  have hw_ne : jacobiPhi s ^ r * jacobiWeight α β s ≠ 0 :=
    (mul_pos (pow_pos (jacobiPhi_pos hs_Ioo) r) (jacobiWeight_pos α β hs_Ioo)).ne'
  exact mul_inv_cancel_right₀ hw_ne (iteratedDeriv r g s)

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
    exact h1.congr fun _ _ ↦ by simp only [hjac]
  have hcont_rev : ContDiffOn ℝ (r - 1) (fun t ↦ g (-t)) (Ioo (-1 : ℝ) 1) :=
    hg.contDiffOn.comp contDiff_neg.contDiffOn fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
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
    refine (h1.const_mul ((-1 : ℝ) ^ r)).congr fun t _ ↦ ?_
    rw [iteratedDeriv_comp_neg, smul_eq_mul, jacobiPhi_neg, hjac]
    ring
  exact ⟨hg.one_le, hL1_rev.memWeightedLp_one, hcont_rev, hAC_rev, hD_rev.memWeightedLp_one⟩

/-! ### Existence of finite endpoint limits under the trace condition -/

/-- **Right-endpoint trace limit**: if `1 ≤ r` and `2 * α + 2 ≤ r`, then every
`g ∈ MemWeightedSobolev (jacobiWeight α β) 1 r` admits a finite left-hand limit as `t → 1⁻`. -/
theorem exists_tendsto_right_of_memWeightedSobolev {α β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hrα : 2 * α + 2 ≤ (r : ℝ)) {g : ℝ → ℝ}
    (hg : MemWeightedSobolev (jacobiWeight α β) 1 r g) :
    ∃ L : ℝ, Filter.Tendsto g (𝓝[<] 1) (𝓝 L) := by
  let P : ℝ[X] := ∑ k ∈ Finset.range r, C (iteratedDeriv k g 0 / (k ! : ℝ)) * X ^ k
  set c_βr : ℝ := min 1 ((2 : ℝ) ^ (β + (r : ℝ) / 2))
  let F : ℝ → ℝ → ℝ := fun y s ↦
    (Iic y).indicator (fun s ↦ ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s) s
  let f_lim : ℝ → ℝ := fun s ↦ ((1 - s) ^ (r - 1) / ((r - 1)! : ℝ)) * iteratedDeriv r g s
  let bound : ℝ → ℝ := fun s ↦
    (((r - 1)! : ℝ) * c_βr)⁻¹ * |iteratedDeriv r g s * (jacobiPhi s ^ r * jacobiWeight α β s)|
  -- Step 1: measurability, integrable majorant, and pointwise limit of the Taylor remainder
  have hD_int_Ioo := integrableOn_iteratedDeriv_weight_Ioo_zero_one hg
  have h_meas_dr := aestronglyMeasurable_iteratedDeriv_Ioo_zero_one hg
  have hIoo_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hF_meas : ∀ᶠ y in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable (F y) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Eventually.of_forall fun y ↦ ?_
    have hkern : Continuous (fun s : ℝ ↦ (y - s) ^ (r - 1) / ((r - 1)! : ℝ)) :=
      ((continuous_const.sub continuous_id).pow (r - 1)).div_const _
    exact (hkern.aestronglyMeasurable.mul h_meas_dr).indicator measurableSet_Iic
  have h_bound_int : Integrable bound (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hD_int_Ioo.norm.const_mul (((r - 1)! : ℝ) * c_βr)⁻¹
  have hF_bound : ∀ᶠ y in 𝓝[<] (1 : ℝ),
      ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖F y s‖ ≤ bound s := by
    refine Filter.eventually_of_mem hIoo_mem fun y hy ↦ ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    dsimp [F, bound]
    by_cases hsy : s ≤ y
    · rw [indicator_of_mem hsy, abs_mul, abs_div]
      have hys_nn : 0 ≤ y - s := sub_nonneg.mpr hsy
      have hpow_ys : (y - s) ^ (r - 1) ≤ (1 - s) ^ (r - 1) :=
        pow_le_pow_left₀ hys_nn (by linarith [hy.2]) _
      have hfac_pos : (0 : ℝ) < ((r - 1)! : ℝ) := by positivity
      have hs_Ioo : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have hw_pos : 0 < jacobiPhi s ^ r * jacobiWeight α β s :=
        mul_pos (pow_pos (jacobiPhi_pos hs_Ioo) r) (jacobiWeight_pos α β hs_Ioo)
      have hkern := kernel_le_jacobiPhi_weight_on_Ioo (β := β) hr hrα hs
      rw [abs_of_nonneg (pow_nonneg hys_nn _), abs_of_pos hfac_pos, abs_mul, abs_of_pos hw_pos]
      calc ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) * |iteratedDeriv r g s|
          ≤ ((1 - s) ^ (r - 1) / ((r - 1)! : ℝ)) * |iteratedDeriv r g s| :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_ys hfac_pos.le)
              (abs_nonneg _)
        _ = ((r - 1)! : ℝ)⁻¹ * (1 - s) ^ (r - 1) * |iteratedDeriv r g s| := by ring
        _ ≤ ((r - 1)! : ℝ)⁻¹ * (c_βr⁻¹ * (jacobiPhi s ^ r * jacobiWeight α β s)) *
              |iteratedDeriv r g s| := by gcongr
        _ = (((r - 1)! : ℝ) * c_βr)⁻¹ *
              (|iteratedDeriv r g s| * (jacobiPhi s ^ r * jacobiWeight α β s)) := by
            rw [mul_inv_rev]; ring
    · rw [indicator_of_notMem hsy, abs_zero]
      exact mul_nonneg (by positivity) (abs_nonneg _)
  have hF_lim : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun y ↦ F y s) (𝓝[<] 1) (𝓝 (f_lim s)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hcont_y : Continuous (fun y : ℝ ↦ ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) *
        iteratedDeriv r g s) :=
      (((continuous_id.sub continuous_const).pow (r - 1)).div_const _).mul continuous_const
    have htend : Tendsto (fun y : ℝ ↦ ((y - s) ^ (r - 1) / ((r - 1)! : ℝ)) *
        iteratedDeriv r g s) (𝓝[<] 1) (𝓝 (f_lim s)) :=
      hcont_y.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hs.2) fun y hy ↦ ?_)
    dsimp [F]
    rw [indicator_of_mem hy.1.le]
  -- Step 2: dominated convergence on `(0, 1)` combined with the Taylor polynomial limit
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
    hF_meas hF_bound h_bound_int hF_lim
  have hP_lim : Tendsto (fun y : ℝ ↦ P.eval y) (𝓝[<] 1) (𝓝 (P.eval 1)) :=
    P.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨P.eval 1 + ∫ s in Ioo (0 : ℝ) 1, f_lim s, ?_⟩
  refine (hP_lim.add hint_lim).congr' (Filter.eventually_of_mem hIoo_mem fun y hy ↦ ?_)
  have hT := taylor_integral_at_zero hr hg hy
  dsimp only [P] at hT ⊢
  rw [hT]
  congr 1
  have hset : Ioo (0 : ℝ) 1 ∩ Iic y = Ioc (0 : ℝ) y := by
    ext s
    simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨⟨hs0, _⟩, hsy⟩ ↦ ⟨hs0, hsy⟩,
      fun ⟨hs0, hsy⟩ ↦ ⟨⟨hs0, lt_of_le_of_lt hsy hy.2⟩, hsy⟩⟩
  rw [setIntegral_indicator measurableSet_Iic, hset, ← intervalIntegral.integral_of_le hy.1.le]

/-- **Left-endpoint trace limit**: if `1 ≤ r` and `2 * β + 2 ≤ r`, then every
`g ∈ MemWeightedSobolev (jacobiWeight α β) 1 r` admits a finite right-hand limit as
`t → (-1)⁺`. -/
theorem exists_tendsto_left_of_memWeightedSobolev {α β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hrβ : 2 * β + 2 ≤ (r : ℝ)) {g : ℝ → ℝ}
    (hg : MemWeightedSobolev (jacobiWeight α β) 1 r g) :
    ∃ L : ℝ, Filter.Tendsto g (𝓝[>] (-1)) (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_right_of_memWeightedSobolev hr hrβ
    (memWeightedSobolev_comp_neg hg)
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (-1 : ℝ)) (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by
          have hc : Tendsto (fun t : ℝ ↦ -t) (𝓝 (-1 : ℝ)) (𝓝 (-(-1 : ℝ))) :=
            (continuous_neg (G := ℝ)).continuousAt.tendsto
          rw [neg_neg] at hc
          exact hc.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦
          show -_ ∈ Iio (1 : ℝ) by simp only [mem_Iio]; linarith [mem_Ioi.mp ht]⟩
  exact ⟨L, (hL.comp hneg).congr fun _ ↦ by simp only [Function.comp_apply, neg_neg]⟩

/-! ### Continuity on `[-1, 1]` and unique continuous extensions -/

private lemma continuousWithinAt_Icc_left_of_tendsto {g : ℝ → ℝ}
    (hleft : Tendsto g (𝓝[>] (-1)) (𝓝 (g (-1)))) :
    ContinuousWithinAt g (Icc (-1 : ℝ) 1) (-1) := by
  intro U hU
  have hgU : g (-1) ∈ U := mem_of_mem_nhds hU
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hleft hU)
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨V, hV, fun _ ⟨htV, htIcc⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le htIcc.1 with rfl | ht_gt
  · exact hgU
  · exact hVsub ⟨htV, ht_gt⟩

private lemma continuousWithinAt_Icc_right_of_tendsto {g : ℝ → ℝ}
    (hright : Tendsto g (𝓝[<] 1) (𝓝 (g 1))) :
    ContinuousWithinAt g (Icc (-1 : ℝ) 1) 1 := by
  intro U hU
  have hgU : g 1 ∈ U := mem_of_mem_nhds hU
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hright hU)
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨V, hV, fun _ ⟨htV, htIcc⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le htIcc.2 with rfl | ht_lt
  · exact hgU
  · exact hVsub ⟨htV, ht_lt⟩

/-- A function `g ∈ MemWeightedSobolev w p r` is continuous on `[-1, 1]` if and only if its
right-hand limit at `-1` equals `g (-1)` and its left-hand limit at `+1` equals `g 1`. -/
theorem continuousOn_Icc_iff_tendsto_endpoints_of_memWeightedSobolev
    {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {g : ℝ → ℝ} (hg : MemWeightedSobolev w p r g) :
    ContinuousOn g (Icc (-1 : ℝ) 1) ↔
      Tendsto g (𝓝[>] (-1)) (𝓝 (g (-1))) ∧ Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := by
  constructor
  · intro hc
    exact ⟨(hc (-1) ⟨le_rfl, by norm_num⟩).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT (by norm_num)))),
      (hc 1 ⟨by norm_num, le_rfl⟩).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT (by norm_num))))⟩
  · rintro ⟨hleft, hright⟩ x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · exact continuousWithinAt_Icc_left_of_tendsto hleft
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · exact continuousWithinAt_Icc_right_of_tendsto hright
      · exact (hg.contDiffOn.continuousOn.continuousAt
          (isOpen_Ioo.mem_nhds ⟨hx_gt, hx_lt⟩)).continuousWithinAt

/-- When `1 ≤ r`, `2 * α + 2 ≤ r`, and `2 * β + 2 ≤ r`, every
`g ∈ MemWeightedSobolev (jacobiWeight α β) 1 r` agrees on `(-1, 1)` with a continuous function
`g_ext` on `[-1, 1]` that also belongs to `MemWeightedSobolev (jacobiWeight α β) 1 r`, preserves
`weightedL1Norm` and `iteratedDeriv r` almost everywhere on `(-1, 1]`, and is uniquely determined
on `[-1, 1]` among continuous functions agreeing with `g` on `(-1, 1)`. -/
theorem exists_continuousOn_Icc_memWeightedSobolev_eqOn_Ioo
    {α β : ℝ} {r : ℕ} (hr : 1 ≤ r) (hrα : 2 * α + 2 ≤ (r : ℝ))
    (hrβ : 2 * β + 2 ≤ (r : ℝ)) {g : ℝ → ℝ}
    (hg : MemWeightedSobolev (jacobiWeight α β) 1 r g) :
    ∃ g_ext : ℝ → ℝ,
      ContinuousOn g_ext (Icc (-1 : ℝ) 1) ∧
      EqOn g_ext g (Ioo (-1 : ℝ) 1) ∧
      MemWeightedSobolev (jacobiWeight α β) 1 r g_ext ∧
      weightedL1Norm (jacobiWeight α β) g_ext = weightedL1Norm (jacobiWeight α β) g ∧
      (iteratedDeriv r g_ext =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] iteratedDeriv r g) ∧
      (∀ h : ℝ → ℝ, ContinuousOn h (Icc (-1 : ℝ) 1) →
        EqOn h g (Ioo (-1 : ℝ) 1) → EqOn h g_ext (Icc (-1 : ℝ) 1)) := by
  -- Step 1: extract endpoint limits and define `g_ext` by patching `-1` and `1`
  obtain ⟨L, hL⟩ := exists_tendsto_left_of_memWeightedSobolev hr hrβ hg
  obtain ⟨R, hR⟩ := exists_tendsto_right_of_memWeightedSobolev hr hrα hg
  let g_ext : ℝ → ℝ := fun t ↦ if t = -1 then L else if t = 1 then R else g t
  have heq_Ioo : EqOn g_ext g (Ioo (-1 : ℝ) 1) := fun _ ht ↦ by
    dsimp [g_ext]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [ht.1]),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [ht.2])]
  have hg_ext_sob : MemWeightedSobolev (jacobiWeight α β) 1 r g_ext := hg.congr_Ioo heq_Ioo
  -- Step 2: deduce continuity on `[-1, 1]`, `L¹` norm equality, and a.e. `r`-th derivative equality
  have hIoo_L : Ioo (-1 : ℝ) 1 ∈ 𝓝[>] (-1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have hIoo_R : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hL_ext : Tendsto g_ext (𝓝[>] (-1)) (𝓝 (g_ext (-1))) := by
    have hg_ext_m1 : g_ext (-1) = L := by simp [g_ext]
    rw [hg_ext_m1]
    exact hL.congr' (Filter.eventually_of_mem hIoo_L fun t ht ↦ (heq_Ioo ht).symm)
  have hR_ext : Tendsto g_ext (𝓝[<] 1) (𝓝 (g_ext 1)) := by
    have hg_ext_1 : g_ext 1 = R := by
      dsimp [g_ext]
      rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hg_ext_1]
    exact hR.congr' (Filter.eventually_of_mem hIoo_R fun t ht ↦ (heq_Ioo ht).symm)
  have hcont_ext : ContinuousOn g_ext (Icc (-1 : ℝ) 1) :=
    (continuousOn_Icc_iff_tendsto_endpoints_of_memWeightedSobolev hg_ext_sob).mpr ⟨hL_ext, hR_ext⟩
  have hnorm : weightedL1Norm (jacobiWeight α β) g_ext = weightedL1Norm (jacobiWeight α β) g :=
    weightedL1Norm_congr_ae (ae_eq_Ioc_of_eqOn_Ioo heq_Ioo)
  have hderiv_ae : iteratedDeriv r g_ext =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] iteratedDeriv r g :=
    ae_eq_Ioc_of_eqOn_Ioo (eqOn_iteratedDeriv_Ioo_of_eqOn_Ioo heq_Ioo r)
  -- Step 3: uniqueness on `[-1, 1]` by uniqueness of one-sided limits
  have huniq : ∀ h : ℝ → ℝ, ContinuousOn h (Icc (-1 : ℝ) 1) →
      EqOn h g (Ioo (-1 : ℝ) 1) → EqOn h g_ext (Icc (-1 : ℝ) 1) := by
    intro h hcont hhg
    have hh_sob : MemWeightedSobolev (jacobiWeight α β) 1 r h := hg.congr_Ioo hhg
    obtain ⟨hh_L, hh_R⟩ :=
      (continuousOn_Icc_iff_tendsto_endpoints_of_memWeightedSobolev hh_sob).mp hcont
    have hh_L' : Tendsto g_ext (𝓝[>] (-1)) (𝓝 (h (-1))) :=
      hh_L.congr' (Filter.eventually_of_mem hIoo_L fun t ht ↦ (hhg ht).trans (heq_Ioo ht).symm)
    have hh_R' : Tendsto g_ext (𝓝[<] 1) (𝓝 (h 1)) :=
      hh_R.congr' (Filter.eventually_of_mem hIoo_R fun t ht ↦ (hhg ht).trans (heq_Ioo ht).symm)
    have hm1 : h (-1) = g_ext (-1) := tendsto_nhds_unique hh_L' hL_ext
    have hp1 : h 1 = g_ext 1 := tendsto_nhds_unique hh_R' hR_ext
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht1
    · exact hm1
    · rcases eq_or_lt_of_le ht.2 with rfl | ht2
      · exact hp1
      · exact (hhg ⟨ht1, ht2⟩).trans (heq_Ioo ⟨ht1, ht2⟩).symm
  exact ⟨g_ext, hcont_ext, heq_Ioo, hg_ext_sob, hnorm, hderiv_ae, huniq⟩

/-- **Unique continuous boundary modification**: when `1 ≤ r`, `2 * α + 2 ≤ r`, and
`2 * β + 2 ≤ r`, every `g ∈ MemWeightedSobolev (jacobiWeight α β) 1 r` admits a unique function
`g_ext : ℝ → ℝ` that agrees with `g` outside `[-1, 1]` and on `(-1, 1)` and is continuous on
`[-1, 1]`. -/
theorem exists_unique_continuousOn_Icc_eqOn_Ioo_of_memWeightedSobolev
    {α β : ℝ} {r : ℕ} (hr : 1 ≤ r) (hrα : 2 * α + 2 ≤ (r : ℝ))
    (hrβ : 2 * β + 2 ≤ (r : ℝ)) {g : ℝ → ℝ}
    (hg : MemWeightedSobolev (jacobiWeight α β) 1 r g) :
    ∃! g_ext : ℝ → ℝ,
      (∀ t ∉ Icc (-1 : ℝ) 1, g_ext t = g t) ∧
      EqOn g_ext g (Ioo (-1 : ℝ) 1) ∧
      ContinuousOn g_ext (Icc (-1 : ℝ) 1) := by
  obtain ⟨g₀, hg₀_cont, hg₀_Ioo, _, _, _, hg₀_uniq⟩ :=
    exists_continuousOn_Icc_memWeightedSobolev_eqOn_Ioo hr hrα hrβ hg
  let g_ext : ℝ → ℝ := fun t ↦ if t ∈ Icc (-1 : ℝ) 1 then g₀ t else g t
  have heq_Icc : EqOn g_ext g₀ (Icc (-1 : ℝ) 1) := fun _ ht ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have heq_out : ∀ t ∉ Icc (-1 : ℝ) 1, g_ext t = g t := fun _ ht ↦
    ite_eq_right_iff.mpr fun hmem ↦ absurd hmem ht
  have heq_Ioo : EqOn g_ext g (Ioo (-1 : ℝ) 1) := fun t ht ↦
    (heq_Icc (Ioo_subset_Icc_self ht)).trans (hg₀_Ioo ht)
  have hcont : ContinuousOn g_ext (Icc (-1 : ℝ) 1) := hg₀_cont.congr heq_Icc
  refine ⟨g_ext, ⟨heq_out, heq_Ioo, hcont⟩, ?_⟩
  rintro h ⟨hh_out, hh_Ioo, hh_cont⟩
  ext t
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · exact (hg₀_uniq h hh_cont hh_Ioo ht).trans (heq_Icc ht).symm
  · exact (hh_out t ht).trans (heq_out t ht).symm

/-! ### Non-degenerate concrete witness -/

private lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
  ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)

private lemma deriv_rpow_three_halves_one_sub_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv (fun s : ℝ ↦ (1 - s) ^ (3 / 2 : ℝ)) t = -(3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hrp := (hasDerivAt_one_sub t).rpow_const (p := (3 / 2 : ℝ)) (Or.inl h1t.ne')
  rw [hrp.deriv, show (3 / 2 : ℝ) - 1 = 1 / 2 by ring]
  ring

private lemma iteratedDeriv_two_rpow_three_halves_one_sub_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv 2 (fun s : ℝ ↦ (1 - s) ^ (3 / 2 : ℝ)) t =
      (3 / 4 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hev : deriv (fun s : ℝ ↦ (1 - s) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -(3 / 2 : ℝ) * (1 - s) ^ (1 / 2 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht)
      fun _ hs ↦ deriv_rpow_three_halves_one_sub_Ioo hs
  have hrp := ((hasDerivAt_one_sub t).rpow_const (p := (1 / 2 : ℝ))
    (Or.inl h1t.ne')).const_mul (-(3 / 2 : ℝ))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hrp.deriv,
    show (1 / 2 : ℝ) - 1 = -1 / 2 by ring]
  ring

private lemma memWeightedSobolev_rpow_three_halves_one_sub :
    MemWeightedSobolev (jacobiWeight 0 0) 1 2 (fun t : ℝ ↦ (1 - t) ^ (3 / 2 : ℝ)) := by
  let f₀ : ℝ → ℝ := fun t ↦ (1 - t) ^ (3 / 2 : ℝ)
  have hf₀_cont : Continuous f₀ :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)
  have hf₀_smooth_Ioo : ContDiffOn ℝ 2 f₀ (Ioo (-1 : ℝ) 1) :=
    (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun _ ht ↦ sub_ne_zero.mpr ht.2.ne'
  have hLp : MemWeightedLp (jacobiWeight 0 0) 1 f₀ :=
    (memWeightedL1_jacobiWeight_of_continuousOn (by norm_num) (by norm_num)
      hf₀_cont.continuousOn).memWeightedLp_one
  have hAC1 : ACOnOpenUnitInterval (iteratedDeriv 1 f₀) := by
    rw [iteratedDeriv_one]
    exact ContDiffOn.acOnOpenUnitInterval
      (hf₀_smooth_Ioo.deriv_of_isOpen isOpen_Ioo (by norm_num))
  have hD2_l1 : MemWeightedL1 (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 0 0 t)
      (iteratedDeriv 2 f₀) := by
    rw [memWeightedL1_iff_integrableOn_Ioo]
    let h_prod : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) * (1 + t)
    have hh_cont : ContinuousOn h_prod (Icc (-1 : ℝ) 1) :=
      ((continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by norm_num))).mul (continuous_const.add continuous_id)).continuousOn
    have hh_int : IntegrableOn h_prod (Ioo (-1 : ℝ) 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (hh_cont.intervalIntegrable_of_Icc (by norm_num))).mono_set Ioo_subset_Ioc_self
    refine hh_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [iteratedDeriv_two_rpow_three_halves_one_sub_Ioo ht,
      jacobiPhi_pow_mul_jacobiWeight 0 0 2 ht, jacobiWeight_def,
      show (0 : ℝ) + ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    dsimp [h_prod]
    have hrp_prod : (1 - t) ^ (-1 / 2 : ℝ) * (1 - t) = (1 - t) ^ (1 / 2 : ℝ) := by
      calc (1 - t) ^ (-1 / 2 : ℝ) * (1 - t)
          = (1 - t) ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (1 - t) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add h1t]; norm_num
    symm
    calc (3 / 4 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ) * ((1 - t) * (1 + t))
        = (3 / 4 : ℝ) * ((1 - t) ^ (-1 / 2 : ℝ) * (1 - t)) * (1 + t) := by ring
      _ = (3 / 4 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) * (1 + t) := by rw [hrp_prod]
  exact ⟨by norm_num, hLp, hf₀_smooth_Ioo.of_le (by norm_num), hAC1, hD2_l1.memWeightedLp_one⟩

private lemma not_contDiffOn_two_Icc_of_eqOn_Ioo_rpow {h : ℝ → ℝ}
    (hh : EqOn h (fun t : ℝ ↦ (1 - t) ^ (3 / 2 : ℝ)) (Ioo (-1 : ℝ) 1)) :
    ¬ ContDiffOn ℝ 2 h (Icc (-1 : ℝ) 1) := by
  intro hc2
  have hcont_d2 : ContinuousOn (iteratedDerivWithin 2 h (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) :=
    hc2.continuousOn_iteratedDerivWithin rfl.le (uniqueDiffOn_Icc (by norm_num))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d2
  set B : ℝ := max (M + 1) 1
  set ε : ℝ := (2 * B)⁻¹ ^ 2
  have h2B_ge : 2 ≤ 2 * B := by linarith [le_max_right (M + 1) 1]
  have hinv_le : (2 * B)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos h2B_ge
  have hε_le : ε ≤ 1 / 4 := by
    dsimp [ε]
    nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * B)]
  set t₀ : ℝ := 1 - ε
  have hε_pos : 0 < ε := by positivity
  have ht₀_Ioo : t₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have ht₀_Icc : t₀ ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht₀_Ioo
  have hid_eq : iteratedDerivWithin 2 h (Icc (-1 : ℝ) 1) t₀ = iteratedDeriv 2 h t₀ :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hc2.contDiffAt (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)) ht₀_Icc
  have hh_d2 : iteratedDeriv 2 h t₀ = (3 / 4 : ℝ) * ε ^ (-1 / 2 : ℝ) := by
    rw [eqOn_iteratedDeriv_Ioo_of_eqOn_Ioo hh 2 ht₀_Ioo,
      iteratedDeriv_two_rpow_three_halves_one_sub_Ioo ht₀_Ioo]
    dsimp [t₀]
    ring_nf
  have hε_rpow : ε ^ (-1 / 2 : ℝ) = 2 * B := by
    dsimp [ε]
    rw [← Real.rpow_natCast ((2 * B)⁻¹) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
  have hval : iteratedDerivWithin 2 h (Icc (-1 : ℝ) 1) t₀ = (3 / 2 : ℝ) * B := by
    rw [hid_eq, hh_d2, hε_rpow]
    ring
  have hbd := hM t₀ ht₀_Icc
  rw [hval, Real.norm_of_nonneg (by positivity)] at hbd
  have hBM : M + 1 ≤ B := le_max_left _ _
  linarith

/-- Non-degenerate witness at the critical trace threshold `α = 0, β = 0, r = 2`: the function
`g(t) = (1 - t)^{3/2}` on `(-1, 1)` (and `42` outside `(-1, 1)`) belongs to
`MemWeightedSobolev (jacobiWeight 0 0) 1 2` and is discontinuous at `±1`, while its unique
continuous modification `g_ext` on `[-1, 1]` satisfies `g_ext 1 = 0`, `g_ext (-1) = 2 * √2`,
and fails to be $C^2$ on `[-1, 1]`. -/
theorem continuous_trace_witness_rpow :
    let g : ℝ → ℝ := fun t ↦ if t ∈ Ioo (-1 : ℝ) 1 then (1 - t) ^ (3 / 2 : ℝ) else 42
    MemWeightedSobolev (jacobiWeight 0 0) 1 2 g ∧
    ¬ ContinuousOn g (Icc (-1 : ℝ) 1) ∧
    ∃! g_ext : ℝ → ℝ,
      (∀ t ∉ Icc (-1 : ℝ) 1, g_ext t = g t) ∧
      EqOn g_ext g (Ioo (-1 : ℝ) 1) ∧
      ContinuousOn g_ext (Icc (-1 : ℝ) 1) ∧
      g_ext 1 = 0 ∧
      g_ext (-1) = 2 * Real.sqrt 2 ∧
      ¬ ContDiffOn ℝ 2 g_ext (Icc (-1 : ℝ) 1) := by
  intro g
  let f₀ : ℝ → ℝ := fun t ↦ (1 - t) ^ (3 / 2 : ℝ)
  have hg_eq : EqOn g f₀ (Ioo (-1 : ℝ) 1) := fun _ ht ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have hf₀_cont : Continuous f₀ :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)
  -- Step 1: `g` belongs to `W_2^1(w^{0,0})` by agreement on `(-1, 1)` with `f₀`, yet fails
  -- continuity at `1`
  have hg_sob : MemWeightedSobolev (jacobiWeight 0 0) 1 2 g :=
    memWeightedSobolev_rpow_three_halves_one_sub.congr_Ioo hg_eq
  have hg_not_cont : ¬ ContinuousOn g (Icc (-1 : ℝ) 1) := by
    intro hc
    have h_lim := ((continuousOn_Icc_iff_tendsto_endpoints_of_memWeightedSobolev hg_sob).mp hc).2
    have hf₀_lim : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (f₀ 1)) :=
      (hf₀_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num)) fun t ht ↦ (hg_eq ht).symm)
    have heq1 : g 1 = f₀ 1 := tendsto_nhds_unique h_lim hf₀_lim
    have hg1 : g 1 = 42 := ite_eq_right_iff.mpr fun h1 ↦ absurd h1.2 (lt_irrefl 1)
    have hf01 : f₀ 1 = 0 := by simp [f₀]
    linarith
  -- Step 2: construct `g_ext` and identify it with `f₀` on `[-1, 1]`
  obtain ⟨g_ext, ⟨heq_out, heq_Ioo, hcont_ext⟩, huniq⟩ :=
    exists_unique_continuousOn_Icc_eqOn_Ioo_of_memWeightedSobolev
      (by norm_num) (by norm_num) (by norm_num) hg_sob
  have hf₀_eq_ext : EqOn f₀ g_ext (Icc (-1 : ℝ) 1) := by
    let f_mod : ℝ → ℝ := fun t ↦ if t ∈ Icc (-1 : ℝ) 1 then f₀ t else g t
    have hf_mod_Icc : EqOn f_mod f₀ (Icc (-1 : ℝ) 1) := fun _ ht ↦
      ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
    have hf_mod : f_mod = g_ext := huniq f_mod
      ⟨fun _ ht ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem ht,
        fun t ht ↦ (hf_mod_Icc (Ioo_subset_Icc_self ht)).trans (hg_eq ht).symm,
        hf₀_cont.continuousOn.congr hf_mod_Icc⟩
    intro t ht
    rw [← hf_mod]
    exact (hf_mod_Icc ht).symm
  -- Step 3: evaluate `g_ext` at `±1` and refute `C^2([-1, 1])` regularity near `1`
  have hg_ext_1 : g_ext 1 = 0 := by
    rw [← hf₀_eq_ext ⟨by norm_num, le_rfl⟩]
    simp [f₀]
  have hg_ext_m1 : g_ext (-1) = 2 * Real.sqrt 2 := by
    rw [← hf₀_eq_ext ⟨le_rfl, by norm_num⟩]
    dsimp [f₀]
    rw [show (1 : ℝ) - -1 = 2 by ring, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring,
      Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hnot_c2 : ¬ ContDiffOn ℝ 2 g_ext (Icc (-1 : ℝ) 1) :=
    not_contDiffOn_two_Icc_of_eqOn_Ioo_rpow (heq_Ioo.trans hg_eq)
  exact ⟨hg_sob, hg_not_cont, g_ext,
    ⟨heq_out, heq_Ioo, hcont_ext, hg_ext_1, hg_ext_m1, hnot_c2⟩,
    fun h ⟨hh_out, hh_Ioo, hh_cont, _, _, _⟩ ↦ huniq h ⟨hh_out, hh_Ioo, hh_cont⟩⟩

end Polynomial
end
