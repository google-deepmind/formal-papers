/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.ClausenIdentities
public import PaperLib.Analysis.SpecialFunctions.MultipleSine.Kurokawa
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Special Values, Clausen Representations, and Derivative of Kurokawa Multiple Sines

This module establishes the Clausen--logarithm representations of Kurokawa's double and triple
sine functions $\mathcal{S}_2(x)$ and $\mathcal{S}_3(x)$ on $x \in (0, 1)$, derives the
Koyama--Kurokawa and Kurokawa--Wakayama special values $\mathcal{S}_2(1/4)$, $\mathcal{S}_3(1/2)$,
and $\mathcal{C}_3(1/4)$ in terms of Catalan's constant $G$ and $\zeta(3)$, evaluates
$\mathcal{S}_3'(1) = -2\pi$, and deduces Holcombe's infinite product representation of $\pi$.

## Main declarations

* `Complex.kurokawaSine_two_eq_mul_exp_clausen`: Clausen--sine representation
  $\mathcal{S}_2(x) = (2\sin(\pi x))^x \exp(\mathrm{Cl}_2(2\pi x) / (2\pi))$ for $0 < x < 1$.
* `Complex.kurokawaSine_three_eq_mul_exp_clausen`: Clausen--sine representation
  $\mathcal{S}_3(x) = (2\sin(\pi x))^{x^2} \exp(\frac{x}{\pi}\mathrm{Cl}_2(2\pi x) +
  \frac{\mathrm{Cl}_3(2\pi x) - \zeta(3)}{2\pi^2})$ for $0 < x < 1$.
* `Complex.kurokawaSine_two_quarter`: $\mathcal{S}_2(1/4) = 2^{1/8} \exp(G / (2\pi))$.
* `Complex.kurokawaSine_three_half`: $\mathcal{S}_3(1/2) = 2^{1/4} \exp(-7\zeta(3) / (8\pi^2))$.
* `Complex.kurokawaCosThree_quarter`:
  $\mathcal{C}_3(1/4) = 2^{1/32} \exp(21\zeta(3) / (64\pi^2) - G / (4\pi))$.
* `Complex.hasDerivAt_kurokawaSine_three_one`, `Complex.deriv_kurokawaSine_three_one`:
  $\mathcal{S}_3'(1) = -2\pi$.
* `Real.holcombe_pi_product`: Holcombe's product
  $\pi = e^{3/2} \prod_{n \ge 2} \bigl(e(1 - 1/n^2)^{n^2}\bigr)$.

## References

* J. -P. Allouche, *Hölder and Kurokawa meet Borwein--Dykshoorn and Adamchik*, arXiv:2205.09492
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology

namespace Complex

/-! ### Private auxiliary helpers -/

private lemma ofReal_not_int_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ) :
    (x : ℂ) ≠ (k : ℂ) := by
  intro h
  have hre : x = (k : ℝ) := by exact_mod_cast congrArg Complex.re h
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    linarith [hx.1]
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith [hx.2]

private lemma sin_pi_mul_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
    (by nlinarith [Real.pi_pos, hx.2])

private lemma tprod_ofReal_iff {f : ℕ → ℝ} (hf : Multipliable (fun n : ℕ ↦ (f n : ℂ))) :
    Multipliable f ∧ (∏' n : ℕ, (f n : ℂ)) = ((∏' n : ℕ, f n : ℝ) : ℂ) := by
  obtain ⟨z, hz⟩ := hf
  have hre : HasProd f z.re := by
    have ht := (Complex.continuous_re.tendsto z).comp hz
    refine ht.congr fun s ↦ ?_
    simp [← Complex.ofReal_prod]
  have hmR : Multipliable f := ⟨z.re, hre⟩
  have hC : HasProd (fun n : ℕ ↦ (f n : ℂ)) ((∏' n : ℕ, f n : ℝ) : ℂ) := by
    have ht := (Complex.continuous_ofReal.tendsto (∏' n : ℕ, f n)).comp hmR.hasProd
    refine ht.congr fun s ↦ ?_
    simp [← Complex.ofReal_prod]
  exact ⟨hmR, hC.tprod_eq⟩

private lemma hasDerivAt_kurokawaSine_two_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ kurokawaSine 2 (t : ℂ))
      (kurokawaSine 2 (x : ℂ) *
        ((Real.pi * x * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) : ℝ) : ℂ)) x := by
  have hnot_int : ∀ k : ℤ, (x : ℂ) ≠ (k : ℂ) := ofReal_not_int_of_mem_Ioo hx
  have h1x_not_int : ∀ k : ℤ, 1 - (x : ℂ) ≠ (k : ℂ) := fun k hk ↦
    hnot_int (1 - k) (by push_cast; linear_combination -hk)
  have hdiffC : DifferentiableAt ℂ (kurokawaSine 2) (x : ℂ) := by
    have heq : kurokawaSine 2 = fun z : ℂ ↦ normSineTwo (1 - z) :=
      funext kurokawaSine_two_eq_normSineTwo
    rw [heq]
    exact (differentiableAt_normSineTwo fun k ↦ Or.inl (h1x_not_int k)).comp (x : ℂ)
      ((differentiableAt_const 1).sub differentiableAt_id)
  have hnz : kurokawaSine 2 (x : ℂ) ≠ 0 := by
    rw [kurokawaSine_two_eq_normSineTwo]
    exact normSineTwo_ne_zero fun k ↦ Or.inl (h1x_not_int k)
  have hlog := logDeriv_kurokawaSine_two hnot_int
  have hderivC : HasDerivAt (kurokawaSine 2)
      (kurokawaSine 2 (x : ℂ) *
        ((Real.pi * x * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) : ℝ) : ℂ)) (x : ℂ) := by
    refine hdiffC.hasDerivAt.congr_deriv ?_
    have h1 : deriv (kurokawaSine 2) (x : ℂ) =
        kurokawaSine 2 (x : ℂ) * logDeriv (kurokawaSine 2) (x : ℂ) := by
      rw [logDeriv_apply, mul_div_cancel₀ _ hnz]
    rw [h1, hlog]
    congr 1
    rw [Complex.cot, show (Real.pi : ℂ) * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div]
    push_cast
    ring
  exact hderivC.comp_ofReal

private lemma hasDerivAt_kurokawaSine_three_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ kurokawaSine 3 (t : ℂ))
      (kurokawaSine 3 (x : ℂ) *
        ((Real.pi * x ^ 2 *
          (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) : ℝ) : ℂ)) x := by
  have hnot_int : ∀ k : ℤ, (x : ℂ) ≠ (k : ℂ) := ofReal_not_int_of_mem_Ioo hx
  have hnz : kurokawaSine 3 (x : ℂ) ≠ 0 :=
    kurokawaSine_three_ne_zero fun k _ ↦ hnot_int k
  have hlog := logDeriv_kurokawaSine_three hnot_int
  have hderivC : HasDerivAt (kurokawaSine 3)
      (kurokawaSine 3 (x : ℂ) *
        ((Real.pi * x ^ 2 *
          (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) : ℝ) : ℂ)) (x : ℂ) := by
    refine (differentiable_kurokawaSine_three (x : ℂ)).hasDerivAt.congr_deriv ?_
    have h1 : deriv (kurokawaSine 3) (x : ℂ) =
        kurokawaSine 3 (x : ℂ) * logDeriv (kurokawaSine 3) (x : ℂ) := by
      rw [logDeriv_apply, mul_div_cancel₀ _ hnz]
    rw [h1, hlog]
    congr 1
    rw [Complex.cot, show (Real.pi : ℂ) * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div]
    push_cast
    ring
  exact hderivC.comp_ofReal

private lemma hasDerivAt_log_two_sin_pi {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log (2 * Real.sin (Real.pi * t)))
      (Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x))) x := by
  have hsin_pos : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos_of_mem_Ioo hx
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hsin : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin (Real.pi * t))
      (2 * (Real.cos (Real.pi * x) * Real.pi)) x :=
    ((Real.hasDerivAt_sin (Real.pi * x)).comp x hlin).const_mul 2
  refine (hsin.log (by positivity)).congr_deriv ?_
  have hne : Real.sin (Real.pi * x) ≠ 0 := hsin_pos.ne'
  field_simp [hne]

private lemma tendsto_mul_log_two_mul_sin_pi :
    Tendsto (fun t : ℝ ↦ t * Real.log (2 * Real.sin (Real.pi * t))) (𝓝[>] 0) (𝓝 0) := by
  have hlo : Tendsto (fun t : ℝ ↦ t * Real.log (2 * t)) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ((2 * t) * Real.log (2 * t)))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ((2 * 0) * Real.log (2 * 0)))) := by
      have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * ((2 * t) * Real.log (2 * t))) :=
        continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.mul continuous_id))
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simp only [mul_zero, Real.log_zero] at hmul
    exact hmul.congr fun t ↦ by ring
  have hhi : Tendsto (fun t : ℝ ↦ t * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ t * Real.log 2) := continuous_id.mul continuous_const
    convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hu : 0 < Real.pi * t := mul_pos Real.pi_pos ht.1
    have hsin_gt := Real.sin_gt_sub_cube hu
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hle_two : 2 * t ≤ 2 * Real.sin (Real.pi * t) := by
      have hu_le : Real.pi * t ≤ 2 := by nlinarith [ht.1, ht.2]
      have hsq : (Real.pi * t) ^ 2 ≤ 4 := by nlinarith [hu, hu_le]
      have hcub : (Real.pi * t) ^ 3 ≤ 4 * (Real.pi * t) := by
        calc (Real.pi * t) ^ 3 = (Real.pi * t) * (Real.pi * t) ^ 2 := by ring
          _ ≤ (Real.pi * t) * 4 := mul_le_mul_of_nonneg_left hsq hu.le
          _ = 4 * (Real.pi * t) := by ring
      nlinarith
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos two_pos ht.1) hle_two) ht.1.le
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hsin_pos : 0 < Real.sin (Real.pi * t) :=
      sin_pi_mul_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2]⟩
    have h2sin_pos : 0 < 2 * Real.sin (Real.pi * t) := mul_pos two_pos hsin_pos
    have hle1 : 2 * Real.sin (Real.pi * t) ≤ 2 := by linarith [Real.sin_le_one (Real.pi * t)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log h2sin_pos hle1) ht.1.le

private lemma multipleClausen_two_pi_div_two :
    Real.multipleClausen [2] (Real.pi / 2) = PaperLib.DirichletBeta.catalanConstant := by
  rw [Real.multipleClausen_singleton le_rfl (Real.pi / 2), ite_eq_left (by decide),
    PaperLib.DirichletBeta.catalanConstant_eq_tsum]
  let g : ℕ → ℝ := fun k ↦ Real.sin ((k + 1 : ℝ) * (Real.pi / 2)) / ((k + 1 : ℝ) ^ 2)
  have hsum_g : Summable g := by
    have hbase : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
    refine hbase.of_norm_bounded fun k ↦ ?_
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have heven_eq : (fun j : ℕ ↦ g (2 * j)) =
      fun j : ℕ ↦ (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) ^ 2 := by
    ext j
    dsimp only [g]
    have harg : ((2 * j : ℕ) + 1 : ℝ) * (Real.pi / 2) = (j : ℝ) * Real.pi + Real.pi / 2 := by
      push_cast; ring
    have hden : ((2 * j : ℕ) + 1 : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; rfl
    rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, hden]
  have hodd_eq : (fun j : ℕ ↦ g (2 * j + 1)) = fun _ : ℕ ↦ (0 : ℝ) := by
    ext j
    dsimp only [g]
    have harg : ((2 * j + 1 : ℕ) + 1 : ℝ) * (Real.pi / 2) = ((j + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_nat_mul_pi, zero_div]
  have heven_sum : Summable (fun j : ℕ ↦ g (2 * j)) :=
    hsum_g.comp_injective (mul_right_injective₀ (by decide : 2 ≠ 0))
  have hodd_sum : Summable (fun j : ℕ ↦ g (2 * j + 1)) := by
    rw [hodd_eq]; exact summable_zero
  have htsum_even : (∑' j : ℕ, g (2 * j)) =
      ∑' j : ℕ, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) ^ 2 := by
    rw [heven_eq]
  have htsum_odd : (∑' j : ℕ, g (2 * j + 1)) = 0 := by
    rw [hodd_eq, tsum_zero]
  change (∑' k : ℕ, g k) = _
  rw [(heven_sum.hasSum.even_add_odd hodd_sum.hasSum).tsum_eq, htsum_even, htsum_odd, add_zero]

/-! ### Clausen--sine representations on `(0, 1)` -/

/-- Clausen--sine representation of Kurokawa's double sine function on `(0, 1)`:
$\mathcal{S}_2(x) = (2\sin(\pi x))^x \exp(\mathrm{Cl}_2(2\pi x) / (2\pi))$. -/
theorem kurokawaSine_two_eq_mul_exp_clausen {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    kurokawaSine 2 (x : ℂ) =
      (((2 * Real.sin (Real.pi * x)) ^ x *
        Real.exp (Real.multipleClausen [2] (2 * Real.pi * x) / (2 * Real.pi)) : ℝ) : ℂ) := by
  let g : ℝ → ℝ := fun t ↦
    Real.exp (t * Real.log (2 * Real.sin (Real.pi * t)) +
      Real.multipleClausen [2] (2 * Real.pi * t) / (2 * Real.pi))
  have hg_eq : ∀ t : ℝ, 0 < t → t < 1 →
      g t = (2 * Real.sin (Real.pi * t)) ^ t *
        Real.exp (Real.multipleClausen [2] (2 * Real.pi * t) / (2 * Real.pi)) := by
    intro t ht0 ht1
    have hpos : 0 < 2 * Real.sin (Real.pi * t) :=
      mul_pos two_pos (sin_pi_mul_pos_of_mem_Ioo ⟨ht0, ht1⟩)
    dsimp only [g]
    rw [Real.exp_add, Real.rpow_def_of_pos hpos, mul_comm t]
  rw [← hg_eq x hx0 hx1]
  let q : ℝ → ℂ := fun t ↦ kurokawaSine 2 (t : ℂ) / (g t : ℂ)
  have hq_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt q 0 t := by
    intro t ht
    have h2pi_t0 : 0 < 2 * Real.pi * t := mul_pos Real.two_pi_pos ht.1
    have h2pi_t1 : 2 * Real.pi * t < 2 * Real.pi := by nlinarith [Real.pi_pos, ht.2]
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hcl2 : HasDerivAt (fun s : ℝ ↦ Real.multipleClausen [2] (2 * Real.pi * s) / (2 * Real.pi))
        (-Real.log (2 * Real.sin (Real.pi * t))) t := by
      have hc := ((Real.hasDerivAt_multipleClausen_two h2pi_t0 h2pi_t1).comp t hlin).div_const
        (2 * Real.pi)
      refine hc.congr_deriv ?_
      have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring]
      field_simp [hpi]
    have hlog_term : HasDerivAt (fun s : ℝ ↦ s * Real.log (2 * Real.sin (Real.pi * s)))
        (Real.log (2 * Real.sin (Real.pi * t)) +
          Real.pi * t * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t))) t := by
      refine ((hasDerivAt_id t).mul (hasDerivAt_log_two_sin_pi ht)).congr_deriv ?_
      simp only [id_eq, one_mul]
      ring
    have hexp_arg : HasDerivAt
        (fun s : ℝ ↦ s * Real.log (2 * Real.sin (Real.pi * s)) +
          Real.multipleClausen [2] (2 * Real.pi * s) / (2 * Real.pi))
        (Real.pi * t * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t))) t := by
      refine (hlog_term.add hcl2).congr_deriv ?_
      ring
    have hg_deriv : HasDerivAt g
        (g t * (Real.pi * t * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)))) t := by
      simpa [g] using hexp_arg.exp
    have hgC_deriv : HasDerivAt (fun s : ℝ ↦ (g s : ℂ))
        ((g t : ℂ) * ((Real.pi * t * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) : ℝ) : ℂ))
        t := by
      simpa [Complex.ofReal_mul] using hg_deriv.ofReal_comp
    have hs_deriv := hasDerivAt_kurokawaSine_two_of_mem_Ioo ht
    have hg_ne : (g t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    refine (hs_deriv.div hgC_deriv hg_ne).congr_deriv ?_
    have h0 : (kurokawaSine 2 (t : ℂ) *
        ((Real.pi * t * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) : ℝ) : ℂ)) * (g t : ℂ) -
        kurokawaSine 2 (t : ℂ) * ((g t : ℂ) *
          ((Real.pi * t * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) : ℝ) : ℂ)) = 0 := by
      ring
    rw [h0, zero_div]
  have hconst : q x = q (1 / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
      (fun t ht ↦ (hq_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hq_deriv t ht).deriv) ⟨hx0, hx1⟩ ⟨by norm_num, by norm_num⟩
  have hhalf_val : g (1 / 2) = Real.sqrt 2 := by
    rw [hg_eq (1 / 2) (by norm_num) (by norm_num),
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      Real.multipleClausen_even_pi (by decide) le_rfl, zero_div, Real.exp_zero, mul_one,
      ← Real.sqrt_eq_rpow]
  have hq_half : q (1 / 2) = 1 := by
    dsimp only [q]
    have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [h12, kurokawaSine_two_one_half, hhalf_val,
      div_self (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne')]
  have hqx1 : q x = 1 := hconst.trans hq_half
  dsimp only [q] at hqx1
  have hgx_ne : (g x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact ((div_eq_iff hgx_ne).mp hqx1).trans (one_mul _)

/-- Clausen--sine representation of Kurokawa's triple sine function on `(0, 1)`:
$\mathcal{S}_3(x) = (2\sin(\pi x))^{x^2}
\exp\bigl(\frac{x}{\pi}\mathrm{Cl}_2(2\pi x) +
\frac{\mathrm{Cl}_3(2\pi x) - \zeta(3)}{2\pi^2}\bigr)$. -/
theorem kurokawaSine_three_eq_mul_exp_clausen {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    kurokawaSine 3 (x : ℂ) =
      (((2 * Real.sin (Real.pi * x)) ^ (x ^ 2) *
        Real.exp (x / Real.pi * Real.multipleClausen [2] (2 * Real.pi * x) +
          (Real.multipleClausen [3] (2 * Real.pi * x) - (riemannZeta 3).re) /
            (2 * Real.pi ^ 2)) : ℝ) : ℂ) := by
  let h : ℝ → ℝ := fun t ↦
    Real.exp (t ^ 2 * Real.log (2 * Real.sin (Real.pi * t)) +
      t / Real.pi * Real.multipleClausen [2] (2 * Real.pi * t) +
      (Real.multipleClausen [3] (2 * Real.pi * t) - (riemannZeta 3).re) / (2 * Real.pi ^ 2))
  have hh_eq : ∀ t : ℝ, 0 < t → t < 1 →
      h t = (2 * Real.sin (Real.pi * t)) ^ (t ^ 2) *
        Real.exp (t / Real.pi * Real.multipleClausen [2] (2 * Real.pi * t) +
          (Real.multipleClausen [3] (2 * Real.pi * t) - (riemannZeta 3).re) /
            (2 * Real.pi ^ 2)) := by
    intro t ht0 ht1
    have hpos : 0 < 2 * Real.sin (Real.pi * t) :=
      mul_pos two_pos (sin_pi_mul_pos_of_mem_Ioo ⟨ht0, ht1⟩)
    dsimp only [h]
    rw [add_assoc, Real.exp_add, Real.rpow_def_of_pos hpos, mul_comm (t ^ 2)]
  rw [← hh_eq x hx0 hx1]
  let q : ℝ → ℂ := fun t ↦ kurokawaSine 3 (t : ℂ) / (h t : ℂ)
  have hq_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt q 0 t := by
    intro t ht
    have h2pi_t0 : 0 < 2 * Real.pi * t := mul_pos Real.two_pi_pos ht.1
    have h2pi_t1 : 2 * Real.pi * t < 2 * Real.pi := by nlinarith [Real.pi_pos, ht.2]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hterm1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.log (2 * Real.sin (Real.pi * s)))
        (2 * t * Real.log (2 * Real.sin (Real.pi * t)) +
          Real.pi * t ^ 2 * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t))) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      refine (hp.mul (hasDerivAt_log_two_sin_pi ht)).congr_deriv ?_
      ring
    have hcl2_raw : HasDerivAt (fun s : ℝ ↦ Real.multipleClausen [2] (2 * Real.pi * s))
        (-2 * Real.pi * Real.log (2 * Real.sin (Real.pi * t))) t := by
      refine ((Real.hasDerivAt_multipleClausen_two h2pi_t0 h2pi_t1).comp t hlin).congr_deriv ?_
      rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring]
      ring
    have hterm2 : HasDerivAt
        (fun s : ℝ ↦ s / Real.pi * Real.multipleClausen [2] (2 * Real.pi * s))
        (1 / Real.pi * Real.multipleClausen [2] (2 * Real.pi * t) -
          2 * t * Real.log (2 * Real.sin (Real.pi * t))) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / Real.pi) (1 / Real.pi) t :=
        (hasDerivAt_id t).div_const Real.pi
      refine (hdiv.mul hcl2_raw).congr_deriv ?_
      field_simp [hpi_ne]
      ring
    have hterm3 : HasDerivAt
        (fun s : ℝ ↦
          (Real.multipleClausen [3] (2 * Real.pi * s) - (riemannZeta 3).re) / (2 * Real.pi ^ 2))
        (-(1 / Real.pi * Real.multipleClausen [2] (2 * Real.pi * t))) t := by
      have hcl3 := ((Real.hasDerivAt_multipleClausen_three (2 * Real.pi * t)).comp t hlin).sub_const
        (riemannZeta 3).re
      refine (hcl3.div_const (2 * Real.pi ^ 2)).congr_deriv ?_
      field_simp [hpi_ne]
    have hexp_arg : HasDerivAt
        (fun s : ℝ ↦ s ^ 2 * Real.log (2 * Real.sin (Real.pi * s)) +
          s / Real.pi * Real.multipleClausen [2] (2 * Real.pi * s) +
          (Real.multipleClausen [3] (2 * Real.pi * s) - (riemannZeta 3).re) / (2 * Real.pi ^ 2))
        (Real.pi * t ^ 2 * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t))) t := by
      refine ((hterm1.add hterm2).add hterm3).congr_deriv ?_
      ring
    have hh_deriv : HasDerivAt h
        (h t * (Real.pi * t ^ 2 * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)))) t := by
      simpa [h] using hexp_arg.exp
    have hhC_deriv : HasDerivAt (fun s : ℝ ↦ (h s : ℂ))
        ((h t : ℂ) *
          ((Real.pi * t ^ 2 *
            (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) : ℝ) : ℂ))
        t := by
      simpa [Complex.ofReal_mul] using hh_deriv.ofReal_comp
    have hs_deriv := hasDerivAt_kurokawaSine_three_of_mem_Ioo ht
    have hh_ne : (h t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    refine (hs_deriv.div hhC_deriv hh_ne).congr_deriv ?_
    have h0 : (kurokawaSine 3 (t : ℂ) *
        ((Real.pi * t ^ 2 * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) : ℝ) : ℂ)) *
        (h t : ℂ) - kurokawaSine 3 (t : ℂ) * ((h t : ℂ) *
          ((Real.pi * t ^ 2 * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) : ℝ) : ℂ)) =
        0 := by
      ring
    rw [h0, zero_div]
  have hlim_zero : Tendsto q (𝓝[>] 0) (𝓝 1) := by
    have hs_lim : Tendsto (fun t : ℝ ↦ kurokawaSine 3 (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ kurokawaSine 3 (t : ℂ)) :=
        differentiable_kurokawaSine_three.continuous.comp Complex.continuous_ofReal
      convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
      simp [kurokawaSine_three_zero]
    have hh_lim : Tendsto (fun t : ℝ ↦ (h t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have harg_lim : Tendsto (fun t : ℝ ↦
          t ^ 2 * Real.log (2 * Real.sin (Real.pi * t)) +
            t / Real.pi * Real.multipleClausen [2] (2 * Real.pi * t) +
            (Real.multipleClausen [3] (2 * Real.pi * t) - (riemannZeta 3).re) / (2 * Real.pi ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        have ht1 : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.log (2 * Real.sin (Real.pi * t)))
            (𝓝[>] 0) (𝓝 0) := by
          have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
            continuous_id.continuousWithinAt
          simpa [sq, mul_assoc] using hid.mul tendsto_mul_log_two_mul_sin_pi
        have ht2 : Tendsto (fun t : ℝ ↦ t / Real.pi * Real.multipleClausen [2] (2 * Real.pi * t))
            (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦
              t / Real.pi * Real.multipleClausen [2] (2 * Real.pi * t)) :=
            (continuous_id.div_const Real.pi).mul
              ((Real.continuous_multipleClausen_singleton le_rfl).comp
                (continuous_const.mul continuous_id))
          convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
          simp
        have ht3 : Tendsto (fun t : ℝ ↦
            (Real.multipleClausen [3] (2 * Real.pi * t) - (riemannZeta 3).re) / (2 * Real.pi ^ 2))
            (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦
              (Real.multipleClausen [3] (2 * Real.pi * t) - (riemannZeta 3).re) /
                (2 * Real.pi ^ 2)) :=
            (((Real.continuous_multipleClausen_singleton (by decide)).comp
              (continuous_const.mul continuous_id)).sub continuous_const).div_const _
          convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
          rw [mul_zero, Real.multipleClausen_three_zero]
          norm_num
        simpa using (ht1.add ht2).add ht3
      have hreal : Tendsto h (𝓝[>] 0) (𝓝 1) := by
        have h1 := (Real.continuous_exp.tendsto 0).comp harg_lim
        rw [Real.exp_zero] at h1
        exact h1
      rw [← Complex.ofReal_one]
      exact (Complex.continuous_ofReal.tendsto 1).comp hreal
    rw [← div_one (1 : ℂ)]
    exact hs_lim.div hh_lim one_ne_zero
  have hconst_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, q t = q x := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
      (fun s hs ↦ (hq_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hq_deriv s hs).deriv) ht ⟨hx0, hx1⟩
  have hlim_const : Tendsto q (𝓝[>] 0) (𝓝 (q x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (hconst_eq t ht).symm
  have hqx1 : q x = 1 := tendsto_nhds_unique hlim_const hlim_zero
  dsimp only [q] at hqx1
  have hhx_ne : (h x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact ((div_eq_iff hhx_ne).mp hqx1).trans (one_mul _)

/-! ### Special values of $\mathcal{S}_2$, $\mathcal{S}_3$, and $\mathcal{C}_3$ -/

/-- Exact value $\mathcal{S}_2(1/4) = 2^{1/8} \exp(G / (2\pi))$. -/
theorem kurokawaSine_two_quarter :
    kurokawaSine 2 (1 / 4 : ℂ) =
      (((2 : ℝ) ^ (1 / 8 : ℝ) *
        Real.exp (PaperLib.DirichletBeta.catalanConstant / (2 * Real.pi)) : ℝ) : ℂ) := by
  have h := kurokawaSine_two_eq_mul_exp_clausen (x := 1 / 4) (by norm_num) (by norm_num)
  have h14 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
  rw [h14] at h
  rw [h]
  congr 1
  have hsin : 2 * Real.sin (Real.pi * (1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hne]
  have hpow : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_mul zero_le_two]
    norm_num
  rw [hsin, hpow, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
    multipleClausen_two_pi_div_two]

/-- Exact value $\mathcal{S}_3(1/2) = 2^{1/4} \exp(-7\zeta(3) / (8\pi^2))$. -/
theorem kurokawaSine_three_half :
    kurokawaSine 3 (1 / 2 : ℂ) =
      (((2 : ℝ) ^ (1 / 4 : ℝ) *
        Real.exp (-7 * (riemannZeta 3).re / (8 * Real.pi ^ 2)) : ℝ) : ℂ) := by
  have h := kurokawaSine_three_eq_mul_exp_clausen (x := 1 / 2) (by norm_num) (by norm_num)
  have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  rw [h12] at h
  rw [h]
  congr 1
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
    show (1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ) by norm_num,
    show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
    Real.multipleClausen_even_pi (by decide) le_rfl, mul_zero, zero_add,
    Real.multipleClausen_three_pi]
  congr 2
  ring

/-- Exact value $\mathcal{C}_3(1/4) = 2^{1/32} \exp(21\zeta(3) / (64\pi^2) - G / (4\pi))$. -/
theorem kurokawaCosThree_quarter :
    kurokawaCosThree (1 / 4 : ℂ) =
      (((2 : ℝ) ^ (1 / 32 : ℝ) *
        Real.exp (21 * (riemannZeta 3).re / (64 * Real.pi ^ 2) -
          PaperLib.DirichletBeta.catalanConstant / (4 * Real.pi)) : ℝ) : ℂ) := by
  have h14_eval : kurokawaSine 3 (1 / 4 : ℂ) =
      (((2 : ℝ) ^ (1 / 32 : ℝ) *
        Real.exp (PaperLib.DirichletBeta.catalanConstant / (4 * Real.pi) -
          35 * (riemannZeta 3).re / (64 * Real.pi ^ 2)) : ℝ) : ℂ) := by
    have h := kurokawaSine_three_eq_mul_exp_clausen (x := 1 / 4) (by norm_num) (by norm_num)
    have h14 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
    rw [h14] at h
    rw [h]
    congr 1
    have hsin : 2 * Real.sin (Real.pi * (1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four,
        ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hne]
    have hpow : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ ((1 / 4 : ℝ) ^ 2) = (2 : ℝ) ^ (1 / 32 : ℝ) := by
      rw [← Real.rpow_mul zero_le_two]
      norm_num
    rw [hsin, hpow, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      multipleClausen_two_pi_div_two, Real.multipleClausen_three_pi_div_two]
    congr 2
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  let fR : ℕ → ℝ := fun n ↦
    Real.exp ((1 / 4 : ℝ) ^ 2) *
      (1 - 4 * (1 / 4 : ℝ) ^ 2 / (2 * (n : ℝ) + 1) ^ 2) ^ (((2 * (n : ℝ) + 1) ^ 2) / 4)
  have hfR_pos : ∀ n : ℕ, 0 < fR n := by
    intro n
    dsimp only [fR]
    refine mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ?_ _)
    have hden : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hle : 4 * (1 / 4 : ℝ) ^ 2 / (2 * (n : ℝ) + 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hterm : (fun n : ℕ ↦
      Complex.exp ((1 / 4 : ℂ) ^ 2) *
        (1 - 4 * (1 / 4 : ℂ) ^ 2 / (2 * (n : ℂ) + 1) ^ 2) ^ (((2 * (n : ℂ) + 1) ^ 2) / 4)) =
      fun n : ℕ ↦ ((fR n : ℝ) : ℂ) := by
    ext n
    dsimp only [fR]
    have hbase_pos : 0 < 1 - 4 * (1 / 4 : ℝ) ^ 2 / (2 * (n : ℝ) + 1) ^ 2 := by
      have hden : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      have hle : 4 * (1 / 4 : ℝ) ^ 2 / (2 * (n : ℝ) + 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow hbase_pos.le]
    push_cast
    rfl
  have hmC : Multipliable (fun n : ℕ ↦ ((fR n : ℝ) : ℂ)) := by
    have h := multipliable_kurokawaCosThree (1 / 4 : ℂ)
    rwa [hterm] at h
  obtain ⟨hmR, hprod_ofReal⟩ := tprod_ofReal_iff hmC
  have hcos_real : kurokawaCosThree (1 / 4 : ℂ) = ((∏' n : ℕ, fR n : ℝ) : ℂ) := by
    rw [kurokawaCosThree_def, hterm, hprod_ofReal]
  have hr_nonneg : 0 ≤ ∏' n : ℕ, fR n :=
    ge_of_tendsto hmR.tendsto_prod_tprod_nat
      (Eventually.of_forall fun N ↦ Finset.prod_nonneg fun n _ ↦ (hfR_pos n).le)
  let c : ℝ := (2 : ℝ) ^ (1 / 32 : ℝ) *
    Real.exp (21 * (riemannZeta 3).re / (64 * Real.pi ^ 2) -
      PaperLib.DirichletBeta.catalanConstant / (4 * Real.pi))
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)
  have hdup := kurokawaSine_three_two_mul (1 / 4 : ℂ)
  rw [show 2 * (1 / 4 : ℂ) = (1 / 2 : ℂ) by norm_num,
    kurokawaSine_three_half, h14_eval, hcos_real] at hdup
  have hpow4 : ((∏' n : ℕ, fR n : ℝ) : ℂ) ^ 4 = ((c : ℝ) : ℂ) ^ 4 := by
    have h2 : ((2 : ℝ) ^ (1 / 32 : ℝ)) ^ 4 * ((2 : ℝ) ^ (1 / 32 : ℝ)) ^ 4 =
        (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      norm_num
    have hexp :
        Real.exp (PaperLib.DirichletBeta.catalanConstant / (4 * Real.pi) -
          35 * (riemannZeta 3).re / (64 * Real.pi ^ 2)) ^ 4 *
        Real.exp (21 * (riemannZeta 3).re / (64 * Real.pi ^ 2) -
          PaperLib.DirichletBeta.catalanConstant / (4 * Real.pi)) ^ 4 =
        Real.exp (-7 * (riemannZeta 3).re / (8 * Real.pi ^ 2)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    have hrel :
        ((2 : ℝ) ^ (1 / 4 : ℝ) *
          Real.exp (-7 * (riemannZeta 3).re / (8 * Real.pi ^ 2))) =
        ((2 : ℝ) ^ (1 / 32 : ℝ) *
          Real.exp (PaperLib.DirichletBeta.catalanConstant / (4 * Real.pi) -
            35 * (riemannZeta 3).re / (64 * Real.pi ^ 2))) ^ 4 * c ^ 4 := by
      calc (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-7 * (riemannZeta 3).re / (8 * Real.pi ^ 2))
          = (((2 : ℝ) ^ (1 / 32 : ℝ)) ^ 4 * ((2 : ℝ) ^ (1 / 32 : ℝ)) ^ 4) *
              (Real.exp (PaperLib.DirichletBeta.catalanConstant / (4 * Real.pi) -
                35 * (riemannZeta 3).re / (64 * Real.pi ^ 2)) ^ 4 *
              Real.exp (21 * (riemannZeta 3).re / (64 * Real.pi ^ 2) -
                PaperLib.DirichletBeta.catalanConstant / (4 * Real.pi)) ^ 4) := by rw [h2, hexp]
        _ = _ := by dsimp only [c]; ring
    have hrelC :
        (((2 : ℝ) ^ (1 / 4 : ℝ) *
          Real.exp (-7 * (riemannZeta 3).re / (8 * Real.pi ^ 2)) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (1 / 32 : ℝ) *
          Real.exp (PaperLib.DirichletBeta.catalanConstant / (4 * Real.pi) -
            35 * (riemannZeta 3).re / (64 * Real.pi ^ 2)) : ℝ) : ℂ) ^ 4 *
          ((c : ℝ) : ℂ) ^ 4 := by
      exact_mod_cast hrel
    rw [hdup] at hrelC
    have hs14_ne :
        (((2 : ℝ) ^ (1 / 32 : ℝ) *
          Real.exp (PaperLib.DirichletBeta.catalanConstant / (4 * Real.pi) -
            35 * (riemannZeta 3).re / (64 * Real.pi ^ 2)) : ℝ) : ℂ) ^ 4 ≠ 0 :=
      pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr
        (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)).ne')
    exact mul_left_cancel₀ hs14_ne hrelC
  have hnorm := congrArg (‖·‖) hpow4
  simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_nonneg,
    Real.norm_of_nonneg hc_pos.le] at hnorm
  have hr_eq_c : (∏' n : ℕ, fR n) = c := by
    have hsq : (∏' n : ℕ, fR n) ^ 2 = c ^ 2 := by
      nlinarith [sq_nonneg (∏' n : ℕ, fR n), sq_nonneg c]
    nlinarith
  rw [hcos_real, hr_eq_c]

/-! ### Derivative of $\mathcal{S}_3$ at $1$ and Holcombe's infinite product -/

/-- Derivative of Kurokawa's triple sine function at $z = 1$:
$\mathcal{S}_3'(1) = -2\pi$. -/
theorem hasDerivAt_kurokawaSine_three_one :
    HasDerivAt (kurokawaSine 3) (-2 * (Real.pi : ℂ)) 1 := by
  have hd_orig : HasDerivAt (kurokawaSine 3) (deriv (kurokawaSine 3) 1) 1 :=
    (differentiable_kurokawaSine_three 1).hasDerivAt
  have hd_real : HasDerivAt (fun x : ℝ ↦ kurokawaSine 3 (x : ℂ))
      (deriv (kurokawaSine 3) 1) 1 := by
    simpa using hd_orig.comp_ofReal
  have hslope_lim : Tendsto
      (fun x : ℝ ↦ (kurokawaSine 3 (x : ℂ) - kurokawaSine 3 1) / ((x : ℂ) - 1))
      (𝓝[<] 1) (𝓝 (deriv (kurokawaSine 3) 1)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd_real).mono_left
      (nhdsWithin_mono 1 fun _ hx ↦ (Set.mem_Iio.mp hx).ne)
    refine hs.congr fun x ↦ ?_
    rw [slope_def_module, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_one, div_eq_inv_mul]
  have hclausen_lim : Tendsto
      (fun x : ℝ ↦ ((kurokawaSine 3 (x : ℂ) - kurokawaSine 3 1) / ((x : ℂ) - 1)))
      (𝓝[<] 1) (𝓝 (-2 * (Real.pi : ℂ))) := by
    have hsin_deriv : HasDerivAt (fun x : ℝ ↦ 2 * Real.sin (Real.pi * x)) (-2 * Real.pi) 1 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi 1 := by
        simpa using (hasDerivAt_id 1).const_mul Real.pi
      refine (((Real.hasDerivAt_sin (Real.pi * 1)).comp 1 hlin).const_mul 2).congr_deriv ?_
      rw [mul_one, Real.cos_pi]
      ring
    have hlim1 : Tendsto (fun x : ℝ ↦ 2 * Real.sin (Real.pi * x) / (x - 1))
        (𝓝[<] 1) (𝓝 (-2 * Real.pi)) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp hsin_deriv).mono_left
        (nhdsWithin_mono 1 fun _ hx ↦ (Set.mem_Iio.mp hx).ne)
      refine hs.congr fun x ↦ ?_
      rw [slope_def_field, mul_one, Real.sin_pi, mul_zero, sub_zero]
    have hlim2 : Tendsto
        (fun x : ℝ ↦ Real.exp ((x ^ 2 - 1) * Real.log (2 * Real.sin (Real.pi * x))))
        (𝓝[<] 1) (𝓝 1) := by
      have hexp0 : Tendsto
          (fun x : ℝ ↦ (x ^ 2 - 1) * Real.log (2 * Real.sin (Real.pi * x)))
          (𝓝[<] 1) (𝓝 0) := by
        have ht_tend : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : Continuous (fun x : ℝ ↦ 1 - x) := continuous_const.sub continuous_id
            convert (hc.tendsto 1).mono_left nhdsWithin_le_nhds using 2
            simp
          · filter_upwards [self_mem_nhdsWithin] with x hx
            exact sub_pos.mpr hx
        have hmul_tend := tendsto_mul_log_two_mul_sin_pi.comp ht_tend
        have hneg_tend : Tendsto (fun x : ℝ ↦ -(1 + x)) (𝓝[<] 1) (𝓝 (-2)) := by
          have hc : Continuous (fun x : ℝ ↦ -(1 + x)) := (continuous_const.add continuous_id).neg
          convert (hc.tendsto 1).mono_left nhdsWithin_le_nhds using 2
          norm_num
        have hprod := hneg_tend.mul hmul_tend
        rw [mul_zero] at hprod
        refine hprod.congr fun x ↦ ?_
        dsimp only [Function.comp_def]
        rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
        ring
      have h1 := (Real.continuous_exp.tendsto 0).comp hexp0
      rw [Real.exp_zero] at h1
      exact h1
    have hlim3 : Tendsto
        (fun x : ℝ ↦ Real.exp (x / Real.pi * Real.multipleClausen [2] (2 * Real.pi * x) +
          (Real.multipleClausen [3] (2 * Real.pi * x) - (riemannZeta 3).re) /
            (2 * Real.pi ^ 2)))
        (𝓝[<] 1) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦
          x / Real.pi * Real.multipleClausen [2] (2 * Real.pi * x) +
            (Real.multipleClausen [3] (2 * Real.pi * x) - (riemannZeta 3).re) /
              (2 * Real.pi ^ 2)) :=
        ((continuous_id.div_const Real.pi).mul
          ((Real.continuous_multipleClausen_singleton le_rfl).comp
            (continuous_const.mul continuous_id))).add
          ((((Real.continuous_multipleClausen_singleton (by decide)).comp
            (continuous_const.mul continuous_id)).sub continuous_const).div_const _)
      have h0 : Tendsto (fun x : ℝ ↦
          x / Real.pi * Real.multipleClausen [2] (2 * Real.pi * x) +
            (Real.multipleClausen [3] (2 * Real.pi * x) - (riemannZeta 3).re) /
              (2 * Real.pi ^ 2))
          (𝓝[<] 1) (𝓝 0) := by
        convert (hc.tendsto 1).mono_left nhdsWithin_le_nhds using 2
        rw [mul_one, show (2 * Real.pi : ℝ) = 2 * Real.pi + 0 by ring,
          Real.multipleClausen_two_pi_add, Real.multipleClausen_two_pi_add,
          Real.multipleClausen_even_zero (by decide), Real.multipleClausen_three_zero]
        ring
      have h1 := (Real.continuous_exp.tendsto 0).comp h0
      rw [Real.exp_zero] at h1
      exact h1
    have hprodR : Tendsto (fun x : ℝ ↦
        (2 * Real.sin (Real.pi * x) / (x - 1)) *
          Real.exp ((x ^ 2 - 1) * Real.log (2 * Real.sin (Real.pi * x))) *
          Real.exp (x / Real.pi * Real.multipleClausen [2] (2 * Real.pi * x) +
            (Real.multipleClausen [3] (2 * Real.pi * x) - (riemannZeta 3).re) /
              (2 * Real.pi ^ 2)))
        (𝓝[<] 1) (𝓝 (-2 * Real.pi)) := by
      simpa using (hlim1.mul hlim2).mul hlim3
    have hprodC : Tendsto (fun x : ℝ ↦
        (((2 * Real.sin (Real.pi * x) / (x - 1)) *
          Real.exp ((x ^ 2 - 1) * Real.log (2 * Real.sin (Real.pi * x))) *
          Real.exp (x / Real.pi * Real.multipleClausen [2] (2 * Real.pi * x) +
            (Real.multipleClausen [3] (2 * Real.pi * x) - (riemannZeta 3).re) /
              (2 * Real.pi ^ 2)) : ℝ) : ℂ))
        (𝓝[<] 1) (𝓝 (-2 * (Real.pi : ℂ))) := by
      have h := (Complex.continuous_ofReal.tendsto (-2 * Real.pi)).comp hprodR
      simpa [Function.comp_def] using h
    refine hprodC.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [kurokawaSine_three_one, sub_zero, kurokawaSine_three_eq_mul_exp_clausen hx.1 hx.2]
    have hpos : 0 < 2 * Real.sin (Real.pi * x) := mul_pos two_pos (sin_pi_mul_pos_of_mem_Ioo hx)
    have hrpow : (2 * Real.sin (Real.pi * x)) ^ (x ^ 2) =
        (2 * Real.sin (Real.pi * x)) *
          Real.exp ((x ^ 2 - 1) * Real.log (2 * Real.sin (Real.pi * x))) := by
      calc (2 * Real.sin (Real.pi * x)) ^ (x ^ 2)
          = Real.exp (Real.log (2 * Real.sin (Real.pi * x)) * x ^ 2) :=
            Real.rpow_def_of_pos hpos _
        _ = Real.exp (Real.log (2 * Real.sin (Real.pi * x)) +
              (x ^ 2 - 1) * Real.log (2 * Real.sin (Real.pi * x))) := by
            congr 1; ring
        _ = Real.exp (Real.log (2 * Real.sin (Real.pi * x))) *
              Real.exp ((x ^ 2 - 1) * Real.log (2 * Real.sin (Real.pi * x))) :=
            Real.exp_add _ _
        _ = (2 * Real.sin (Real.pi * x)) *
              Real.exp ((x ^ 2 - 1) * Real.log (2 * Real.sin (Real.pi * x))) := by
            rw [Real.exp_log hpos]
    rw [hrpow]
    push_cast
    ring
  rw [tendsto_nhds_unique hslope_lim hclausen_lim] at hd_orig
  exact hd_orig

/-- Derivative value $\mathcal{S}_3'(1) = -2\pi$. -/
theorem deriv_kurokawaSine_three_one :
    deriv (kurokawaSine 3) 1 = -2 * (Real.pi : ℂ) :=
  hasDerivAt_kurokawaSine_three_one.deriv

end Complex

namespace Real

/-! ### Holcombe's infinite product representation of $\pi$ -/

private noncomputable def holcombeComplexFactor (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) * (1 - z ^ 2 / (((n + 1 : ℕ) : ℂ) + 1) ^ 2) ^ ((n + 1 + 1) ^ 2)

private lemma holcombeComplexFactor_locally_summable :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖holcombeComplexFactor n z - 1‖ ≤ u n := by
  intro R hR
  refine ⟨fun n : ℕ ↦ 8 * R ^ 4 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2, ?_, ?_⟩
  · have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2 : Summable (fun n : ℕ ↦ 8 * R ^ 4 * (1 / ((n + 2 : ℕ) : ℝ) ^ 2)) :=
      ((summable_nat_add_iff 2).mpr h1).mul_left (8 * R ^ 4)
    refine h2.congr fun n ↦ ?_
    push_cast
    ring
  · obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * R) (4 * R ^ 4 + 1))
    rw [eventually_atTop]
    refine ⟨N, fun n hn z hz ↦ ?_⟩
    have hn_gt1 : 2 * R < ((n + 1 : ℕ) : ℝ) + 1 := by
      have h1 : max (2 * R) (4 * R ^ 4 + 1) < ((n + 1 : ℕ) : ℝ) + 1 := by
        have : (N : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : N < n + 1 + 1)
        exact lt_trans hN this
      exact lt_of_le_of_lt (le_max_left _ _) h1
    have hn_gt2 : 4 * R ^ 4 + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by
      have h1 : max (2 * R) (4 * R ^ 4 + 1) < ((n + 1 : ℕ) : ℝ) + 1 := by
        have : (N : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : N < n + 1 + 1)
        exact lt_trans hN this
      exact lt_of_le_of_lt (le_max_right _ _) h1
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hden_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    set w : ℂ := z ^ 2 / (((n + 1 : ℕ) : ℂ) + 1) ^ 2
    have hw_norm : ‖w‖ ≤ R ^ 2 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      rw [norm_div, norm_pow, norm_pow]
      have hden : ‖((n + 1 : ℕ) : ℂ) + 1‖ = ((n + 1 : ℕ) : ℝ) + 1 := by
        have : ((n + 1 : ℕ) : ℂ) + 1 = ((((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      rw [hden]
      gcongr
    have hw_half : ‖w‖ ≤ 1 / 4 := by
      refine hw_norm.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h1w_ne : 1 - w ≠ 0 := fun h ↦ by
      rw [(sub_eq_zero.mp h).symm, norm_one] at hw_half
      norm_num at hw_half
    have hfac_eq : holcombeComplexFactor n z =
        Complex.exp ((((n + 1 + 1) ^ 2 : ℕ) : ℂ) * (Complex.log (1 - w) + w)) := by
      dsimp only [holcombeComplexFactor]
      change Complex.exp (z ^ 2) * (1 - w) ^ ((n + 1 + 1) ^ 2) = _
      rw [← Complex.cpow_natCast (1 - w) ((n + 1 + 1) ^ 2),
        Complex.cpow_def_of_ne_zero h1w_ne, ← Complex.exp_add]
      congr 1
      have hden_ne : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      have hmul : (((n + 1 + 1) ^ 2 : ℕ) : ℂ) * w = z ^ 2 := by
        dsimp only [w]
        push_cast
        field_simp [hden_ne]
      rw [mul_add, hmul]
      ring
    have hlog_le : ‖Complex.log (1 - w) + w‖ ≤ ‖w‖ ^ 2 := by
      have hw_lt : ‖-w‖ < 1 := by
        rw [norm_neg]
        exact lt_of_le_of_lt hw_half (by norm_num)
      have hlog_eq : Complex.log (1 - w) + w =
          Complex.log (1 + -w) - Complex.logTaylor 2 (-w) := by
        rw [Complex.logTaylor_succ, Complex.logTaylor_succ, Complex.logTaylor_zero]
        simp [sub_eq_add_neg]
      rw [hlog_eq]
      have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      refine (Complex.norm_log_sub_logTaylor_le 1 hw_lt).trans ?_
      rw [norm_neg]
      norm_num
      calc ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2
          ≤ ‖w‖ ^ 2 * 2 / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (sq_nonneg _)) (by norm_num)
        _ = ‖w‖ ^ 2 := by ring
    have hexp_norm :
        ‖(((n + 1 + 1) ^ 2 : ℕ) : ℂ) * (Complex.log (1 - w) + w)‖ ≤
          4 * R ^ 4 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      rw [norm_mul, Complex.norm_natCast]
      have hcast : (((n + 1 + 1) ^ 2 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        push_cast; ring
      rw [hcast]
      have hpow : ‖w‖ ^ 2 ≤ (R ^ 2 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
      have hstep :
          (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * ‖w‖ ^ 2 ≤ R ^ 4 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        calc (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * ‖w‖ ^ 2
            ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (R ^ 2 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = R ^ 4 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
              field_simp [hden_pos.ne']
      refine (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans (hstep.trans ?_)
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hexp_le_one : ‖(((n + 1 + 1) ^ 2 : ℕ) : ℂ) * (Complex.log (1 - w) + w)‖ ≤ 1 := by
      refine hexp_norm.trans ?_
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
      nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ) + 1)]
    rw [hfac_eq]
    refine (Complex.norm_exp_sub_one_le hexp_le_one).trans ?_
    exact (mul_le_mul_of_nonneg_left hexp_norm (by norm_num)).trans_eq (by ring)

/-- Holcombe's infinite product representation of $\pi$:
$\pi = e^{3/2} \prod_{n \ge 2} \bigl(e(1 - 1/n^2)^{n^2}\bigr)$, indexed by $n = m + 2$
($m \in \mathbb{N}$). -/
theorem holcombe_pi_product :
    Real.pi = Real.exp (3 / 2) *
      ∏' m : ℕ, (Real.exp 1 * (1 - 1 / ((m : ℝ) + 2) ^ 2) ^ ((m + 2) ^ 2)) := by
  let T : ℂ → ℂ := fun z ↦ Complex.exp (3 * z ^ 2 / 2) * ∏' m : ℕ, holcombeComplexFactor m z
  have hT_diff : Differentiable ℂ T := by
    refine (Complex.differentiable_exp.comp
      ((differentiable_id.pow 2).const_mul (3 : ℂ) |>.div_const (2 : ℂ))).mul ?_
    refine AutomorphicForm.differentiable_tprod_of_locally_summable (fun m ↦ ?_)
      holcombeComplexFactor_locally_summable
    change Differentiable ℂ (fun z : ℂ ↦
      Complex.exp (z ^ 2) * (1 - z ^ 2 / (((m + 1 : ℕ) : ℂ) + 1) ^ 2) ^ ((m + 1 + 1) ^ 2))
    fun_prop
  have hs3_eq : ∀ z : ℂ, Complex.kurokawaSine 3 z = (1 - z ^ 2) * T z := by
    intro z
    rw [Complex.kurokawaSine_three_eq_tprod z]
    have hm_tail : Multipliable (fun m : ℕ ↦ holcombeComplexFactor m z) :=
      AutomorphicForm.multipliable_of_locally_summable holcombeComplexFactor_locally_summable z
    have hsplit : (∏' n : ℕ,
        Complex.exp (z ^ 2) * (1 - z ^ 2 / ((n : ℂ) + 1) ^ 2) ^ ((n + 1) ^ 2)) =
        (Complex.exp (z ^ 2) * (1 - z ^ 2)) * ∏' m : ℕ, holcombeComplexFactor m z := by
      have h0 :
          Complex.exp (z ^ 2) * (1 - z ^ 2 / (((0 : ℕ) : ℂ) + 1) ^ 2) ^ ((0 + 1) ^ 2) =
            Complex.exp (z ^ 2) * (1 - z ^ 2) := by
        simp
      rw [← h0]
      exact tprod_eq_zero_mul' (f := fun n : ℕ ↦
        Complex.exp (z ^ 2) * (1 - z ^ 2 / ((n : ℂ) + 1) ^ 2) ^ ((n + 1) ^ 2)) hm_tail
    rw [hsplit]
    dsimp only [T]
    have hexp_mul :
        Complex.exp (z ^ 2 / 2) * Complex.exp (z ^ 2) = Complex.exp (3 * z ^ 2 / 2) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc Complex.exp (z ^ 2 / 2) * ((Complex.exp (z ^ 2) * (1 - z ^ 2)) *
            ∏' m : ℕ, holcombeComplexFactor m z)
        = (1 - z ^ 2) * ((Complex.exp (z ^ 2 / 2) * Complex.exp (z ^ 2)) *
            ∏' m : ℕ, holcombeComplexFactor m z) := by ring
      _ = (1 - z ^ 2) * (Complex.exp (3 * z ^ 2 / 2) * ∏' m : ℕ, holcombeComplexFactor m z) := by
            rw [hexp_mul]
  have hd_prod : HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) * T z) (-2 * T 1) 1 := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - z ^ 2) (-2) 1 := by
      refine ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_pow 2 (1 : ℂ))).congr_deriv ?_
      ring
    have hd2 : HasDerivAt T (deriv T 1) 1 := (hT_diff 1).hasDerivAt
    refine (hd1.mul hd2).congr_deriv ?_
    ring
  have hd_s3 : HasDerivAt (Complex.kurokawaSine 3) (-2 * T 1) 1 := by
    have heq : Complex.kurokawaSine 3 = fun z : ℂ ↦ (1 - z ^ 2) * T z := funext hs3_eq
    rw [heq]
    exact hd_prod
  have hT1 : T 1 = (Real.pi : ℂ) := by
    have heq := hd_s3.unique Complex.hasDerivAt_kurokawaSine_three_one
    exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) heq
  let fR : ℕ → ℝ := fun m ↦ Real.exp 1 * (1 - 1 / ((m : ℝ) + 2) ^ 2) ^ ((m + 2) ^ 2)
  have hterm :
      (fun m : ℕ ↦ holcombeComplexFactor m 1) = fun m : ℕ ↦ ((fR m : ℝ) : ℂ) := by
    ext m
    dsimp only [holcombeComplexFactor, fR]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
    push_cast
    ring_nf
  have hmC : Multipliable (fun m : ℕ ↦ ((fR m : ℝ) : ℂ)) := by
    simpa [hterm] using
      AutomorphicForm.multipliable_of_locally_summable holcombeComplexFactor_locally_summable 1
  have hT1_real : T 1 = ((Real.exp (3 / 2) * ∏' m : ℕ, fR m : ℝ) : ℂ) := by
    dsimp only [T]
    rw [hterm, (Complex.tprod_ofReal_iff hmC).2, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hT1_real] at hT1
  exact (Complex.ofReal_inj.mp hT1).symm

end Real
