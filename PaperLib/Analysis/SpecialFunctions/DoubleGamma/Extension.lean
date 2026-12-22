module

public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Barnes/Zamolodchikov Double Gamma Function: Continuation, Duality, and Double Sine

This module builds the shift recurrence, global meromorphic continuation, `b ↔ b⁻¹` duality,
double sine function `S_b(z)`, and irrational-lattice monotone dense-extension lemmas on top of
`PaperLib.Analysis.SpecialFunctions.DoubleGamma.Basic`.

## Main declarations

* `Real.doubleGammaLog_sub_add`, `Complex.doubleGammaLog_sub_add`,
  `Complex.exp_doubleGammaLog_eq_mul_shift`: real and complex logarithmic shift equations via
  Binet's first formula (`PaperLib.Analysis.SpecialFunctions.StirlingBinet`), Frullani's
  integral, and analytic continuation on `{z : ℂ | 0 < z.re}`.
* `Complex.doubleGammaShiftFactor`, `Complex.doubleGamma`, `Real.doubleGamma`: global double gamma
  function `Γ_b(z)`, shift recurrences (`doubleGamma_eq_mul_shift`,
  `doubleGamma_eq_mul_shift_inv`), duality (`doubleGamma_inv`), nonvanishing outside the pole
  lattice, special values (`doubleGamma_half_Q`, `doubleGamma_b_inv_eq`), and pole-removal residue
  at `z = 0` (`tendsto_mul_doubleGamma_zero`).
* `Complex.doubleSine`: Zamolodchikov double sine `S_b(z) = Γ_b(z) / Γ_b(Q - z)`, duality,
  reflection `S_b(z) * S_b(Q - z) = 1`, and concrete witnesses (`Γ₁(1) = 1`, `S₁(1) = 1`,
  `Γ₁(2) = √(2π) ≠ 1`).
* `dense_add_nat_smul_sub_nat_smul_of_irrational`, `dense_inter_Iio_of_dense`,
  `eqOn_Iio_of_monotoneOn_of_continuousOn_of_dense`: irrational-lattice density on `ℝ` and
  `(-∞, M)`, and uniqueness of monotone extensions from dense subsets.

## References

* Morris Ang, Nina Holden, Xin Sun, *Integrability of SLE via conformal welding of random
  surfaces*, arXiv:2104.09477 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped Topology

/-! ### Shift recurrence and global meromorphic continuation -/

namespace Real

private theorem integrableOn_frullani_exp_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ (exp (-a * u) - exp (-b * u)) / u) (Ioi 0) := by
  have hmeas : Measurable (fun u : ℝ ↦ (exp (-a * u) - exp (-b * u)) / u) := by fun_prop
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (lt_min ha hb)) 0).const_mul
    |b - a|).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hderiv : ∀ s ∈ uIcc (min a b) (max a b),
      HasDerivAt (fun r : ℝ ↦ exp (-r * u)) (-u * exp (-s * u)) s := fun s _ ↦ by
    simpa [mul_comm] using ((hasDerivAt_id s).neg.mul_const u).exp
  have hmean : ∀ s ∈ uIcc (min a b) (max a b), ‖-u * exp (-s * u)‖ ≤
      u * exp (-(min a b) * u) := fun s hs ↦ by
    rw [uIcc_of_le min_le_max] at hs
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hu, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [hs.1])) hu.le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hmean (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  have hmin_max : ‖exp (-(max a b) * u) - exp (-(min a b) * u)‖ =
      ‖exp (-a * u) - exp (-b * u)‖ := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, min_eq_left hab, norm_sub_rev]
    · rw [max_eq_left hab, min_eq_right hab]
  have hdist : ‖max a b - min a b‖ = |b - a| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr min_le_max)]
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, min_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    · rw [max_eq_left hab, min_eq_right hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  rw [hmin_max, hdist] at hmv
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu, div_le_iff₀ hu]
  rw [Real.norm_eq_abs] at hmv
  exact hmv.trans_eq (by ring)

private theorem integral_frullani_exp_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), (exp (-a * u) - exp (-b * u)) / u = log (b / a) := by
  have hf : LocallyIntegrableOn (fun x : ℝ ↦ exp (-x)) (Ioi 0) :=
    (by fun_prop : Continuous fun x : ℝ ↦ exp (-x)).locallyIntegrable.locallyIntegrableOn _
  have hL : Tendsto (fun x : ℝ ↦ exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ exp (-x)) (𝓝 0) (𝓝 (exp (-0))) :=
      (by fun_prop : Continuous fun x : ℝ ↦ exp (-x)).continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hint : IntegrableOn (fun x : ℝ ↦ x⁻¹ • (exp (-(a * x)) - exp (-(b * x)))) (Ioi 0) :=
    (integrableOn_frullani_exp_pair ha hb).congr_fun
      (fun u _ ↦ by simp only [smul_eq_mul, div_eq_inv_mul, neg_mul]) measurableSet_Ioi
  have hfr := Frullani.integral_Ioi_eq hf ha hb hL tendsto_exp_neg_atTop_nhds_zero hint
  simp only [sub_zero, smul_eq_mul, mul_one] at hfr
  rw [← hfr]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [div_eq_inv_mul, neg_mul]

private theorem integrableOn_ibp_tail {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun u : ℝ ↦ w * exp (-w * u) / u - (1 - exp (-w * u)) / u ^ 2) (Ioi 0) := by
  let f : ℝ → ℝ := fun u ↦ w * exp (-w * u) / u - (1 - exp (-w * u)) / u ^ 2
  have hmeas : Measurable f := by fun_prop
  have hdom : IntegrableOn (fun u : ℝ ↦ if u ≤ 1 then w ^ 2 else w * exp (-w * u) + u ^ (-2 : ℝ))
      (Ioi 0) := by
    rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
    have hIoc : IntegrableOn (fun _ : ℝ ↦ w ^ 2) (Ioc 0 1) := by simp [Real.volume_Ioc]
    have he : IntegrableOn (fun u : ℝ ↦ w * exp (-w * u)) (Ioi 1) :=
      IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 1).const_mul w)
        (fun u _ ↦ by simp [neg_mul]) measurableSet_Ioi
    have hr := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    exact ⟨hIoc.congr_fun (fun u hu ↦ by simp [hu.2]) measurableSet_Ioc,
      (he.add hr).congr_fun (fun u hu ↦ by simp [not_le.mpr hu]) measurableSet_Ioi⟩
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  by_cases hu1 : u ≤ 1
  · simp only [hu1, ↓reduceIte]
    have hwu : 0 ≤ w * u := mul_nonneg hw.le hu.le
    have hexp_ge1 : 1 - w * u ≤ exp (-w * u) := by linarith [add_one_le_exp (-w * u)]
    have hexp_ge2 : 1 + w * u ≤ exp (w * u) := by linarith [add_one_le_exp (w * u)]
    have hprod_le : (1 + w * u) * exp (-w * u) ≤ 1 := by
      rw [show (-w * u : ℝ) = -(w * u) by ring, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      exact hexp_ge2
    have hlow : 1 - (1 + w * u) * exp (-w * u) ≤ w ^ 2 * u ^ 2 := by
      have h1 : 1 - exp (-w * u) ≤ w * u := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hwu
      linarith [show w * u * (w * u) = w ^ 2 * u ^ 2 by ring]
    have hid : f u = ((w * u + 1) * exp (-w * u) - 1) / u ^ 2 := by
      dsimp only [f]; field_simp [hu.ne']; ring
    change ‖f u‖ ≤ w ^ 2
    rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hu),
      div_le_iff₀ (sq_pos_of_pos hu),
      abs_of_nonpos (by linarith : (w * u + 1) * exp (-w * u) - 1 ≤ 0)]
    linarith
  · simp only [hu1, ↓reduceIte]
    have hu_gt : 1 < u := not_le.mp hu1
    have h1 : ‖w * exp (-w * u) / u‖ ≤ w * exp (-w * u) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_self (by positivity) hu_gt.le
    have h2 : ‖(1 - exp (-w * u)) / u ^ 2‖ ≤ u ^ (-2 : ℝ) := by
      have hnn : 0 ≤ 1 - exp (-w * u) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (sq_nonneg u)),
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hu.le, rpow_natCast,
        div_eq_mul_inv, inv_eq_one_div]
      exact mul_le_of_le_one_left (by positivity) (by linarith [exp_pos (-w * u)])
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private theorem integral_ibp_tail {w : ℝ} (hw : 0 < w) :
    ∫ u in Ioi (0 : ℝ), (w * exp (-w * u) / u - (1 - exp (-w * u)) / u ^ 2) = -w := by
  let H : ℝ → ℝ := fun u ↦ (1 - exp (-w * u)) / u
  let f : ℝ → ℝ := fun u ↦ w * exp (-w * u) / u - (1 - exp (-w * u)) / u ^ 2
  have hderiv (u : ℝ) (hu : 0 < u) : HasDerivAt H (f u) u := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 - exp (-w * s)) (w * exp (-w * u)) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ exp (-w * s)) (exp (-w * u) * (-w)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-w)).exp
      exact (h1.const_sub 1).congr_deriv (by ring)
    refine (hnum.div (hasDerivAt_id u) hu.ne').congr_deriv ?_
    dsimp only [f, id]; field_simp [hu.ne']
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 w) := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 - exp (-w * s)) w 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ exp (-w * s)) (-w) 0 := by
        simpa [mul_zero, exp_zero] using ((hasDerivAt_id (0 : ℝ)).const_mul (-w)).exp
      exact (h1.const_sub 1).congr_deriv (by ring)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hnum
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun u (hu : 0 < u) ↦
      Set.mem_compl_singleton_iff.mpr hu.ne'
    refine (hslope.mono_left (nhdsWithin_mono 0 hsub)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp only [slope_def_field, H, mul_zero, exp_zero, sub_self, sub_zero]
  have hH_top : Tendsto H atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun u : ℝ ↦ 1 / u) atTop (𝓝 0))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))) hu.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact div_le_div_of_nonneg_right (by linarith [exp_pos (-w * u)]) hu.le
  have hint := integrableOn_ibp_tail hw
  have h_eps (ε : ℝ) (hε : 0 < ε) : ∫ u in Ioi ε, f u = -H ε := by
    have h_int_lim := intervalIntegral_tendsto_integral_Ioi ε
      (hint.mono_set (Ioi_subset_Ioi hε.le)) tendsto_id
    have h_ftc : (fun R : ℝ ↦ ∫ u in ε..R, f u) =ᶠ[atTop] fun R : ℝ ↦ H R - H ε := by
      filter_upwards [eventually_ge_atTop ε] with R hR
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ by rw [uIcc_of_le hR] at hu; exact hderiv u (lt_of_lt_of_le hε hu.1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          (hint.mono_set fun u hu ↦ lt_trans hε hu.1))
    have h_sub_lim : Tendsto (fun R : ℝ ↦ H R - H ε) atTop (𝓝 (-H ε)) := by
      simpa [zero_sub] using hH_top.sub tendsto_const_nhds
    exact tendsto_nhds_unique h_int_lim (h_sub_lim.congr' h_ftc.symm)
  have h_prim := hint.continuousWithinAt_Ici_primitive_Ioi.mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact tendsto_nhds_unique h_prim (hH_zero.neg.congr'
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using (h_eps ε hε).symm))

/-- **Real Zamolodchikov shift equation** for `0 < b` and `0 < x`:
`doubleGammaLog b x - doubleGammaLog b (x + b) = log (Gamma (b * x)) - log (2 * π) / 2 +
(-b * x + 1 / 2) * log b`. -/
theorem doubleGammaLog_sub_add {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    doubleGammaLog b x - doubleGammaLog b (x + b) =
      log (Gamma (b * x)) - log (2 * Real.pi) / 2 + (-b * x + 1 / 2) * log b := by
  have hxb : 0 < x + b := by positivity
  set w : ℝ := b * x
  have hw : 0 < w := mul_pos hb hx
  simp only [doubleGammaLog_def, hb, hx, hxb, and_self, ↓reduceIte]
  rw [← integral_sub (integrableOn_doubleGammaIntegrand hb hx)
    (integrableOn_doubleGammaIntegrand hb hxb)]
  have hdiff_eq (t : ℝ) (ht : 0 < t) :
      doubleGammaIntegrand b x t - doubleGammaIntegrand b (x + b) t =
        t⁻¹ * (exp (-x * t) / (1 - exp (-b⁻¹ * t)) - (1 / 2 - b * x) * exp (-t) - b / t) := by
    have h1mb : 1 - exp (-b * t) ≠ 0 :=
      (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))).ne'
    have hexp_fac : exp (-x * t) - exp (-(x + b) * t) = exp (-x * t) * (1 - exp (-b * t)) := by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
    have hq_sq : (doubleGammaQ b / 2 - x) ^ 2 / 2 - (doubleGammaQ b / 2 - (x + b)) ^ 2 / 2 =
        1 / 2 - b * x := by
      rw [doubleGammaQ_def]; field_simp [hb.ne']; ring
    simp only [doubleGammaIntegrand_def]
    calc _ = t⁻¹ * ((exp (-x * t) - exp (-(x + b) * t)) /
          ((1 - exp (-b * t)) * (1 - exp (-b⁻¹ * t))) -
          ((doubleGammaQ b / 2 - x) ^ 2 / 2 - (doubleGammaQ b / 2 - (x + b)) ^ 2 / 2) *
            exp (-t) - b / t) := by ring
      _ = _ := by rw [hexp_fac, hq_sq, mul_comm (exp (-x * t)), mul_div_mul_left _ _ h1mb]
  let g : ℝ → ℝ := fun t ↦
    t⁻¹ * (exp (-x * t) / (1 - exp (-b⁻¹ * t)) - (1 / 2 - b * x) * exp (-t) - b / t)
  have hsub_var : ∫ t in Ioi (0 : ℝ),
      (doubleGammaIntegrand b x t - doubleGammaIntegrand b (x + b) t) =
      ∫ u in Ioi (0 : ℝ), u⁻¹ * (exp (-w * u) / (1 - exp (-u)) -
        (1 / 2 - w) * exp (-b * u) - 1 / u) := by
    have hsub0 := integral_comp_mul_left_Ioi' g 0 hb
    rw [mul_zero, smul_eq_mul] at hsub0
    rw [setIntegral_congr_fun measurableSet_Ioi hdiff_eq, ← hsub0, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [g, w]
    rw [show -x * (b * u) = -(b * x) * u by ring, show -b⁻¹ * (b * u) = -u by field_simp [hb.ne'],
      show b / (b * u) = 1 / u by field_simp [hb.ne']]
    field_simp [hb.ne', hu.ne']
  let P₁ : ℝ → ℝ := fun u ↦ binetKernel u * exp (-w * u)
  let P₂ : ℝ → ℝ := fun u ↦ (1 / 2 - w) * ((exp (-w * u) - exp (-b * u)) / u)
  let P₃ : ℝ → ℝ := fun u ↦ w * exp (-w * u) / u - (1 - exp (-w * u)) / u ^ 2
  have hsplit_u (u : ℝ) (hu : 0 < u) :
      u⁻¹ * (exp (-w * u) / (1 - exp (-u)) - (1 / 2 - w) * exp (-b * u) - 1 / u) =
        (P₁ u + P₂ u) + P₃ u := by
    dsimp only [P₁, P₂, P₃]; rw [binetKernel_def]
    have h1me : 1 - exp (-u) ≠ 0 := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).ne'
    have he1 : exp u - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr hu)).ne'
    have hrec : 1 / (1 - exp (-u)) = 1 + 1 / (exp u - 1) := by
      rw [exp_neg] at h1me ⊢; field_simp [h1me, he1, (exp_pos u).ne']; ring
    rw [show exp (-w * u) / (1 - exp (-u)) = exp (-w * u) * (1 / (1 - exp (-u))) by ring, hrec]
    field_simp [hu.ne']; ring
  have hi1 := integrableOn_binetKernel_mul_exp hw
  have hi2 := (integrableOn_frullani_exp_pair hw hb).const_mul (1 / 2 - w)
  have hi3 := integrableOn_ibp_tail hw
  rw [hsub_var, setIntegral_congr_fun measurableSet_Ioi hsplit_u,
    show (fun u : ℝ ↦ (P₁ u + P₂ u) + P₃ u) = fun u ↦ (P₁ + P₂) u + P₃ u from rfl,
    integral_add (hi1.add hi2) hi3,
    show (fun u : ℝ ↦ (P₁ + P₂) u) = fun u ↦ P₁ u + P₂ u from rfl,
    integral_add hi1 hi2]
  have hint1 : ∫ u in Ioi (0 : ℝ), P₁ u = binetMu w := (binetMu_def w).symm
  have hint2 : ∫ u in Ioi (0 : ℝ), P₂ u = (1 / 2 - w) * (log b - log w) := by
    dsimp only [P₂]
    rw [integral_const_mul, integral_frullani_exp_pair hw hb, log_div hb.ne' hw.ne']
  have hint3 : ∫ u in Ioi (0 : ℝ), P₃ u = -w := integral_ibp_tail hw
  rw [hint1, hint2, hint3]
  have hbin := log_Gamma_eq_binetMu hw
  dsimp only [w] at hbin ⊢; linarith

end Real

namespace Complex

/-- Shift factor `S_b(z) = (2 * π) ^ (-1 / 2) * Γ(b * z) * b ^ (-b * z + 1 / 2)` for the
Zamolodchikov double gamma shift recurrence `Γ_b(z) = Γ_b(z + b) * S_b(z)`. -/
noncomputable def doubleGammaShiftFactor (b : ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma ((b : ℂ) * z) *
    (b : ℂ) ^ (-(b : ℂ) * z + 1 / 2)

/-- Definitional unfolding of `Complex.doubleGammaShiftFactor`. -/
theorem doubleGammaShiftFactor_def (b : ℝ) (z : ℂ) :
    doubleGammaShiftFactor b z =
      (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma ((b : ℂ) * z) *
        (b : ℂ) ^ (-(b : ℂ) * z + 1 / 2) := by
  rfl

@[simp, grind =]
theorem doubleGammaShiftFactor_one (z : ℂ) :
    doubleGammaShiftFactor 1 z = (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma z := by
  simp [doubleGammaShiftFactor_def]

/-- Coercion compatibility for `doubleGammaShiftFactor` at real arguments. -/
theorem doubleGammaShiftFactor_ofReal {b x : ℝ} (hb : 0 < b) :
    doubleGammaShiftFactor b (x : ℂ) =
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (b * x) *
        b ^ (-b * x + 1 / 2) : ℝ) : ℂ) := by
  rw [doubleGammaShiftFactor_def]
  have h1 : (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) =
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi) (-(1 / 2 : ℝ))).symm
  have h2 : Complex.Gamma ((b : ℂ) * (x : ℂ)) = (Real.Gamma (b * x) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.Gamma_ofReal]
  have h3 : (b : ℂ) ^ (-(b : ℂ) * (x : ℂ) + 1 / 2) = ((b ^ (-b * x + 1 / 2) : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_cpow hb.le (-b * x + 1 / 2)).symm
  rw [h1, h2, h3]; push_cast; rfl

/-- Nonvanishing of `Complex.doubleGammaShiftFactor b z` for `0 < b` when `b * z ∉ -ℕ`. -/
theorem doubleGammaShiftFactor_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : ∀ n : ℕ, z ≠ -(n : ℂ) * (b⁻¹ : ℂ)) :
    doubleGammaShiftFactor b z ≠ 0 := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hbz : ∀ n : ℕ, (b : ℂ) * z ≠ -(n : ℂ) := fun n hn ↦ by
    apply hz n
    have h' := congrArg (fun w ↦ (b : ℂ)⁻¹ * w) hn
    rw [← mul_assoc, inv_mul_cancel₀ hbC, one_mul, mul_neg] at h'
    rw [h']; ring
  rw [doubleGammaShiftFactor_def]
  exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
    (Complex.Gamma_ne_zero hbz)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hbC))

/-- Algebraic commutation of the `b` and `b⁻¹` shift factors for every `w : ℂ`:
`S_b(w) * S_{b⁻¹}(w + b) = S_{b⁻¹}(w) * S_b(w + b⁻¹)`. -/
theorem doubleGammaShiftFactor_comm {b : ℝ} (hb : 0 < b) (w : ℂ) :
    doubleGammaShiftFactor b w * doubleGammaShiftFactor b⁻¹ (w + b) =
      doubleGammaShiftFactor b⁻¹ w * doubleGammaShiftFactor b (w + b⁻¹) := by
  by_cases hw : w = 0
  · subst hw; simp [doubleGammaShiftFactor_def]
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hbiC : (b : ℂ)⁻¹ ≠ 0 := inv_ne_zero hbC
  have hG1 : Complex.Gamma ((b : ℂ)⁻¹ * (w + (b : ℂ))) =
      (b : ℂ)⁻¹ * w * Complex.Gamma ((b : ℂ)⁻¹ * w) := by
    rw [show (b : ℂ)⁻¹ * (w + (b : ℂ)) = (b : ℂ)⁻¹ * w + 1 by field_simp [hbC],
      Complex.Gamma_add_one _ (mul_ne_zero hbiC hw)]
  have hG2 : Complex.Gamma ((b : ℂ) * (w + (b : ℂ)⁻¹)) =
      (b : ℂ) * w * Complex.Gamma ((b : ℂ) * w) := by
    rw [show (b : ℂ) * (w + (b : ℂ)⁻¹) = (b : ℂ) * w + 1 by field_simp [hbC],
      Complex.Gamma_add_one _ (mul_ne_zero hbC hw)]
  have hlog_b : (b : ℂ) = Complex.exp (Real.log b : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hb]
  have hlog_bi : (b : ℂ)⁻¹ = Complex.exp (-(Real.log b : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hb,
      Complex.ofReal_inv]
  have hpow_b (s : ℂ) : (b : ℂ) ^ s = Complex.exp ((Real.log b : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero hbC, ← Complex.ofReal_log hb.le]
  have hpow_bi (s : ℂ) : (b : ℂ)⁻¹ ^ s = Complex.exp (-(Real.log b : ℂ) * s) := by
    have hbi_ne : ((b⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hb).ne'
    rw [← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero hbi_ne,
      ← Complex.ofReal_log (inv_pos.mpr hb).le, Real.log_inv, Complex.ofReal_neg, neg_mul]
  have hpow_eq : (b : ℂ)⁻¹ * (b : ℂ) ^ (-(b : ℂ) * w + 1 / 2) *
      (b : ℂ)⁻¹ ^ (-(b : ℂ)⁻¹ * (w + (b : ℂ)) + 1 / 2) =
      (b : ℂ) * (b : ℂ)⁻¹ ^ (-(b : ℂ)⁻¹ * w + 1 / 2) *
        (b : ℂ) ^ (-(b : ℂ) * (w + (b : ℂ)⁻¹) + 1 / 2) := by
    rw [hpow_b, hpow_bi, hpow_bi, hpow_b]
    conv_lhs => arg 1; arg 1; rw [hlog_bi]
    conv_rhs => arg 1; arg 1; rw [hlog_b]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; field_simp [hbC]; ring
  simp only [doubleGammaShiftFactor_def, Complex.ofReal_inv]
  rw [hG1, hG2]
  calc _ = (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.Gamma ((b : ℂ) * w) * Complex.Gamma ((b : ℂ)⁻¹ * w) * w *
        ((b : ℂ)⁻¹ * (b : ℂ) ^ (-(b : ℂ) * w + 1 / 2) *
          (b : ℂ)⁻¹ ^ (-(b : ℂ)⁻¹ * (w + (b : ℂ)) + 1 / 2)) := by ring
    _ = _ := by rw [hpow_eq]; ring

/-- **Complex Zamolodchikov logarithmic shift equation** on the open right half-plane
`{z : ℂ | 0 < z.re}` for `0 < b`. -/
theorem doubleGammaLog_sub_add {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    doubleGammaLog b z - doubleGammaLog b (z + b) =
      TauCeti.logGamma ((b : ℂ) * z) - (Real.log (2 * Real.pi) / 2 : ℂ) +
        (-(b : ℂ) * z + 1 / 2) * (Real.log b : ℂ) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let lhs : ℂ → ℂ := fun w ↦ doubleGammaLog b w - doubleGammaLog b (w + b)
  let rhs : ℂ → ℂ := fun w ↦
    TauCeti.logGamma ((b : ℂ) * w) - (Real.log (2 * Real.pi) / 2 : ℂ) +
      (-(b : ℂ) * w + 1 / 2) * (Real.log b : ℂ)
  have h_shift_in : ∀ w ∈ U, w + (b : ℂ) ∈ U := fun w hw ↦ by
    change 0 < (w + (b : ℂ)).re; rw [add_re, Complex.ofReal_re]; linarith [show 0 < w.re from hw]
  have hlhs_an : AnalyticOnNhd ℂ lhs U :=
    (analyticOnNhd_doubleGammaLog hb).sub
      ((analyticOnNhd_doubleGammaLog hb).comp (analyticOnNhd_id.add analyticOnNhd_const) h_shift_in)
  have hrhs_an : AnalyticOnNhd ℂ rhs U := by
    have hmul_slit : ∀ w ∈ U, (b : ℂ) * w ∈ slitPlane := fun w hw ↦ by
      rw [Complex.mem_slitPlane_iff]; left
      rw [mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact mul_pos hb hw
    have hlg :=
      TauCeti.analyticOnNhd_logGamma.comp (analyticOnNhd_const.mul analyticOnNhd_id) hmul_slit
    exact (hlg.sub analyticOnNhd_const).add
      (((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const).mul analyticOnNhd_const)
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), lhs w = rhs w := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let x : ℝ := 1 + 1 / ((n : ℝ) + 1)
    have hx_pos : 0 < x := by positivity
    have hx_ne : (x : ℂ) ≠ 1 := fun h ↦ by
      have := Complex.ofReal_injective h
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hx_ball : (x : ℂ) ∈ Metric.ball (1 : ℂ) ε := by
      rw [Metric.mem_ball, dist_eq_norm,
        show (x : ℂ) - 1 = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) by dsimp only [x]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hn
    refine ⟨(x : ℂ), hsub ⟨hx_ball, hx_ne⟩, ?_⟩
    dsimp only [lhs, rhs]
    rw [show (x : ℂ) + (b : ℂ) = ((x + b : ℝ) : ℂ) by push_cast; rfl,
      doubleGammaLog_ofReal, doubleGammaLog_ofReal, ← Complex.ofReal_sub,
      Real.doubleGammaLog_sub_add hb hx_pos, ← Complex.ofReal_mul,
      TauCeti.logGamma_ofReal (mul_pos hb hx_pos)]
    push_cast; ring
  have h1 : (1 : ℂ) ∈ U := by change (0 : ℝ) < (1 : ℂ).re; norm_num
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected h1 hfreq hz

/-- Exponential form of `doubleGammaLog_sub_add` on `{z : ℂ | 0 < z.re}`. -/
theorem exp_doubleGammaLog_eq_mul_shift {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    Complex.exp (doubleGammaLog b z) =
      Complex.exp (doubleGammaLog b (z + b)) * doubleGammaShiftFactor b z := by
  have hlog : doubleGammaLog b z = doubleGammaLog b (z + b) +
      (TauCeti.logGamma ((b : ℂ) * z) - (Real.log (2 * Real.pi) / 2 : ℂ) +
        (-(b : ℂ) * z + 1 / 2) * (Real.log b : ℂ)) := by
    linear_combination doubleGammaLog_sub_add hb hz
  have hbz_slit : (b : ℂ) * z ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    rw [mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact mul_pos hb hz
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hexp1 : Complex.exp (-(Real.log (2 * Real.pi) / 2 : ℂ)) =
      (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hpiC,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity)]
    congr 1; ring
  have hexp2 : Complex.exp ((-(b : ℂ) * z + 1 / 2) * (Real.log b : ℂ)) =
      (b : ℂ) ^ (-(b : ℂ) * z + 1 / 2) := by
    rw [Complex.cpow_def_of_ne_zero hbC, ← Complex.ofReal_log hb.le]; congr 1; ring
  rw [hlog, Complex.exp_add, Complex.exp_add, Complex.exp_sub, TauCeti.exp_logGamma hbz_slit,
    div_eq_mul_inv, ← Complex.exp_neg, hexp1, hexp2, doubleGammaShiftFactor_def]
  ring

private theorem shiftCount_re_pos {b : ℝ} (hb : 0 < b) (z : ℂ) :
    0 < (z + ((if 0 < z.re then 0 else Nat.floor (-z.re / b) + 1 : ℕ) : ℂ) * (b : ℂ)).re := by
  by_cases hz : 0 < z.re
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hre : (z + ((Nat.floor (-z.re / b) + 1 : ℕ) : ℂ) * (b : ℂ)).re =
        z.re + ((Nat.floor (-z.re / b) : ℝ) + 1) * b := by simp
    have hmul := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (-z.re / b))
    linarith

/-- Global meromorphic Barnes/Zamolodchikov double gamma function `Γ_b(z)` for `b > 0`
(totalized to `0` for `b ≤ 0`). -/
noncomputable def doubleGamma (b : ℝ) (z : ℂ) : ℂ :=
  if 0 < b then
    let n : ℕ := if 0 < z.re then 0 else Nat.floor (-z.re / b) + 1
    Complex.exp (doubleGammaLog b (z + (n : ℂ) * (b : ℂ))) *
      ∏ k ∈ Finset.range n, doubleGammaShiftFactor b (z + (k : ℂ) * (b : ℂ))
  else 0

/-- Definitional unfolding of `Complex.doubleGamma`. -/
theorem doubleGamma_def (b : ℝ) (z : ℂ) :
    doubleGamma b z =
      if 0 < b then
        let n : ℕ := if 0 < z.re then 0 else Nat.floor (-z.re / b) + 1
        Complex.exp (doubleGammaLog b (z + (n : ℂ) * (b : ℂ))) *
          ∏ k ∈ Finset.range n, doubleGammaShiftFactor b (z + (k : ℂ) * (b : ℂ))
      else 0 := by
  rfl

private theorem doubleGamma_shift_add {b : ℝ} (hb : 0 < b) (z : ℂ) (m d : ℕ)
    (hm : 0 < (z + (m : ℂ) * (b : ℂ)).re) :
    Complex.exp (doubleGammaLog b (z + ((m + d : ℕ) : ℂ) * (b : ℂ))) *
        ∏ k ∈ Finset.range (m + d), doubleGammaShiftFactor b (z + (k : ℂ) * (b : ℂ)) =
      Complex.exp (doubleGammaLog b (z + (m : ℂ) * (b : ℂ))) *
        ∏ k ∈ Finset.range m, doubleGammaShiftFactor b (z + (k : ℂ) * (b : ℂ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmd : 0 < (z + ((m + d : ℕ) : ℂ) * (b : ℂ)).re := by
      have hm' : 0 < z.re + (m : ℝ) * b := by simpa using hm
      have hre : (z + ((m + d : ℕ) : ℂ) * (b : ℂ)).re = z.re + ((m : ℝ) + d) * b := by simp
      rw [hre]; nlinarith
    have heq : z + ((m + d + 1 : ℕ) : ℂ) * (b : ℂ) =
        (z + ((m + d : ℕ) : ℂ) * (b : ℂ)) + (b : ℂ) := by push_cast; ring
    rw [← add_assoc, heq, Finset.prod_range_succ,
      show Complex.exp (doubleGammaLog b ((z + ((m + d : ℕ) : ℂ) * (b : ℂ)) + (b : ℂ))) *
          ((∏ k ∈ Finset.range (m + d), doubleGammaShiftFactor b (z + (k : ℂ) * (b : ℂ))) *
            doubleGammaShiftFactor b (z + ((m + d : ℕ) : ℂ) * (b : ℂ))) =
        (Complex.exp (doubleGammaLog b ((z + ((m + d : ℕ) : ℂ) * (b : ℂ)) + (b : ℂ))) *
            doubleGammaShiftFactor b (z + ((m + d : ℕ) : ℂ) * (b : ℂ))) *
          ∏ k ∈ Finset.range (m + d), doubleGammaShiftFactor b (z + (k : ℂ) * (b : ℂ)) by ring,
      ← exp_doubleGammaLog_eq_mul_shift hb hmd, ih]

/-- Shift-count independence: any `m : ℕ` with `0 < (z + m * b).re` computes `doubleGamma b z`. -/
theorem doubleGamma_eq_of_re_pos {b : ℝ} (hb : 0 < b) (z : ℂ) {m : ℕ}
    (hm : 0 < (z + (m : ℂ) * (b : ℂ)).re) :
    doubleGamma b z =
      Complex.exp (doubleGammaLog b (z + (m : ℂ) * (b : ℂ))) *
        ∏ k ∈ Finset.range m, doubleGammaShiftFactor b (z + (k : ℂ) * (b : ℂ)) := by
  simp only [doubleGamma_def, hb, ↓reduceIte]
  set n : ℕ := if 0 < z.re then 0 else Nat.floor (-z.re / b) + 1
  have hn := shiftCount_re_pos hb z
  rcases le_total n m with hnm | hmn
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnm
    rw [hd]; exact (doubleGamma_shift_add hb z n d hn).symm
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
    rw [hd]; exact doubleGamma_shift_add hb z m d hm

/-- On the open right half-plane `0 < z.re`, `doubleGamma b z = exp (doubleGammaLog b z)`. -/
theorem doubleGamma_eq_exp_doubleGammaLog {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    doubleGamma b z = Complex.exp (doubleGammaLog b z) := by
  simpa using doubleGamma_eq_of_re_pos hb z (m := 0) (by simpa using hz)

/-- Primary shift recurrence `Γ_b(z) = Γ_b(z + b) * S_b(z)` for all `0 < b` and all `z : ℂ`. -/
theorem doubleGamma_eq_mul_shift {b : ℝ} (hb : 0 < b) (z : ℂ) :
    doubleGamma b z = doubleGamma b (z + b) * doubleGammaShiftFactor b z := by
  set n : ℕ := if 0 < (z + b).re then 0 else Nat.floor (-(z + b).re / b) + 1
  have hn := shiftCount_re_pos hb (z + b)
  have heq : z + ((n + 1 : ℕ) : ℂ) * (b : ℂ) = (z + b) + (n : ℂ) * (b : ℂ) := by push_cast; ring
  have hn1 : 0 < (z + ((n + 1 : ℕ) : ℂ) * (b : ℂ)).re := by rwa [heq]
  rw [doubleGamma_eq_of_re_pos hb z (m := n + 1) hn1, doubleGamma_eq_of_re_pos hb (z + b) hn,
    heq, Finset.prod_range_succ']
  have hprod : ∏ k ∈ Finset.range n, doubleGammaShiftFactor b (z + ((k + 1 : ℕ) : ℂ) * (b : ℂ)) =
      ∏ k ∈ Finset.range n, doubleGammaShiftFactor b ((z + b) + (k : ℂ) * (b : ℂ)) :=
    Finset.prod_congr rfl fun k _ ↦ by congr 1; push_cast; ring
  rw [hprod, Nat.cast_zero, zero_mul, add_zero]; ring

private theorem prod_shiftFactor_grid {b : ℝ} (hb : 0 < b) (z : ℂ) (m n : ℕ) :
    (∏ j ∈ Finset.range n,
          doubleGammaShiftFactor b⁻¹ (z + (m : ℂ) * (b : ℂ) + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ))) *
        (∏ k ∈ Finset.range m, doubleGammaShiftFactor b (z + (k : ℂ) * (b : ℂ))) =
      (∏ k ∈ Finset.range m,
          doubleGammaShiftFactor b (z + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (k : ℂ) * (b : ℂ))) *
        (∏ j ∈ Finset.range n, doubleGammaShiftFactor b⁻¹ (z + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ))) := by
  have hrow (w : ℂ) :
      (∏ j ∈ Finset.range n, doubleGammaShiftFactor b⁻¹ ((w + b) + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ))) *
          doubleGammaShiftFactor b w =
        doubleGammaShiftFactor b (w + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) *
          ∏ j ∈ Finset.range n, doubleGammaShiftFactor b⁻¹ (w + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ)) := by
    induction n generalizing w with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hsplit : (w + b) + (k : ℂ) * ((b⁻¹ : ℝ) : ℂ) =
          (w + (k : ℂ) * ((b⁻¹ : ℝ) : ℂ)) + (b : ℂ) := by ring
      calc _ = ((∏ j ∈ Finset.range k,
                doubleGammaShiftFactor b⁻¹ ((w + b) + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ))) *
              doubleGammaShiftFactor b w) *
              doubleGammaShiftFactor b⁻¹ ((w + (k : ℂ) * ((b⁻¹ : ℝ) : ℂ)) + (b : ℂ)) := by
            rw [hsplit]; ring
        _ = (doubleGammaShiftFactor b (w + (k : ℂ) * ((b⁻¹ : ℝ) : ℂ)) *
              doubleGammaShiftFactor b⁻¹ ((w + (k : ℂ) * ((b⁻¹ : ℝ) : ℂ)) + (b : ℂ))) *
            ∏ j ∈ Finset.range k, doubleGammaShiftFactor b⁻¹ (w + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ)) := by
            rw [ih w]; ring
        _ = (doubleGammaShiftFactor b⁻¹ (w + (k : ℂ) * ((b⁻¹ : ℝ) : ℂ)) *
              doubleGammaShiftFactor b ((w + (k : ℂ) * ((b⁻¹ : ℝ) : ℂ)) + ((b⁻¹ : ℝ) : ℂ))) *
            ∏ j ∈ Finset.range k, doubleGammaShiftFactor b⁻¹ (w + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ)) := by
            rw [doubleGammaShiftFactor_comm hb]
        _ = _ := by
            rw [show (w + (k : ℂ) * ((b⁻¹ : ℝ) : ℂ)) + ((b⁻¹ : ℝ) : ℂ) =
              w + ((k + 1 : ℕ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) by push_cast; ring]; ring
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h1 : (∏ j ∈ Finset.range n, doubleGammaShiftFactor b⁻¹
          (z + ((m + 1 : ℕ) : ℂ) * (b : ℂ) + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ))) =
        ∏ j ∈ Finset.range n, doubleGammaShiftFactor b⁻¹
          (((z + (b : ℂ)) + (m : ℂ) * (b : ℂ)) + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ)) :=
      Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring
    have h2 : (∏ k ∈ Finset.range m, doubleGammaShiftFactor b (z + ((k + 1 : ℕ) : ℂ) * (b : ℂ))) =
        ∏ k ∈ Finset.range m, doubleGammaShiftFactor b ((z + (b : ℂ)) + (k : ℂ) * (b : ℂ)) :=
      Finset.prod_congr rfl fun k _ ↦ by congr 1; push_cast; ring
    have h3 : (∏ k ∈ Finset.range m, doubleGammaShiftFactor b
          (z + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + ((k + 1 : ℕ) : ℂ) * (b : ℂ))) =
        ∏ k ∈ Finset.range m, doubleGammaShiftFactor b
          ((z + (b : ℂ)) + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (k : ℂ) * (b : ℂ)) :=
      Finset.prod_congr rfl fun k _ ↦ by congr 1; push_cast; ring
    rw [h1, h2, h3, ← mul_assoc, ih (z + (b : ℂ)), mul_assoc, hrow z]; ring

/-- Duality `Γ_{b⁻¹}(z) = Γ_b(z)` for all `b : ℝ` and all `z : ℂ`. -/
@[simp, grind =]
theorem doubleGamma_inv (b : ℝ) (z : ℂ) : doubleGamma b⁻¹ z = doubleGamma b z := by
  by_cases hb : 0 < b
  · have hbi : 0 < b⁻¹ := inv_pos.mpr hb
    let m : ℕ := if 0 < z.re then 0 else Nat.floor (-z.re / b) + 1
    let n : ℕ := if 0 < z.re then 0 else Nat.floor (-z.re / b⁻¹) + 1
    have hm : 0 < (z + (m : ℂ) * (b : ℂ)).re := shiftCount_re_pos hb z
    have hn : 0 < (z + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)).re := by
      simpa only [Complex.ofReal_inv] using shiftCount_re_pos hbi z
    have hmn : 0 < (z + (m : ℂ) * (b : ℂ) + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)).re := by
      have hm' : 0 < z.re + (m : ℝ) * b := by simpa using hm
      have hre : (z + (m : ℂ) * (b : ℂ) + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)).re =
          z.re + (m : ℝ) * b + (n : ℝ) * b⁻¹ := by simp
      rw [hre]; nlinarith [inv_pos.mpr hb]
    have hnm : 0 < (z + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (m : ℂ) * (b : ℂ)).re := by
      rwa [add_assoc, add_comm ((n : ℂ) * ((b⁻¹ : ℝ) : ℂ)), ← add_assoc]
    have hlhs : doubleGamma b z =
        Complex.exp (doubleGammaLog b (z + (m : ℂ) * (b : ℂ) + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ))) *
          ((∏ j ∈ Finset.range n,
              doubleGammaShiftFactor b⁻¹ (z + (m : ℂ) * (b : ℂ) + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ))) *
            ∏ k ∈ Finset.range m, doubleGammaShiftFactor b (z + (k : ℂ) * (b : ℂ))) := by
      rw [doubleGamma_eq_of_re_pos hb z hm, ← doubleGammaLog_inv b,
        ← doubleGamma_eq_exp_doubleGammaLog hbi hm,
        doubleGamma_eq_of_re_pos hbi (z + (m : ℂ) * (b : ℂ)) hmn, doubleGammaLog_inv b]; ring
    have hrhs : doubleGamma b⁻¹ z =
        Complex.exp (doubleGammaLog b (z + (m : ℂ) * (b : ℂ) + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ))) *
          ((∏ k ∈ Finset.range m,
              doubleGammaShiftFactor b (z + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (k : ℂ) * (b : ℂ))) *
            ∏ j ∈ Finset.range n,
              doubleGammaShiftFactor b⁻¹ (z + (j : ℂ) * ((b⁻¹ : ℝ) : ℂ))) := by
      rw [doubleGamma_eq_of_re_pos hbi z hn, doubleGammaLog_inv b,
        ← doubleGamma_eq_exp_doubleGammaLog hb hn,
        doubleGamma_eq_of_re_pos hb (z + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) hnm,
        show z + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (m : ℂ) * (b : ℂ) =
          z + (m : ℂ) * (b : ℂ) + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) by ring]; ring
    rw [hlhs, hrhs, prod_shiftFactor_grid hb z m n]
  · simp [doubleGamma_def, hb, show ¬ 0 < b⁻¹ from fun h ↦ hb (inv_pos.mp h)]

/-- Dual shift recurrence `Γ_b(z) = Γ_b(z + b⁻¹) * S_{b⁻¹}(z)` for all `0 < b` and `z : ℂ`. -/
theorem doubleGamma_eq_mul_shift_inv {b : ℝ} (hb : 0 < b) (z : ℂ) :
    doubleGamma b z = doubleGamma b (z + (b⁻¹ : ℝ)) * doubleGammaShiftFactor b⁻¹ z := by
  rw [← doubleGamma_inv b z, doubleGamma_eq_mul_shift (inv_pos.mpr hb) z, doubleGamma_inv]

/-- Nonvanishing of `Complex.doubleGamma b z` for `0 < b` outside the pole lattice
`{-(m * b + n * b⁻¹) | m, n : ℕ}`. -/
theorem doubleGamma_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : ∀ m n : ℕ, z ≠ -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) :
    doubleGamma b z ≠ 0 := by
  simp only [doubleGamma_def, hb, ↓reduceIte]
  refine mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
  refine doubleGammaShiftFactor_ne_zero hb fun n hn ↦ hz k n ?_
  calc z = (z + (k : ℂ) * (b : ℂ)) - (k : ℂ) * (b : ℂ) := by ring
    _ = -(n : ℂ) * ((b⁻¹ : ℝ) : ℂ) - (k : ℂ) * (b : ℂ) := by rw [hn]; push_cast; rfl
    _ = -(k : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) := by ring

/-- Normalization `Γ_b(Q / 2) = 1` for `0 < b`. -/
@[simp, grind =]
theorem doubleGamma_half_Q {b : ℝ} (hb : 0 < b) :
    doubleGamma b (doubleGammaQ b / 2) = 1 := by
  have hre : 0 < (doubleGammaQ b / 2).re := by
    rw [← doubleGammaQ_ofReal, div_ofNat_re, Complex.ofReal_re]
    exact half_pos (Real.doubleGammaQ_pos hb)
  rw [doubleGamma_eq_exp_doubleGammaLog hb hre, doubleGammaLog_half_Q, Complex.exp_zero]

private theorem shiftFactor_inv_at_self {b : ℝ} (hb : 0 < b) :
    doubleGammaShiftFactor b⁻¹ (b : ℂ) =
      (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (b : ℂ) ^ (1 / 2 : ℂ) := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hbiC : ((b⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hb).ne'
  have harg : ((b⁻¹ : ℝ) : ℂ) * (b : ℂ) = 1 := by push_cast; exact inv_mul_cancel₀ hbC
  rw [doubleGammaShiftFactor_def, harg, Complex.Gamma_one, mul_one,
    show -((b⁻¹ : ℝ) : ℂ) * (b : ℂ) + 1 / 2 = -(1 / 2 : ℂ) by rw [neg_mul, harg]; ring]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hbiC, Complex.cpow_def_of_ne_zero hbC,
    ← Complex.ofReal_log (inv_pos.mpr hb).le, ← Complex.ofReal_log hb.le, Real.log_inv]
  congr 1; push_cast; ring

/-- Special-value ratio `Γ_b(b⁻¹) = Γ_b(b) / b` for `0 < b`. -/
theorem doubleGamma_b_inv_eq {b : ℝ} (hb : 0 < b) :
    doubleGamma b ((b⁻¹ : ℝ) : ℂ) = doubleGamma b (b : ℂ) / (b : ℂ) := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have h1 : doubleGamma b ((b⁻¹ : ℝ) : ℂ) =
      doubleGamma b (doubleGammaQ b) * doubleGammaShiftFactor b ((b⁻¹ : ℝ) : ℂ) := by
    rw [show doubleGammaQ b = ((b⁻¹ : ℝ) : ℂ) + (b : ℂ) by rw [doubleGammaQ_def]; push_cast; ring]
    exact doubleGamma_eq_mul_shift hb ((b⁻¹ : ℝ) : ℂ)
  have h2 : doubleGamma b (b : ℂ) =
      doubleGamma b (doubleGammaQ b) * doubleGammaShiftFactor b⁻¹ (b : ℂ) := by
    rw [show doubleGammaQ b = (b : ℂ) + ((b⁻¹ : ℝ) : ℂ) by rw [doubleGammaQ_def]; push_cast; ring]
    exact doubleGamma_eq_mul_shift_inv hb (b : ℂ)
  have hs1 : doubleGammaShiftFactor b ((b⁻¹ : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (b : ℂ) ^ (-(1 / 2 : ℂ)) := by
    have harg : (b : ℂ) * ((b⁻¹ : ℝ) : ℂ) = 1 := by push_cast; exact mul_inv_cancel₀ hbC
    rw [doubleGammaShiftFactor_def, harg, Complex.Gamma_one, mul_one,
      show -(b : ℂ) * ((b⁻¹ : ℝ) : ℂ) + 1 / 2 = -(1 / 2 : ℂ) by rw [neg_mul, harg]; ring]
  have hpow : (b : ℂ) ^ (-(1 / 2 : ℂ)) = (b : ℂ) ^ (1 / 2 : ℂ) / (b : ℂ) := by
    refine eq_div_of_mul_eq hbC ?_
    conv_lhs => arg 2; rw [← Complex.cpow_one (b : ℂ)]
    rw [← Complex.cpow_add _ _ hbC]
    congr 1; ring
  rw [h1, h2, hs1, shiftFactor_inv_at_self hb, hpow]; ring

/-- Pole-removal formula for `z * Γ_b(z)` near `z = 0` (`0 < b`, `z ≠ 0`). -/
theorem mul_doubleGamma_eq {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z ≠ 0) :
    z * doubleGamma b z =
      doubleGamma b (z + b) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.Gamma ((b : ℂ) * z + 1) * (b : ℂ) ^ (-(b : ℂ) * z - 1 / 2) := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hG := (Complex.Gamma_add_one _ (mul_ne_zero hbC hz)).symm
  have hpow : (b : ℂ) ^ (-(b : ℂ) * z + 1 / 2) =
      (b : ℂ) * (b : ℂ) ^ (-(b : ℂ) * z - 1 / 2) := by
    conv_rhs =>
      arg 1; rw [← Complex.cpow_one (b : ℂ)]
    rw [← Complex.cpow_add _ _ hbC]
    congr 1; ring
  rw [doubleGamma_eq_mul_shift hb z, doubleGammaShiftFactor_def]
  calc z * (doubleGamma b (z + b) * ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.Gamma ((b : ℂ) * z) * (b : ℂ) ^ (-(b : ℂ) * z + 1 / 2)))
      = doubleGamma b (z + b) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
          ((b : ℂ) * z * Complex.Gamma ((b : ℂ) * z)) * (b : ℂ) ^ (-(b : ℂ) * z - 1 / 2) := by
        rw [hpow]; field_simp [hbC]
    _ = _ := by rw [hG]

/-- Pole residue at `z = 0`: `z * Γ_b(z) → Γ_b(Q) / (2 * π)` as `z → 0` (`z ≠ 0`). -/
theorem tendsto_mul_doubleGamma_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun z : ℂ ↦ z * doubleGamma b z) (𝓝[≠] 0)
      (𝓝 (doubleGamma b (doubleGammaQ b) / (2 * Real.pi : ℂ))) := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hcont_dg : ContinuousAt (fun z : ℂ ↦ doubleGamma b (z + b)) 0 := by
    have hre : 0 < ((0 : ℂ) + (b : ℂ)).re := by simpa using hb
    have hadd : Continuous (fun z : ℂ ↦ z + (b : ℂ)) := continuous_id.add continuous_const
    have hlog : ContinuousAt (fun z : ℂ ↦ doubleGammaLog b (z + (b : ℂ))) 0 :=
      ContinuousAt.comp (g := doubleGammaLog b) (f := fun z : ℂ ↦ z + (b : ℂ))
        ((differentiableOn_doubleGammaLog hb).continuousOn.continuousAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre))
        (hadd.continuousAt (x := 0))
    refine hlog.cexp.congr ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).preimage
      hadd |>.mem_nhds hre] with w hw
    exact (doubleGamma_eq_exp_doubleGammaLog hb hw).symm
  have hcont_gam : ContinuousAt (fun z : ℂ ↦ Complex.Gamma ((b : ℂ) * z + 1)) 0 :=
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have := congrArg Complex.re hm; simp only [mul_zero, zero_add] at this
      have := congrArg Complex.re hm; norm_num at this; linarith).continuousAt.comp
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  have hcont_pow : ContinuousAt (fun z : ℂ ↦ (b : ℂ) ^ (-(b : ℂ) * z - 1 / 2)) 0 := by
    rw [show (fun z : ℂ ↦ (b : ℂ) ^ (-(b : ℂ) * z - 1 / 2)) =
      fun z : ℂ ↦ Complex.exp (Complex.log (b : ℂ) * (-(b : ℂ) * z - 1 / 2)) from
      funext fun z ↦ Complex.cpow_def_of_ne_zero hbC _]
    fun_prop
  have hlim : Tendsto (fun z : ℂ ↦ doubleGamma b (z + b) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
      Complex.Gamma ((b : ℂ) * z + 1) * (b : ℂ) ^ (-(b : ℂ) * z - 1 / 2)) (𝓝[≠] 0)
      (𝓝 (doubleGamma b (b : ℂ) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * 1 *
        (b : ℂ) ^ (-(1 / 2 : ℂ)))) :=
    Tendsto.mono_left (by simpa [mul_zero, zero_add] using
      (((hcont_dg.tendsto.mul tendsto_const_nhds).mul hcont_gam.tendsto).mul hcont_pow.tendsto))
      nhdsWithin_le_nhds
  have hval : doubleGamma b (b : ℂ) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
      1 * (b : ℂ) ^ (-(1 / 2 : ℂ)) = doubleGamma b (doubleGammaQ b) / (2 * Real.pi : ℂ) := by
    have h2 := doubleGamma_eq_mul_shift_inv hb (b : ℂ)
    rw [show (b : ℂ) + ((b⁻¹ : ℝ) : ℂ) = doubleGammaQ b by rw [doubleGammaQ_def]; push_cast; ring,
      shiftFactor_inv_at_self hb] at h2
    have hpow_b : (b : ℂ) ^ (1 / 2 : ℂ) * (b : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ hbC]; simp
    have hpow_pi : (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) =
        (2 * Real.pi : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ hpiC, show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by ring,
        Complex.cpow_neg_one]
    rw [h2, mul_one]
    calc _ = doubleGamma b (doubleGammaQ b) *
          ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ))) *
          ((b : ℂ) ^ (1 / 2 : ℂ) * (b : ℂ) ^ (-(1 / 2 : ℂ))) := by ring
      _ = _ := by rw [hpow_b, hpow_pi, mul_one, div_eq_mul_inv]
  rw [← hval]
  exact hlim.congr'
    (by filter_upwards [self_mem_nhdsWithin] with z hz using (mul_doubleGamma_eq hb hz).symm)

end Complex

namespace Real

/-- Real Barnes/Zamolodchikov double gamma function `Γ_b(x)` for `b > 0`
(totalized to `0` for `b ≤ 0`). -/
noncomputable def doubleGamma (b x : ℝ) : ℝ := (Complex.doubleGamma b x).re

/-- Definitional unfolding of `Real.doubleGamma`. -/
theorem doubleGamma_def (b x : ℝ) : doubleGamma b x = (Complex.doubleGamma b x).re := by rfl

/-- Coercion compatibility `↑(Real.doubleGamma b x) = Complex.doubleGamma b x`
for all `b, x : ℝ`. -/
theorem doubleGamma_ofReal (b x : ℝ) :
    (doubleGamma b x : ℂ) = Complex.doubleGamma b (x : ℂ) := by
  rw [doubleGamma_def]; apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    by_cases hb : 0 < b
    · simp only [Complex.doubleGamma_def, hb, ↓reduceIte]
      set n : ℕ := if 0 < (x : ℂ).re then 0 else Nat.floor (-(x : ℂ).re / b) + 1
      have hlog : Complex.exp (Complex.doubleGammaLog b ((x : ℂ) + (n : ℂ) * (b : ℂ))) =
          ((Real.exp (Real.doubleGammaLog b (x + n * b)) : ℝ) : ℂ) := by
        rw [show (x : ℂ) + (n : ℂ) * (b : ℂ) = ((x + n * b : ℝ) : ℂ) by push_cast; rfl,
          Complex.doubleGammaLog_ofReal, ← Complex.ofReal_exp]
      have hprod : ∏ k ∈ Finset.range n,
            Complex.doubleGammaShiftFactor b ((x : ℂ) + (k : ℂ) * (b : ℂ)) =
          ((∏ k ∈ Finset.range n, ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
            Real.Gamma (b * (x + k * b)) * b ^ (-b * (x + k * b) + 1 / 2)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [show (x : ℂ) + (k : ℂ) * (b : ℂ) = ((x + k * b : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.doubleGammaShiftFactor_ofReal hb
      rw [hlog, hprod, ← Complex.ofReal_mul, Complex.ofReal_im]
    · simp [Complex.doubleGamma_def, hb]

/-- Strict positivity `0 < Real.doubleGamma b x` on `0 < b` and `0 < x`. -/
theorem doubleGamma_pos {b x : ℝ} (hb : 0 < b) (hx : 0 < x) : 0 < doubleGamma b x := by
  have heq : (doubleGamma b x : ℂ) = (Real.exp (Real.doubleGammaLog b x) : ℂ) := by
    rw [doubleGamma_ofReal, Complex.doubleGamma_eq_exp_doubleGammaLog hb (by simpa using hx),
      Complex.doubleGammaLog_ofReal, ← Complex.ofReal_exp]
  rw [Complex.ofReal_injective heq]; exact Real.exp_pos _

/-- Duality `Real.doubleGamma b⁻¹ x = Real.doubleGamma b x`. -/
@[simp, grind =]
theorem doubleGamma_inv (b x : ℝ) : doubleGamma b⁻¹ x = doubleGamma b x := by
  rw [doubleGamma_def, doubleGamma_def, Complex.doubleGamma_inv]

/-- Normalization `Real.doubleGamma b (doubleGammaQ b / 2) = 1` for `0 < b`. -/
@[simp, grind =]
theorem doubleGamma_half_Q {b : ℝ} (hb : 0 < b) :
    doubleGamma b (doubleGammaQ b / 2) = 1 := by
  apply Complex.ofReal_injective
  rw [doubleGamma_ofReal, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.doubleGammaQ_ofReal]
  exact Complex.doubleGamma_half_Q hb

end Real

/-! ### Double sine function and concrete witnesses -/

namespace Complex

/-- Zamolodchikov double sine function `S_b(z) = Γ_b(z) / Γ_b(Q - z)`. -/
noncomputable def doubleSine (b : ℝ) (z : ℂ) : ℂ :=
  doubleGamma b z / doubleGamma b (doubleGammaQ b - z)

/-- Definitional unfolding of `Complex.doubleSine`. -/
theorem doubleSine_def (b : ℝ) (z : ℂ) :
    doubleSine b z = doubleGamma b z / doubleGamma b (doubleGammaQ b - z) := by
  rfl

/-- Duality `S_{b⁻¹}(z) = S_b(z)`. -/
@[simp, grind =]
theorem doubleSine_inv (b : ℝ) (z : ℂ) : doubleSine b⁻¹ z = doubleSine b z := by
  simp [doubleSine_def]

/-- Normalization `S_b(Q / 2) = 1` for `0 < b`. -/
@[simp, grind =]
theorem doubleSine_half_Q {b : ℝ} (hb : 0 < b) :
    doubleSine b (doubleGammaQ b / 2) = 1 := by
  rw [doubleSine_def, show doubleGammaQ b - doubleGammaQ b / 2 = doubleGammaQ b / 2 by ring,
    doubleGamma_half_Q hb, div_one]

/-- Reflection identity `S_b(z) * S_b(Q - z) = 1` for `0 < b` when neither `z` nor `Q - z` lies
on the pole lattice of `Γ_b`. -/
theorem doubleSine_mul_sub {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz1 : ∀ m n : ℕ, z ≠ -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ))
    (hz2 : ∀ m n : ℕ, doubleGammaQ b - z ≠ -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) :
    doubleSine b z * doubleSine b (doubleGammaQ b - z) = 1 := by
  have h1 := doubleGamma_ne_zero hb hz1
  have h2 := doubleGamma_ne_zero hb hz2
  rw [doubleSine_def, doubleSine_def, sub_sub_cancel]
  field_simp [h1, h2]

/-- Witness `Γ₁(1) = 1`. -/
@[simp, grind =]
theorem doubleGamma_one_one : doubleGamma 1 1 = 1 := by
  simpa using doubleGamma_half_Q (b := 1) zero_lt_one

/-- Witness `S₁(1) = 1`. -/
@[simp, grind =]
theorem doubleSine_one_one : doubleSine 1 1 = 1 := by
  simpa using doubleSine_half_Q (b := 1) zero_lt_one

/-- Exact value `Γ₁(2) = √(2π)`. -/
theorem doubleGamma_one_two : doubleGamma 1 2 = (Real.sqrt (2 * Real.pi) : ℂ) := by
  have h := doubleGamma_eq_mul_shift zero_lt_one (1 : ℂ)
  rw [show (1 : ℂ) + (1 : ℝ) = 2 by norm_num, doubleGamma_one_one,
    doubleGammaShiftFactor_one, Complex.Gamma_one, mul_one] at h
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpow : (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ := by
    have hnn : 0 ≤ 2 * Real.pi := by positivity
    have hc := Complex.ofReal_cpow hnn (-(1 / 2 : ℝ))
    rw [Real.rpow_neg hnn, ← Real.sqrt_eq_rpow, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at hc
    simpa using hc.symm
  rw [hpow] at h
  have hmul := congrArg (fun w ↦ w * (Real.sqrt (2 * Real.pi) : ℂ)) h
  rw [mul_assoc, inv_mul_cancel₀ hsqrt_ne, mul_one, one_mul] at hmul
  exact hmul.symm

/-- Negative witness `Γ₁(2) ≠ 1`. -/
theorem doubleGamma_one_two_ne_one : doubleGamma 1 2 ≠ 1 := by
  rw [doubleGamma_one_two]
  intro h
  have hsq := congrArg (fun w : ℝ ↦ w ^ 2) (Complex.ofReal_injective h)
  rw [Real.sq_sqrt (by positivity), one_pow] at hsq
  linarith [Real.two_le_pi]

end Complex

/-! ### Irrational-lattice density and monotone dense extension -/

/-- **Irrational-lattice density**: for `a > 0`, `b > 0` with `Irrational (a / b)` and any base
point `x₀ : ℝ`, the positive-integer shift lattice `{x₀ + m * a - n * b | m, n : ℕ}` is dense
in `ℝ`. -/
theorem dense_add_nat_smul_sub_nat_smul_of_irrational {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : Irrational (a / b)) (x₀ : ℝ) :
    Dense {x : ℝ | ∃ m n : ℕ, x = x₀ + (m : ℝ) * a - (n : ℝ) * b} := by
  let S : Set ℝ := {x : ℝ | ∃ m n : ℕ, x = x₀ + (m : ℝ) * a - (n : ℝ) * b}
  have hd := dense_addSubgroupClosure_pair_iff.mpr hab
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨u, v, huv⟩ : ∃ u v : ℝ, u < v ∧ Ioo u v ⊆ Metric.ball x ε :=
    ⟨x - ε / 2, x + ε / 2, by linarith, fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  let η : ℝ := min (v - u) (min a b)
  have hη : 0 < η := lt_min (sub_pos.mpr huv.1) (lt_min ha hb)
  obtain ⟨c, hc_ball, hc_mem⟩ := Metric.dense_iff.mp hd (η / 2) (η / 2) (half_pos hη)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc_ball
  have hc_pos : 0 < c := by linarith
  have hc_lt_gap : c < v - u := (by linarith : c < η).trans_le (min_le_left _ _)
  obtain ⟨p, q, hpq⟩ := AddSubgroup.mem_closure_pair.mp (hc_mem : c ∈ AddSubgroup.closure {a, b})
  have hcpq : c = (p : ℝ) * a + (q : ℝ) * b := by simpa [zsmul_eq_mul] using hpq.symm
  have hstep : ∃ y ∈ S, y ∈ Ioo u v := by
    rcases le_or_gt 0 p with hp | hp <;> rcases le_or_gt 0 q with hq | hq
    · have hpz : p = 0 := by
        by_contra hne
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith [show c < a from (by linarith : c < η).trans_le
          ((min_le_right _ _).trans (min_le_left _ _))]
      have hqz : q = 0 := by
        by_contra hne
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        nlinarith [show c < b from (by linarith : c < η).trans_le
          ((min_le_right _ _).trans (min_le_right _ _))]
      subst hpz; subst hqz; simp at hcpq; linarith
    · obtain ⟨m₀, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      obtain ⟨k₀, hqk⟩ : ∃ k₀ : ℕ, q = -(k₀ : ℤ) := ⟨(-q).toNat, by omega⟩
      have hcpq' : c = (m₀ : ℝ) * a - (k₀ : ℝ) * b := by rw [hcpq, hqk]; push_cast; ring
      let N : ℕ := Nat.floor (max 0 (x₀ - u) / b) + 1
      have hN : u - x₀ > -((N : ℝ) * b) := by
        have hmul := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (max 0 (x₀ - u) / b))
        have hN' : max 0 (x₀ - u) < ((N : ℝ) * b) := by
          simpa [N, Nat.cast_add, Nat.cast_one] using hmul
        linarith [le_max_right (0 : ℝ) (x₀ - u)]
      let s₀ : ℝ := -((N : ℝ) * b)
      let r : ℕ := Nat.floor ((u - x₀ - s₀) / c) + 1
      have hr1 : u - x₀ - s₀ < (r : ℝ) * c := by
        simpa [r, Nat.cast_add, Nat.cast_one] using
          (div_lt_iff₀ hc_pos).mp (Nat.lt_floor_add_one ((u - x₀ - s₀) / c))
      have hr2 : ((r - 1 : ℕ) : ℝ) * c ≤ u - x₀ - s₀ := by
        rw [show ((r - 1 : ℕ) : ℝ) = (Nat.floor ((u - x₀ - s₀) / c) : ℝ) by simp [r]]
        exact (le_div_iff₀ hc_pos).mp (Nat.floor_le (div_nonneg (by linarith) hc_pos.le))
      have hr_upper : (r : ℝ) * c < v - x₀ - s₀ := by
        linarith [show (r : ℝ) * c = ((r - 1 : ℕ) : ℝ) * c + c by
          simp [r, Nat.cast_add, Nat.cast_one]; ring]
      have hid : x₀ + ((r * m₀ : ℕ) : ℝ) * a - ((N + r * k₀ : ℕ) : ℝ) * b =
          x₀ + s₀ + (r : ℝ) * c := by rw [hcpq']; dsimp only [s₀]; push_cast; ring
      exact ⟨_, ⟨r * m₀, N + r * k₀, rfl⟩, by linarith, by linarith⟩
    · obtain ⟨m₀, hpm⟩ : ∃ m₀ : ℕ, p = -(m₀ : ℤ) := ⟨(-p).toNat, by omega⟩
      obtain ⟨k₀, rfl⟩ := Int.eq_ofNat_of_zero_le hq
      have hcpq' : c = (k₀ : ℝ) * b - (m₀ : ℝ) * a := by rw [hcpq, hpm]; push_cast; ring
      let M : ℕ := Nat.floor (max 0 (v - x₀) / a) + 1
      have hM : v - x₀ < (M : ℝ) * a := by
        have hmul := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (max 0 (v - x₀) / a))
        have hM' : max 0 (v - x₀) < ((M : ℝ) * a) := by
          simpa [M, Nat.cast_add, Nat.cast_one] using hmul
        linarith [le_max_right (0 : ℝ) (v - x₀)]
      let s₀ : ℝ := (M : ℝ) * a
      let r : ℕ := Nat.floor ((s₀ - (v - x₀)) / c) + 1
      have hr1 : s₀ - (v - x₀) < (r : ℝ) * c := by
        simpa [r, Nat.cast_add, Nat.cast_one] using
          (div_lt_iff₀ hc_pos).mp (Nat.lt_floor_add_one ((s₀ - (v - x₀)) / c))
      have hr2 : ((r - 1 : ℕ) : ℝ) * c ≤ s₀ - (v - x₀) := by
        rw [show ((r - 1 : ℕ) : ℝ) = (Nat.floor ((s₀ - (v - x₀)) / c) : ℝ) by simp [r]]
        exact (le_div_iff₀ hc_pos).mp (Nat.floor_le (div_nonneg (by linarith) hc_pos.le))
      have hr_upper : (r : ℝ) * c < s₀ - (u - x₀) := by
        linarith [show (r : ℝ) * c = ((r - 1 : ℕ) : ℝ) * c + c by
          simp [r, Nat.cast_add, Nat.cast_one]; ring]
      have hid : x₀ + ((M + r * m₀ : ℕ) : ℝ) * a - ((r * k₀ : ℕ) : ℝ) * b =
          x₀ + s₀ - (r : ℝ) * c := by rw [hcpq']; dsimp only [s₀]; push_cast; ring
      exact ⟨_, ⟨M + r * m₀, r * k₀, rfl⟩, by linarith, by linarith⟩
    · have hp0 : (p : ℝ) * a < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hp) ha
      have hq0 : (q : ℝ) * b < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hq) hb
      linarith
  obtain ⟨y, hyS, hyI⟩ := hstep
  exact ⟨y, huv.2 hyI, hyS⟩

/-- Density of `S ∩ Iio M` inside `Iio M` for any dense set `S ⊆ ℝ`. -/
theorem dense_inter_Iio_of_dense {S : Set ℝ} (hS : Dense S) (M : ℝ) :
    Iio M ⊆ closure (S ∩ Iio M) := by
  intro x hx
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (Filter.inter_mem ht (Iio_mem_nhds hx))
  obtain ⟨y, hyU, hyS⟩ := hS.inter_open_nonempty U hUopen ⟨x, hxU⟩
  exact ⟨y, (hUsub hyU).1, hyS, (hUsub hyU).2⟩

/-- **Monotone dense extension**: if `f : ℝ → ℝ` is monotone on `Iio M`, `g : ℝ → ℝ` is
continuous on `Iio M`, and `f = g` on a dense subset `S ∩ Iio M` of `Iio M`, then `f = g`
everywhere on `Iio M`. -/
theorem eqOn_Iio_of_monotoneOn_of_continuousOn_of_dense {f g : ℝ → ℝ} {M : ℝ} {S : Set ℝ}
    (hf : MonotoneOn f (Iio M)) (hg : ContinuousOn g (Iio M))
    (hS : Iio M ⊆ closure (S ∩ Iio M)) (hfg : EqOn f g (S ∩ Iio M)) :
    EqOn f g (Iio M) := by
  intro x hx
  have hxM : x < M := hx
  have hg_cont : ContinuousAt g x := hg.continuousAt (Iio_mem_nhds hx)
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont (f x - g x) (sub_pos.mpr hlt)
    let x₀ : ℝ := (x + min (x + δ) M) / 2
    have hx_lt_min : x < min (x + δ) M := lt_min (by linarith) hxM
    have hx₀_lt : x₀ < M := by dsimp only [x₀]; linarith [min_le_right (x + δ) M]
    obtain ⟨y, hyI, hyS⟩ := mem_closure_iff.mp (hS hx₀_lt) (Ioo x (min (x + δ) M)) isOpen_Ioo
      (by dsimp only [x₀]; exact ⟨by linarith, by linarith⟩)
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hyI.1], by linarith [hyI.2.trans_le (min_le_left _ _)]⟩
    have hgd := hball hdist; rw [Real.dist_eq, abs_lt] at hgd
    have hfy : f x ≤ f y := hf hx hyS.2 hyI.1.le; rw [hfg hyS] at hfy; linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont (g x - f x) (sub_pos.mpr hlt)
    let x₀ : ℝ := x - δ / 2
    have hx₀_lt : x₀ < M := by dsimp only [x₀]; linarith
    obtain ⟨y, hyI, hyS⟩ := mem_closure_iff.mp (hS hx₀_lt) (Ioo (x - δ) x) isOpen_Ioo
      (by dsimp only [x₀]; exact ⟨by linarith, by linarith⟩)
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
    have hgd := hball hdist; rw [Real.dist_eq, abs_lt] at hgd
    have hfy : f y ≤ f x := hf hyS.2 hx hyI.2.le; rw [hfg hyS] at hfy; linarith
