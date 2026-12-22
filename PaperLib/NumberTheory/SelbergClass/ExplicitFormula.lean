/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.SelbergClass.BilateralFourier

import PaperLib.Analysis.Contour.WeightedArgument
import PaperLib.Analysis.SpecialFunctions.ArctanResolvent
import PaperLib.NumberTheory.SelbergClass.HorizontalLogDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Weil / Rudnick–Sarnak Explicit Formula in the Selberg Class

Unconditional Weil / Rudnick–Sarnak explicit formula for $L$-functions $F$ in the Selberg
class $\mathcal{S}$ (Rudnick–Sarnak 1996, *Duke Math. J.* 81, Proposition 2.1):

- `IsSelbergClass.weilExplicitFormula`: exact spectral-to-arithmetic identity relating the
  multiplicity-weighted zero sum of $\xi_F$ to the pole residues at $s = 0, 1$, the archimedean
  digamma integral, and the generalized von Mangoldt prime-power sum for every
  $u \in C_c^2(\mathbb{R}, \mathbb{C})$.

## References

* Michael Farmer, *Strong multiplicity one for the Selberg class*, arXiv:2101.02771 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate FourierTransform Real

namespace SelbergClass

namespace SelbergLFunction

section ExplicitFormulaProof

variable {F : SelbergLFunction}

private lemma one_le_two_mul_log_add_two (t : ℝ) : (1 : ℝ) ≤ 2 * Real.log (|t| + 2) := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ |t| + 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ), abs_nonneg t]
  linarith [(Real.le_log_iff_exp_le (by positivity)).mpr hexp]

private lemma log_add_two_le_four_rpow_half {r : ℝ} (hr : 1 ≤ r) :
    Real.log (r + 2) ≤ 4 * r ^ (1 / 2 : ℝ) := by
  have h1 : Real.log (r + 2) = 2 * Real.log ((r + 2) ^ (1 / 2 : ℝ)) := by
    rw [Real.log_rpow (by positivity)]; ring
  have h2 : (r + 2) ^ (1 / 2 : ℝ) ≤ 2 * r ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) (by linarith : r + 2 ≤ 4 * r) (by positivity)).trans_eq
      (by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith),
        show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num)
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (r + 2) ^ (1 / 2 : ℝ))]

private lemma exists_radius_tsupport_subset {u : ℝ → ℂ} (hu : HasCompactSupport u) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, x ∉ Icc (-R) R → u x = 0 := by
  obtain ⟨M, hM⟩ := hu.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M 1, le_max_right _ _, fun x hx ↦ by_contra fun hux ↦ ?_⟩
  have hmem := hM (subset_tsupport u (Function.mem_support.mpr hux))
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
  exact hx ⟨by linarith [le_max_left M 1], by linarith [le_max_left M 1]⟩

private lemma contDiff_conj_reflect {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (fun x ↦ starRingEnd ℂ (u (-x))) :=
  (Complex.conjCLE.contDiff).comp (hu_diff.comp contDiff_neg)

private lemma hasCompactSupport_conj_reflect {u : ℝ → ℂ} (hu_supp : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ starRingEnd ℂ (u (-x))) := by
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset hu_supp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun x hx ↦ by_contra fun hmem ↦ (Function.mem_support.mp hx)
      (by simp [hR (-x) (fun h ↦ hmem ⟨by linarith [h.2], by linarith [h.1]⟩)])

private lemma contDiff_mul_exp {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (a : ℝ) :
    ContDiff ℝ 2 (fun x ↦ u x * Complex.exp ((a : ℂ) * (x : ℂ))) :=
  hu_diff.mul (((Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff))

private lemma xiFunction_analyticOrderAt_ne_top (hF : F.IsSelbergClass) (z : ℂ) :
    analyticOrderAt F.xiFunction z ≠ ⊤ := fun htop ↦
  hF.xiFunction_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hF.xiEntire.analyticAt).mp htop)
      2)

private lemma xiFunction_divisor_toNat_eq (hF : F.IsSelbergClass) (z : ℂ) :
    (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat = analyticOrderNatAt F.xiFunction z ∧
      (F.xiFunction z = 0 ↔ 0 < (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat) := by
  have hmer : MeromorphicOn F.xiFunction Set.univ :=
    fun w _ ↦ (hF.xiEntire.analyticAt w).meromorphicAt
  have hntop := xiFunction_analyticOrderAt_ne_top hF z
  have hdiv : (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat =
      analyticOrderNatAt F.xiFunction z := by
    rw [MeromorphicOn.divisor_apply hmer (Set.mem_univ z),
      (hF.xiEntire.analyticAt z).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hntop]; simp
  refine ⟨hdiv, ?_⟩; rw [hdiv]; constructor
  · intro hz0; refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hne0 : analyticOrderAt F.xiFunction z ≠ 0 := by
      rw [ne_eq, analyticOrderAt_eq_zero]; push Not; exact ⟨hF.xiEntire.analyticAt z, hz0⟩
    exact hne0 (by rw [← Nat.cast_analyticOrderNatAt hntop, h0, Nat.cast_zero])
  · intro hpos; by_contra hne
    have h0 : analyticOrderAt F.xiFunction z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hne)
    simp [analyticOrderNatAt, h0] at hpos

private lemma xiFunction_zeros_closedBall_finite (hF : F.IsSelbergClass) (T R : ℝ) :
    ({z ∈ closedBall ((2 : ℂ) + (T : ℂ) * I) R | F.xiFunction z = 0}).Finite := by
  have hfin := TauCeti.zeroCount_support_finite
    (MeromorphicOn.divisor_finite_inter_support_of_isCompact (f := F.xiFunction) (U := Set.univ)
      (R := closedBall ((2 : ℂ) + (T : ℂ) * I) R ∩
        Function.support (MeromorphicOn.divisor F.xiFunction Set.univ))
      (isCompact_closedBall _ R) (subset_univ _) inter_subset_left)
  refine hfin.subset fun z ⟨hz_ball, hz0⟩ ↦ ?_
  have hpos := (xiFunction_divisor_toNat_eq hF z).2.mp hz0
  exact ⟨⟨hz_ball, Function.mem_support.mpr fun hdiv0 ↦ by simp [hdiv0] at hpos⟩,
    Function.mem_support.mpr hpos.ne'⟩

private lemma exists_norm_digamma_gammaParam_le_log (hF : F.IsSelbergClass) :
    ∃ C > 0, ∀ (j : Fin F.numGamma) (σ r : ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 →
      ‖Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ)) +
        F.gammaShift j)‖ ≤ C * Real.log (|r| + 2) := by
  have hj_bound : ∀ j : Fin F.numGamma, ∃ C_j > 0, ∀ (σ r : ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 →
      ‖Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ)) +
        F.gammaShift j)‖ ≤ C_j * Real.log (|r| + 2) := fun j ↦ by
    have hlam := hF.gammaScale_pos j; have hmu := hF.gammaShift_re_nonneg j
    set δ₀ : ℝ := F.gammaScale j / 2; have hδ₀ : 0 < δ₀ := by positivity
    set K_hi : ℝ := F.gammaScale j * 3 + ‖F.gammaShift j‖ + 2
    have hK_hi_pos : 0 < K_hi := by dsimp [K_hi]; positivity
    set B_j : ℝ := 5 / δ₀ + max (|Real.log δ₀|) (Real.log K_hi) + Real.pi / 2
    have hB_pos : 0 < B_j := by
      dsimp only [B_j]
      linarith [le_trans (abs_nonneg (Real.log δ₀)) (le_max_left _ (Real.log K_hi)),
        show (0 : ℝ) < 5 / δ₀ by positivity, Real.pi_pos]
    refine ⟨4 * B_j + 2, by linarith, fun σ r hσ ↦ ?_⟩
    set w : ℂ := (F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ)) + F.gammaShift j
    have hw_re : δ₀ ≤ w.re := by
      rw [show w.re = F.gammaScale j * σ + (F.gammaShift j).re by simp [w]]
      dsimp [δ₀]; nlinarith [hσ.1]
    have hw_norm_lo : δ₀ ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
    have hw_norm_hi : ‖w‖ ≤ K_hi * (|r| + 2) := by
      have h1 :=
        norm_add_le ((F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ))) (F.gammaShift j)
      have h2 : ‖(σ : ℂ) + Complex.I * (r : ℂ)‖ ≤ 2 + |r| := (norm_add_le _ _).trans
        (by simp; linarith [(abs_le.mpr ⟨by linarith [hσ.1], hσ.2⟩ : |σ| ≤ 2)])
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam] at h1
      dsimp only [K_hi]; nlinarith [abs_nonneg r, norm_nonneg (F.gammaShift j)]
    have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
      exact Complex.abs_arg_le_pi_div_two_iff.mpr (lt_of_lt_of_le hδ₀ hw_re).le
    have hdig := (Complex.norm_digamma_sub_log_le_of_abs_arg_le
      (by positivity : 0 < Real.pi / 2) (by linarith [Real.pi_pos]) harg).trans
      (div_le_div_of_nonneg_left (by rw [Real.cos_pi_div_two]; positivity) hδ₀ hw_norm_lo)
    rw [Real.cos_pi_div_two] at hdig
    have hlog_norm : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi / 2 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (by simp [Complex.log_re, Complex.log_im]; linarith)
    have hlog2_int := one_le_two_mul_log_add_two r
    set M_lk : ℝ := max (|Real.log δ₀|) (Real.log K_hi) + 1
    have hM_lk1 : (1 : ℝ) ≤ M_lk := by
      dsimp [M_lk]; linarith [abs_nonneg (Real.log δ₀), le_max_left (|Real.log δ₀|) (Real.log K_hi)]
    have hlogr_nn : 0 ≤ Real.log (|r| + 2) := Real.log_nonneg (by linarith [abs_nonneg r])
    have habs_log : |Real.log ‖w‖| ≤ 2 * M_lk * Real.log (|r| + 2) := by
      rw [abs_le]; refine ⟨?_, ?_⟩
      · have := Real.log_le_log hδ₀ hw_norm_lo; have := neg_abs_le (Real.log δ₀)
        have : |Real.log δ₀| ≤ M_lk := (le_max_left _ _).trans (by dsimp [M_lk]; linarith)
        nlinarith [abs_nonneg (Real.log δ₀)]
      · have h1 := (Real.log_le_log (lt_of_lt_of_le hδ₀ hw_norm_lo) hw_norm_hi).trans_eq
          (Real.log_mul hK_hi_pos.ne' (by positivity))
        have h2 : Real.log K_hi ≤ M_lk - 1 := by
          dsimp [M_lk]; linarith [le_max_right (|Real.log δ₀|) (Real.log K_hi)]
        nlinarith
    have hnorm_w : ‖Complex.digamma w‖ ≤ ‖Complex.digamma w - Complex.log w‖ + ‖Complex.log w‖ := by
      simpa using norm_add_le (Complex.digamma w - Complex.log w) (Complex.log w)
    have hBj_eq : (1 + 4 / (1 - (0 : ℝ)) ^ 2) / δ₀ + Real.pi / 2 ≤ B_j := by
      dsimp only [B_j]; norm_num
    have hb2 := mul_le_mul_of_nonneg_right (show 2 * M_lk ≤ 2 * B_j + 2 by
      dsimp only [M_lk, B_j]; linarith [show (0 : ℝ) < 5 / δ₀ by positivity, Real.pi_pos]) hlogr_nn
    linarith [show B_j ≤ 2 * B_j * Real.log (|r| + 2) by nlinarith,
      show (4 * B_j + 2) * Real.log (|r| + 2) =
        2 * B_j * Real.log (|r| + 2) + (2 * B_j + 2) * Real.log (|r| + 2) by ring]
  choose C_j hC_j hbd_j using hj_bound
  refine ⟨∑ j : Fin F.numGamma, C_j j + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ (hC_j j).le) zero_lt_one,
    fun j σ r hσ ↦ (hbd_j j σ r hσ).trans (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun i _ ↦ (hC_j i).le) (Finset.mem_univ j)).trans (by linarith))
      (Real.log_nonneg (by linarith [abs_nonneg r])))⟩

private lemma integrable_log_abs_add_two_div_one_add_sq :
    Integrable (fun r : ℝ ↦ Real.log (|r| + 2) / (1 + r ^ 2)) := by
  have hcont : Continuous (fun r : ℝ ↦ Real.log (|r| + 2) / (1 + r ^ 2)) :=
    (Continuous.log (f := fun r : ℝ ↦ |r| + 2) (continuous_abs.add continuous_const) fun r ↦ by
      linarith [abs_nonneg r]).div (by fun_prop) fun r ↦ by positivity
  have hIoi : IntegrableOn (fun r : ℝ ↦ Real.log (|r| + 2) / (1 + r ^ 2)) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul
      4).mono' hcont.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
    rw [mem_Ioi] at hr
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith [abs_nonneg r])) (by positivity)),
      abs_of_pos (by linarith), div_le_iff₀ (by positivity)]
    exact (log_add_two_le_four_rpow_half hr.le).trans ((le_of_eq (by
      rw [mul_assoc, ← Real.rpow_add (by linarith), show (-3 / 2 : ℝ) + 2 = 1 / 2 by norm_num] :
      4 * r ^ (1 / 2 : ℝ) = 4 * r ^ (-3 / 2 : ℝ) * r ^ (2 : ℝ))).trans
      (by rw [Real.rpow_two]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)))
  have hIic : IntegrableOn (fun r : ℝ ↦ Real.log (|r| + 2) / (1 + r ^ 2)) (Iic (-1)) := by
    have hmap : Measure.map (fun r : ℝ ↦ -r) (volume.restrict (Ioi 1)) =
        volume.restrict (Iio (-1)) := by
      rw [show Ioi (1 : ℝ) = Neg.neg ⁻¹' Iio (-1) by ext x; simp,
        ← Measure.restrict_map measurable_neg measurableSet_Iio,
        Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hIio : IntegrableOn (fun r : ℝ ↦ Real.log (|r| + 2) / (1 + r ^ 2)) (Iio (-1)) := by
      rw [IntegrableOn, ← hmap,
        integrable_map_measure (hmap ▸ hcont.aestronglyMeasurable) measurable_neg.aemeasurable]
      exact hIoi.congr_fun (fun r _ ↦ by simp only [Function.comp_apply, abs_neg, neg_sq])
        measurableSet_Ioi
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Iic (-1) ∪ (Icc (-1) 1 ∪ Ioi 1) by
    ext r; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : r ≤ -1
    · exact Or.inl h1
    · by_cases h2 : r ≤ 1
      · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
      · exact Or.inr (Or.inr (by linarith))]
  exact hIic.union (hcont.continuousOn.integrableOn_Icc.union hIoi)

private lemma differentiableOn_digamma_re_pos :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have hΓ_an : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m, show (0 : ℝ) < z.re from hz]).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  exact fun z hz ↦ ((hΓ_an z hz).deriv.differentiableAt.div (hΓ_an z hz).differentiableAt
    (Complex.Gamma_ne_zero_of_re_pos hz)).differentiableWithinAt

private lemma continuous_gammaDigammaSum (hF : F.IsSelbergClass) {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun r : ℝ ↦ ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + (r : ℂ) * I) + F.gammaShift j) :=
  continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    (differentiableOn_digamma_re_pos.continuousOn.comp_continuous (by fun_prop) fun r ↦ by
      change 0 < ((F.gammaScale j : ℂ) * ((σ : ℂ) + (r : ℂ) * I) + F.gammaShift j).re
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_self, add_zero]
      linarith [mul_pos (hF.gammaScale_pos j) hσ, hF.gammaShift_re_nonneg j])

private lemma norm_gammaDigammaSum_le (hF : F.IsSelbergClass) {C_ψ : ℝ}
    (hdig : ∀ (j : Fin F.numGamma) (σ r : ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 →
      ‖Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ)) +
        F.gammaShift j)‖ ≤ C_ψ * Real.log (|r| + 2))
    {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (r : ℝ) :
    ‖∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + (r : ℂ) * I) + F.gammaShift j)‖ ≤
      (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ * Real.log (|r| + 2) := by
  calc ‖∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
          Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + (r : ℂ) * I) + F.gammaShift j)‖
      ≤ ∑ j : Fin F.numGamma, F.gammaScale j * (C_ψ * Real.log (|r| + 2)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hF.gammaScale_pos j),
            mul_comm (r : ℂ) I]
          exact mul_le_mul_of_nonneg_left (hdig j σ r hσ) (hF.gammaScale_pos j).le)
    _ = (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ * Real.log (|r| + 2) := by
        rw [← Finset.sum_mul, mul_assoc]

private lemma hasFiniteSupport_weilPrimeBranch (c : ℕ → ℂ) {u : ℝ → ℂ}
    (hu_supp : HasCompactSupport u) (ε : ℝ) (hε : |ε| = 1) :
    Function.HasFiniteSupport fun m : ℕ ↦ c m * u (ε * Real.log (m : ℝ)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset hu_supp
  refine (Finset.finite_toSet (Finset.range (⌊Real.exp R⌋₊ + 2))).subset fun m hm ↦ ?_
  rw [Function.mem_support] at hm; rw [Finset.coe_range, mem_Iio]; by_contra hle; push Not at hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_gt : R < Real.log (m : ℝ) := (Real.lt_log_iff_exp_lt hm_pos).mpr
    ((Nat.lt_floor_add_one (Real.exp R)).trans_le
      (by exact_mod_cast (by omega : ⌊Real.exp R⌋₊ + 1 ≤ m)))
  exact hm (by simp [hR (ε * Real.log (m : ℝ)) fun hmem ↦ by
    have habs : |ε * Real.log (m : ℝ)| ≤ R := abs_le.mpr hmem
    rw [abs_mul, hε, one_mul, abs_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))]
      at habs
    linarith])

private lemma norm_LSeries_term_eq (c : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    ‖LSeries.term c s n‖ = if n = 0 then 0 else ‖c n‖ * (n : ℝ) ^ (-s.re) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    simp [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]

private lemma norm_LSeries_le_tsum {c : ℕ → ℂ} {s : ℂ} (hs : s.re ≠ 0)
    (hsum : LSeriesSummable c s) :
    ‖LSeries c s‖ ≤ ∑' n : ℕ, ‖c n‖ * (n : ℝ) ^ (-s.re) :=
  (norm_tsum_le_tsum_norm hsum.norm).trans_eq (tsum_congr fun n ↦ by
    rw [norm_LSeries_term_eq]; rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (neg_ne_zero.mpr hs)]
    · simp [hn])

private lemma abscissaOfAbsConv_genVonMangoldt_le_one (hF : F.IsSelbergClass) :
    LSeries.abscissaOfAbsConv F.genVonMangoldt ≤ 1 := by
  have habs : LSeries.abscissaOfAbsConv F.logDerivCoeff ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
      hF.lSeriesSummable_logDerivCoeff (by simpa using hx)
  have hgen : F.genVonMangoldt = LSeries.logMul F.logDerivCoeff := by
    ext m; rw [genVonMangoldt_def, LSeries.logMul, mul_comm,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg m)]
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦ by
    rw [hgen]; exact LSeriesSummable_logMul_of_lt_re (lt_of_le_of_lt habs (by exact_mod_cast hx))

private noncomputable def weilArchKer (F : SelbergLFunction) (z : ℂ) : ℂ :=
  (F.poleOrder : ℂ) / z + (Real.log F.conductor : ℂ) +
    ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      Complex.digamma ((F.gammaScale j : ℂ) * z + F.gammaShift j)

private noncomputable def weilHalfLineKer (F : SelbergLFunction) (z : ℂ) : ℂ :=
  (F.poleOrder : ℂ) / z + (F.poleOrder : ℂ) / (z - 1) + (Real.log F.conductor : ℂ) +
    ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      Complex.digamma ((F.gammaScale j : ℂ) * z + F.gammaShift j)

private lemma norm_weilArchKer_le (hF : F.IsSelbergClass) {C_ψ : ℝ}
    (hdig : ∀ (j : Fin F.numGamma) (σ r : ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 →
      ‖Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ)) +
        F.gammaShift j)‖ ≤ C_ψ * Real.log (|r| + 2))
    {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (r : ℝ) :
    ‖weilArchKer F ((σ : ℂ) + (r : ℂ) * I)‖ ≤
      (4 * (F.poleOrder : ℝ) + 2 * |Real.log F.conductor| +
        (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ + 1) * Real.log (|r| + 2) := by
  dsimp only [weilArchKer]
  have hlog2 := one_le_two_mul_log_add_two r
  have hz_re : (1 / 2 : ℝ) ≤ ((σ : ℂ) + (r : ℂ) * I).re := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    exact hσ.1
  have h1 : ‖(F.poleOrder : ℂ) / ((σ : ℂ) + (r : ℂ) * I)‖ ≤ 2 * (F.poleOrder : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
      (hz_re.trans (Complex.re_le_norm _))).trans_eq (by ring)
  have h2 : ‖(Real.log F.conductor : ℂ)‖ ≤ |Real.log F.conductor| := by simp
  have h3 := norm_gammaDigammaSum_le hF hdig hσ r
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  have hmp : (2 * (F.poleOrder : ℝ) + |Real.log F.conductor|) * 1 ≤
      (2 * (F.poleOrder : ℝ) + |Real.log F.conductor|) * (2 * Real.log (|r| + 2)) :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) F.poleOrder, abs_nonneg (Real.log F.conductor), htri]

private lemma vertical_line_shift_holomorphic {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ {z : ℂ | 0 < z.re})
    (hφ_bd : ∃ C > 0, ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ r : ℝ,
      ‖φ ((σ : ℂ) + (r : ℂ) * I)‖ ≤ C * Real.log (|r| + 2) / (1 + r ^ 2)) :
    (∫ r : ℝ, φ ((2 : ℂ) + (r : ℂ) * I)) = ∫ r : ℝ, φ ((1 / 2 : ℂ) + (r : ℂ) * I) := by
  obtain ⟨C, hC, hbd⟩ := hφ_bd
  have hint_line : ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      Integrable fun r : ℝ ↦ φ ((σ : ℂ) + (r : ℂ) * I) := fun σ hσ ↦
    (integrable_log_abs_add_two_div_one_add_sq.const_mul C).mono'
      ((hφ_diff.continuousOn.comp_continuous (by fun_prop) fun r ↦ by
        simp; linarith [hσ.1]).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun r ↦ (hbd σ hσ r).trans_eq (by ring))
  have hrect : ∀ T : ℝ, (∫ x : ℝ in (1 / 2 : ℝ)..2, φ ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (1 / 2 : ℝ)..2, φ ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ r : ℝ in (-T)..T, φ ((2 : ℂ) + (r : ℂ) * I)) -
      I * (∫ r : ℝ in (-T)..T, φ ((1 / 2 : ℂ) + (r : ℂ) * I)) = 0 := fun T ↦ by
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn φ
      ((1 / 2 : ℝ) - (T : ℂ) * I) ((2 : ℝ) + (T : ℂ) * I) (hφ_diff.mono fun u hu ↦ by
        simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, sub_zero, add_re, add_zero, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2),
          mem_reProdIm, mem_Icc] at hu
        change (0 : ℝ) < u.re; linarith [hu.1.1])
    simpa [smul_eq_mul] using hc
  have hhoriz : ∀ (ε : ℝ), ε = 1 ∨ ε = -1 →
      Tendsto (fun T : ℝ ↦ ∫ x : ℝ in (1 / 2 : ℝ)..2, φ ((x : ℂ) + ((ε * T : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun ε hε ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (6 * C))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 4 * C * T ^ (-3 / 2 : ℝ)) fun x hx ↦ ?_).trans_eq
      (by rw [show |(2 : ℝ) - 1 / 2| = 3 / 2 by norm_num,
        show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]; ring)
    rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hx
    have habs_eT : |ε * T| = T := by
      rcases hε with rfl | rfl <;> simp [abs_of_pos (zero_lt_one.trans_le hT1)]
    refine (hbd x (Ioc_subset_Icc_self hx) (ε * T)).trans ?_
    rw [habs_eT, show (ε * T) ^ 2 = T ^ 2 by rcases hε with rfl | rfl <;> ring,
      div_le_iff₀ (by positivity)]
    calc C * Real.log (T + 2) ≤ C * (4 * T ^ (1 / 2 : ℝ)) := by
          gcongr; exact log_add_two_le_four_rpow_half hT1
      _ = 4 * C * (T ^ (-3 / 2 : ℝ) * T ^ (2 : ℝ)) := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hT1),
            show (-3 / 2 : ℝ) + 2 = 1 / 2 by norm_num]; ring
      _ ≤ 4 * C * T ^ (-3 / 2 : ℝ) * (1 + T ^ 2) := by
          rw [Real.rpow_two, ← mul_assoc (4 * C)]
          exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg T])
            (mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans hT1) _))
  have hlim := (((hhoriz (-1) (Or.inr rfl)).sub (hhoriz 1 (Or.inl rfl))).add
    ((MeasureTheory.intervalIntegral_tendsto_integral (hint_line 2 (by norm_num))
      tendsto_neg_atTop_atBot tendsto_id).const_mul I)).sub
    ((MeasureTheory.intervalIntegral_tendsto_integral (hint_line (1 / 2) (by norm_num))
      tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  simp only [neg_one_mul, one_mul, id_eq] at hlim
  push_cast at hlim
  have hlim' : Tendsto (fun T : ℝ ↦
      (∫ x : ℝ in (1 / 2 : ℝ)..2, φ ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (1 / 2 : ℝ)..2, φ ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ r : ℝ in (-T)..T, φ ((2 : ℂ) + (r : ℂ) * I)) -
      I * (∫ r : ℝ in (-T)..T, φ ((1 / 2 : ℂ) + (r : ℂ) * I))) atTop
      (𝓝 ((0 : ℂ) - 0 + I * (∫ r : ℝ, φ ((2 : ℂ) + (r : ℂ) * I)) -
        I * (∫ r : ℝ, φ ((1 / 2 : ℂ) + (r : ℂ) * I)))) := by
    refine hlim.congr fun T ↦ ?_
    push_cast
    rfl
  have heq0 : (0 : ℂ) - 0 + I * (∫ r : ℝ, φ ((2 : ℂ) + (r : ℂ) * I)) -
      I * (∫ r : ℝ, φ ((1 / 2 : ℂ) + (r : ℂ) * I)) = 0 :=
    tendsto_nhds_unique hlim' ((tendsto_const_nhds (x := (0 : ℂ))).congr fun T ↦ (hrect T).symm)
  have hI_mul : I * ((∫ r : ℝ, φ ((2 : ℂ) + (r : ℂ) * I)) -
      ∫ r : ℝ, φ ((1 / 2 : ℂ) + (r : ℂ) * I)) = 0 := by linear_combination heq0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hI_mul).resolve_left Complex.I_ne_zero)

private lemma intervalIntegral_inv_add_mul_I {a T : ℝ} (ha : a ≠ 0) :
    (∫ r : ℝ in (-T)..T, ((a : ℂ) + (r : ℂ) * I)⁻¹) =
      ((2 * Real.arctan (T / a) : ℝ) : ℂ) := by
  have hden_pos : ∀ r : ℝ, 0 < a ^ 2 + r ^ 2 := fun r ↦ by positivity
  have hdecomp : ∀ r : ℝ, ((a : ℂ) + (r : ℂ) * I)⁻¹ =
      ((a / (a ^ 2 + r ^ 2) : ℝ) : ℂ) + ((-r / (a ^ 2 + r ^ 2) : ℝ) : ℂ) * I := fun r ↦ by
    have hden : ((a : ℂ) ^ 2 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (hden_pos r).ne'
    refine inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right ?_); push_cast
    calc ((a : ℂ) / ((a : ℂ) ^ 2 + (r : ℂ) ^ 2) +
            (-(r : ℂ) / ((a : ℂ) ^ 2 + (r : ℂ) ^ 2)) * I) * ((a : ℂ) + (r : ℂ) * I)
        = (((a : ℂ) ^ 2 + (r : ℂ) ^ 2) - ((r : ℂ) ^ 2 * (I ^ 2 + 1))) /
            ((a : ℂ) ^ 2 + (r : ℂ) ^ 2) := by field_simp [hden]; ring
      _ = 1 := by simp [Complex.I_sq, hden]
  simp_rw [hdecomp]
  have hcont_re : Continuous fun r : ℝ ↦ a / (a ^ 2 + r ^ 2) :=
    continuous_const.div (by fun_prop) fun r ↦ (hden_pos r).ne'
  have hcont_im : Continuous fun r : ℝ ↦ -r / (a ^ 2 + r ^ 2) :=
    continuous_neg.div (by fun_prop) fun r ↦ (hden_pos r).ne'
  have hint_re : IntervalIntegrable (fun r : ℝ ↦ ((a / (a ^ 2 + r ^ 2) : ℝ) : ℂ)) volume (-T) T :=
    (Complex.continuous_ofReal.comp hcont_re).intervalIntegrable (-T) T
  have hint_im :
      IntervalIntegrable (fun r : ℝ ↦ ((-r / (a ^ 2 + r ^ 2) : ℝ) : ℂ) * I) volume (-T) T :=
    ((Complex.continuous_ofReal.comp hcont_im).mul continuous_const).intervalIntegrable (-T) T
  rw [intervalIntegral.integral_add hint_re hint_im,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal]
  have hre_int : (∫ r : ℝ in (-T)..T, a / (a ^ 2 + r ^ 2)) = 2 * Real.arctan (T / a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ Real.arctan (t / a))
      (fun r _ ↦ by simpa [add_comm (r ^ 2)] using Real.hasDerivAt_arctan_div ha r)
      (hcont_re.intervalIntegrable (-T) T), neg_div, Real.arctan_neg]; ring
  have him_int : (∫ r : ℝ in (-T)..T, -r / (a ^ 2 + r ^ 2)) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (fun r : ℝ ↦ -r / (a ^ 2 + r ^ 2))
    simp only [neg_neg, neg_sq] at hneg
    have hsub : (∫ r : ℝ in (-T)..T, r / (a ^ 2 + r ^ 2)) =
        -(∫ r : ℝ in (-T)..T, -r / (a ^ 2 + r ^ 2)) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun r _ ↦ by ring
    linarith
  simp [hre_int, him_int]

private lemma integrable_bilatFourier_div_sub_one {u : ℝ → ℂ}
    (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) {σ : ℝ} (hσ : σ = 2 ∨ σ = 1 / 2) :
    Integrable fun r : ℝ ↦ bilatFourier u ((σ : ℂ) + (r : ℂ) * I) *
      (((σ : ℂ) + (r : ℂ) * I) - 1)⁻¹ := by
  obtain ⟨C_u, hC_u, hdecay⟩ :=
    exists_norm_bilatFourier_le_div_one_add_sq hu_diff hu_supp (σ₀ := 2) (by norm_num)
  have hσ_abs : |σ| ≤ 2 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_half : (1 / 2 : ℝ) ≤ |σ - 1| := by rcases hσ with rfl | rfl <;> norm_num
  have hne1 : ∀ r : ℝ, ((σ : ℂ) + (r : ℂ) * I) - 1 ≠ 0 := fun r h ↦ by
    have := congrArg Complex.re h; simp at this; rcases hσ with rfl | rfl <;> linarith
  refine ((integrable_inv_one_add_sq.const_mul (2 * C_u)).mono'
    (((differentiable_bilatFourier hu_diff hu_supp).continuous.comp (by fun_prop)).mul
      ((continuous_const.div (by fun_prop) hne1).congr fun r ↦ one_div _)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_))
  rw [norm_mul, norm_inv]
  have hden : 1 / 2 ≤ ‖(σ : ℂ) + (r : ℂ) * I - 1‖ := hσ_half.trans
    (by simpa using Complex.abs_re_le_norm ((σ : ℂ) + (r : ℂ) * I - 1))
  calc ‖bilatFourier u ((σ : ℂ) + (r : ℂ) * I)‖ * ‖(σ : ℂ) + (r : ℂ) * I - 1‖⁻¹
      ≤ (C_u / (1 + r ^ 2)) * (1 / 2)⁻¹ :=
        mul_le_mul (by simpa using hdecay ((σ : ℂ) + (r : ℂ) * I) (by simpa using hσ_abs))
          (inv_anti₀ (by norm_num) hden) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    _ = 2 * C_u * (1 + r ^ 2)⁻¹ := by ring

private lemma integral_bilatFourier_div_sub_one_eq {u : ℝ → ℂ}
    (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) :
    (∫ r : ℝ, bilatFourier u ((2 : ℂ) + (r : ℂ) * I) * (((2 : ℂ) + (r : ℂ) * I) - 1)⁻¹) =
      2 * (Real.pi : ℂ) * bilatFourier u 1 +
        ∫ r : ℝ, bilatFourier u ((1 / 2 : ℂ) + (r : ℂ) * I) *
          (((1 / 2 : ℂ) + (r : ℂ) * I) - 1)⁻¹ := by
  obtain ⟨C_u, hC_u, hdecay⟩ :=
    exists_norm_bilatFourier_le_div_one_add_sq hu_diff hu_supp (σ₀ := 2) (by norm_num)
  let g : ℂ → ℂ := dslope (bilatFourier u) 1
  have hg_diff : Differentiable ℂ g := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      (differentiableOn_univ.mpr (differentiable_bilatFourier hu_diff hu_supp)))
  have hg_split : ∀ z : ℂ, z ≠ 1 →
      g z = bilatFourier u z * (z - 1)⁻¹ - bilatFourier u 1 * (z - 1)⁻¹ := fun z hz ↦ by
    have h1 := sub_smul_dslope (bilatFourier u) 1 z; rw [smul_eq_mul] at h1
    rw [← sub_mul, eq_mul_inv_iff_mul_eq₀ (sub_ne_zero.mpr hz), mul_comm]; exact h1
  have hrect : ∀ T : ℝ, (∫ x : ℝ in (1 / 2 : ℝ)..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (1 / 2 : ℝ)..2, g ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ r : ℝ in (-T)..T, g ((2 : ℂ) + (r : ℂ) * I)) -
      I * (∫ r : ℝ in (-T)..T, g ((1 / 2 : ℂ) + (r : ℂ) * I)) = 0 := fun T ↦ by
    simpa [smul_eq_mul] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      ((1 / 2 : ℝ) - (T : ℂ) * I) ((2 : ℝ) + (T : ℂ) * I) hg_diff.differentiableOn
  have hhoriz : ∀ (ε : ℝ), ε = 1 ∨ ε = -1 →
      Tendsto (fun T : ℝ ↦ ∫ x : ℝ in (1 / 2 : ℝ)..2, g ((x : ℂ) + ((ε * T : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun ε hε ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (2 * (C_u + ‖bilatFourier u 1‖)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (C_u + ‖bilatFourier u 1‖) * T⁻¹) fun x hx ↦ ?_).trans
      (by rw [show |(2 : ℝ) - 1 / 2| = 3 / 2 by norm_num]
          nlinarith [show 0 ≤ (C_u + ‖bilatFourier u 1‖) * T⁻¹ by positivity])
    rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hx
    have hne1 : (x : ℂ) + ((ε * T : ℝ) : ℂ) * I ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, Complex.one_im, zero_add] at him
      rcases mul_eq_zero.mp (by linear_combination him : ε * T = 0) with h0 | h0 <;>
        rcases hε with rfl | rfl <;> linarith
    rw [hg_split _ hne1, ← sub_mul, norm_mul, norm_inv]
    have hT_le : T ≤ ‖(x : ℂ) + ((ε * T : ℝ) : ℂ) * I - 1‖ := by
      have him := Complex.abs_im_le_norm ((x : ℂ) + ((ε * T : ℝ) : ℂ) * I - 1)
      have him_eq : ((x : ℂ) + ((ε * T : ℝ) : ℂ) * I - 1).im = ε * T := by
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero,
          Complex.one_im, sub_zero, zero_add]
      rw [him_eq] at him
      rcases hε with rfl | rfl
      · simpa only [one_mul, abs_of_pos (zero_lt_one.trans_le hT1)] using him
      · simpa only [neg_one_mul, abs_neg, abs_of_pos (zero_lt_one.trans_le hT1)] using him
    have hub : ‖bilatFourier u ((x : ℂ) + ((ε * T : ℝ) : ℂ) * I)‖ ≤ C_u :=
      (hdecay _ (by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).trans
        (div_le_self hC_u.le (by nlinarith [sq_nonneg (((x : ℂ) + ((ε * T : ℝ) : ℂ) * I).im)]))
    exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add_left hub _))
      (inv_anti₀ (zero_lt_one.trans_le hT1) hT_le) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  have hv_split : ∀ (σ a T : ℝ), σ = 2 ∨ σ = 1 / 2 → a = σ - 1 →
      (∫ r : ℝ in (-T)..T, g ((σ : ℂ) + (r : ℂ) * I)) =
        (∫ r : ℝ in (-T)..T, bilatFourier u ((σ : ℂ) + (r : ℂ) * I) *
          (((σ : ℂ) + (r : ℂ) * I) - 1)⁻¹) -
          bilatFourier u 1 * ((2 * Real.arctan (T / a) : ℝ) : ℂ) := fun σ a T hσ ha ↦ by
    have ha0 : a ≠ 0 := by rcases hσ with rfl | rfl <;> linarith
    have hne_a : ∀ r : ℝ, (a : ℂ) + (r : ℂ) * I ≠ 0 := fun r h ↦ by
      have := congrArg Complex.re h; simp [ha0] at this
    have hcongr : (∫ r : ℝ in (-T)..T, g ((σ : ℂ) + (r : ℂ) * I)) =
        ∫ r : ℝ in (-T)..T, (bilatFourier u ((σ : ℂ) + (r : ℂ) * I) *
          (((σ : ℂ) + (r : ℂ) * I) - 1)⁻¹ - bilatFourier u 1 * (((a : ℂ) + (r : ℂ) * I)⁻¹)) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hne1 : (σ : ℂ) + (r : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; rcases hσ with rfl | rfl <;> linarith
      rw [hg_split _ hne1, show (σ : ℂ) + (r : ℂ) * I - 1 = (a : ℂ) + (r : ℂ) * I by
        rw [ha]; push_cast; ring]
    rw [hcongr, intervalIntegral.integral_sub
      (integrable_bilatFourier_div_sub_one hu_diff hu_supp hσ).intervalIntegrable
      ((((continuous_const.div (by fun_prop) hne_a).congr
        fun r ↦ one_div _).intervalIntegrable (-T) T).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral_inv_add_mul_I ha0]
  have hlim_r : Tendsto (fun T : ℝ ↦ ∫ r : ℝ in (-T)..T, g ((2 : ℂ) + (r : ℂ) * I)) atTop
      (𝓝 ((∫ r : ℝ, bilatFourier u ((2 : ℂ) + (r : ℂ) * I) * (((2 : ℂ) + (r : ℂ) * I) - 1)⁻¹) -
        bilatFourier u 1 * (Real.pi : ℂ))) := by
    have hv_r : ∀ T : ℝ, ∫ r : ℝ in (-T)..T, g ((2 : ℂ) + (r : ℂ) * I) =
        (∫ r : ℝ in (-T)..T, bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
          (((2 : ℂ) + (r : ℂ) * I) - 1)⁻¹) -
          bilatFourier u 1 * ((2 * Real.arctan (T / 1) : ℝ) : ℂ) := fun T ↦ by
      simpa using hv_split 2 1 T (Or.inl rfl) (by norm_num)
    simp_rw [hv_r]
    refine (MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_bilatFourier_div_sub_one hu_diff hu_supp (Or.inl rfl))
      tendsto_neg_atTop_atBot tendsto_id).sub ?_
    have hat : Tendsto (fun T : ℝ ↦ ((2 * Real.arctan (T / 1) : ℝ) : ℂ)) atTop
        (𝓝 (Real.pi : ℂ)) := by
      rw [show (Real.pi : ℂ) = ((2 * (Real.pi / 2) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2).congr
          fun T ↦ by simp)
    exact hat.const_mul _
  have hlim_l : Tendsto (fun T : ℝ ↦ ∫ r : ℝ in (-T)..T, g ((1 / 2 : ℂ) + (r : ℂ) * I)) atTop
      (𝓝 ((∫ r : ℝ, bilatFourier u ((1 / 2 : ℂ) + (r : ℂ) * I) *
        (((1 / 2 : ℂ) + (r : ℂ) * I) - 1)⁻¹) - bilatFourier u 1 * (-(Real.pi : ℂ)))) := by
    have hv_l : ∀ T : ℝ, ∫ r : ℝ in (-T)..T, g ((1 / 2 : ℂ) + (r : ℂ) * I) =
        (∫ r : ℝ in (-T)..T, bilatFourier u ((1 / 2 : ℂ) + (r : ℂ) * I) *
          (((1 / 2 : ℂ) + (r : ℂ) * I) - 1)⁻¹) -
          bilatFourier u 1 * ((2 * Real.arctan (T / (-1 / 2)) : ℝ) : ℂ) := fun T ↦ by
      simpa using hv_split (1 / 2) (-1 / 2) T (Or.inr rfl) (by norm_num)
    simp_rw [hv_l]
    have hl_base := MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_bilatFourier_div_sub_one hu_diff hu_supp (Or.inr rfl))
      tendsto_neg_atTop_atBot tendsto_id
    push_cast at hl_base
    refine hl_base.sub ?_
    have hat : Tendsto (fun T : ℝ ↦ ((2 * Real.arctan (T / (-1 / 2)) : ℝ) : ℂ)) atTop
        (𝓝 (-(Real.pi : ℂ))) := by
      rw [show -(Real.pi : ℂ) = ((-(2 * (Real.pi / 2)) : ℝ) : ℂ) by push_cast; ring]
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      exact (((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Tendsto.const_mul_atTop zero_lt_two tendsto_id)).const_mul 2).neg.congr fun T ↦ by
        simp only [Function.comp_apply, id_eq]
        rw [show T / (-1 / 2) = -(2 * T) by ring, Real.arctan_neg]; ring
    exact hat.const_mul _
  have htot := (((hhoriz (-1) (Or.inr rfl)).sub (hhoriz 1 (Or.inl rfl))).add
    (hlim_r.const_mul I)).sub (hlim_l.const_mul I)
  simp only [neg_one_mul, one_mul] at htot
  have htot' : Tendsto (fun T : ℝ ↦
      (∫ x : ℝ in (1 / 2 : ℝ)..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (1 / 2 : ℝ)..2, g ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ r : ℝ in (-T)..T, g ((2 : ℂ) + (r : ℂ) * I)) -
      I * (∫ r : ℝ in (-T)..T, g ((1 / 2 : ℂ) + (r : ℂ) * I))) atTop
      (𝓝 ((0 : ℂ) - 0 + I * ((∫ r : ℝ, bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
        (((2 : ℂ) + (r : ℂ) * I) - 1)⁻¹) - bilatFourier u 1 * (Real.pi : ℂ)) -
      I * ((∫ r : ℝ, bilatFourier u ((1 / 2 : ℂ) + (r : ℂ) * I) *
        (((1 / 2 : ℂ) + (r : ℂ) * I) - 1)⁻¹) - bilatFourier u 1 * (-(Real.pi : ℂ))))) := by
    refine htot.congr fun T ↦ ?_; push_cast; rfl
  have heq0 := tendsto_nhds_unique htot' ((tendsto_const_nhds (x := (0 : ℂ))).congr fun T ↦
    (hrect T).symm)
  have hI_mul : I * ((∫ r : ℝ, bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
      (((2 : ℂ) + (r : ℂ) * I) - 1)⁻¹) -
      (2 * (Real.pi : ℂ) * bilatFourier u 1 +
        ∫ r : ℝ, bilatFourier u ((1 / 2 : ℂ) + (r : ℂ) * I) *
          (((1 / 2 : ℂ) + (r : ℂ) * I) - 1)⁻¹)) = 0 := by linear_combination heq0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hI_mul).resolve_left Complex.I_ne_zero)

private lemma integral_bilatFourier_LSeries_genVonMangoldt (hF : F.IsSelbergClass)
    {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) :
    (∫ r : ℝ, bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
        LSeries F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I)) =
      2 * (Real.pi : ℂ) * ∑' m : ℕ,
        (F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ)) := by
  obtain ⟨C_u, _, hdecay⟩ :=
    exists_norm_bilatFourier_le_div_one_add_sq hu_diff hu_supp (σ₀ := 2) (by norm_num)
  let Φ : ℕ → ℝ → ℂ := fun m r ↦
    bilatFourier u ((2 : ℂ) + (r : ℂ) * I) * LSeries.term F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I) m
  have hsum_line : ∀ r : ℝ, LSeriesSummable F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I) := fun r ↦
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (lt_of_le_of_lt (abscissaOfAbsConv_genVonMangoldt_le_one hF)
        (by
          simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact_mod_cast (by norm_num : (1 : ℝ) < 2)))
  have hsum2 : LSeriesSummable F.genVonMangoldt 2 := by simpa using hsum_line 0
  have hΦ_int : ∀ m : ℕ, Integrable (Φ m) := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [Φ]
    · have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hterm_cont : Continuous fun r : ℝ ↦
          LSeries.term F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I) m := by
        simp only [LSeries.term_of_ne_zero hm]
        exact continuous_const.div ((continuous_const.cpow (by fun_prop)) fun _ ↦
          Complex.mem_slitPlane_iff.mpr (Or.inl (by
            simp only [Complex.natCast_re]
            exact Nat.cast_pos.mpr (by omega))))
          fun r ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hm_ne)
      refine ((integrable_inv_one_add_sq.const_mul (C_u * ‖F.genVonMangoldt m‖)).mono'
        (((differentiable_bilatFourier hu_diff hu_supp).continuous.comp (by fun_prop)).mul
          hterm_cont).aestronglyMeasurable
        (Filter.Eventually.of_forall fun r ↦ ?_))
      dsimp only [Φ]
      rw [norm_mul, norm_LSeries_term_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      simp only [add_re, re_ofNat, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      have hrpow_le : (m : ℝ) ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (by omega)) (by norm_num)
      calc ‖bilatFourier u ((2 : ℂ) + (r : ℂ) * I)‖ * (‖F.genVonMangoldt m‖ * (m : ℝ) ^ (-2 : ℝ))
          ≤ (C_u / (1 + r ^ 2)) * (‖F.genVonMangoldt m‖ * 1) :=
            mul_le_mul (by simpa using hdecay ((2 : ℂ) + (r : ℂ) * I) (by norm_num))
              (mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)) (by positivity) (by positivity)
        _ = C_u * ‖F.genVonMangoldt m‖ * (1 + r ^ 2)⁻¹ := by ring
  have hΦ_norm_sum : Summable fun m : ℕ ↦ ∫ r : ℝ, ‖Φ m r‖ := by
    refine (hsum2.norm.mul_left (C_u * ∫ r : ℝ, (1 + r ^ 2)⁻¹)).of_nonneg_of_le
      (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    have hbd_r : ∀ r : ℝ, ‖Φ m r‖ ≤ ‖LSeries.term F.genVonMangoldt 2 m‖ * (C_u * (1 + r ^ 2)⁻¹) :=
      fun r ↦ by
        dsimp only [Φ]; rw [norm_mul, norm_LSeries_term_eq, norm_LSeries_term_eq]
        rcases eq_or_ne m 0 with rfl | hm
        · simp
        · simp only [hm, ↓reduceIte, add_re, re_ofNat, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero]
          calc ‖bilatFourier u ((2 : ℂ) + (r : ℂ) * I)‖ *
                (‖F.genVonMangoldt m‖ * (m : ℝ) ^ (-2 : ℝ))
              ≤ (C_u / (1 + r ^ 2)) * (‖F.genVonMangoldt m‖ * (m : ℝ) ^ (-2 : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (by simpa using hdecay ((2 : ℂ) + (r : ℂ) * I) (by norm_num)) (by positivity)
            _ = _ := by ring
    exact (integral_mono (hΦ_int m).norm (integrable_inv_one_add_sq.const_mul _ |>.const_mul _)
      hbd_r).trans_eq (by rw [integral_const_mul, integral_const_mul]; ring)
  have hΦ_eval : ∀ m : ℕ, (∫ r : ℝ, Φ m r) =
      2 * (Real.pi : ℂ) * ((F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ))) :=
    fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [Φ]
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        let v : ℝ → ℂ := fun x ↦ u x * Complex.exp (((3 / 2 : ℝ) : ℂ) * (x : ℂ))
        have hinv_v := bilatFourier_inversion (contDiff_mul_exp hu_diff (3 / 2)) hu_supp.mul_right
          (Real.log (m : ℝ))
        have h2pi_ne : 2 * (Real.pi : ℂ) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        have hint_v : (∫ r : ℝ, bilatFourier v (1 / 2 + Complex.I * (r : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (Real.log (m : ℝ) : ℂ))) =
            2 * (Real.pi : ℂ) * (u (Real.log (m : ℝ)) *
              Complex.exp (((3 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ))) := by
          dsimp only [v]; rw [← hinv_v, ← mul_assoc, mul_one_div_cancel h2pi_ne, one_mul]
        have hlogm : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hm_pos.le]
        have hpow_half : ((m : ℂ) ^ (1 / 2 : ℂ))⁻¹ =
            Complex.exp (-((1 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero hm_ne, ← Complex.exp_neg, hlogm]; congr 1; push_cast; ring
        have hterm_eq : ∀ r : ℝ, Φ m r =
            (F.genVonMangoldt m * Complex.exp (-((3 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ)) *
              ((m : ℂ) ^ (1 / 2 : ℂ))⁻¹) *
            (bilatFourier v (1 / 2 + Complex.I * (r : ℂ)) *
              Complex.exp (-Complex.I * (r : ℂ) * (Real.log (m : ℝ) : ℂ))) := fun r ↦ by
          dsimp only [Φ]; rw [LSeries.term_of_ne_zero hm]
          have hbf : bilatFourier u ((2 : ℂ) + (r : ℂ) * I) =
              bilatFourier v (1 / 2 + Complex.I * (r : ℂ)) := by
            dsimp only [v]
            convert (bilatFourier_exp_mul u (3 / 2) (1 / 2 + Complex.I * (r : ℂ))).symm using 2
            push_cast; ring
          rw [div_eq_mul_inv, hpow_half, hbf, Complex.cpow_def_of_ne_zero hm_ne,
            ← Complex.exp_neg, hlogm]
          calc bilatFourier v (1 / 2 + Complex.I * (r : ℂ)) *
                (F.genVonMangoldt m *
                  Complex.exp (-((Real.log (m : ℝ) : ℂ) * ((2 : ℂ) + (r : ℂ) * I))))
              = F.genVonMangoldt m * bilatFourier v (1 / 2 + Complex.I * (r : ℂ)) *
                  Complex.exp (-((Real.log (m : ℝ) : ℂ) * ((2 : ℂ) + (r : ℂ) * I))) := by ring
            _ = F.genVonMangoldt m * bilatFourier v (1 / 2 + Complex.I * (r : ℂ)) *
                  Complex.exp (-((3 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) +
                    (-((1 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) +
                      -Complex.I * (r : ℂ) * (Real.log (m : ℝ) : ℂ))) := by
                congr 2; push_cast; ring
            _ = _ := by rw [Complex.exp_add, Complex.exp_add]; ring
        simp_rw [hterm_eq]; rw [integral_const_mul, hint_v, div_eq_mul_inv]
        calc F.genVonMangoldt m * Complex.exp (-((3 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ)) *
              ((m : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
              (2 * (Real.pi : ℂ) * (u (Real.log (m : ℝ)) *
                Complex.exp (((3 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ))))
            = 2 * (Real.pi : ℂ) * ((F.genVonMangoldt m * ((m : ℂ) ^ (1 / 2 : ℂ))⁻¹) *
                u (Real.log (m : ℝ)) *
                (Complex.exp (-((3 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ)) *
                  Complex.exp (((3 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ)))) := by ring
          _ = _ := by
              rw [← Complex.exp_add,
                show -((3 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) +
                  ((3 / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) = 0 by ring,
                Complex.exp_zero, mul_one, ← div_eq_mul_inv]
  have hcongr : (fun r : ℝ ↦ bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
      LSeries F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I)) = fun r : ℝ ↦ ∑' m : ℕ, Φ m r := by
    ext r; rw [LSeries, ← tsum_mul_left]
  rw [hcongr, ← MeasureTheory.integral_tsum_of_summable_integral_norm hΦ_int hΦ_norm_sum]
  simp_rw [hΦ_eval]; rw [tsum_mul_left]

private noncomputable def rightLineIntegral (F : SelbergLFunction) (u : ℝ → ℂ) : ℂ :=
  ∫ r : ℝ, bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
    logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I)

private lemma rightLineIntegral_eq (hF : F.IsSelbergClass)
    {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) :
    rightLineIntegral F u =
      2 * (Real.pi : ℂ) * ((F.poleOrder : ℂ) * bilatFourier u 1 -
        ∑' m : ℕ, (F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ))) +
      ∫ r : ℝ, bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
        weilHalfLineKer F (1 / 2 + Complex.I * (r : ℂ)) := by
  obtain ⟨C_u, hC_u, hdecay⟩ :=
    exists_norm_bilatFourier_le_div_one_add_sq hu_diff hu_supp (σ₀ := 2) (by norm_num)
  obtain ⟨C_ψ, hC_ψ, hdig⟩ := exists_norm_digamma_gammaParam_le_log hF
  set K_arch : ℝ := 4 * (F.poleOrder : ℝ) + 2 * |Real.log F.conductor| +
    (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ + 1
  have hK_pos : 0 < K_arch := by
    dsimp only [K_arch]
    have hsum_nn : 0 ≤ (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ :=
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ (hF.gammaScale_pos j).le) hC_ψ.le
    linarith [Nat.cast_nonneg (α := ℝ) F.poleOrder, abs_nonneg (Real.log F.conductor)]
  let φ_arch : ℂ → ℂ := fun z ↦ bilatFourier u z * weilArchKer F z
  have hφ_bd : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ r : ℝ,
      ‖φ_arch ((σ : ℂ) + (r : ℂ) * I)‖ ≤ C_u * K_arch * Real.log (|r| + 2) / (1 + r ^ 2) :=
    fun σ hσ r ↦ by
      dsimp only [φ_arch]; rw [norm_mul]
      have hσ_abs : |σ| ≤ 2 := abs_le.mpr ⟨by linarith [hσ.1], hσ.2⟩
      exact (mul_le_mul (by simpa using hdecay ((σ : ℂ) + (r : ℂ) * I) (by simpa using hσ_abs))
        (norm_weilArchKer_le hF hdig hσ r) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hshift_arch : (∫ r : ℝ, φ_arch ((2 : ℂ) + (r : ℂ) * I)) =
      ∫ r : ℝ, φ_arch ((1 / 2 : ℂ) + (r : ℂ) * I) := by
    refine vertical_line_shift_holomorphic ?_ ⟨C_u * K_arch, by positivity, hφ_bd⟩
    intro z (hz : 0 < z.re)
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; linarith
    have hγ_diff : ∀ j : Fin F.numGamma,
        DifferentiableAt ℂ
          (fun w ↦ Complex.digamma ((F.gammaScale j : ℂ) * w + F.gammaShift j)) z :=
      fun j ↦ ((differentiableOn_digamma_re_pos.analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_re) _ (by
          change 0 < ((F.gammaScale j : ℂ) * z + F.gammaShift j).re
          simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          linarith [mul_pos (hF.gammaScale_pos j) hz, hF.gammaShift_re_nonneg j])
        ).differentiableAt).comp z (by fun_prop)
    exact ((differentiable_bilatFourier hu_diff hu_supp z).mul
      (((differentiableAt_const _).div differentiableAt_id hz0).add
        (differentiableAt_const _) |>.add
        (DifferentiableAt.fun_sum fun j _ ↦ (hγ_diff j).const_mul _))).differentiableWithinAt
  have hint_arch : ∀ (σ : ℝ), σ = 2 ∨ σ = 1 / 2 →
      Integrable fun r : ℝ ↦ φ_arch ((σ : ℂ) + (r : ℂ) * I) := fun σ hσ ↦ by
    have hσ_mem : σ ∈ Icc (1 / 2 : ℝ) 2 := by rcases hσ with rfl | rfl <;> norm_num
    have hz0 : ∀ r : ℝ, (σ : ℂ) + (r : ℂ) * I ≠ 0 := fun r h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [hσ_mem.1]
    refine (integrable_log_abs_add_two_div_one_add_sq.const_mul (C_u * K_arch)).mono'
      (((differentiable_bilatFourier hu_diff hu_supp).continuous.comp (by fun_prop)).mul
        (((continuous_const.div (by fun_prop) hz0).add continuous_const).add
          (continuous_gammaDigammaSum hF (by linarith [hσ_mem.1])))
      ).aestronglyMeasurable (Filter.Eventually.of_forall fun r ↦ (hφ_bd σ hσ_mem r).trans_eq
        (by ring))
  have hint_pole1 : ∀ (σ : ℝ), σ = 2 ∨ σ = 1 / 2 →
      Integrable fun r : ℝ ↦ (F.poleOrder : ℂ) *
        (bilatFourier u ((σ : ℂ) + (r : ℂ) * I) * (((σ : ℂ) + (r : ℂ) * I) - 1)⁻¹) := fun σ hσ ↦
    (integrable_bilatFourier_div_sub_one hu_diff hu_supp hσ).const_mul _
  have hint_L : Integrable fun r : ℝ ↦ bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
      LSeries F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I) := by
    have habs_gen := abscissaOfAbsConv_genVonMangoldt_le_one hF
    set C_L : ℝ := ∑' m : ℕ, ‖F.genVonMangoldt m‖ * (m : ℝ) ^ (-2 : ℝ)
    have hsum_line : ∀ r : ℝ, LSeriesSummable F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I) := fun r ↦
      LSeriesSummable_of_abscissaOfAbsConv_lt_re
        (lt_of_le_of_lt habs_gen (by
          simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact_mod_cast (by norm_num : (1 : ℝ) < 2)))
    have hL_meas : AEStronglyMeasurable
        (fun r : ℝ ↦ LSeries F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I)) volume := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (N : ℕ) (r : ℝ) ↦
        ∑ m ∈ Finset.range N, LSeries.term F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I) m)
        (fun N ↦ (continuous_finsetSum _ fun m _ ↦ by
          rcases eq_or_ne m 0 with rfl | hm
          · simp [continuous_const]
          · have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
            simp only [LSeries.term_of_ne_zero hm]
            exact continuous_const.div ((continuous_const.cpow (by fun_prop)) fun _ ↦
              Complex.mem_slitPlane_iff.mpr (Or.inl (by
                simp only [Complex.natCast_re]
                exact Nat.cast_pos.mpr (by omega))))
              fun r ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hm_ne)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun r ↦ (hsum_line r).hasSum.tendsto_sum_nat)
    refine ((integrable_inv_one_add_sq.const_mul (C_u * C_L)).mono'
      (((differentiable_bilatFourier hu_diff hu_supp).continuous.comp
        (by fun_prop)).aestronglyMeasurable.mul hL_meas)
      (Filter.Eventually.of_forall fun r ↦ ?_))
    rw [norm_mul]
    have hL_bd : ‖LSeries F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I)‖ ≤ C_L :=
      (norm_LSeries_le_tsum (by simp) (hsum_line r)).trans_eq
        (tsum_congr fun m ↦ by simp)
    exact (mul_le_mul (by simpa using hdecay ((2 : ℂ) + (r : ℂ) * I) (by norm_num))
      hL_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hcongr_r : rightLineIntegral F u =
      ∫ r : ℝ, (φ_arch ((2 : ℂ) + (r : ℂ) * I) +
        (F.poleOrder : ℂ) * (bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
          (((2 : ℂ) + (r : ℂ) * I) - 1)⁻¹) -
        bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
          LSeries F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I)) := by
    dsimp only [rightLineIntegral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [hF.logDeriv_xiFunction_eq_of_one_lt_re (by simp : (1 : ℝ) < ((2 : ℂ) + (r : ℂ) * I).re)]
    dsimp only [φ_arch, weilArchKer]; rw [div_eq_mul_inv]; ring
  have hint_a2 : Integrable (fun r : ℝ ↦ φ_arch ((2 : ℂ) + (r : ℂ) * I)) volume := by
    simpa using hint_arch 2 (Or.inl rfl)
  have hint_p2 : Integrable (fun r : ℝ ↦ (F.poleOrder : ℂ) *
      (bilatFourier u ((2 : ℂ) + (r : ℂ) * I) * (((2 : ℂ) + (r : ℂ) * I) - 1)⁻¹)) volume := by
    simpa using hint_pole1 2 (Or.inl rfl)
  have hint_ap2 : Integrable (fun r : ℝ ↦ φ_arch ((2 : ℂ) + (r : ℂ) * I) +
      (F.poleOrder : ℂ) * (bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
        (((2 : ℂ) + (r : ℂ) * I) - 1)⁻¹)) volume := hint_a2.add hint_p2
  have hint_sub_eq : (∫ r : ℝ, (φ_arch ((2 : ℂ) + (r : ℂ) * I) +
        (F.poleOrder : ℂ) * (bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
          (((2 : ℂ) + (r : ℂ) * I) - 1)⁻¹) -
        bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
          LSeries F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I))) =
      ((∫ r : ℝ, φ_arch ((2 : ℂ) + (r : ℂ) * I)) +
        ∫ r : ℝ, (F.poleOrder : ℂ) * (bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
          (((2 : ℂ) + (r : ℂ) * I) - 1)⁻¹)) -
        ∫ r : ℝ, bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
          LSeries F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I) := by
    rw [integral_sub hint_ap2 hint_L, integral_add hint_a2 hint_p2]
  rw [hcongr_r, hint_sub_eq, integral_const_mul, hshift_arch,
    integral_bilatFourier_div_sub_one_eq hu_diff hu_supp,
    integral_bilatFourier_LSeries_genVonMangoldt hF hu_diff hu_supp]
  have hcongr_half : (∫ r : ℝ, φ_arch ((1 / 2 : ℂ) + (r : ℂ) * I)) +
      (F.poleOrder : ℂ) * ∫ r : ℝ, bilatFourier u ((1 / 2 : ℂ) + (r : ℂ) * I) *
        (((1 / 2 : ℂ) + (r : ℂ) * I) - 1)⁻¹ =
      ∫ r : ℝ, bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
        weilHalfLineKer F (1 / 2 + Complex.I * (r : ℂ)) := by
    rw [← integral_const_mul, ← integral_add (by simpa using hint_arch (1 / 2) (Or.inr rfl))
      (by simpa using hint_pole1 (1 / 2) (Or.inr rfl))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only [φ_arch, weilArchKer, weilHalfLineKer]
    rw [show (1 / 2 : ℂ) + (r : ℂ) * I = 1 / 2 + Complex.I * (r : ℂ) by ring, div_eq_mul_inv]
    ring
  linear_combination hcongr_half

private lemma integrable_bilatFourier_mul_logDeriv_xi_two (hF : F.IsSelbergClass)
    {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) :
    Integrable fun r : ℝ ↦ bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
      logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I) := by
  obtain ⟨C_u, hC_u, hdecay⟩ :=
    exists_norm_bilatFourier_le_div_one_add_sq hu_diff hu_supp (σ₀ := 2) (by norm_num)
  obtain ⟨C_ψ, hC_ψ, hdig⟩ := exists_norm_digamma_gammaParam_le_log hF
  have habs_gen := abscissaOfAbsConv_genVonMangoldt_le_one hF
  set C_L : ℝ := ∑' m : ℕ, ‖F.genVonMangoldt m‖ * (m : ℝ) ^ (-2 : ℝ)
  set K : ℝ := 2 * (2 * (F.poleOrder : ℝ) + |Real.log F.conductor| + C_L) +
    (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ
  have hcont_ld : Continuous fun r : ℝ ↦ logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I) := by
    simp only [logDeriv_apply]
    refine ((hF.xiEntire.contDiff.continuous_deriv le_rfl).comp (by fun_prop)).div
      (hF.xiEntire.continuous.comp (by fun_prop)) fun r ↦
      hF.xiFunction_ne_zero_of_one_lt_re (by simp)
  refine (integrable_log_abs_add_two_div_one_add_sq.const_mul (C_u * K)).mono'
    (((differentiable_bilatFourier hu_diff hu_supp).continuous.comp (by fun_prop)).mul
      hcont_ld).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [norm_mul]; have hlog2 := one_le_two_mul_log_add_two r
  have hld_bd : ‖logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I)‖ ≤ K * Real.log (|r| + 2) := by
    rw [hF.logDeriv_xiFunction_eq_of_one_lt_re (by simp : (1 : ℝ) < ((2 : ℂ) + (r : ℂ) * I).re)]
    have h1 : ‖(F.poleOrder : ℂ) / ((2 : ℂ) + (r : ℂ) * I)‖ ≤ (F.poleOrder : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_two
        ((by simp : (2 : ℝ) ≤ ((2 : ℂ) + (r : ℂ) * I).re).trans (Complex.re_le_norm _))).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) F.poleOrder])
    have h2 : ‖(F.poleOrder : ℂ) / (((2 : ℂ) + (r : ℂ) * I) - 1)‖ ≤ (F.poleOrder : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one
        ((by simp; norm_num : (1 : ℝ) ≤ ((2 : ℂ) + (r : ℂ) * I - 1).re).trans
          (Complex.re_le_norm _))).trans_eq (by ring)
    have h3 := norm_gammaDigammaSum_le hF hdig (by norm_num : (2 : ℝ) ∈ Icc (1 / 2) 2) r
    have hsum_r : LSeriesSummable F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re
        (lt_of_le_of_lt habs_gen (by
          simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact_mod_cast (by norm_num : (1 : ℝ) < 2)))
    have h4 : ‖LSeries F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I)‖ ≤ C_L :=
      (norm_LSeries_le_tsum (by simp) hsum_r).trans_eq (tsum_congr fun m ↦ by simp)
    have hC_L_nn : 0 ≤ C_L := tsum_nonneg fun m ↦ by positivity
    have htri : ‖(F.poleOrder : ℂ) / ((2 : ℂ) + (r : ℂ) * I) +
          (F.poleOrder : ℂ) / (((2 : ℂ) + (r : ℂ) * I) - 1) + (Real.log F.conductor : ℂ) +
          (∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
            Complex.digamma ((F.gammaScale j : ℂ) * ((2 : ℂ) + (r : ℂ) * I) + F.gammaShift j)) -
          LSeries F.genVonMangoldt ((2 : ℂ) + (r : ℂ) * I)‖ ≤
        (F.poleOrder : ℝ) + (F.poleOrder : ℝ) + |Real.log F.conductor| +
          (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ * Real.log (|r| + 2) + C_L :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
          (by simp : ‖(Real.log F.conductor : ℂ)‖ ≤ |Real.log F.conductor|))) h3)) h4)
    have hmp : (2 * (F.poleOrder : ℝ) + |Real.log F.conductor| + C_L) * 1 ≤
        (2 * (F.poleOrder : ℝ) + |Real.log F.conductor| + C_L) * (2 * Real.log (|r| + 2)) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) F.poleOrder, abs_nonneg (Real.log F.conductor), htri]
  exact (mul_le_mul (by simpa using hdecay ((2 : ℂ) + (r : ℂ) * I) (by norm_num))
    hld_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integrable_weilHalfLineKer (hF : F.IsSelbergClass)
    {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) :
    Integrable fun r : ℝ ↦ bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
      weilHalfLineKer F (1 / 2 + Complex.I * (r : ℂ)) := by
  obtain ⟨C_u, hC_u, hdecay⟩ :=
    exists_norm_bilatFourier_le_div_one_add_sq hu_diff hu_supp (σ₀ := 2) (by norm_num)
  obtain ⟨C_ψ, hC_ψ, hdig⟩ := exists_norm_digamma_gammaParam_le_log hF
  have hsub : (fun r : ℝ ↦ bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
      weilHalfLineKer F (1 / 2 + Complex.I * (r : ℂ))) =
      fun r : ℝ ↦
        (bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
          ((Real.log F.conductor : ℂ) +
            ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
              Complex.digamma
                ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j))) +
        (F.poleOrder : ℂ) * (bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
          (1 / (1 / 2 + Complex.I * (r : ℂ)) + 1 / (1 / 2 + Complex.I * (r : ℂ) - 1))) := by
    ext r; dsimp only [weilHalfLineKer]; ring
  rw [hsub]; refine Integrable.add ?_ ?_
  · have hcont_sum : Continuous fun r : ℝ ↦ ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
        Complex.digamma
          ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) := by
      convert continuous_gammaDigammaSum hF (by norm_num : (0 : ℝ) < 1 / 2) using 6; push_cast; ring
    refine (integrable_log_abs_add_two_div_one_add_sq.const_mul
      (C_u * (2 * |Real.log F.conductor| + (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ))).mono'
      (((differentiable_bilatFourier hu_diff hu_supp).continuous.comp (by fun_prop)).mul
        (continuous_const.add hcont_sum)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ ?_)
    rw [norm_mul]; have hlog2 := one_le_two_mul_log_add_two r
    have h1' : ‖∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
        Complex.digamma
          ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)‖ ≤
        (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ * Real.log (|r| + 2) := by
      convert norm_gammaDigammaSum_le hF hdig (by norm_num : (1 / 2 : ℝ) ∈ Icc (1 / 2) 2) r using 5
      push_cast; ring
    have hker : ‖(Real.log F.conductor : ℂ) + ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
        Complex.digamma
          ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)‖ ≤
        (2 * |Real.log F.conductor| + (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ) *
          Real.log (|r| + 2) := by
      have htri := (norm_add_le _ _).trans (add_le_add
        (by simp : ‖(Real.log F.conductor : ℂ)‖ ≤ |Real.log F.conductor|) h1')
      nlinarith [abs_nonneg (Real.log F.conductor)]
    exact (mul_le_mul (by simpa using hdecay (1 / 2 + Complex.I * (r : ℂ)) (by norm_num))
      hker (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · refine ((integrable_inv_one_add_sq.const_mul (4 * C_u)).mono'
      (((differentiable_bilatFourier hu_diff hu_supp).continuous.comp (by fun_prop)).mul
        ((continuous_const.div (by fun_prop) fun r h ↦ by
          have := congrArg Complex.re h; simp at this).add
          (continuous_const.div (by fun_prop) fun r h ↦ by
            have := congrArg Complex.re h; simp at this; norm_num at this))
      ).aestronglyMeasurable (Filter.Eventually.of_forall fun r ↦ ?_)).const_mul _
    change ‖bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
        (1 / (1 / 2 + Complex.I * (r : ℂ)) + 1 / (1 / 2 + Complex.I * (r : ℂ) - 1))‖ ≤ _
    rw [norm_mul]
    have h1 : ‖(1 : ℂ) / (1 / 2 + Complex.I * (r : ℂ))‖ ≤ 2 := by
      rw [norm_div, norm_one]; exact div_le_of_le_mul₀ (norm_nonneg _) zero_le_two
        (by have := Complex.abs_re_le_norm (1 / 2 + Complex.I * (r : ℂ)); simp at this; linarith)
    have h2 : ‖(1 : ℂ) / (1 / 2 + Complex.I * (r : ℂ) - 1)‖ ≤ 2 := by
      rw [norm_div, norm_one]; refine div_le_of_le_mul₀ (norm_nonneg _) zero_le_two ?_
      have := Complex.abs_re_le_norm (1 / 2 + Complex.I * (r : ℂ) - 1)
      simp at this; linarith
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    calc ‖bilatFourier u (1 / 2 + Complex.I * (r : ℂ))‖ *
          ‖(1 : ℂ) / (1 / 2 + Complex.I * (r : ℂ)) + 1 / (1 / 2 + Complex.I * (r : ℂ) - 1)‖
        ≤ (C_u / (1 + r ^ 2)) * 4 :=
          mul_le_mul (by simpa using hdecay (1 / 2 + Complex.I * (r : ℂ)) (by norm_num))
            (by linarith) (norm_nonneg _) (by positivity)
      _ = 4 * C_u * (1 + r ^ 2)⁻¹ := by ring

/-- **Weil / Rudnick–Sarnak Explicit Formula** for Selberg-class $L$-functions $F \in \mathcal{S}$
and test functions $u \in C_c^2(\mathbb{R}, \mathbb{C})$. -/
theorem IsSelbergClass.weilExplicitFormula (hF : F.IsSelbergClass) {u : ℝ → ℂ}
    (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) :
    (∑' ρ : {ρ : ℂ // F.xiFunction ρ = 0},
        (analyticOrderNatAt F.xiFunction ρ.val : ℂ) * bilatFourier u ρ.val) =
      (F.poleOrder : ℂ) * (bilatFourier u 0 + bilatFourier u 1) +
        (1 / (2 * (Real.pi : ℂ))) *
          (∫ r : ℝ, bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
            (2 * (Real.log F.conductor : ℂ) +
              ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
                (Complex.digamma
                    ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) +
                  starRingEnd ℂ
                    (Complex.digamma
                      ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j))))) -
        ∑' m : ℕ,
          ((F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ)) +
            (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ (1 / 2 : ℂ))) *
              u (-Real.log (m : ℝ))) := by
  classical
  obtain ⟨C_u, hC_u, hdecay⟩ :=
    exists_norm_bilatFourier_le_div_one_add_sq hu_diff hu_supp (σ₀ := 2) (by norm_num)
  obtain ⟨C_H, hC_H, hhoriz_bd⟩ := hF.exists_norm_logDeriv_xiFunction_le_log_sq
  choose T hT_lo hT_hi hT_ne hT_top hT_bot using hhoriz_bd
  let u_tilde : ℝ → ℂ := fun x ↦ starRingEnd ℂ (u (-x))
  have hutilde_diff : ContDiff ℝ 2 u_tilde := contDiff_conj_reflect hu_diff
  have hutilde_supp : HasCompactSupport u_tilde := hasCompactSupport_conj_reflect hu_supp
  let S_k : ℕ → Finset ℂ := fun k ↦ (xiFunction_zeros_closedBall_finite hF 0 ((k : ℝ) + 5)).toFinset
  have harg_k : ∀ k : ℕ,
      (∫ x : ℝ in (-1 : ℝ)..2,
          bilatFourier u ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) *
            logDeriv F.xiFunction ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-1 : ℝ)..2,
          bilatFourier u ((x : ℂ) + (T k : ℂ) * I) *
            logDeriv F.xiFunction ((x : ℂ) + (T k : ℂ) * I)) +
        I * (∫ r : ℝ in (-T k)..T k,
          bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
            logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I)) -
        I * (∫ r : ℝ in (-T k)..T k,
          bilatFourier u ((-1 : ℂ) + (r : ℂ) * I) *
            logDeriv F.xiFunction ((-1 : ℂ) + (r : ℂ) * I)) =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ ρ ∈ S_k k with ρ ∈ Complex.Rectangle (-1 - (T k : ℂ) * I) (2 + (T k : ℂ) * I),
          (analyticOrderNatAt F.xiFunction ρ : ℂ) * bilatFourier u ρ := fun k ↦ by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hTk_pos : 0 ≤ T k := le_trans hk_nn (hT_lo k)
    let z₁ : ℂ := -1 - (T k : ℂ) * I; let z₂ : ℂ := 2 + (T k : ℂ) * I
    have hz₁_re : z₁.re = -1 := by simp [z₁]
    have hz₂_re : z₂.re = 2 := by simp [z₂]
    have hz₁_im : z₁.im = -T k := by simp [z₁]
    have hz₂_im : z₂.im = T k := by simp [z₂]
    have hRU : Complex.Rectangle z₁ z₂ ⊆ ball (2 : ℂ) ((k : ℝ) + 5) := fun z hz ↦ by
      rw [Complex.Rectangle, mem_reProdIm, hz₁_re, hz₂_re, hz₁_im, hz₂_im,
        uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2), uIcc_of_le (by linarith)] at hz
      rw [mem_ball, dist_eq_norm]
      have hre : |z.re - 2| ≤ 3 := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      have him : |z.im| ≤ T k := abs_le.mpr ⟨hz.2.1, hz.2.2⟩
      calc ‖z - 2‖ ≤ |z.re - 2| + |z.im| := by
            simpa using Complex.norm_le_abs_re_add_abs_im (z - 2)
        _ ≤ 3 + T k := add_le_add hre him
        _ < (k : ℝ) + 5 := by linarith [hT_hi k]
    have hno_bd : ∀ s ∈ S_k k, s ∉ frontier (Complex.Rectangle z₁ z₂) := fun s hs hfr ↦ by
      have hs0 := ((xiFunction_zeros_closedBall_finite hF 0 ((k : ℝ) + 5)).mem_toFinset.mp hs).2
      have hre := hF.re_mem_Icc_of_xiFunction_eq_zero hs0
      rw [Complex.frontier_rectangle, hz₁_re, hz₂_re, hz₁_im, hz₂_im,
        uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2), uIcc_of_le (by linarith),
        mem_union, mem_reProdIm, mem_reProdIm, mem_insert_iff, mem_singleton_iff,
        mem_insert_iff, mem_singleton_iff] at hfr
      rcases hfr with ⟨_, him | him⟩ | ⟨hre' | hre', _⟩
      · exact (hT_ne k s hs0).2 him
      · exact (hT_ne k s hs0).1 him
      · linarith [hre.1]
      · linarith [hre.2]
    have hrect_eq := TauCeti.Contour.weightedArgumentPrinciple_mul_rectBoundary
      (f := F.xiFunction) (g := bilatFourier u) (S := S_k k)
      (U := ball (2 : ℂ) ((k : ℝ) + 5))
      (ord := fun ρ ↦ (analyticOrderNatAt F.xiFunction ρ : ℤ))
      (z₁ := z₁) (z₂ := z₂) (by linarith) (by linarith) isOpen_ball hRU
      (fun z hz hzS ↦ ⟨hF.xiEntire.analyticAt z, fun hξ0 ↦ hzS
        ((xiFunction_zeros_closedBall_finite hF 0 ((k : ℝ) + 5)).mem_toFinset.mpr
          ⟨by simpa using ball_subset_closedBall hz, hξ0⟩)⟩)
      (fun s _ _ ↦ (hF.xiEntire.analyticAt s).meromorphicAt)
      (fun s _ _ ↦ by
        rw [(hF.xiEntire.analyticAt s).meromorphicOrderAt_eq,
          ← Nat.cast_analyticOrderNatAt (xiFunction_analyticOrderAt_ne_top hF s)]; norm_cast)
      (differentiable_bilatFourier hu_diff hu_supp).differentiableOn hno_bd
    rw [Complex.integral_rectBoundary (f := fun w ↦ bilatFourier u w * logDeriv F.xiFunction w)]
      at hrect_eq
    · simpa only [z₁, z₂, hz₁_re, hz₂_re, hz₁_im, hz₂_im, smul_eq_mul, Int.cast_natCast,
        Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one,
        mul_comm (bilatFourier u _)] using hrect_eq
    · refine (differentiable_bilatFourier hu_diff hu_supp).continuous.continuousOn.mul
        (ContinuousOn.div (hF.xiEntire.contDiff.continuous_deriv le_rfl).continuousOn
          hF.xiEntire.continuous.continuousOn fun s hs hξ0 ↦ hno_bd s ?_ hs)
      have hsub : frontier (Complex.Rectangle z₁ z₂) ⊆ Complex.Rectangle z₁ z₂ :=
        frontier_subset_iff_isClosed.mpr (isClosed_Icc.reProdIm isClosed_Icc)
      exact (xiFunction_zeros_closedBall_finite hF 0 ((k : ℝ) + 5)).mem_toFinset.mpr
        ⟨by simpa using ball_subset_closedBall (hRU (hsub hs)), hξ0⟩
  have hleft_refl : ∀ k : ℕ,
      -I * (∫ r : ℝ in (-T k)..T k,
        bilatFourier u ((-1 : ℂ) + (r : ℂ) * I) *
          logDeriv F.xiFunction ((-1 : ℂ) + (r : ℂ) * I)) =
      I * starRingEnd ℂ (∫ r : ℝ in (-T k)..T k,
        bilatFourier u_tilde ((2 : ℂ) + (r : ℂ) * I) *
          logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I)) := fun k ↦ by
    have hcongr : (∫ r : ℝ in (-T k)..T k,
        bilatFourier u ((-1 : ℂ) + (r : ℂ) * I) *
          logDeriv F.xiFunction ((-1 : ℂ) + (r : ℂ) * I)) =
        -(∫ r : ℝ in (-T k)..T k, starRingEnd ℂ
          (bilatFourier u_tilde ((2 : ℂ) + (r : ℂ) * I) *
            logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I))) := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have h1s : 1 - starRingEnd ℂ ((2 : ℂ) + (r : ℂ) * I) = (-1 : ℂ) + (r : ℂ) * I := by
        apply Complex.ext <;> simp; norm_num
      have hbf : bilatFourier u ((-1 : ℂ) + (r : ℂ) * I) =
          starRingEnd ℂ (bilatFourier u_tilde ((2 : ℂ) + (r : ℂ) * I)) := by
        rw [← h1s]; dsimp only [u_tilde]; rw [bilatFourier_conj_reflect, Complex.conj_conj]
      have hld : logDeriv F.xiFunction ((-1 : ℂ) + (r : ℂ) * I) =
          -starRingEnd ℂ (logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I)) := by
        rw [← h1s]; exact hF.logDeriv_xiFunction_one_sub_conj
      rw [hbf, hld, map_mul]; ring
    have hint_conj : ∀ (f : ℝ → ℂ) (a b : ℝ),
        (∫ r in a..b, starRingEnd ℂ (f r)) = starRingEnd ℂ (∫ r in a..b, f r) := fun f a b ↦ by
      simp only [intervalIntegral, integral_conj, map_sub]
    rw [hcongr, hint_conj]; ring
  have hhoriz_lim : ∀ (ε : ℝ), ε = 1 ∨ ε = -1 →
      Tendsto (fun k : ℕ ↦ ∫ x : ℝ in (-1 : ℝ)..2,
        bilatFourier u ((x : ℂ) + ((ε * T k : ℝ) : ℂ) * I) *
          logDeriv F.xiFunction ((x : ℂ) + ((ε * T k : ℝ) : ℂ) * I)) atTop (𝓝 0) := fun ε hε ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_lim : Tendsto (fun k : ℕ ↦ (Real.log ((k : ℝ) + 4)) ^ 2 / (1 + (k : ℝ) ^ 2))
        atTop (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ by positivity) ?_
        (by simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp
          tendsto_natCast_atTop_atTop).const_mul (48 : ℝ))
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk2_1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
      have h1 : Real.log ((k : ℝ) + 4) ≤ 4 * ((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        convert log_add_two_le_four_rpow_half hk2_1 using 2; push_cast; ring
      have h2 : (Real.log ((k : ℝ) + 4)) ^ 2 ≤ 16 * ((k : ℝ) + 2) := by
        refine (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 2).trans_eq ?_
        rw [mul_pow, show ((4 : ℝ) ^ 2) = 16 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num [Nat.cast_add]
      rw [div_le_iff₀ (by positivity)]
      have hk_inv : (k : ℝ) ^ (-1 : ℝ) * (k : ℝ) = 1 := by
        rw [Real.rpow_neg hk_pos.le, Real.rpow_one, inv_mul_cancel₀ hk_pos.ne']
      have hstep : 16 * ((k : ℝ) + 2) ≤ 48 * ((k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ 2) := by
        rw [show (k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ 2 = ((k : ℝ) ^ (-1 : ℝ) * (k : ℝ)) * (k : ℝ) by
          ring, hk_inv, one_mul]
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1; linarith
      nlinarith [show 0 ≤ (k : ℝ) ^ (-1 : ℝ) by positivity]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (hsq_lim.const_mul (C_u * C_H)).mul_const 3)
    filter_upwards [eventually_ge_atTop 1] with k _
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C_u * C_H * ((Real.log ((k : ℝ) + 4)) ^ 2 / (1 + (k : ℝ) ^ 2))) fun x hx ↦ ?_).trans_eq
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 - (-1 : ℝ))]; ring)
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] at hx
    have hx_mem : x ∈ Icc (-1 : ℝ) 2 := Ioc_subset_Icc_self hx
    rw [norm_mul]
    have hbf_bd : ‖bilatFourier u ((x : ℂ) + ((ε * T k : ℝ) : ℂ) * I)‖ ≤
        C_u / (1 + (k : ℝ) ^ 2) := by
      have hre2 : |((x : ℂ) + ((ε * T k : ℝ) : ℂ) * I).re| ≤ 2 := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact abs_le.mpr ⟨by linarith [hx_mem.1], hx_mem.2⟩
      refine (hdecay _ hre2).trans (div_le_div_of_nonneg_left hC_u.le (by positivity) ?_)
      have him_sq : ((x : ℂ) + ((ε * T k : ℝ) : ℂ) * I).im ^ 2 = (T k) ^ 2 := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
        rcases hε with rfl | rfl <;> ring
      rw [him_sq]; nlinarith [hT_lo k, Nat.cast_nonneg (α := ℝ) k]
    have hld_bd : ‖logDeriv F.xiFunction ((x : ℂ) + ((ε * T k : ℝ) : ℂ) * I)‖ ≤
        C_H * (Real.log ((k : ℝ) + 4)) ^ 2 := by
      rcases hε with rfl | rfl
      · simpa using hT_top k x hx_mem
      · simpa using hT_bot k x hx_mem
    exact (mul_le_mul hbf_bd hld_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT_atTop : Tendsto T atTop atTop :=
    tendsto_atTop_mono hT_lo tendsto_natCast_atTop_atTop
  have hv_u : Tendsto (fun k : ℕ ↦ ∫ r : ℝ in (-T k)..T k,
      bilatFourier u ((2 : ℂ) + (r : ℂ) * I) * logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I))
      atTop (𝓝 (rightLineIntegral F u)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_bilatFourier_mul_logDeriv_xi_two hF hu_diff hu_supp)
      tendsto_neg_atTop_atBot tendsto_id).comp hT_atTop
  have hv_utilde : Tendsto (fun k : ℕ ↦ I * starRingEnd ℂ (∫ r : ℝ in (-T k)..T k,
      bilatFourier u_tilde ((2 : ℂ) + (r : ℂ) * I) *
        logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I)))
      atTop (𝓝 (I * starRingEnd ℂ (rightLineIntegral F u_tilde))) :=
    ((Complex.conjCLE.continuous.continuousAt.tendsto.comp
      ((MeasureTheory.intervalIntegral_tendsto_integral
        (integrable_bilatFourier_mul_logDeriv_xi_two hF hutilde_diff hutilde_supp)
        tendsto_neg_atTop_atBot tendsto_id).comp hT_atTop)).const_mul I)
  let ZType := {ρ : ℂ // F.xiFunction ρ = 0}
  let term : ZType → ℂ := fun ρ ↦ (analyticOrderNatAt F.xiFunction ρ.val : ℂ) * bilatFourier u ρ.val
  let F_k : ℕ → Finset ZType := fun k ↦
    ((S_k k).subtype (fun ρ ↦ F.xiFunction ρ = 0)).filter fun ρ ↦
      ρ.val ∈ Complex.Rectangle (-1 - (T k : ℂ) * I) (2 + (T k : ℂ) * I)
  have hFk_atTop : Tendsto F_k atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun s ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact Filter.Eventually.of_forall fun _ ↦ Finset.empty_subset _
    · refine (eventually_ge_atTop (⌈s.sup' hs (fun ρ ↦ |ρ.val.im|)⌉₊ + 1)).mono fun k hk ρ hρs ↦ ?_
      have him_le : |ρ.val.im| ≤ (k : ℝ) :=
        (Finset.le_sup' (fun ρ : ZType ↦ |ρ.val.im|) hρs).trans ((Nat.le_ceil _).trans
          (by exact_mod_cast (by omega : ⌈s.sup' hs (fun ρ ↦ |ρ.val.im|)⌉₊ ≤ k)))
      have hre := hF.re_mem_Icc_of_xiFunction_eq_zero ρ.property
      have hρ_rect : ρ.val ∈ Complex.Rectangle (-1 - (T k : ℂ) * I) (2 + (T k : ℂ) * I) := by
        rw [Complex.Rectangle, mem_reProdIm]
        have hz₁_re : (-1 - (T k : ℂ) * I).re = -1 := by simp
        have hz₂_re : (2 + (T k : ℂ) * I).re = 2 := by simp
        have hz₁_im : (-1 - (T k : ℂ) * I).im = -T k := by simp
        have hz₂_im : (2 + (T k : ℂ) * I).im = T k := by simp
        rw [hz₁_re, hz₂_re, hz₁_im, hz₂_im, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2),
          uIcc_of_le (by linarith [hT_lo k, Nat.cast_nonneg (α := ℝ) k])]
        exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩,
          ⟨by linarith [(abs_le.mp him_le).1, hT_lo k],
           by linarith [(abs_le.mp him_le).2, hT_lo k]⟩⟩
      have hρ_Sk : ρ.val ∈ S_k k :=
        (xiFunction_zeros_closedBall_finite hF 0 ((k : ℝ) + 5)).mem_toFinset.mpr ⟨by
          rw [mem_closedBall, dist_eq_norm, Complex.ofReal_zero, zero_mul, add_zero]
          have hre2 : |(ρ.val - (2 : ℂ)).re| ≤ 2 := by
            simp only [sub_re, re_ofNat]
            exact abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
          have him2 : |(ρ.val - (2 : ℂ)).im| = |ρ.val.im| := by simp
          exact (Complex.norm_le_abs_re_add_abs_im (ρ.val - (2 : ℂ))).trans
            (by linarith [hre2, him2, him_le]), ρ.property⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr hρ_Sk, hρ_rect⟩
  have hspec_lim : Tendsto (fun k : ℕ ↦ 2 * (Real.pi : ℂ) * Complex.I *
      ∑ ρ ∈ S_k k with ρ ∈ Complex.Rectangle (-1 - (T k : ℂ) * I) (2 + (T k : ℂ) * I),
        (analyticOrderNatAt F.xiFunction ρ : ℂ) * bilatFourier u ρ)
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I * ∑' ρ : ZType, term ρ)) := by
    have hsum_eq : ∀ k : ℕ,
        (∑ ρ ∈ S_k k with ρ ∈ Complex.Rectangle (-1 - (T k : ℂ) * I) (2 + (T k : ℂ) * I),
          (analyticOrderNatAt F.xiFunction ρ : ℂ) * bilatFourier u ρ) =
        ∑ ρ ∈ F_k k, term ρ := fun k ↦ by
      refine Finset.sum_bij (fun ρ hρ ↦ ⟨ρ, ((xiFunction_zeros_closedBall_finite hF 0
          ((k : ℝ) + 5)).mem_toFinset.mp (Finset.mem_filter.mp hρ).1).2⟩)
        (fun ρ hρ ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_filter.mp hρ).1,
          (Finset.mem_filter.mp hρ).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ρ hρ ↦ ⟨ρ.val, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp
            (Finset.mem_filter.mp hρ).1,
          (Finset.mem_filter.mp hρ).2⟩, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hsum_eq]
    exact (((hF.summable_analyticOrderNatAt_mul_bilatFourier hu_diff hu_supp).hasSum).comp
      hFk_atTop).const_mul _
  have hlim_lhs : Tendsto (fun k : ℕ ↦
      (∫ x : ℝ in (-1 : ℝ)..2,
          bilatFourier u ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) *
            logDeriv F.xiFunction ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-1 : ℝ)..2,
          bilatFourier u ((x : ℂ) + (T k : ℂ) * I) *
            logDeriv F.xiFunction ((x : ℂ) + (T k : ℂ) * I)) +
        I * (∫ r : ℝ in (-T k)..T k,
          bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
            logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I)) -
        I * (∫ r : ℝ in (-T k)..T k,
          bilatFourier u ((-1 : ℂ) + (r : ℂ) * I) *
            logDeriv F.xiFunction ((-1 : ℂ) + (r : ℂ) * I)))
      atTop (𝓝 ((0 : ℂ) - 0 + I * rightLineIntegral F u +
        I * starRingEnd ℂ (rightLineIntegral F u_tilde))) := by
    have hcongr_k : ∀ k : ℕ,
        (∫ x : ℝ in (-1 : ℝ)..2,
            bilatFourier u ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) *
              logDeriv F.xiFunction ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-1 : ℝ)..2,
            bilatFourier u ((x : ℂ) + (T k : ℂ) * I) *
              logDeriv F.xiFunction ((x : ℂ) + (T k : ℂ) * I)) +
          I * (∫ r : ℝ in (-T k)..T k,
            bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
              logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I)) -
          I * (∫ r : ℝ in (-T k)..T k,
            bilatFourier u ((-1 : ℂ) + (r : ℂ) * I) *
              logDeriv F.xiFunction ((-1 : ℂ) + (r : ℂ) * I)) =
        (∫ x : ℝ in (-1 : ℝ)..2,
            bilatFourier u ((x : ℂ) + ((-1 * T k : ℝ) : ℂ) * I) *
              logDeriv F.xiFunction ((x : ℂ) + ((-1 * T k : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-1 : ℝ)..2,
            bilatFourier u ((x : ℂ) + ((1 * T k : ℝ) : ℂ) * I) *
              logDeriv F.xiFunction ((x : ℂ) + ((1 * T k : ℝ) : ℂ) * I)) +
          I * (∫ r : ℝ in (-T k)..T k,
            bilatFourier u ((2 : ℂ) + (r : ℂ) * I) *
              logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I)) +
          I * starRingEnd ℂ (∫ r : ℝ in (-T k)..T k,
            bilatFourier u_tilde ((2 : ℂ) + (r : ℂ) * I) *
              logDeriv F.xiFunction ((2 : ℂ) + (r : ℂ) * I)) := fun k ↦ by
      rw [sub_eq_add_neg _ (I * _), ← neg_mul, hleft_refl k]; simp only [neg_one_mul, one_mul]
    simp_rw [hcongr_k]
    exact (((hhoriz_lim (-1) (Or.inr rfl)).sub (hhoriz_lim 1 (Or.inl rfl))).add
      (hv_u.const_mul I)).add hv_utilde
  have heq_lim := tendsto_nhds_unique hlim_lhs (hspec_lim.congr fun k ↦ (harg_k k).symm)
  have h2pi_ne : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI_cancel : 2 * (Real.pi : ℂ) * (∑' ρ : ZType, term ρ) =
      rightLineIntegral F u + starRingEnd ℂ (rightLineIntegral F u_tilde) := by
    have hmul : I * (2 * (Real.pi : ℂ) * (∑' ρ : ZType, term ρ) -
        (rightLineIntegral F u + starRingEnd ℂ (rightLineIntegral F u_tilde))) = 0 := by
      linear_combination -heq_lim
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)
  rw [rightLineIntegral_eq hF hu_diff hu_supp,
    rightLineIntegral_eq hF hutilde_diff hutilde_supp] at hI_cancel
  have hpole_tilde : starRingEnd ℂ (bilatFourier u_tilde 1) = bilatFourier u 0 := by
    dsimp only [u_tilde]; rw [bilatFourier_conj_reflect, Complex.conj_conj]; simp
  have hprime_tilde : starRingEnd ℂ (∑' m : ℕ,
      (F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u_tilde (Real.log (m : ℝ))) =
      ∑' m : ℕ, (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ (1 / 2 : ℂ))) *
        u (-Real.log (m : ℝ)) := by
    rw [Complex.conj_tsum]
    refine tsum_congr fun m ↦ ?_
    have hm_half : starRingEnd ℂ ((m : ℂ) ^ (1 / 2 : ℂ)) = (m : ℂ) ^ (1 / 2 : ℂ) := by
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [← Complex.ofReal_natCast, h12, ← Complex.ofReal_cpow (Nat.cast_nonneg m),
        Complex.conj_ofReal]
    dsimp only [u_tilde]; simp only [map_mul, map_div₀, hm_half, Complex.conj_conj]
  have hprime_sum : (∑' m : ℕ,
        (F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ))) +
      (∑' m : ℕ, (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ (1 / 2 : ℂ))) *
        u (-Real.log (m : ℝ))) =
      ∑' m : ℕ, ((F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ)) +
        (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ (1 / 2 : ℂ))) *
          u (-Real.log (m : ℝ))) := by
    have hfin1 := hasFiniteSupport_weilPrimeBranch
      (fun m ↦ F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) hu_supp 1 abs_one
    have hfin2 := hasFiniteSupport_weilPrimeBranch
      (fun m ↦ starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ (1 / 2 : ℂ))) hu_supp (-1)
      (by norm_num)
    simpa using ((summable_of_ne_finset_zero (s := hfin1.toFinset) fun m hm ↦
        by_contra fun h0 ↦ hm (hfin1.mem_toFinset.mpr h0)).tsum_add
      (summable_of_ne_finset_zero (s := hfin2.toFinset) fun m hm ↦
        by_contra fun h0 ↦ hm (hfin2.mem_toFinset.mpr h0))).symm
  have harch_sum :
      (∫ r : ℝ, bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
        weilHalfLineKer F (1 / 2 + Complex.I * (r : ℂ))) +
      starRingEnd ℂ (∫ r : ℝ, bilatFourier u_tilde (1 / 2 + Complex.I * (r : ℂ)) *
        weilHalfLineKer F (1 / 2 + Complex.I * (r : ℂ))) =
      ∫ r : ℝ, bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
        (2 * (Real.log F.conductor : ℂ) +
          ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
            (Complex.digamma
                ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) +
              starRingEnd ℂ
                (Complex.digamma
                  ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)))) := by
    have hint_utilde_conj : Integrable (fun r : ℝ ↦ starRingEnd ℂ
        (bilatFourier u_tilde (1 / 2 + Complex.I * (r : ℂ)) *
          weilHalfLineKer F (1 / 2 + Complex.I * (r : ℂ)))) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (integrable_weilHalfLineKer hF hutilde_diff hutilde_supp)
    rw [← integral_conj, ← integral_add (integrable_weilHalfLineKer hF hu_diff hu_supp)
      hint_utilde_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only [weilHalfLineKer]; set s : ℂ := 1 / 2 + Complex.I * (r : ℂ)
    have hs_conj : 1 - starRingEnd ℂ s = s := by apply Complex.ext <;> simp [s]; norm_num
    have hbf_conj : starRingEnd ℂ (bilatFourier u_tilde s) = bilatFourier u s := by
      dsimp only [u_tilde]; rw [bilatFourier_conj_reflect, Complex.conj_conj, hs_conj]
    have hpole_conj : starRingEnd ℂ ((F.poleOrder : ℂ) / s + (F.poleOrder : ℂ) / (s - 1)) =
        -((F.poleOrder : ℂ) / s + (F.poleOrder : ℂ) / (s - 1)) := by
      have hsc1 : starRingEnd ℂ s = -(s - 1) := by linear_combination -hs_conj
      have hsc2 : starRingEnd ℂ (s - 1) = -s := by
        simp only [map_sub, map_one]; linear_combination -hs_conj
      simp only [map_add, map_div₀, Complex.conj_natCast, hsc1, hsc2, div_neg]; ring
    simp only [map_mul, hbf_conj, map_add, hpole_conj, Complex.conj_ofReal, map_sum]
    rw [← mul_add]
    congr 1
    calc (F.poleOrder : ℂ) / s + (F.poleOrder : ℂ) / (s - 1) + (Real.log F.conductor : ℂ) +
          ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
            Complex.digamma ((F.gammaScale j : ℂ) * s + F.gammaShift j) +
          (-((F.poleOrder : ℂ) / s + (F.poleOrder : ℂ) / (s - 1)) +
            (Real.log F.conductor : ℂ) +
            ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
              starRingEnd ℂ (Complex.digamma ((F.gammaScale j : ℂ) * s + F.gammaShift j)))
        = 2 * (Real.log F.conductor : ℂ) +
            ((∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
              Complex.digamma ((F.gammaScale j : ℂ) * s + F.gammaShift j)) +
             ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
              starRingEnd ℂ (Complex.digamma ((F.gammaScale j : ℂ) * s + F.gammaShift j))) := by
          ring
      _ = 2 * (Real.log F.conductor : ℂ) +
            ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
              (Complex.digamma ((F.gammaScale j : ℂ) * s + F.gammaShift j) +
                starRingEnd ℂ
                  (Complex.digamma ((F.gammaScale j : ℂ) * s + F.gammaShift j))) := by
          rw [← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2pi_eq : 2 * (Real.pi : ℂ) *
      (∑' ρ : {ρ : ℂ // F.xiFunction ρ = 0},
        (analyticOrderNatAt F.xiFunction ρ.val : ℂ) * bilatFourier u ρ.val) =
      2 * (Real.pi : ℂ) * ((F.poleOrder : ℂ) * (bilatFourier u 0 + bilatFourier u 1) -
        ∑' m : ℕ, ((F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ)) +
          (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ (1 / 2 : ℂ))) *
            u (-Real.log (m : ℝ)))) +
      ∫ r : ℝ, bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
        (2 * (Real.log F.conductor : ℂ) +
          ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
            (Complex.digamma
                ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) +
              starRingEnd ℂ
                (Complex.digamma
                  ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)))) := by
    calc 2 * (Real.pi : ℂ) *
          (∑' ρ : {ρ : ℂ // F.xiFunction ρ = 0},
            (analyticOrderNatAt F.xiFunction ρ.val : ℂ) * bilatFourier u ρ.val)
        = (2 * (Real.pi : ℂ) * ((F.poleOrder : ℂ) * bilatFourier u 1 -
            ∑' m : ℕ, (F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ))) +
          ∫ r : ℝ, bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
            weilHalfLineKer F (1 / 2 + Complex.I * (r : ℂ))) +
          starRingEnd ℂ (2 * (Real.pi : ℂ) * ((F.poleOrder : ℂ) * bilatFourier u_tilde 1 -
            ∑' m : ℕ, (F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) *
              u_tilde (Real.log (m : ℝ))) +
          ∫ r : ℝ, bilatFourier u_tilde (1 / 2 + Complex.I * (r : ℂ)) *
            weilHalfLineKer F (1 / 2 + Complex.I * (r : ℂ))) := hI_cancel
      _ = _ := by
          simp only [map_add, map_sub, map_mul, map_ofNat, Complex.conj_ofReal,
            Complex.conj_natCast, hpole_tilde, hprime_tilde]
          linear_combination harch_sum - 2 * (Real.pi : ℂ) * hprime_sum
  calc (∑' ρ : {ρ : ℂ // F.xiFunction ρ = 0},
          (analyticOrderNatAt F.xiFunction ρ.val : ℂ) * bilatFourier u ρ.val)
      = (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) *
          (∑' ρ : {ρ : ℂ // F.xiFunction ρ = 0},
            (analyticOrderNatAt F.xiFunction ρ.val : ℂ) * bilatFourier u ρ.val)) := by
        field_simp [h2pi_ne]
    _ = _ := by
        rw [h2pi_eq, mul_add, ← mul_assoc, one_div_mul_cancel h2pi_ne, one_mul]; ring

end ExplicitFormulaProof

end SelbergLFunction

end SelbergClass
