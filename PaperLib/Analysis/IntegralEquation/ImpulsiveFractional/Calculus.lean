module

public import PaperLib.Analysis.IntegralEquation.ImpulsiveFractional.Space
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional Integral Regularity and Caputo Impulsive Cauchy–Volterra Equivalences

Develops $L^{1/p}$-dominated fractional integral regularity ($0 < p < \kappa < 1$) and both
classical $C^1$ and unconditional Kilbas–Srivastava–Trujillo regularized Caputo Cauchy–Volterra
integral equivalences on Banach spaces:

1. **Fractional integral smoothing under $L^{1/p}$ domination**
   (`MeasureTheory.riemannLiouvilleIntegrable_of_memLp`,
   `MeasureTheory.holder_riemannLiouvilleIntegral_of_memLp`,
   `MeasureTheory.continuousOn_riemannLiouvilleIntegral_of_memLp`,
   `MeasureTheory.norm_riemannLiouvilleIntegral_le_of_bound`): Bochner integrability, explicit
   $(\kappa - p)$-Hölder continuity on $[0, T]$, continuity on $[0, T]$, and $L^\infty$ bounds.
2. **Classical $C^1$ Caputo impulsive Cauchy–Volterra equivalences**
   (`MeasureTheory.caputoDeriv_eq_iff_integral_eq`,
   `MeasureTheory.riemannLiouvilleDeriv_eq_of_impulsive_integral`,
   `MeasureTheory.impulsiveCaputo_iff_integral`): interior-anchored equivalence, direct
   Riemann–Liouville differentiation of impulsive integrals, and piecewise-$C^1$ impulsive Caputo
   equivalence.
3. **Unconditional Kilbas–Srivastava–Trujillo regularized Caputo equivalences**
   (`MeasureTheory.regCaputoDeriv`, `MeasureTheory.regCaputoDeriv_eq_caputoDeriv`,
   `MeasureTheory.regCaputoDeriv_eq_iff_integral_eq`,
   `MeasureTheory.impulsiveRegCaputo_iff_integral`): equivalence between regularized Caputo
   problems and fractional Volterra integral equations for arbitrary continuous trajectories
   $z \in C([0, T]; E)$ and arbitrary piecewise continuous trajectories
   $z \in \mathcal{IC}([0, T]; E)$ without $C^1$ differentiability assumptions.

## Main declarations

- `MeasureTheory.riemannLiouvilleIntegrable_of_memLp`,
  `MeasureTheory.holder_riemannLiouvilleIntegral_of_memLp`,
  `MeasureTheory.continuousOn_riemannLiouvilleIntegral_of_memLp`,
  `MeasureTheory.norm_riemannLiouvilleIntegral_le_of_bound`.
- `MeasureTheory.caputoDeriv_eq_iff_integral_eq`,
  `MeasureTheory.riemannLiouvilleDeriv_eq_of_impulsive_integral`,
  `MeasureTheory.impulsiveCaputo_iff_integral`.
- `MeasureTheory.regCaputoDeriv`, `MeasureTheory.regCaputoDeriv_def`,
  `MeasureTheory.regCaputoDeriv_eq_caputoDeriv`,
  `MeasureTheory.regCaputoDeriv_eq_iff_integral_eq`,
  `MeasureTheory.impulsiveRegCaputo_iff_integral`.

## References

* Yun-hua Weng, Tao Chen, Nan-jing Huang, Donal O'Regan, *A new class of fractional impulsive
  differential hemivariational inequalities with an application*, arXiv:2011.07789 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Fractional Integral Regularity under $L^{1/p}$ Domination -/

section FractionalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_rpow_Ioo_of_neg_one_lt {α a b : ℝ} (hα : -1 < α) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ α) (Ioo a b) volume := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ α) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' hα
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (by simpa [sub_self] using (h0.comp_sub_left b).symm)

private lemma integral_rpow_Ioo_of_neg_one_lt {α a b : ℝ} (hα : -1 < α) (hab : a ≤ b) :
    ∫ s in Ioo a b, (b - s) ^ α = (b - a) ^ (α + 1) / (α + 1) := by
  have hpos : 0 < α + 1 := by linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Real.zero_rpow hpos.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ α) b, sub_self,
      integral_rpow (Or.inl hα), Real.zero_rpow hpos.ne', sub_zero]

private lemma holderConjugate_one_div_sub {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Real.HolderConjugate (1 / (1 - p)) (1 / p) where
  inv_add_inv_eq_inv := by
    have h1 : 0 < 1 - p := sub_pos.mpr hp1
    field_simp [hp.ne', h1.ne']; ring
  left_pos := one_div_pos.mpr (sub_pos.mpr hp1)
  right_pos := one_div_pos.mpr hp

private lemma lintegral_enorm_sub_rpow_eq {κ p a b : ℝ}
    (hpκ : p < κ) (hκ1 : κ < 1) (hab : a ≤ b) :
    (∫⁻ s in Ioo a b, ‖(b - s) ^ (κ - 1)‖ₑ ^ (1 / (1 - p))) ^ (1 - p) =
      ENNReal.ofReal (((b - a) ^ (1 + (κ - 1) / (1 - p)) /
        (1 + (κ - 1) / (1 - p))) ^ (1 - p)) := by
  have hp1 : 0 < 1 - p := by linarith
  have hexp_gt : -1 < (κ - 1) / (1 - p) := by rw [lt_div_iff₀ hp1]; linarith
  have hexp_pos : 0 < 1 + (κ - 1) / (1 - p) := by linarith
  have hint := integrableOn_rpow_Ioo_of_neg_one_lt hexp_gt hab
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun s : ℝ ↦ (b - s) ^ ((κ - 1) / (1 - p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
  have hlint : ∫⁻ s in Ioo a b, ‖(b - s) ^ (κ - 1)‖ₑ ^ (1 / (1 - p)) =
      ENNReal.ofReal ((b - a) ^ (1 + (κ - 1) / (1 - p)) / (1 + (κ - 1) / (1 - p))) := by
    have hcongr : ∫⁻ s in Ioo a b, ‖(b - s) ^ (κ - 1)‖ₑ ^ (1 / (1 - p)) =
        ∫⁻ s in Ioo a b, ENNReal.ofReal ((b - s) ^ ((κ - 1) / (1 - p))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hbs : 0 < b - s := sub_pos.mpr hs.2
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hbs.le _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hbs _),
        ← Real.rpow_mul hbs.le, mul_one_div]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_rpow_Ioo_of_neg_one_lt hexp_gt hab, add_comm ((κ - 1) / (1 - p)) 1]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg
    (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hexp_pos.le) hp1.le]

/-- Under an $L^{1/p}$ domination bound ($0 < p < \kappa < 1$), the left-sided Riemann–Liouville
integrand is integrable at every $t \in [0, T]$. -/
theorem riemannLiouvilleIntegrable_of_memLp {κ p T : ℝ} {φ : ℝ → ℝ} {h : ℝ → E}
    (hp : 0 < p) (hpκ : p < κ) (hκ1 : κ < 1)
    (hφ : MemLp φ (ENNReal.ofReal (1 / p)) (volume.restrict (Icc 0 T)))
    (hφ_nn : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 T)))
    (hh_le : ∀ t ∈ Icc 0 T, ‖h t‖ ≤ φ t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    RiemannLiouvilleIntegrable κ 0 h t := by
  rw [riemannLiouvilleIntegrable_iff]
  have hκ0 : 0 < κ := hp.trans hpκ
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ0
  have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hh_sub := hh_meas.mono_measure (Measure.restrict_mono hsub (le_refl volume))
  have hker_meas : Measurable (fun s : ℝ ↦ (t - s) ^ (κ - 1)) :=
    ((measurable_const (a := t)).sub measurable_id).pow_const (κ - 1)
  have hmeas : AEStronglyMeasurable (fun s ↦ ((t - s) ^ (κ - 1) / Real.Gamma κ) • h s)
      (volume.restrict (Ioo 0 t)) :=
    (hker_meas.div_const _).aestronglyMeasurable.smul hh_sub
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hconj := holderConjugate_one_div_sub hp (hpκ.trans hκ1)
  have hφ_sub := hφ.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub (le_refl volume))
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 t)) hconj
    hker_meas.aestronglyMeasurable.eNorm hφ_sub.eNorm
  have h1 : ∫⁻ s in Ioo 0 t, ‖((t - s) ^ (κ - 1) / Real.Gamma κ) • h s‖ₑ ≤
      ENNReal.ofReal (Real.Gamma κ)⁻¹ * ∫⁻ s in Ioo 0 t, ‖(t - s) ^ (κ - 1)‖ₑ * ‖φ s‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [eNorm_smul, div_eq_mul_inv, eNorm_mul, mul_comm ‖(t - s) ^ (κ - 1)‖ₑ, mul_assoc,
      Real.eNorm_eq_ofReal (inv_nonneg.mpr hG.le)]
    gcongr
    rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg (hφ_nn s (hsub hs))]
    exact hh_le s (hsub hs)
  have hflp :
      (∫⁻ s in Ioo 0 t, ‖(t - s) ^ (κ - 1)‖ₑ ^ (1 / (1 - p))) ^ (1 / (1 / (1 - p))) < ⊤ := by
    rw [one_div_one_div, lintegral_enorm_sub_rpow_eq hpκ hκ1 ht.1]; exact ENNReal.ofReal_lt_top
  have hglq : (∫⁻ s in Ioo 0 t, ‖φ s‖ₑ ^ (1 / p)) ^ (1 / (1 / p)) < ⊤ := by
    have hlt : eLpNorm φ (ENNReal.ofReal (1 / p)) (volume.restrict (Ioo 0 t)) < ⊤ :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub (le_refl volume))).trans_lt
        hφ.eLpNorm_lt_top
    have hp_pos : ENNReal.ofReal (1 / p) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (one_div_pos.mpr hp)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos ENNReal.ofReal_ne_top hφ_sub,
      ENNReal.toReal_ofReal (one_div_pos.mpr hp).le] at hlt
    exact hlt
  exact (h1.trans (mul_le_mul_right hholder _)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hflp hglq))

private lemma lintegral_kernel_diff_le {κ p t₁ t₂ : ℝ}
    (hp : 0 < p) (hpκ : p < κ) (hκ1 : κ < 1) (ht₁ : 0 < t₁) (hlt : t₁ < t₂) :
    (∫⁻ s in Ioo 0 t₁, ‖(t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)‖ₑ ^ (1 / (1 - p))) ^ (1 - p) ≤
      ENNReal.ofReal ((1 / (1 + (κ - 1) / (1 - p))) ^ (1 - p) * (t₂ - t₁) ^ (κ - p)) := by
  have hp1 : 0 < 1 - p := by linarith
  have hq : 0 < 1 / (1 - p) := one_div_pos.mpr hp1
  have hexp_gt : -1 < (κ - 1) / (1 - p) := by rw [lt_div_iff₀ hp1]; linarith
  have hα_pos : 0 < 1 + (κ - 1) / (1 - p) := by linarith
  have hα_eq : (1 + (κ - 1) / (1 - p)) * (1 - p) = κ - p := by field_simp [hp1.ne']; ring
  have hpoint : ∀ s ∈ Ioo 0 t₁,
      ((t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)) ^ (1 / (1 - p)) ≤
        (t₁ - s) ^ ((κ - 1) / (1 - p)) - (t₂ - s) ^ ((κ - 1) / (1 - p)) := by
    intro s hs
    have hs1 : 0 < t₁ - s := sub_pos.mpr hs.2
    have hs2 : 0 < t₂ - s := sub_pos.mpr (hs.2.trans hlt)
    have hle_pow : (t₂ - s) ^ (κ - 1) ≤ (t₁ - s) ^ (κ - 1) :=
      Real.rpow_le_rpow_of_nonpos hs1 (by linarith) (by linarith)
    set A : ℝ := ((t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)) ^ (1 / (1 - p))
    set B : ℝ := ((t₂ - s) ^ (κ - 1)) ^ (1 / (1 - p))
    have hA_nn : 0 ≤ A := Real.rpow_nonneg (sub_nonneg.mpr hle_pow) _
    have hB_nn : 0 ≤ B := Real.rpow_nonneg (Real.rpow_nonneg hs2.le _) _
    have hsub_add := Real.rpow_add_le_add_rpow hA_nn hB_nn hp1.le (by linarith)
    have hl1 : A ^ (1 - p) = (t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1) := by
      rw [← Real.rpow_mul (sub_nonneg.mpr hle_pow), one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hl2 : B ^ (1 - p) = (t₂ - s) ^ (κ - 1) := by
      rw [← Real.rpow_mul (Real.rpow_nonneg hs2.le _), one_div_mul_cancel hp1.ne', Real.rpow_one]
    rw [hl1, hl2, sub_add_cancel] at hsub_add
    have hpowq := Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg hA_nn hB_nn) _) hsub_add hq.le
    rw [← Real.rpow_mul (add_nonneg hA_nn hB_nn), mul_one_div_cancel hp1.ne', Real.rpow_one,
      ← Real.rpow_mul hs1.le, mul_one_div] at hpowq
    have hB_eq : B = (t₂ - s) ^ ((κ - 1) / (1 - p)) := by
      dsimp only [B]; rw [← Real.rpow_mul hs2.le, mul_one_div]
    linarith
  have hint_a := integrableOn_rpow_Ioo_of_neg_one_lt hexp_gt ht₁.le
  have hint_b := (integrableOn_rpow_Ioo_of_neg_one_lt hexp_gt (ht₁.trans hlt).le).mono_set
    (Ioo_subset_Ioo_right hlt.le)
  have hnn_diff : 0 ≤ᵐ[volume.restrict (Ioo 0 t₁)]
      fun s : ℝ ↦ (t₁ - s) ^ ((κ - 1) / (1 - p)) - (t₂ - s) ^ ((κ - 1) / (1 - p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2)
      (by linarith) (div_nonpos_of_nonpos_of_nonneg (by linarith) hp1.le))
  have hint_b_val : ∫ s in Ioo 0 t₁, (t₂ - s) ^ ((κ - 1) / (1 - p)) =
      (t₂ ^ (1 + (κ - 1) / (1 - p)) - (t₂ - t₁) ^ (1 + (κ - 1) / (1 - p))) /
        (1 + (κ - 1) / (1 - p)) := by
    have hsplit : (∫ s in Ioo 0 t₂, (t₂ - s) ^ ((κ - 1) / (1 - p))) =
        (∫ s in Ioo 0 t₁, (t₂ - s) ^ ((κ - 1) / (1 - p))) +
          ∫ s in Ioo t₁ t₂, (t₂ - s) ^ ((κ - 1) / (1 - p)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (ht₁.trans hlt).le,
        ← intervalIntegral.integral_of_le ht₁.le, ← intervalIntegral.integral_of_le hlt.le]
      have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (ht₁.trans hlt).le).mpr
        (integrableOn_rpow_Ioo_of_neg_one_lt hexp_gt (ht₁.trans hlt).le)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (uIcc_subset_uIcc_left
          (by rw [uIcc_of_le (ht₁.trans hlt).le]; exact ⟨ht₁.le, hlt.le⟩)))
        (hi.mono_set (uIcc_subset_uIcc_right
          (by rw [uIcc_of_le (ht₁.trans hlt).le]; exact ⟨ht₁.le, hlt.le⟩)))).symm
    have htot := integral_rpow_Ioo_of_neg_one_lt hexp_gt (ht₁.trans hlt).le
    have htail := integral_rpow_Ioo_of_neg_one_lt hexp_gt hlt.le
    rw [sub_zero, add_comm ((κ - 1) / (1 - p)) 1] at htot
    rw [add_comm ((κ - 1) / (1 - p)) 1] at htail
    linarith [hsplit, htot, htail, sub_div (t₂ ^ (1 + (κ - 1) / (1 - p)))
      ((t₂ - t₁) ^ (1 + (κ - 1) / (1 - p))) (1 + (κ - 1) / (1 - p))]
  have hint_diff_le : ∫ s in Ioo 0 t₁,
        ((t₁ - s) ^ ((κ - 1) / (1 - p)) - (t₂ - s) ^ ((κ - 1) / (1 - p))) ≤
      (t₂ - t₁) ^ (1 + (κ - 1) / (1 - p)) / (1 + (κ - 1) / (1 - p)) := by
    rw [integral_sub hint_a hint_b, integral_rpow_Ioo_of_neg_one_lt hexp_gt ht₁.le,
      sub_zero, add_comm ((κ - 1) / (1 - p)) 1, hint_b_val, ← sub_div]
    have h1 : t₁ ^ (1 + (κ - 1) / (1 - p)) ≤ t₂ ^ (1 + (κ - 1) / (1 - p)) :=
      Real.rpow_le_rpow ht₁.le hlt.le hα_pos.le
    exact div_le_div_of_nonneg_right (by linarith) hα_pos.le
  have hlint_le : ∫⁻ s in Ioo 0 t₁,
        ‖(t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)‖ₑ ^ (1 / (1 - p)) ≤
      ENNReal.ofReal ((t₂ - t₁) ^ (1 + (κ - 1) / (1 - p)) / (1 + (κ - 1) / (1 - p))) := by
    calc ∫⁻ s in Ioo 0 t₁, ‖(t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)‖ₑ ^ (1 / (1 - p))
        ≤ ∫⁻ s in Ioo 0 t₁, ENNReal.ofReal
            ((t₁ - s) ^ ((κ - 1) / (1 - p)) - (t₂ - s) ^ ((κ - 1) / (1 - p))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hs1 : 0 < t₁ - s := sub_pos.mpr hs.2
          have hle_pow : (t₂ - s) ^ (κ - 1) ≤ (t₁ - s) ^ (κ - 1) :=
            Real.rpow_le_rpow_of_nonpos hs1 (by linarith) (by linarith)
          rw [Real.eNorm_eq_ofReal (sub_nonneg.mpr hle_pow),
            ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hle_pow) hq.le]
          exact ENNReal.ofReal_le_ofReal (hpoint s hs)
      _ = ENNReal.ofReal (∫ s in Ioo 0 t₁,
            ((t₁ - s) ^ ((κ - 1) / (1 - p)) - (t₂ - s) ^ ((κ - 1) / (1 - p)))) :=
          (ofReal_integral_eq_lintegral_ofReal (hint_a.sub hint_b) hnn_diff).symm
      _ ≤ ENNReal.ofReal ((t₂ - t₁) ^ (1 + (κ - 1) / (1 - p)) / (1 + (κ - 1) / (1 - p))) :=
          ENNReal.ofReal_le_ofReal hint_diff_le
  calc (∫⁻ s in Ioo 0 t₁, ‖(t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)‖ₑ ^ (1 / (1 - p))) ^ (1 - p)
      ≤ (ENNReal.ofReal ((t₂ - t₁) ^ (1 + (κ - 1) / (1 - p)) /
          (1 + (κ - 1) / (1 - p)))) ^ (1 - p) :=
        ENNReal.rpow_le_rpow hlint_le hp1.le
    _ = ENNReal.ofReal ((1 / (1 + (κ - 1) / (1 - p))) ^ (1 - p) * (t₂ - t₁) ^ (κ - p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg
          (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _) hα_pos.le) hp1.le]
        congr 1
        rw [div_eq_mul_inv, mul_comm, ← one_div,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _),
          ← Real.rpow_mul (sub_nonneg.mpr hlt.le), hα_eq]

/-- Explicit $(\kappa - p)$-Hölder bound for the left-sided Riemann–Liouville fractional integral
under an $L^{1/p}$-dominated integrand ($0 < p < \kappa < 1$). -/
theorem holder_riemannLiouvilleIntegral_of_memLp {κ p T : ℝ} {φ : ℝ → ℝ} {h : ℝ → E}
    (hp : 0 < p) (hpκ : p < κ) (hκ1 : κ < 1) (_hT : 0 < T)
    (hφ : MemLp φ (ENNReal.ofReal (1 / p)) (volume.restrict (Icc 0 T)))
    (hφ_nn : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 T)))
    (hh_le : ∀ t ∈ Icc 0 T, ‖h t‖ ≤ φ t) :
    ∃ C ≥ 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ‖riemannLiouvilleIntegral κ 0 h t₂ - riemannLiouvilleIntegral κ 0 h t₁‖ ≤
        C * |t₂ - t₁| ^ (κ - p) := by
  have hκ0 : 0 < κ := hp.trans hpκ
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ0
  have hp1 : 0 < 1 - p := by linarith
  have hα_pos : 0 < 1 + (κ - 1) / (1 - p) := by
    have : (κ - p) / (1 - p) = 1 + (κ - 1) / (1 - p) := by field_simp [hp1.ne']; ring
    rw [← this]; exact div_pos (by linarith) hp1
  have hα_eq : (1 + (κ - 1) / (1 - p)) * (1 - p) = κ - p := by field_simp [hp1.ne']; ring
  let q : ℝ := 1 / (1 - p)
  let q' : ℝ := 1 / p
  have hconj := holderConjugate_one_div_sub hp (hpκ.trans hκ1)
  let Mφ : ℝ := (eLpNorm φ (ENNReal.ofReal q') (volume.restrict (Icc 0 T))).toReal
  have hMφ_nn : 0 ≤ Mφ := ENNReal.toReal_nonneg
  let K : ℝ := (1 / (1 + (κ - 1) / (1 - p))) ^ (1 - p)
  have hK_nn : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  let C : ℝ := 2 * (Real.Gamma κ)⁻¹ * K * Mφ
  have hC_nn : 0 ≤ C := by positivity
  have hφ_lq : ∀ sset : Set ℝ, sset ⊆ Icc 0 T →
      (∫⁻ s in sset, ‖φ s‖ₑ ^ q') ^ (1 / q') ≤ ENNReal.ofReal Mφ := by
    intro sset hss
    have hmono : volume.restrict sset ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono hss (le_refl volume)
    have h1 := eLpNorm_mono_measure φ hmono (p := ENNReal.ofReal q')
    have hq'_pos : ENNReal.ofReal q' ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (one_div_pos.mpr hp)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'_pos ENNReal.ofReal_ne_top
      (hφ.aestronglyMeasurable.mono_measure hmono),
      ENNReal.toReal_ofReal (one_div_pos.mpr hp).le] at h1
    exact h1.trans (ENNReal.ofReal_toReal_eq_iff.mpr hφ.eLpNorm_lt_top.ne).ge
  have hstep : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, t₁ ≤ t₂ →
      ‖riemannLiouvilleIntegral κ 0 h t₂ - riemannLiouvilleIntegral κ 0 h t₁‖ ≤
        C * (t₂ - t₁) ^ (κ - p) := by
    intro t₁ ht₁ t₂ ht₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp [Real.zero_rpow (sub_pos.mpr hpκ).ne']
    · have hint1 := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ hφ_nn hh_meas hh_le ht₁
      have hint2 := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ hφ_nn hh_meas hh_le ht₂
      have hsplit2 : riemannLiouvilleIntegral κ 0 h t₂ =
          (∫ s in Ioo 0 t₁, ((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s) +
            ∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s := by
        rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
          ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht₂.1, ← intervalIntegral.integral_of_le ht₁.1,
          ← intervalIntegral.integral_of_le hlt.le]
        have hi2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₂.1).mpr hint2
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hi2.mono_set (uIcc_subset_uIcc_left
            (by rw [uIcc_of_le ht₂.1]; exact ⟨ht₁.1, hlt.le⟩)))
          (hi2.mono_set (uIcc_subset_uIcc_right
            (by rw [uIcc_of_le ht₂.1]; exact ⟨ht₁.1, hlt.le⟩)))).symm
      have hdiff_eq : riemannLiouvilleIntegral κ 0 h t₂ - riemannLiouvilleIntegral κ 0 h t₁ =
          (∫ s in Ioo 0 t₁, (((t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1)) / Real.Gamma κ) • h s) +
            ∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s := by
        rw [hsplit2, riemannLiouvilleIntegral_def, add_sub_right_comm]
        congr 1
        rw [← integral_sub (hint2.mono_set (Ioo_subset_Ioo_right hlt.le)) hint1]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [← sub_smul, sub_div]
      have hterm2 : ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s‖ ≤
          (Real.Gamma κ)⁻¹ * K * Mφ * (t₂ - t₁) ^ (κ - p) := by
        have hsub : Ioo t₁ t₂ ⊆ Icc 0 T := fun s hs ↦ ⟨ht₁.1.trans hs.1.le, hs.2.le.trans ht₂.2⟩
        have hle_e : ENNReal.ofReal ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s‖ ≤
            ENNReal.ofReal ((Real.Gamma κ)⁻¹ * K * Mφ * (t₂ - t₁) ^ (κ - p)) := by
          have h1 : ENNReal.ofReal ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s‖ ≤
              ∫⁻ s in Ioo t₁ t₂, ‖((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s‖ₑ := by
            rw [ofReal_norm]; exact eNorm_integral_le_lintegral_eNorm _
          have h2 : ∫⁻ s in Ioo t₁ t₂, ‖((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s‖ₑ ≤
              ENNReal.ofReal (Real.Gamma κ)⁻¹ *
                ∫⁻ s in Ioo t₁ t₂, ‖(t₂ - s) ^ (κ - 1)‖ₑ * ‖φ s‖ₑ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [eNorm_smul, div_eq_mul_inv, eNorm_mul, mul_comm ‖(t₂ - s) ^ (κ - 1)‖ₑ, mul_assoc,
              Real.eNorm_eq_ofReal (inv_nonneg.mpr hG.le)]
            gcongr
            rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg (hφ_nn s (hsub hs))]
            exact hh_le s (hsub hs)
          have hker_m : Measurable (fun s : ℝ ↦ (t₂ - s) ^ (κ - 1)) :=
            ((measurable_const (a := t₂)).sub measurable_id).pow_const (κ - 1)
          have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo t₁ t₂)) hconj
            hker_m.aestronglyMeasurable.eNorm
            (hφ.aestronglyMeasurable.mono_measure
              (Measure.restrict_mono hsub (le_refl volume))).eNorm
          have h4 : (∫⁻ s in Ioo t₁ t₂, ‖(t₂ - s) ^ (κ - 1)‖ₑ ^ q) ^ (1 / q) =
              ENNReal.ofReal (K * (t₂ - t₁) ^ (κ - p)) := by
            dsimp only [q]
            rw [one_div_one_div, lintegral_enorm_sub_rpow_eq hpκ hκ1 hlt.le]
            congr 1
            rw [div_eq_mul_inv, mul_comm, ← one_div,
              Real.mul_rpow (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _),
              ← Real.rpow_mul (sub_nonneg.mpr hlt.le), hα_eq]
          calc ENNReal.ofReal ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s‖
              ≤ ENNReal.ofReal (Real.Gamma κ)⁻¹ *
                  ((∫⁻ s in Ioo t₁ t₂, ‖(t₂ - s) ^ (κ - 1)‖ₑ ^ q) ^ (1 / q) *
                    (∫⁻ s in Ioo t₁ t₂, ‖φ s‖ₑ ^ q') ^ (1 / q')) :=
                h1.trans (h2.trans (mul_le_mul_right h3 _))
            _ ≤ ENNReal.ofReal (Real.Gamma κ)⁻¹ *
                  (ENNReal.ofReal (K * (t₂ - t₁) ^ (κ - p)) * ENNReal.ofReal Mφ) := by
                rw [h4]; gcongr; exact hφ_lq _ hsub
            _ = ENNReal.ofReal ((Real.Gamma κ)⁻¹ * K * Mφ * (t₂ - t₁) ^ (κ - p)) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
        have hrhs_nn : 0 ≤ (Real.Gamma κ)⁻¹ * K * Mφ * (t₂ - t₁) ^ (κ - p) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _)
        exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle_e
      have hterm1 : ‖∫ s in Ioo 0 t₁,
            (((t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1)) / Real.Gamma κ) • h s‖ ≤
          (Real.Gamma κ)⁻¹ * K * Mφ * (t₂ - t₁) ^ (κ - p) := by
        rcases eq_or_lt_of_le ht₁.1 with ht₁0 | ht₁_pos
        · subst ht₁0
          rw [Ioo_self, setIntegral_empty, norm_zero]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _)
        · have hsub : Ioo 0 t₁ ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht₁.2)
          have hle_e : ENNReal.ofReal ‖∫ s in Ioo 0 t₁,
                (((t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1)) / Real.Gamma κ) • h s‖ ≤
              ENNReal.ofReal ((Real.Gamma κ)⁻¹ * K * Mφ * (t₂ - t₁) ^ (κ - p)) := by
            have h1 : ENNReal.ofReal ‖∫ s in Ioo 0 t₁,
                  (((t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1)) / Real.Gamma κ) • h s‖ ≤
                ∫⁻ s in Ioo 0 t₁,
                  ‖(((t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1)) / Real.Gamma κ) • h s‖ₑ := by
              rw [ofReal_norm]; exact eNorm_integral_le_lintegral_eNorm _
            have h2 : ∫⁻ s in Ioo 0 t₁,
                  ‖(((t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1)) / Real.Gamma κ) • h s‖ₑ ≤
                ENNReal.ofReal (Real.Gamma κ)⁻¹ *
                  ∫⁻ s in Ioo 0 t₁, ‖(t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)‖ₑ * ‖φ s‖ₑ := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [eNorm_smul, div_eq_mul_inv, eNorm_mul,
                mul_comm ‖(t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1)‖ₑ, mul_assoc,
                Real.eNorm_eq_ofReal (inv_nonneg.mpr hG.le),
                show (t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1) =
                  -((t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)) by ring, eNorm_neg]
              gcongr
              rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg (hφ_nn s (hsub hs))]
              exact hh_le s (hsub hs)
            have hf1_m : Measurable (fun s : ℝ ↦ (t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)) :=
              (((measurable_const (a := t₁)).sub measurable_id).pow_const (κ - 1)).sub
                (((measurable_const (a := t₂)).sub measurable_id).pow_const (κ - 1))
            have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 t₁)) hconj
              hf1_m.aestronglyMeasurable.eNorm
              (hφ.aestronglyMeasurable.mono_measure
                (Measure.restrict_mono hsub (le_refl volume))).eNorm
            have h4 : (∫⁻ s in Ioo 0 t₁,
                  ‖(t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)‖ₑ ^ q) ^ (1 / q) ≤
                ENNReal.ofReal (K * (t₂ - t₁) ^ (κ - p)) := by
              dsimp only [q, K]; rw [one_div_one_div]
              exact lintegral_kernel_diff_le hp hpκ hκ1 ht₁_pos hlt
            calc ENNReal.ofReal ‖∫ s in Ioo 0 t₁,
                  (((t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1)) / Real.Gamma κ) • h s‖
                ≤ ENNReal.ofReal (Real.Gamma κ)⁻¹ *
                    ((∫⁻ s in Ioo 0 t₁,
                      ‖(t₁ - s) ^ (κ - 1) - (t₂ - s) ^ (κ - 1)‖ₑ ^ q) ^ (1 / q) *
                      (∫⁻ s in Ioo 0 t₁, ‖φ s‖ₑ ^ q') ^ (1 / q')) :=
                  h1.trans (h2.trans (mul_le_mul_right h3 _))
              _ ≤ ENNReal.ofReal (Real.Gamma κ)⁻¹ *
                    (ENNReal.ofReal (K * (t₂ - t₁) ^ (κ - p)) * ENNReal.ofReal Mφ) := by
                  gcongr; exact hφ_lq _ hsub
              _ = ENNReal.ofReal ((Real.Gamma κ)⁻¹ * K * Mφ * (t₂ - t₁) ^ (κ - p)) := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; ring
          have hrhs_nn : 0 ≤ (Real.Gamma κ)⁻¹ * K * Mφ * (t₂ - t₁) ^ (κ - p) :=
            mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _)
          exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle_e
      rw [hdiff_eq]
      calc ‖(∫ s in Ioo 0 t₁, (((t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1)) / Real.Gamma κ) • h s) +
              ∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s‖
          ≤ ‖∫ s in Ioo 0 t₁, (((t₂ - s) ^ (κ - 1) - (t₁ - s) ^ (κ - 1)) / Real.Gamma κ) • h s‖ +
              ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (κ - 1) / Real.Gamma κ) • h s‖ := norm_add_le _ _
        _ ≤ (Real.Gamma κ)⁻¹ * K * Mφ * (t₂ - t₁) ^ (κ - p) +
              (Real.Gamma κ)⁻¹ * K * Mφ * (t₂ - t₁) ^ (κ - p) := add_le_add hterm1 hterm2
        _ = C * (t₂ - t₁) ^ (κ - p) := by dsimp only [C]; ring
  refine ⟨C, hC_nn, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]; exact hstep t₁ ht₁ t₂ ht₂ h12
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hstep t₂ ht₂ t₁ ht₁ h21

/-- Continuity of the left-sided Riemann–Liouville fractional integral on $[0, T]$ under an
$L^{1/p}$-dominated integrand ($0 < p < \kappa < 1$). -/
theorem continuousOn_riemannLiouvilleIntegral_of_memLp
    {κ p T : ℝ} {φ : ℝ → ℝ} {h : ℝ → E}
    (hp : 0 < p) (hpκ : p < κ) (hκ1 : κ < 1) (hT : 0 < T)
    (hφ : MemLp φ (ENNReal.ofReal (1 / p)) (volume.restrict (Icc 0 T)))
    (hφ_nn : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 T)))
    (hh_le : ∀ t ∈ Icc 0 T, ‖h t‖ ≤ φ t) :
    ContinuousOn (riemannLiouvilleIntegral κ 0 h) (Icc 0 T) := by
  obtain ⟨C, hC_nn, hhold⟩ :=
    holder_riemannLiouvilleIntegral_of_memLp hp hpκ hκ1 hT hφ hφ_nn hh_meas hh_le
  intro t₁ ht₁
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hC0 : C = 0
  · refine ⟨1, zero_lt_one, fun t₂ ht₂ _ ↦ ?_⟩
    rw [dist_eq_norm]
    have hb := hhold t₁ ht₁ t₂ ht₂; rw [hC0, zero_mul] at hb; exact hb.trans_lt hε
  · have hCpos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    have hα : 0 < κ - p := sub_pos.mpr hpκ
    refine ⟨(ε / C) ^ (1 / (κ - p)), Real.rpow_pos_of_pos (div_pos hε hCpos) _,
      fun t₂ ht₂ hdist ↦ ?_⟩
    rw [dist_eq_norm]; rw [Real.dist_eq] at hdist
    have hrp : |t₂ - t₁| ^ (κ - p) < ε / C := by
      calc |t₂ - t₁| ^ (κ - p) < ((ε / C) ^ (1 / (κ - p))) ^ (κ - p) :=
            Real.rpow_lt_rpow (abs_nonneg _) hdist hα
        _ = ε / C := by
            rw [← Real.rpow_mul (div_pos hε hCpos).le, one_div_mul_cancel hα.ne', Real.rpow_one]
    calc ‖riemannLiouvilleIntegral κ 0 h t₂ - riemannLiouvilleIntegral κ 0 h t₁‖
        ≤ C * |t₂ - t₁| ^ (κ - p) := hhold t₁ ht₁ t₂ ht₂
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hrp hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-- Explicit $L^\infty$ norm bound for the left-sided Riemann–Liouville fractional integral:
for $\kappa > 0$, $t \ge 0$, and $\|h(s)\| \le M$ on $(0, t)$,
$\|(I_{0^+}^\kappa h)(t)\| \le \frac{t^\kappa}{\kappa\,\Gamma(\kappa)} M$. -/
theorem norm_riemannLiouvilleIntegral_le_of_bound {κ t M : ℝ} {h : ℝ → E}
    (hκ : 0 < κ) (ht : 0 ≤ t) (hh_le : ∀ s ∈ Ioo 0 t, ‖h s‖ ≤ M) :
    ‖riemannLiouvilleIntegral κ 0 h t‖ ≤ (t ^ κ / (κ * Real.Gamma κ)) * M := by
  have hb := norm_riemannLiouvilleIntegral_le hκ ht hh_le
  rw [sub_zero, Real.Gamma_add_one hκ.ne'] at hb
  exact hb.trans_eq (by ring)

end FractionalRegularity

/-! ### 2. Caputo Impulsive Cauchy–Volterra Equivalence -/

section CaputoEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_rpow_div_gamma_smul {κ a t : ℝ} (hκ1 : κ < 1) (hat : a < t) (v : E) :
    HasDerivAt (fun y : ℝ ↦ ((y - a) ^ (1 - κ) / Real.Gamma (2 - κ)) • v)
      (((t - a) ^ (-κ) / Real.Gamma (1 - κ)) • v) t := by
  have hta : 0 < t - a := sub_pos.mpr hat
  have h1κ : (1 : ℝ) - κ ≠ 0 := by linarith
  have hG : 0 < Real.Gamma (1 - κ) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (1 - κ)) (1 * (t - a) ^ (-κ) * (1 - κ)) t :=
    (((hasDerivAt_id' t).sub_const a).rpow_const (p := 1 - κ) (Or.inl hta.ne')).congr_deriv
      (by rw [show 1 - κ - 1 = -κ by ring]; ring)
  have hdiv : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (1 - κ) / Real.Gamma (2 - κ))
      ((t - a) ^ (-κ) / Real.Gamma (1 - κ)) t := by
    refine (hpow.div_const (Real.Gamma (2 - κ))).congr_deriv ?_
    rw [show (2 : ℝ) - κ = (1 - κ) + 1 by ring, Real.Gamma_add_one h1κ]
    field_simp [h1κ, hG.ne']
  exact hdiv.smul_const v

private lemma hasDerivAt_setIntegral_Ioo {T t : ℝ} {u : ℝ → E} [CompleteSpace E]
    (hu : ContinuousOn u (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun y ↦ ∫ s in Ioo 0 y, u s) (u t) t := by
  have hT : 0 < T := ht.1.trans ht.2
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hcl : Continuous fun s ↦ u (clamp s) :=
    hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hd_i := intervalIntegral.integral_hasDerivAt_right (hcl.intervalIntegrable 0 t)
    hcl.aestronglyMeasurable.stronglyMeasurableAtFilter hcl.continuousAt
  have hcl_t : clamp t = t := by simp [clamp, min_eq_right ht.2.le, max_eq_right ht.1.le]
  rw [hcl_t] at hd_i
  refine hd_i.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  simp [clamp, min_eq_right (hs.2.le.trans hy.2.le), max_eq_right hs.1.le]

private lemma hasDerivAt_rl_comp_of_continuousOn [CompleteSpace E] {κ T t : ℝ} {u : ℝ → E}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hu : ContinuousOn u (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (riemannLiouvilleIntegral (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u)) (u t) t := by
  have hev : riemannLiouvilleIntegral (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u) =ᶠ[𝓝 t]
      fun y ↦ ∫ s in Ioo 0 y, u s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) hκ0 hu
      (Ioo_subset_Icc_self hy), sub_add_cancel, riemannLiouvilleIntegral_one]
  exact (hasDerivAt_setIntegral_Ioo hu ht).congr_of_eventuallyEq hev

/-- **Interior-anchored Caputo Cauchy–Volterra equivalence**: for $0 < \kappa < 1$,
$0 < a \le T$, continuous $u : \mathbb{R} \to E$ on $[0, T]$, and $z \in C^1([0, T]; E)$,
the Caputo problem ${}^C D_{0^+}^\kappa z = u$ on $(0, T)$ with $z(a) = z_0$ holds if and only if
$z(t) = z_0 - (I_{0^+}^\kappa u)(a) + (I_{0^+}^\kappa u)(t)$ for all $t \in [0, T]$. -/
theorem caputoDeriv_eq_iff_integral_eq [CompleteSpace E] {κ a T : ℝ} {u z : ℝ → E} {z₀ : E}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (ha : 0 < a) (haT : a ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hz : ContDiffOn ℝ 1 z (Icc 0 T)) :
    ((∀ t ∈ Ioo 0 T, caputoDeriv κ 0 z t = u t) ∧ z a = z₀) ↔
      ∀ t ∈ Icc 0 T,
        z t = z₀ - riemannLiouvilleIntegral κ 0 u a + riemannLiouvilleIntegral κ 0 u t := by
  have hT : 0 < T := ha.trans_le haT
  constructor
  · rintro ⟨hcap, hza⟩ t ht
    have hcongr : ∀ x ∈ Icc 0 T,
        riemannLiouvilleIntegral κ 0 (caputoDeriv κ 0 z) x =
          riemannLiouvilleIntegral κ 0 u x := fun x hx ↦
      riemannLiouvilleIntegral_congr fun s hs ↦ hcap s ⟨hs.1, hs.2.trans_le hx.2⟩
    have hzt := riemannLiouvilleIntegral_caputoDeriv hκ0 hκ1 hz ht
    have hza' := riemannLiouvilleIntegral_caputoDeriv hκ0 hκ1 hz ⟨ha.le, haT⟩
    rw [hcongr t ht] at hzt
    rw [hcongr a ⟨ha.le, haT⟩, hza] at hza'
    have h1 : z t = z 0 + riemannLiouvilleIntegral κ 0 u t := eq_add_of_sub_eq' hzt.symm
    have h2 : z 0 = z₀ - riemannLiouvilleIntegral κ 0 u a :=
      eq_sub_of_add_eq (eq_add_of_sub_eq' hza'.symm).symm
    rw [h1, h2]
  · intro hint
    refine ⟨fun t ht ↦ ?_, by simpa using hint a ⟨ha.le, haT⟩⟩
    have hconst : z 0 = z₀ - riemannLiouvilleIntegral κ 0 u a := by
      simpa using hint 0 ⟨le_rfl, hT.le⟩
    have hrl_eq : riemannLiouvilleDeriv κ 0 z t =
        riemannLiouvilleDeriv κ 0 (fun s ↦ z 0 + riemannLiouvilleIntegral κ 0 u s) t := by
      rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      rw [hint s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩, ← hconst]
    have hrl_split :
        riemannLiouvilleDeriv κ 0 (fun s ↦ z 0 + riemannLiouvilleIntegral κ 0 u s) t =
          ((t - 0) ^ (-κ) / Real.Gamma (1 - κ)) • z 0 + u t := by
      rw [riemannLiouvilleDeriv_def]
      have hev : riemannLiouvilleIntegral (1 - κ) 0
            (fun s ↦ z 0 + riemannLiouvilleIntegral κ 0 u s) =ᶠ[𝓝 t]
          fun y ↦ ((y - 0) ^ (1 - κ) / Real.Gamma (2 - κ)) • z 0 +
            riemannLiouvilleIntegral (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u) y := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        have h1 : RiemannLiouvilleIntegrable (1 - κ) 0 (fun _ : ℝ ↦ z 0) y :=
          ContinuousOn.riemannLiouvilleIntegrable (by linarith) continuousOn_const
        have h2 : RiemannLiouvilleIntegrable (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u) y :=
          ContinuousOn.riemannLiouvilleIntegrable (by linarith)
            ((continuousOn_riemannLiouvilleIntegral hκ0 hT.le hu).mono
              (Icc_subset_Icc_right hy.2.le))
        change riemannLiouvilleIntegral (1 - κ) 0
          ((fun _ ↦ z 0) + riemannLiouvilleIntegral κ 0 u) y = _
        rw [riemannLiouvilleIntegral_add h1 h2,
          riemannLiouvilleIntegral_const (by linarith) hy.1.le (z 0),
          show 1 - κ + 1 = 2 - κ by ring]
      exact (((hasDerivAt_rpow_div_gamma_smul hκ1 ht.1 (z 0)).add
        (hasDerivAt_rl_comp_of_continuousOn hκ0 hκ1 hu ht)).congr_of_eventuallyEq hev).deriv
    have hdefect := riemannLiouvilleDeriv_eq_caputoDeriv_add hκ1 hz ht
    rw [hrl_eq, hrl_split] at hdefect
    exact add_left_cancel (by rw [add_comm]; exact hdefect.symm)

/-- Direct Riemann–Liouville fractional differentiation of an impulsive fractional integral
equation: without assuming $C^1$ regularity of the continuous part, if $z$ satisfies the impulsive
integral equation on $[0, T]$, then
$D_{0^+}^\kappa z(t) = u(t) + \frac{t^{-\kappa}}{\Gamma(1 - \kappa)} z_0 +
\sum_{\tau_{i+1} < t} \frac{(t - \tau_{i+1})^{-\kappa}}{\Gamma(1 - \kappa)}
\Theta_i(z(\tau_{i+1}))$
at every non-impulse point $t \in (0, T) \setminus \{\tau_1, \dots, \tau_m\}$. -/
theorem riemannLiouvilleDeriv_eq_of_impulsive_integral [CompleteSpace E] {m : ℕ}
    {g : ImpulseGrid m} {κ : ℝ} {u : ℝ → E} {Θ : Fin m → E → E} {z₀ : E} {z : ImpulsiveCont g E}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hu : ContinuousOn u (Icc 0 g.T))
    (hint : ∀ t ∈ Icc 0 g.T,
      z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
        riemannLiouvilleIntegral κ 0 u t)
    {t : ℝ} (ht : t ∈ Ioo 0 g.T) (hnot : ∀ j : Fin m, t ≠ g.node j) :
    riemannLiouvilleDeriv κ 0 z t =
      u t + (t ^ (-κ) / Real.Gamma (1 - κ)) • z₀ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
          ((t - g.node i) ^ (-κ) / Real.Gamma (1 - κ)) • Θ i (z (g.node i)) := by
  have hG1κ : 0 < Real.Gamma (1 - κ) := Real.Gamma_pos_of_pos (by linarith)
  let step : Fin m → ℝ → E := fun i s ↦ (Ioi (g.node i)).indicator (fun _ ↦ Θ i (z (g.node i))) s
  have hstep_rl : ∀ i : Fin m, ∀ y ∈ Ioo 0 g.T,
      riemannLiouvilleIntegral (1 - κ) 0 (step i) y =
        if g.node i < y then
          ((y - g.node i) ^ (1 - κ) / Real.Gamma (2 - κ)) • Θ i (z (g.node i))
        else 0 := by
    intro i y _
    by_cases hlt : g.node i < y
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), riemannLiouvilleIntegral_def]
      have hsub : Ioo (g.node i) y ⊆ Ioo 0 y := Ioo_subset_Ioo_left (g.node_mem_Ioo i).1.le
      have hcongr : ∫ s in Ioo 0 y, ((y - s) ^ (1 - κ - 1) / Real.Gamma (1 - κ)) • step i s =
          ∫ s in Ioo 0 y, (Ioo (g.node i) y).indicator
            (fun s ↦ ((y - s) ^ (1 - κ - 1) / Real.Gamma (1 - κ)) • Θ i (z (g.node i))) s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        by_cases his : g.node i < s
        · simp [step, indicator_of_mem (show s ∈ Ioi (g.node i) from his),
            indicator_of_mem (show s ∈ Ioo (g.node i) y from ⟨his, hs.2⟩)]
        · simp [step, indicator_of_notMem (show s ∉ Ioi (g.node i) from his),
            indicator_of_notMem (show s ∉ Ioo (g.node i) y from fun h ↦ his h.1)]
      rw [hcongr, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
      simpa [riemannLiouvilleIntegral_def, show 1 - κ + 1 = 2 - κ by ring] using
        riemannLiouvilleIntegral_const (by linarith : 0 < 1 - κ) hlt.le (Θ i (z (g.node i)))
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim), riemannLiouvilleIntegral_def]
      have hzero : ∀ s ∈ Ioo 0 y, ((y - s) ^ (1 - κ - 1) / Real.Gamma (1 - κ)) • step i s = 0 := by
        intro s hs
        have hnotlt : s ∉ Ioi (g.node i) := fun h ↦ hlt (h.trans hs.2)
        simp [step, indicator_of_notMem hnotlt]
      rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]
  have hstep_int : ∀ i : Fin m, ∀ y ∈ Ioo 0 g.T,
      RiemannLiouvilleIntegrable (1 - κ) 0 (step i) y := by
    intro i y hy
    rw [riemannLiouvilleIntegrable_iff]
    have hdom : IntegrableOn (fun s : ℝ ↦ (‖Θ i (z (g.node i))‖ / Real.Gamma (1 - κ)) *
        (y - s) ^ (1 - κ - 1)) (Ioo 0 y) volume :=
      (integrableOn_rpow_Ioo_of_neg_one_lt (by linarith) hy.1.le).const_mul _
    have hker_m : Measurable (fun s : ℝ ↦ (y - s) ^ (1 - κ - 1) / Real.Gamma (1 - κ)) :=
      (((measurable_const (a := y)).sub measurable_id).pow_const _).div_const _
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ((y - s) ^ (1 - κ - 1) / Real.Gamma (1 - κ)) • step i s)
        (volume.restrict (Ioo 0 y)) :=
      hker_m.aestronglyMeasurable.smul (aestronglyMeasurable_const.indicator measurableSet_Ioi)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hys : 0 < y - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hys _),
      abs_of_pos hG1κ]
    have hns : ‖step i s‖ ≤ ‖Θ i (z (g.node i))‖ := by
      dsimp only [step]; rw [norm_indicator_eq_indicator_norm]
      by_cases hmem : s ∈ Ioi (g.node i)
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]; exact norm_nonneg _
    calc (y - s) ^ (1 - κ - 1) / Real.Gamma (1 - κ) * ‖step i s‖
        ≤ (y - s) ^ (1 - κ - 1) / Real.Gamma (1 - κ) * ‖Θ i (z (g.node i))‖ :=
          mul_le_mul_of_nonneg_left hns (by positivity)
      _ = ‖Θ i (z (g.node i))‖ / Real.Gamma (1 - κ) * (y - s) ^ (1 - κ - 1) := by ring
  have hsum_int_set : ∀ (S : Finset (Fin m)), ∀ y ∈ Ioo 0 g.T,
      RiemannLiouvilleIntegrable (1 - κ) 0 (∑ i ∈ S, step i) y := by
    intro S y hy
    induction S using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb]; exact (hstep_int b y hy).add ih
  have hrl_sum_set : ∀ (S : Finset (Fin m)), ∀ y ∈ Ioo 0 g.T,
      riemannLiouvilleIntegral (1 - κ) 0 (∑ i ∈ S, step i) y =
        ∑ i ∈ S, riemannLiouvilleIntegral (1 - κ) 0 (step i) y := by
    intro S y hy
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        riemannLiouvilleIntegral_add (hstep_int a y hy) (hsum_int_set s y hy), ih]
  have hev : riemannLiouvilleIntegral (1 - κ) 0 z =ᶠ[𝓝 t] fun y ↦
      ((y - 0) ^ (1 - κ) / Real.Gamma (2 - κ)) • z₀ +
        (∑ i : Fin m, if g.node i < y then
          ((y - g.node i) ^ (1 - κ) / Real.Gamma (2 - κ)) • Θ i (z (g.node i)) else 0) +
        riemannLiouvilleIntegral (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u) y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    have hcongr : riemannLiouvilleIntegral (1 - κ) 0 z y =
        riemannLiouvilleIntegral (1 - κ) 0
          (((fun _ ↦ z₀) + ∑ i : Fin m, step i) + riemannLiouvilleIntegral κ 0 u) y := by
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      rw [hint s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩]
      simp only [Pi.add_apply, Finset.sum_apply, step, Set.indicator_apply, Set.mem_Ioi,
        Finset.sum_filter]
    have h1 : RiemannLiouvilleIntegrable (1 - κ) 0 (fun _ : ℝ ↦ z₀) y :=
      ContinuousOn.riemannLiouvilleIntegrable (by linarith) continuousOn_const
    have h2 := hsum_int_set Finset.univ y hy
    have h3 : RiemannLiouvilleIntegrable (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u) y :=
      ContinuousOn.riemannLiouvilleIntegrable (by linarith)
        ((continuousOn_riemannLiouvilleIntegral hκ0 g.pos_T.le hu).mono
          (Icc_subset_Icc_right hy.2.le))
    rw [hcongr, riemannLiouvilleIntegral_add (h1.add h2) h3,
      riemannLiouvilleIntegral_add h1 h2,
      riemannLiouvilleIntegral_const (by linarith) hy.1.le z₀,
      show 1 - κ + 1 = 2 - κ by ring, hrl_sum_set Finset.univ y hy]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ hstep_rl i y hy
  have hd_step : ∀ i : Fin m, HasDerivAt
      (fun y : ℝ ↦ if g.node i < y then
        ((y - g.node i) ^ (1 - κ) / Real.Gamma (2 - κ)) • Θ i (z (g.node i)) else 0)
      (if g.node i < t then
        ((t - g.node i) ^ (-κ) / Real.Gamma (1 - κ)) • Θ i (z (g.node i)) else 0) t := by
    intro i
    rcases lt_or_gt_of_ne (hnot i).symm with hlt | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
      refine (hasDerivAt_rpow_div_gamma_smul hκ1 hlt (Θ i (z (g.node i)))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hlt] with y hy
      exact ite_eq_left_iff.mpr (fun h ↦ (h (mem_Ioi.mp hy)).elim)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hgt.le h).elim)]
      refine (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hgt] with y hy
      exact ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr (mem_Iio.mp hy).le h).elim)
  have hd_sum : HasDerivAt (fun y ↦ ∑ i : Fin m, if g.node i < y then
        ((y - g.node i) ^ (1 - κ) / Real.Gamma (2 - κ)) • Θ i (z (g.node i)) else 0)
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
        ((t - g.node i) ^ (-κ) / Real.Gamma (1 - κ)) • Θ i (z (g.node i))) t := by
    rw [Finset.sum_filter]
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd_step i
  rw [riemannLiouvilleDeriv_def]
  have hderiv := ((((hasDerivAt_rpow_div_gamma_smul hκ1 ht.1 z₀).add hd_sum).add
    (hasDerivAt_rl_comp_of_continuousOn hκ0 hκ1 hu ht)).congr_of_eventuallyEq hev).deriv
  rw [hderiv, sub_zero]; abel

private lemma deriv_eq_deriv_contPart_of_not_node {m : ℕ} {g : ImpulseGrid m}
    (z : ImpulsiveCont g E) {s : ℝ} (hnot : ∀ j : Fin m, s ≠ g.node j) :
    deriv z s =
      deriv (fun t ↦
        z t - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i) s := by
  let c : E := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < s), z.jump i
  have hopen : ∀ i : Fin m, {t : ℝ | g.node i < t ↔ g.node i < s} ∈ 𝓝 s := fun i ↦ by
    rcases lt_or_gt_of_ne (hnot i).symm with hlt | hgt
    · filter_upwards [Ioi_mem_nhds hlt] with t ht; simp [mem_Ioi.mp ht, hlt]
    · filter_upwards [Iio_mem_nhds hgt] with t ht
      simp [not_lt.mpr (mem_Iio.mp ht).le, not_lt.mpr hgt.le]
  have hev : (fun t ↦
        z t - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i) =ᶠ[𝓝 s]
      fun t ↦ z t - c := by
    filter_upwards [eventually_all.mpr hopen] with t ht
    dsimp only [c]; congr 2; ext i; simp [ht i]
  rw [hev.deriv_eq, deriv_sub_const]

private lemma jump_and_zero_of_impulsive_integral {m : ℕ} {g : ImpulseGrid m}
    {κ : ℝ} {u : ℝ → E} {Θ : Fin m → E → E} {z₀ : E} {z : ImpulsiveCont g E}
    (hκ0 : 0 < κ) (hu : ContinuousOn u (Icc 0 g.T))
    (hint : ∀ t ∈ Icc 0 g.T,
      z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
        riemannLiouvilleIntegral κ 0 u t) :
    (∀ j : Fin m, z.jump j = Θ j (z (g.node j))) ∧ z 0 = z₀ := by
  have hz0 : z 0 = z₀ := by
    have h0 := hint 0 ⟨le_rfl, g.pos_T.le⟩
    have hempty : Finset.univ.filter (fun i : Fin m ↦ g.node i < 0) = ∅ := by
      ext i; simp [not_lt.mpr (g.node_mem_Ioo i).1.le]
    simpa [hempty] using h0
  refine ⟨fun j ↦ ?_, hz0⟩
  have hnode := hint (g.node j) (Ioo_subset_Icc_self (g.node_mem_Ioo j))
  have hrl_tend : Tendsto (riemannLiouvilleIntegral κ 0 u) (𝓝[>] (g.node j))
      (𝓝 (riemannLiouvilleIntegral κ 0 u (g.node j))) :=
    ((continuousOn_riemannLiouvilleIntegral hκ0 g.pos_T.le hu).continuousAt
      (Icc_mem_nhds (g.node_mem_Ioo j).1 (g.node_mem_Ioo j).2)).tendsto.mono_left
      nhdsWithin_le_nhds
  let S_after : E := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i ≤ g.node j),
    Θ i (z (g.node i))
  have hsum_ev : ∀ᶠ t in 𝓝[>] (g.node j),
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i))) = S_after := by
    filter_upwards [Ioo_mem_nhdsGT (g.castSucc_lt_succ j.succ)] with t ht
    dsimp only [S_after]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hilt; by_contra hgt; push Not at hgt
      have hij : j < i := g.strictMono_node.lt_iff_lt.mp hgt
      have hle : g.τ j.succ.succ ≤ g.node i := by
        rw [ImpulseGrid.node_def]
        exact g.strictMono.monotone (by simp [Fin.le_iff_val_le_val]; omega)
      linarith [ht.2]
    · intro hle; exact lt_of_le_of_lt hle ht.1
  have hmem_Icc : ∀ᶠ t in 𝓝[>] (g.node j), t ∈ Icc 0 g.T := by
    filter_upwards [Ioo_mem_nhdsGT (g.node_mem_Ioo j).2] with t ht
    exact ⟨(g.node_mem_Ioo j).1.le.trans ht.1.le, ht.2.le⟩
  have htend_rhs : Tendsto z (𝓝[>] (g.node j))
      (𝓝 (z₀ + S_after + riemannLiouvilleIntegral κ 0 u (g.node j))) := by
    have h1 : Tendsto (fun t ↦ z₀ +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i))) +
          riemannLiouvilleIntegral κ 0 u t)
        (𝓝[>] (g.node j))
        (𝓝 (z₀ + S_after + riemannLiouvilleIntegral κ 0 u (g.node j))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.congr' (hsum_ev.mono fun _ h ↦ h.symm))).add
        hrl_tend
    exact h1.congr' (hmem_Icc.mono fun t ht ↦ (hint t ht).symm)
  have hright_eq := tendsto_nhds_unique (z.tendsto_rightLim j) htend_rhs
  have hset : Finset.univ.filter (fun i : Fin m ↦ g.node i ≤ g.node j) =
      insert j (Finset.univ.filter (fun i : Fin m ↦ g.node i < g.node j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hle ↦ (eq_or_lt_of_le hle).imp (fun h ↦ g.strictMono_node.injective h) id,
      fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) le_of_lt⟩
  have hnotmem : j ∉ Finset.univ.filter (fun i : Fin m ↦ g.node i < g.node j) := by simp
  rw [ImpulsiveCont.jump_def, hright_eq]
  dsimp only [S_after]
  rw [hset, Finset.sum_insert hnotmem]
  nth_rw 2 [hnode]; abel

/-- **Impulsive Caputo Cauchy–Volterra equivalence**: for $0 < \kappa < 1$, an impulse grid
`g : ImpulseGrid m`, continuous $u : \mathbb{R} \to E$ on $[0, T]$, impulse maps
$\Theta_j : E \to E$, and $z \in \mathcal{IC}([0, T]; E)$ whose continuous part
$z_{\mathrm{cont}}(t) = z(t) - \sum_{\tau_{i+1} < t} \Delta z(\tau_{i+1})$ is $C^1$ on $[0, T]$,
the impulsive Caputo Cauchy problem holds if and only if
$z(t) = z_0 + \sum_{\tau_{i+1} < t} \Theta_i(z(\tau_{i+1})) + (I_{0^+}^\kappa u)(t)$ for all
$t \in [0, T]$. -/
theorem impulsiveCaputo_iff_integral [CompleteSpace E] {m : ℕ} {g : ImpulseGrid m}
    {κ : ℝ} {u : ℝ → E} {Θ : Fin m → E → E} {z₀ : E} {z : ImpulsiveCont g E}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hu : ContinuousOn u (Icc 0 g.T))
    (hz_cont : ContDiffOn ℝ 1
      (fun t ↦ z t - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i)
      (Icc 0 g.T)) :
    ((∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) → caputoDeriv κ 0 z t = u t) ∧
        (∀ j : Fin m, z.jump j = Θ j (z (g.node j))) ∧ z 0 = z₀) ↔
      ∀ t ∈ Icc 0 g.T,
        z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
          riemannLiouvilleIntegral κ 0 u t := by
  let zc : ℝ → E :=
    fun t ↦ z t - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i
  have hcap_eq : ∀ t ∈ Ioo 0 g.T, caputoDeriv κ 0 z t = caputoDeriv κ 0 zc t := by
    intro t _
    rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ s ∂volume, ∀ j : Fin m, s ≠ g.node j :=
      ae_all_iff.mpr fun j ↦ by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with s _ hnot
    rw [deriv_eq_deriv_contPart_of_not_node z hnot]
  have hzc_zero : zc 0 = z 0 := by
    dsimp only [zc]
    have hempty : Finset.univ.filter (fun i : Fin m ↦ g.node i < 0) = ∅ := by
      ext i; simp [not_lt.mpr (g.node_mem_Ioo i).1.le]
    rw [hempty, Finset.sum_empty, sub_zero]
  have hzc_cap_cont : ContinuousOn (caputoDeriv κ 0 zc) (Icc 0 g.T) := by
    have hd_cont := hz_cont.continuousOn_derivWithin (uniqueDiffOn_Icc g.pos_T) le_rfl
    refine (continuousOn_riemannLiouvilleIntegral (by linarith : 0 < 1 - κ) g.pos_T.le
      hd_cont).congr fun t ht ↦ ?_
    rw [caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun s hs ↦
      (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).symm
  constructor
  · rintro ⟨hcap, hjump, hz0⟩ t ht
    have hcap_zc : ∀ s ∈ Ioo 0 g.T, caputoDeriv κ 0 zc s = u s := by
      intro s hs
      have hcont_c := hzc_cap_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
      have hcont_u := hu.continuousAt (Icc_mem_nhds hs.1 hs.2)
      have hdense : ∃ᶠ r in 𝓝[≠] s, r ∈ Ioo 0 g.T ∧ ∀ j : Fin m, r ≠ g.node j := by
        rw [frequently_iff]
        intro U hU
        obtain ⟨V, hV_open, hsV, hVU⟩ := mem_nhdsWithin.mp hU
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open s hsV
        let S : Finset ℝ := Finset.univ.image g.node ∪ {s}
        let d : ℝ := min (min (s / 2) ((g.T - s) / 2)) (ε / 2)
        have hd_pos : 0 < d := lt_min (lt_min (half_pos hs.1) (half_pos (sub_pos.mpr hs.2)))
          (half_pos hε_pos)
        obtain ⟨r, hr_Ioo, hr_notS⟩ := ((Ioo_infinite (by linarith : s < s + d)).sdiff
          S.finite_toSet).nonempty
        refine ⟨r, hVU ⟨hball ?_, ?_⟩, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr_Ioo.1)]
          have : d ≤ ε / 2 := min_le_right _ _; linarith [hr_Ioo.2]
        · intro hr_mem
          have hrs : r = s := mem_singleton_iff.mp hr_mem
          exact hr_notS (Finset.mem_coe.mpr (by simp [S, hrs]))
        · have : d ≤ (g.T - s) / 2 := (min_le_left _ _).trans (min_le_right _ _)
          exact ⟨hs.1.trans hr_Ioo.1, by linarith [hr_Ioo.2]⟩
        · intro j hEq; exact hr_notS (Finset.mem_coe.mpr (by simp [S, hEq]))
      have hlim : Tendsto (fun r ↦ caputoDeriv κ 0 zc r - u r) (𝓝[≠] s)
          (𝓝 (caputoDeriv κ 0 zc s - u s)) :=
        (hcont_c.sub hcont_u).tendsto.mono_left nhdsWithin_le_nhds
      have hfreq0 : ∃ᶠ r in 𝓝[≠] s, caputoDeriv κ 0 zc r - u r = 0 :=
        hdense.mono fun r ⟨hr, hnot⟩ ↦ by rw [← hcap_eq r hr, hcap r hr hnot, sub_self]
      by_contra hne
      exact (hfreq0.and_eventually
        (hlim.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne)))).exists.elim
        fun _ ⟨h1, h2⟩ ↦ h2 h1
    have hzc_eq := (caputoDeriv_eq_iff_integral_eq (z := zc) (z₀ := zc g.T)
      hκ0 hκ1 (a := g.T) g.pos_T le_rfl hu hz_cont).mp ⟨hcap_zc, rfl⟩
    have hzc_t : zc t = zc g.T - riemannLiouvilleIntegral κ 0 u g.T +
        riemannLiouvilleIntegral κ 0 u t := hzc_eq t ht
    have hzc_0 : zc 0 = zc g.T - riemannLiouvilleIntegral κ 0 u g.T := by
      simpa using hzc_eq 0 ⟨le_rfl, g.pos_T.le⟩
    rw [hzc_zero, hz0] at hzc_0
    rw [← hzc_0] at hzc_t
    have hz_t : z t = zc t + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i :=
      (sub_add_cancel _ _).symm
    rw [hz_t, hzc_t, Finset.sum_congr rfl fun i _ ↦ hjump i]; abel
  · intro hint
    obtain ⟨hjump, hz0⟩ := jump_and_zero_of_impulsive_integral hκ0 hu hint
    have hzc_int : ∀ t ∈ Icc 0 g.T, zc t = z₀ + riemannLiouvilleIntegral κ 0 u t := by
      intro t ht
      dsimp only [zc]
      rw [hint t ht, Finset.sum_congr rfl fun i _ ↦ hjump i]; abel
    have hcap_zc := ((caputoDeriv_eq_iff_integral_eq (z := zc) (z₀ := zc g.T)
      hκ0 hκ1 (a := g.T) g.pos_T le_rfl hu hz_cont).mpr
      (fun t ht ↦ by rw [hzc_int t ht, hzc_int g.T ⟨g.pos_T.le, le_rfl⟩]; abel)).1
    exact ⟨fun t ht _ ↦ by rw [hcap_eq t ht]; exact hcap_zc t ht, hjump, hz0⟩

/-! ### 3. Unconditional Regularized Caputo Derivative and Cauchy–Volterra Equivalences -/

/-- **Kilbas–Srivastava–Trujillo regularized Caputo fractional derivative** of order $\kappa$
anchored at $a$:
$({}^C D_{a^+}^\kappa f)(x) := D_{a^+}^\kappa \bigl(s \mapsto f(s) - f(a)\bigr)(x)
= \frac{\mathrm{d}}{\mathrm{d}x} I_{a^+}^{1 - \kappa}\bigl(s \mapsto f(s) - f(a)\bigr)(x)$,
defined for continuous functions without requiring $f \in C^1([a, b]; E)$. -/
def regCaputoDeriv (κ a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  riemannLiouvilleDeriv κ a (fun s ↦ f s - f a) x

/-- Definitional unfolding of `MeasureTheory.regCaputoDeriv`. -/
lemma regCaputoDeriv_def (κ a : ℝ) (f : ℝ → E) (x : ℝ) :
    regCaputoDeriv κ a f x = riemannLiouvilleDeriv κ a (fun s ↦ f s - f a) x := rfl

/-- Consistency of the regularized Caputo derivative with the classical Caputo derivative on
$C^1([a, b]; E)$: for $0 < \kappa < 1$, $f \in C^1([a, b]; E)$, and $x \in (a, b)$,
`regCaputoDeriv κ a f x = caputoDeriv κ a f x`. -/
theorem regCaputoDeriv_eq_caputoDeriv [CompleteSpace E] {κ a b x : ℝ} {f : ℝ → E}
    (_hκ0 : 0 < κ) (hκ1 : κ < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    regCaputoDeriv κ a f x = caputoDeriv κ a f x := by
  have hf_sub : ContDiffOn ℝ 1 (fun s ↦ f s - f a) (Icc a b) := hf.sub contDiffOn_const
  rw [regCaputoDeriv_def, riemannLiouvilleDeriv_eq_caputoDeriv_add hκ1 hf_sub hx,
    sub_self, smul_zero, add_zero, caputoDeriv_def, caputoDeriv_def]
  exact riemannLiouvilleIntegral_congr fun s _ ↦ deriv_sub_const (f := f) (f a)

private lemma eq_zero_on_Icc_of_continuousOn_of_hasDerivAt_zero {a b : ℝ} {f : ℝ → E}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b)) (hf_a : f a = 0)
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    ∀ t ∈ Icc a b, f t = 0 := by
  rcases hab.eq_or_lt with rfl | hlt
  · intro t ht; rw [le_antisymm ht.2 ht.1, hf_a]
  · have hconst_Ioo : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x = f y := fun x hx y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hf_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hf_deriv s hs).deriv) hx hy
    let mid : ℝ := (a + b) / 2
    have hmid : mid ∈ Ioo a b := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    have hseq_a : Tendsto (fun n : ℕ ↦ a + (mid - a) / ((n : ℝ) + 1)) atTop (𝓝[Icc a b] a) := by
      have h0 : Tendsto (fun n : ℕ ↦ (mid - a) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_const_div_atTop_nhds_zero_nat (mid - a)).comp (tendsto_add_atTop_nat 1)
      have h1 := (tendsto_const_nhds (x := a)).add h0
      rw [add_zero] at h1
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
        (Eventually.of_forall fun n ↦ ?_)
      have hpos : 0 < (mid - a) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hmid.1) (by positivity)
      have hle : (mid - a) / ((n : ℝ) + 1) ≤ mid - a :=
        div_le_self (sub_pos.mpr hmid.1).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith, by linarith [hmid.2]⟩
    have hf_mid : f mid = 0 := by
      have htend_a : Tendsto (fun n : ℕ ↦ f (a + (mid - a) / ((n : ℝ) + 1))) atTop (𝓝 (f a)) :=
        (hf_cont a ⟨le_rfl, hlt.le⟩).tendsto.comp hseq_a
      have hev : ∀ᶠ n : ℕ in atTop, f (a + (mid - a) / ((n : ℝ) + 1)) = f mid := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hn
        have hpos : 0 < (mid - a) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hmid.1) (by positivity)
        have hlt_mid : (mid - a) / ((n : ℝ) + 1) < mid - a :=
          div_lt_self (sub_pos.mpr hmid.1) hn1
        exact hconst_Ioo _ ⟨by linarith, by linarith [hmid.2]⟩ mid hmid
      rw [← hf_a]
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) htend_a
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hta
    · exact hf_a
    · rcases eq_or_lt_of_le ht.2 with rfl | htb
      · have hseq_b :
            Tendsto (fun n : ℕ ↦ t - (t - mid) / ((n : ℝ) + 1)) atTop (𝓝[Icc a t] t) := by
          have h0 : Tendsto (fun n : ℕ ↦ (t - mid) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
              (tendsto_const_div_atTop_nhds_zero_nat (t - mid)).comp (tendsto_add_atTop_nat 1)
          have h1 := (tendsto_const_nhds (x := t)).sub h0
          rw [sub_zero] at h1
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
            (Eventually.of_forall fun n ↦ ?_)
          have hpos : 0 < (t - mid) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hmid.2) (by positivity)
          have hle : (t - mid) / ((n : ℝ) + 1) ≤ t - mid :=
            div_le_self (sub_pos.mpr hmid.2).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact ⟨by linarith [hmid.1], by linarith⟩
        have htend_b : Tendsto (fun n : ℕ ↦ f (t - (t - mid) / ((n : ℝ) + 1))) atTop (𝓝 (f t)) :=
          (hf_cont t ⟨hta.le, le_rfl⟩).tendsto.comp hseq_b
        have hev_b : ∀ᶠ n : ℕ in atTop, f (t - (t - mid) / ((n : ℝ) + 1)) = 0 := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hn
          have hpos : 0 < (t - mid) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hmid.2) (by positivity)
          have hlt_mid : (t - mid) / ((n : ℝ) + 1) < t - mid :=
            div_lt_self (sub_pos.mpr hmid.2) hn1
          rw [hconst_Ioo _ ⟨by linarith [hmid.1], by linarith⟩ mid hmid, hf_mid]
        exact tendsto_nhds_unique htend_b
          (tendsto_const_nhds.congr' (hev_b.mono fun _ h ↦ h.symm))
      · rw [hconst_Ioo t ⟨hta, htb⟩ mid hmid, hf_mid]

/-- **Unconditional regularized Caputo Cauchy–Volterra equivalence**: on a real Banach space $E$,
for $0 < \kappa < 1$, $0 \le a \le T$, $0 < T$, and arbitrary continuous functions
$u, z \in C([0, T]; E)$ (with **no** $C^1$ differentiability hypothesis on $z$),
$I_{0^+}^{1 - \kappa}(z - z(0))$ has derivative $u(t)$ at every $t \in (0, T)$ and $z(a) = z_0$
if and only if $z(t) = z_0 - (I_{0^+}^\kappa u)(a) + (I_{0^+}^\kappa u)(t)$ for all
$t \in [0, T]$. -/
theorem regCaputoDeriv_eq_iff_integral_eq [CompleteSpace E] {κ a T : ℝ} {u z : ℝ → E} {z₀ : E}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (ha : 0 ≤ a) (haT : a ≤ T) (hT : 0 < T)
    (hu : ContinuousOn u (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T)) :
    ((∀ t ∈ Ioo 0 T,
        HasDerivAt (riemannLiouvilleIntegral (1 - κ) 0 (fun s ↦ z s - z 0)) (u t) t) ∧
      z a = z₀) ↔
      ∀ t ∈ Icc 0 T,
        z t = z₀ - riemannLiouvilleIntegral κ 0 u a + riemannLiouvilleIntegral κ 0 u t := by
  let w : ℝ → E := fun s ↦ z s - z 0
  have hw_cont : ContinuousOn w (Icc 0 T) := hz.sub continuousOn_const
  constructor
  · rintro ⟨hderiv, hza⟩
    let F : ℝ → E := riemannLiouvilleIntegral (1 - κ) 0 w
    let G : ℝ → E := riemannLiouvilleIntegral (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u)
    have hF_cont : ContinuousOn F (Icc 0 T) :=
      continuousOn_riemannLiouvilleIntegral (by linarith) hT.le hw_cont
    have hG_cont : ContinuousOn G (Icc 0 T) :=
      continuousOn_riemannLiouvilleIntegral (by linarith) hT.le
        (continuousOn_riemannLiouvilleIntegral hκ0 hT.le hu)
    have hFG_zero : ∀ y ∈ Icc 0 T, F y - G y = 0 :=
      eq_zero_on_Icc_of_continuousOn_of_hasDerivAt_zero hT.le (hF_cont.sub hG_cont) (by simp [F, G])
        (fun t ht ↦ by
          simpa using (hderiv t ht).fun_sub (hasDerivAt_rl_comp_of_continuousOn hκ0 hκ1 hu ht))
    have hFG_eq : ∀ y ∈ Icc 0 T, F y = G y := fun y hy ↦ sub_eq_zero.mp (hFG_zero y hy)
    have hint_eq : ∀ x ∈ Icc 0 T,
        ∫ s in Ioo 0 x, w s = ∫ s in Ioo 0 x, riemannLiouvilleIntegral κ 0 u s := by
      intro x hx
      have hcongr : riemannLiouvilleIntegral κ 0 F x = riemannLiouvilleIntegral κ 0 G x :=
        riemannLiouvilleIntegral_congr fun y hy ↦ hFG_eq y ⟨hy.1.le, hy.2.le.trans hx.2⟩
      have hlhs : riemannLiouvilleIntegral κ 0 F x = ∫ s in Ioo 0 x, w s := by
        dsimp only [F]
        rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral hκ0 (by linarith) hw_cont hx,
          add_sub_cancel, riemannLiouvilleIntegral_one]
      have hrhs : riemannLiouvilleIntegral κ 0 G x =
          ∫ s in Ioo 0 x, riemannLiouvilleIntegral κ 0 u s := by
        dsimp only [G]
        rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral hκ0 (by linarith)
            (continuousOn_riemannLiouvilleIntegral hκ0 hT.le hu) hx,
          add_sub_cancel, riemannLiouvilleIntegral_one]
      rw [← hlhs, ← hrhs, hcongr]
    have hw_rl : ∀ t ∈ Icc 0 T, w t = riemannLiouvilleIntegral κ 0 u t := by
      have hrl_cont := continuousOn_riemannLiouvilleIntegral hκ0 hT.le hu
      have hw_Ioo : ∀ t ∈ Ioo 0 T, w t = riemannLiouvilleIntegral κ 0 u t := by
        intro t ht
        have hd1 := hasDerivAt_setIntegral_Ioo hw_cont ht
        have hd2 : HasDerivAt (fun y ↦ ∫ s in Ioo 0 y, w s)
            (riemannLiouvilleIntegral κ 0 u t) t := by
          refine (hasDerivAt_setIntegral_Ioo hrl_cont ht).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
          exact hint_eq y (Ioo_subset_Icc_self hy)
        exact hd1.unique hd2
      have hdiff_cont : ContinuousOn (fun t ↦ w t - riemannLiouvilleIntegral κ 0 u t) (Icc 0 T) :=
        hw_cont.sub hrl_cont
      have hdiff_zero : ∀ t ∈ Icc 0 T, w t - riemannLiouvilleIntegral κ 0 u t = 0 :=
        eq_zero_on_Icc_of_continuousOn_of_hasDerivAt_zero hT.le hdiff_cont (by simp [w])
          (fun t ht ↦ by
            refine (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
            exact sub_eq_zero.mpr (hw_Ioo s hs))
      exact fun t ht ↦ sub_eq_zero.mp (hdiff_zero t ht)
    have hza_eq : z a - z 0 = riemannLiouvilleIntegral κ 0 u a := hw_rl a ⟨ha, haT⟩
    have hz0_eq : z 0 = z₀ - riemannLiouvilleIntegral κ 0 u a := by
      rw [hza] at hza_eq; exact eq_sub_of_add_eq' (eq_add_of_sub_eq hza_eq).symm
    intro t ht
    have hzt := hw_rl t ht
    dsimp only [w] at hzt
    rw [eq_add_of_sub_eq hzt, hz0_eq]; abel
  · intro hint
    refine ⟨fun t ht ↦ ?_, by simpa using hint a ⟨ha, haT⟩⟩
    have hz0_eq : z 0 = z₀ - riemannLiouvilleIntegral κ 0 u a := by
      simpa using hint 0 ⟨le_rfl, hT.le⟩
    have hev : riemannLiouvilleIntegral (1 - κ) 0 w =ᶠ[𝓝 t]
        riemannLiouvilleIntegral (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      dsimp only [w]
      rw [hint s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩, hz0_eq]; abel
    exact (hasDerivAt_rl_comp_of_continuousOn hκ0 hκ1 hu ht).congr_of_eventuallyEq hev

/-- **Unconditional impulsive regularized Caputo Cauchy–Volterra equivalence**: for an impulse grid
`g : ImpulseGrid m`, $0 < \kappa < 1$, continuous $u : \mathbb{R} \to E$ on $[0, T]$, impulse maps
$\Theta_j : E \to E$, initial state $z_0 \in E$, and **any** $z \in \mathcal{IC}([0, T]; E)$
(with zero $C^1$ differentiability assumptions), letting
$z_{\mathrm{cont}}(t) := z(t) - \sum_{\tau_{i+1} < t} \Delta z(\tau_{i+1})$, the regularized Caputo
impulsive problem holds if and only if
$z(t) = z_0 + \sum_{\tau_{i+1} < t} \Theta_i(z(\tau_{i+1})) + (I_{0^+}^\kappa u)(t)$ for all
$t \in [0, T]$. -/
theorem impulsiveRegCaputo_iff_integral [CompleteSpace E] {m : ℕ} {g : ImpulseGrid m}
    {κ : ℝ} {u : ℝ → E} {Θ : Fin m → E → E} {z₀ : E} {z : ImpulsiveCont g E}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hu : ContinuousOn u (Icc 0 g.T)) :
    let z_cont : ℝ → E :=
      fun t ↦ z t - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i
    ((∀ t ∈ Ioo 0 g.T,
        HasDerivAt (riemannLiouvilleIntegral (1 - κ) 0 (fun s ↦ z_cont s - z_cont 0)) (u t) t) ∧
      (∀ j : Fin m, z.jump j = Θ j (z (g.node j))) ∧ z 0 = z₀) ↔
      ∀ t ∈ Icc 0 g.T,
        z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
          riemannLiouvilleIntegral κ 0 u t := by
  intro z_cont
  have hzc_cont : ContinuousOn z_cont (Icc 0 g.T) := z.continuousOn_sub_sum_jump
  have hzc_zero : z_cont 0 = z 0 := by
    dsimp only [z_cont]
    have hempty : Finset.univ.filter (fun i : Fin m ↦ g.node i < 0) = ∅ := by
      ext i; simp [not_lt.mpr (g.node_mem_Ioo i).1.le]
    rw [hempty, Finset.sum_empty, sub_zero]
  constructor
  · rintro ⟨hderiv, hjump, hz0⟩ t ht
    have hzc_eq := (regCaputoDeriv_eq_iff_integral_eq (z := z_cont) (z₀ := z₀)
      hκ0 hκ1 le_rfl g.pos_T.le g.pos_T hu hzc_cont).mp ⟨hderiv, by rw [hzc_zero, hz0]⟩
    have hzc_t := hzc_eq t ht
    rw [riemannLiouvilleIntegral_same, sub_zero] at hzc_t
    have hz_t :
        z t = z_cont t + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i :=
      (sub_add_cancel _ _).symm
    rw [hz_t, hzc_t, Finset.sum_congr rfl fun i _ ↦ hjump i]; abel
  · intro hint
    obtain ⟨hjump, hz0⟩ := jump_and_zero_of_impulsive_integral hκ0 hu hint
    have hzc_int :
        ∀ t ∈ Icc 0 g.T,
          z_cont t = z₀ - riemannLiouvilleIntegral κ 0 u 0 + riemannLiouvilleIntegral κ 0 u t := by
      intro t ht
      dsimp only [z_cont]
      rw [riemannLiouvilleIntegral_same, sub_zero, hint t ht,
        Finset.sum_congr rfl fun i _ ↦ hjump i]
      abel
    have hderiv := ((regCaputoDeriv_eq_iff_integral_eq (z := z_cont) (z₀ := z₀)
      hκ0 hκ1 le_rfl g.pos_T.le g.pos_T hu hzc_cont).mpr hzc_int).1
    exact ⟨hderiv, hjump, hz0⟩

end CaputoEquivalence

end MeasureTheory

end
