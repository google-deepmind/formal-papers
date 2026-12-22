module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundMollifier
public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Estimate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.LeviForm

/-!
# $L^2$ Translation Modulus for Cut-Off $\overline{\partial}$-Neumann Forms

This module establishes the uniform $L^2$ translation-modulus estimate for smoothly cut-off
$(0, k+1)$-forms in the weak $\overline{\partial}$ and flat-weight $\overline{\partial}^*$
domain on an open set $U \subseteq \mathbb{C}^n$, together with the $L^2$ mollification
approximation bound `PaperLib.Complex.integral_norm_sq_mollifyForm_sub_le`.

## Main declarations

* `PaperLib.Complex.integral_norm_sq_mollifyForm_sub_le`: $L^2$ error bound for `mollifyForm` in
  terms of a translation-modulus constant.
* `PaperLib.Complex.l2_translation_modulus_cutoff_coord`: uniform $L^2$ translation-modulus
  estimate for `χ • u` in terms of the graph norm of `u` on `U`.

## References

* E. J. Straube, *Lectures on the $L^2$-Sobolev Theory of the $\overline{\partial}$-Neumann
  Problem*, ESI Lectures in Mathematics and Physics, European Mathematical Society, 2010,
  Section 2.2 and Theorem 4.8.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland,
  1990, Chapter IV.
* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal Pointwise Topology

namespace PaperLib.Complex

/-! ### Young's Inequality, FTC Translation Modulus, and Flat-Weight Gradient Bound -/

section TranslationModulus

variable {n : ℕ}

private lemma norm_sq_integral_prob_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {κ : α → ℝ} (hκ_nn : ∀ y, 0 ≤ κ y) (hκ_int : ∫ y, κ y ∂ν = 1)
    {g : α → ℂ} (hκg1 : Integrable (fun y ↦ κ y * ‖g y‖) ν)
    (hκg2 : Integrable (fun y ↦ κ y * ‖g y‖ ^ 2) ν)
    (hκ_i : Integrable κ ν) :
    ‖∫ y, (κ y : ℂ) * g y ∂ν‖ ^ 2 ≤ ∫ y, κ y * ‖g y‖ ^ 2 ∂ν := by
  have h1 : ‖∫ y, (κ y : ℂ) * g y ∂ν‖ ≤ ∫ y, κ y * ‖g y‖ ∂ν := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hκ_nn y)]
  set c : ℝ := ∫ y, κ y * ‖g y‖ ∂ν
  have hc_nn : 0 ≤ c := integral_nonneg fun y ↦ mul_nonneg (hκ_nn y) (norm_nonneg _)
  have h2 : c ^ 2 ≤ ∫ y, κ y * ‖g y‖ ^ 2 ∂ν := by
    have hnn : 0 ≤ ∫ y, κ y * (‖g y‖ - c) ^ 2 ∂ν :=
      integral_nonneg fun y ↦ mul_nonneg (hκ_nn y) (sq_nonneg _)
    have hexp : (fun y ↦ κ y * (‖g y‖ - c) ^ 2) =
        fun y ↦ (κ y * ‖g y‖ ^ 2 - (2 * c) * (κ y * ‖g y‖)) + c ^ 2 * κ y := by
      ext y; ring
    have hsub_int : Integrable (fun y ↦ κ y * ‖g y‖ ^ 2 - (2 * c) * (κ y * ‖g y‖)) ν :=
      hκg2.sub (hκg1.const_mul (2 * c))
    rw [hexp, integral_add hsub_int (hκ_i.const_mul (c ^ 2)),
      integral_sub hκg2 (hκg1.const_mul (2 * c)), integral_const_mul, integral_const_mul,
      hκ_int] at hnn
    dsimp only [c] at hnn ⊢
    nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma integral_norm_sq_mollifyForm_le {μ : Measure (Fin n → ℂ)} [μ.IsAddHaarMeasure]
    (m : ℕ) {F : (Fin n → ℂ) → ℂ} (hF : MemLp F 2 μ) :
    ∫ x, ‖mollifyForm μ m F x‖ ^ 2 ∂μ ≤ ∫ x, ‖F x‖ ^ 2 ∂μ := by
  let ρ := ContDiffBump.shrinking (c := (0 : Fin n → ℂ)) one_pos m
  let κ : (Fin n → ℂ) → ℝ := ρ.normed μ
  have hκ_nn (y : Fin n → ℂ) : 0 ≤ κ y := ρ.nonneg_normed y
  have hκ_int : ∫ y, κ y ∂μ = 1 := ρ.integral_normed
  have hκ_cont : Continuous κ := ρ.continuous_normed
  have hκ_cpt : HasCompactSupport κ := ρ.hasCompactSupport_normed
  have hκ_i : Integrable κ μ := hκ_cont.integrable_of_hasCompactSupport hκ_cpt
  obtain ⟨Mκ, hMκ⟩ := hκ_cpt.exists_bound_of_continuousOn hκ_cont.continuousOn
  have hMκ_all (y : Fin n → ℂ) : κ y ≤ max Mκ 0 := by
    by_cases hy : y ∈ tsupport κ
    · exact (Real.le_norm_self (κ y)).trans ((hMκ y hy).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hy]; exact le_max_right _ _
  let F₀ : (Fin n → ℂ) → ℂ := hF.aestronglyMeasurable.mk F
  have hF_ae : F =ᵐ[μ] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hF₀_sm : StronglyMeasurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hF₀_mem : MemLp F₀ 2 μ := hF.ae_eq hF_ae
  have hF₀_sq : Integrable (fun x ↦ ‖F₀ x‖ ^ 2) μ := hF₀_mem.norm.integrable_sq
  have hmoll_eq (x : Fin n → ℂ) : mollifyForm μ m F x = ∫ y, (κ y : ℂ) * F₀ (x - y) ∂μ := by
    have hmf : mollifyForm μ m F = κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F := rfl
    rw [hmf, convolution_def]
    refine integral_congr_ae ?_
    have hshift : (fun y ↦ F (x - y)) =ᵐ[μ] (fun y ↦ F₀ (x - y)) :=
      (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae_eq_comp hF_ae
    filter_upwards [hshift] with y hy
    simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, hy]
  have hpt (x : Fin n → ℂ) :
      ‖mollifyForm μ m F x‖ ^ 2 ≤ ∫ y, κ y * ‖F₀ (x - y)‖ ^ 2 ∂μ := by
    rw [hmoll_eq x]
    have hshift_mem : MemLp (fun y ↦ F₀ (x - y)) 2 μ :=
      hF₀_mem.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)
    have hκg2 : Integrable (fun y ↦ κ y * ‖F₀ (x - y)‖ ^ 2) μ :=
      Integrable.mono' (hshift_mem.norm.integrable_sq.const_mul (max Mκ 0))
        (hκ_cont.aestronglyMeasurable.mul
          (hshift_mem.aestronglyMeasurable.norm.pow 2))
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hκ_nn y) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hMκ_all y) (sq_nonneg _))
    have hκg1 : Integrable (fun y ↦ κ y * ‖F₀ (x - y)‖) μ :=
      Integrable.mono' (hκ_i.add hκg2)
        (hκ_cont.aestronglyMeasurable.mul hshift_mem.aestronglyMeasurable.norm)
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hκ_nn y) (norm_nonneg _))]
          have hle : ‖F₀ (x - y)‖ ≤ 1 + ‖F₀ (x - y)‖ ^ 2 := by
            nlinarith [sq_nonneg (‖F₀ (x - y)‖ - 1)]
          calc κ y * ‖F₀ (x - y)‖ ≤ κ y * (1 + ‖F₀ (x - y)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hle (hκ_nn y)
            _ = κ y + κ y * ‖F₀ (x - y)‖ ^ 2 := by ring)
    exact norm_sq_integral_prob_le hκ_nn hκ_int hκg1 hκg2 hκ_i
  have hG_meas : Measurable (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
      ENNReal.ofReal (κ p.2 * ‖F₀ (p.1 - p.2)‖ ^ 2)) :=
    ((hκ_cont.measurable.comp measurable_snd).mul
      (((hF₀_sm.measurable.comp
        (measurable_fst.sub measurable_snd)).norm).pow_const 2)).ennreal_ofReal
  have hlint_le : ∫⁻ x, ENNReal.ofReal (‖mollifyForm μ m F x‖ ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (‖F₀ x‖ ^ 2) ∂μ := by
    calc ∫⁻ x, ENNReal.ofReal (‖mollifyForm μ m F x‖ ^ 2) ∂μ
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (κ y * ‖F₀ (x - y)‖ ^ 2) ∂μ ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          have hshift_mem : MemLp (fun y ↦ F₀ (x - y)) 2 μ :=
            hF₀_mem.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)
          have hκg2 : Integrable (fun y ↦ κ y * ‖F₀ (x - y)‖ ^ 2) μ :=
            Integrable.mono' (hshift_mem.norm.integrable_sq.const_mul (max Mκ 0))
              (hκ_cont.aestronglyMeasurable.mul
                (hshift_mem.aestronglyMeasurable.norm.pow 2))
              (.of_forall fun y ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (hκ_nn y) (sq_nonneg _))]
                exact mul_le_mul_of_nonneg_right (hMκ_all y) (sq_nonneg _))
          calc ENNReal.ofReal (‖mollifyForm μ m F x‖ ^ 2)
              ≤ ENNReal.ofReal (∫ y, κ y * ‖F₀ (x - y)‖ ^ 2 ∂μ) :=
                ENNReal.ofReal_le_ofReal (hpt x)
            _ = ∫⁻ y, ENNReal.ofReal (κ y * ‖F₀ (x - y)‖ ^ 2) ∂μ :=
                (ofReal_integral_eq_lintegral_ofReal hκg2
                  (.of_forall fun y ↦ mul_nonneg (hκ_nn y) (sq_nonneg _)))
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (κ y * ‖F₀ (x - y)‖ ^ 2) ∂μ ∂μ :=
          lintegral_lintegral_swap hG_meas.aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (κ y) * ∫⁻ x, ENNReal.ofReal (‖F₀ (x - y)‖ ^ 2) ∂μ ∂μ := by
          refine lintegral_congr fun y ↦ ?_
          simp_rw [ENNReal.ofReal_mul (hκ_nn y)]
          have hm : Measurable fun x ↦ ENNReal.ofReal (‖F₀ (x - y)‖ ^ 2) :=
            ((hF₀_sm.measurable.comp (measurable_id.sub_const y)).norm.pow_const 2).ennreal_ofReal
          exact lintegral_const_mul _ hm
      _ = ∫⁻ y, ENNReal.ofReal (κ y) * ∫⁻ x, ENNReal.ofReal (‖F₀ x‖ ^ 2) ∂μ ∂μ := by
          refine lintegral_congr fun y ↦ ?_
          congr 1
          exact (measurePreserving_sub_right μ y).lintegral_comp
            (hF₀_sm.measurable.norm.pow_const 2 |>.ennreal_ofReal)
      _ = (∫⁻ y, ENNReal.ofReal (κ y) ∂μ) * ∫⁻ x, ENNReal.ofReal (‖F₀ x‖ ^ 2) ∂μ :=
          lintegral_mul_const _ (hκ_cont.measurable.ennreal_ofReal)
      _ = ENNReal.ofReal 1 * ∫⁻ x, ENNReal.ofReal (‖F₀ x‖ ^ 2) ∂μ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hκ_i (.of_forall hκ_nn), hκ_int]
      _ = ∫⁻ x, ENNReal.ofReal (‖F₀ x‖ ^ 2) ∂μ := by simp
  have hRHS_fin : ∫⁻ x, ENNReal.ofReal (‖F₀ x‖ ^ 2) ∂μ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hF₀_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hmoll_eq_int : ∫ x, ‖mollifyForm μ m F x‖ ^ 2 ∂μ =
      (∫⁻ x, ENNReal.ofReal (‖mollifyForm μ m F x‖ ^ 2) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((contDiff_mollifyForm
        (hF.locallyIntegrable one_le_two) m).continuous.aestronglyMeasurable.norm.pow 2)
  have hF_eq_int : ∫ x, ‖F x‖ ^ 2 ∂μ = (∫⁻ x, ENNReal.ofReal (‖F₀ x‖ ^ 2) ∂μ).toReal := by
    rw [integral_congr_ae (hF_ae.mono fun x hx ↦ by rw [hx]),
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        (hF₀_mem.aestronglyMeasurable.norm.pow 2)]
  rw [hmoll_eq_int, hF_eq_int]
  exact ENNReal.toReal_mono hRHS_fin hlint_le

/-- $L^2$ approximation error of `mollifyForm` controlled by a uniform translation
modulus. -/
theorem integral_norm_sq_mollifyForm_sub_le {μ : Measure (Fin n → ℂ)} [μ.IsAddHaarMeasure]
    (m : ℕ) {F : (Fin n → ℂ) → ℂ} (hF : MemLp F 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hmod : ∀ y : Fin n → ℂ, ∫ x, ‖F (x - y) - F x‖ ^ 2 ∂μ ≤ B * ‖y‖ ^ 2) :
    ∫ x, ‖mollifyForm μ m F x - F x‖ ^ 2 ∂μ ≤
      B * ((ContDiffBump.shrinking (c := (0 : Fin n → ℂ)) one_pos m).rOut) ^ 2 := by
  let ρ := ContDiffBump.shrinking (c := (0 : Fin n → ℂ)) one_pos m
  let κ : (Fin n → ℂ) → ℝ := ρ.normed μ
  have hκ_nn (y : Fin n → ℂ) : 0 ≤ κ y := ρ.nonneg_normed y
  have hκ_int : ∫ y, κ y ∂μ = 1 := ρ.integral_normed
  have hκ_cont : Continuous κ := ρ.continuous_normed
  have hκ_cpt : HasCompactSupport κ := ρ.hasCompactSupport_normed
  have hκ_i : Integrable κ μ := hκ_cont.integrable_of_hasCompactSupport hκ_cpt
  obtain ⟨Mκ, hMκ⟩ := hκ_cpt.exists_bound_of_continuousOn hκ_cont.continuousOn
  have hMκ_all (y : Fin n → ℂ) : κ y ≤ max Mκ 0 := by
    by_cases hy : y ∈ tsupport κ
    · exact (Real.le_norm_self (κ y)).trans ((hMκ y hy).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hy]; exact le_max_right _ _
  let F₀ : (Fin n → ℂ) → ℂ := hF.aestronglyMeasurable.mk F
  have hF_ae : F =ᵐ[μ] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hF₀_sm : StronglyMeasurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hF₀_mem : MemLp F₀ 2 μ := hF.ae_eq hF_ae
  have hmod₀ (y : Fin n → ℂ) : ∫ x, ‖F₀ (x - y) - F₀ x‖ ^ 2 ∂μ ≤ B * ‖y‖ ^ 2 := by
    have hshift : (fun x ↦ F (x - y)) =ᵐ[μ] (fun x ↦ F₀ (x - y)) :=
      (measurePreserving_sub_right μ y).quasiMeasurePreserving.ae_eq_comp hF_ae
    have hcongr : ∫ x, ‖F (x - y) - F x‖ ^ 2 ∂μ = ∫ x, ‖F₀ (x - y) - F₀ x‖ ^ 2 ∂μ :=
      integral_congr_ae (hshift.mp (hF_ae.mono fun x hx1 hx2 ↦ by
        dsimp only at hx2 ⊢; rw [hx1, hx2]))
    exact hcongr ▸ hmod y
  have hdiff_eq (x : Fin n → ℂ) :
      mollifyForm μ m F x - F₀ x = ∫ y, (κ y : ℂ) * (F₀ (x - y) - F₀ x) ∂μ := by
    have hshift_mem : MemLp (fun y ↦ F₀ (x - y)) 2 μ :=
      hF₀_mem.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)
    have h1 : Integrable (fun y ↦ (κ y : ℂ) * F₀ (x - y)) μ :=
      Integrable.mono' (hκ_i.add (hshift_mem.norm.integrable_sq.const_mul (max Mκ 0)))
        ((Complex.continuous_ofReal.comp hκ_cont).aestronglyMeasurable.mul
          hshift_mem.aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hκ_nn y)]
          have hle : ‖F₀ (x - y)‖ ≤ 1 + ‖F₀ (x - y)‖ ^ 2 := by
            nlinarith [sq_nonneg (‖F₀ (x - y)‖ - 1)]
          calc κ y * ‖F₀ (x - y)‖ ≤ κ y * (1 + ‖F₀ (x - y)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hle (hκ_nn y)
            _ = κ y + κ y * ‖F₀ (x - y)‖ ^ 2 := by ring
            _ ≤ κ y + max Mκ 0 * ‖F₀ (x - y)‖ ^ 2 := by
                gcongr; exact hMκ_all y)
    have h2 : Integrable (fun y ↦ (κ y : ℂ) * F₀ x) μ :=
      (Complex.ofRealCLM.integrable_comp hκ_i).mul_const (F₀ x)
    have hF₀_int : ∫ y, (κ y : ℂ) * F₀ x ∂μ = F₀ x := by
      rw [integral_mul_const]
      change (∫ y, Complex.ofRealCLM (κ y) ∂μ) * F₀ x = F₀ x
      rw [Complex.ofRealCLM.integral_comp_comm hκ_i]
      simp [hκ_int]
    have hmoll : mollifyForm μ m F x = ∫ y, (κ y : ℂ) * F₀ (x - y) ∂μ := by
      have hmf : mollifyForm μ m F = κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F := rfl
      rw [hmf, convolution_def]
      refine integral_congr_ae ?_
      have hshift : (fun y ↦ F (x - y)) =ᵐ[μ] (fun y ↦ F₀ (x - y)) :=
        (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae_eq_comp hF_ae
      filter_upwards [hshift] with y hy
      simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, hy]
    conv_lhs => rw [hmoll, ← hF₀_int]
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  have hpt (x : Fin n → ℂ) :
      ‖mollifyForm μ m F x - F₀ x‖ ^ 2 ≤ ∫ y, κ y * ‖F₀ (x - y) - F₀ x‖ ^ 2 ∂μ := by
    rw [hdiff_eq x]
    have hshift_mem : MemLp (fun y ↦ F₀ (x - y)) 2 μ :=
      hF₀_mem.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)
    have hκg2 : Integrable (fun y ↦ κ y * ‖F₀ (x - y) - F₀ x‖ ^ 2) μ := by
      refine Integrable.mono'
        ((hshift_mem.norm.integrable_sq.const_mul (2 * max Mκ 0)).add
          (hκ_i.const_mul (2 * ‖F₀ x‖ ^ 2)))
        (hκ_cont.aestronglyMeasurable.mul
          ((hshift_mem.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2))
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hκ_nn y) (sq_nonneg _))]
      have htri : ‖F₀ (x - y) - F₀ x‖ ^ 2 ≤ 2 * ‖F₀ (x - y)‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2 := by
        have h1 := norm_sub_le (F₀ (x - y)) (F₀ x)
        nlinarith [sq_nonneg (‖F₀ (x - y)‖ - ‖F₀ x‖), norm_nonneg (F₀ (x - y) - F₀ x)]
      calc κ y * ‖F₀ (x - y) - F₀ x‖ ^ 2
          ≤ κ y * (2 * ‖F₀ (x - y)‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left htri (hκ_nn y)
        _ = 2 * κ y * ‖F₀ (x - y)‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2 * κ y := by ring
        _ ≤ 2 * max Mκ 0 * ‖F₀ (x - y)‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2 * κ y := by
            gcongr; exact hMκ_all y
    have hκg1 : Integrable (fun y ↦ κ y * ‖F₀ (x - y) - F₀ x‖) μ :=
      Integrable.mono' (hκ_i.add hκg2)
        (hκ_cont.aestronglyMeasurable.mul
          (hshift_mem.aestronglyMeasurable.sub aestronglyMeasurable_const).norm)
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hκ_nn y) (norm_nonneg _))]
          have hle : ‖F₀ (x - y) - F₀ x‖ ≤ 1 + ‖F₀ (x - y) - F₀ x‖ ^ 2 := by
            nlinarith [sq_nonneg (‖F₀ (x - y) - F₀ x‖ - 1)]
          calc κ y * ‖F₀ (x - y) - F₀ x‖ ≤ κ y * (1 + ‖F₀ (x - y) - F₀ x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hle (hκ_nn y)
            _ = κ y + κ y * ‖F₀ (x - y) - F₀ x‖ ^ 2 := by ring)
    exact norm_sq_integral_prob_le hκ_nn hκ_int hκg1 hκg2 hκ_i
  have hG_meas : Measurable (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
      ENNReal.ofReal (κ p.2 * ‖F₀ (p.1 - p.2) - F₀ p.1‖ ^ 2)) :=
    ((hκ_cont.measurable.comp measurable_snd).mul
      (((hF₀_sm.measurable.comp (measurable_fst.sub measurable_snd)).sub
        (hF₀_sm.measurable.comp measurable_fst)).norm.pow_const 2)).ennreal_ofReal
  have hlint_le : ∫⁻ x, ENNReal.ofReal (‖mollifyForm μ m F x - F₀ x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (B * ρ.rOut ^ 2) := by
    calc ∫⁻ x, ENNReal.ofReal (‖mollifyForm μ m F x - F₀ x‖ ^ 2) ∂μ
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (κ y * ‖F₀ (x - y) - F₀ x‖ ^ 2) ∂μ ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          have hshift_mem : MemLp (fun y ↦ F₀ (x - y)) 2 μ :=
            hF₀_mem.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)
          have hκg2 : Integrable (fun y ↦ κ y * ‖F₀ (x - y) - F₀ x‖ ^ 2) μ := by
            refine Integrable.mono'
              ((hshift_mem.norm.integrable_sq.const_mul (2 * max Mκ 0)).add
                (hκ_i.const_mul (2 * ‖F₀ x‖ ^ 2)))
              (hκ_cont.aestronglyMeasurable.mul
                ((hshift_mem.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2))
              (.of_forall fun y ↦ ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (hκ_nn y) (sq_nonneg _))]
            have htri : ‖F₀ (x - y) - F₀ x‖ ^ 2 ≤ 2 * ‖F₀ (x - y)‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2 := by
              have h1 := norm_sub_le (F₀ (x - y)) (F₀ x)
              nlinarith [sq_nonneg (‖F₀ (x - y)‖ - ‖F₀ x‖), norm_nonneg (F₀ (x - y) - F₀ x)]
            calc κ y * ‖F₀ (x - y) - F₀ x‖ ^ 2
                ≤ κ y * (2 * ‖F₀ (x - y)‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left htri (hκ_nn y)
              _ = 2 * κ y * ‖F₀ (x - y)‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2 * κ y := by ring
              _ ≤ 2 * max Mκ 0 * ‖F₀ (x - y)‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2 * κ y := by
                  gcongr; exact hMκ_all y
          exact (ENNReal.ofReal_le_ofReal (hpt x)).trans_eq
            (ofReal_integral_eq_lintegral_ofReal hκg2
              (.of_forall fun y ↦ mul_nonneg (hκ_nn y) (sq_nonneg _)))
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (κ y * ‖F₀ (x - y) - F₀ x‖ ^ 2) ∂μ ∂μ :=
          lintegral_lintegral_swap hG_meas.aemeasurable
      _ ≤ ∫⁻ y, ENNReal.ofReal (κ y) * ENNReal.ofReal (B * ρ.rOut ^ 2) ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ closedBall (0 : Fin n → ℂ) ρ.rOut
          · have hyn : ‖y‖ ≤ ρ.rOut := by simpa using hy
            have hdiff_int : Integrable (fun x ↦ ‖F₀ (x - y) - F₀ x‖ ^ 2) μ :=
              ((hF₀_mem.comp_measurePreserving (measurePreserving_sub_right μ y)).sub
                hF₀_mem).norm.integrable_sq
            simp_rw [ENNReal.ofReal_mul (hκ_nn y)]
            have hm : Measurable fun x ↦ ENNReal.ofReal (‖F₀ (x - y) - F₀ x‖ ^ 2) :=
              (((hF₀_sm.measurable.comp (measurable_id.sub_const y)).sub
                hF₀_sm.measurable).norm.pow_const 2).ennreal_ofReal
            rw [lintegral_const_mul _ hm,
              ← ofReal_integral_eq_lintegral_ofReal hdiff_int (.of_forall fun _ ↦ sq_nonneg _)]
            gcongr
            exact (hmod₀ y).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg y) hyn 2) hB)
          · have hκ0 : κ y = 0 := by
              by_contra hne
              have hmem : y ∈ Function.support (ρ.normed μ) := hne
              rw [ρ.support_normed_eq] at hmem
              exact hy (Metric.ball_subset_closedBall hmem)
            simp [hκ0]
      _ = (∫⁻ y, ENNReal.ofReal (κ y) ∂μ) * ENNReal.ofReal (B * ρ.rOut ^ 2) :=
          lintegral_mul_const _ (hκ_cont.measurable.ennreal_ofReal)
      _ = ENNReal.ofReal (B * ρ.rOut ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hκ_i (.of_forall hκ_nn), hκ_int]; simp
  have hmoll_eq_int : ∫ x, ‖mollifyForm μ m F x - F x‖ ^ 2 ∂μ =
      (∫⁻ x, ENNReal.ofReal (‖mollifyForm μ m F x - F₀ x‖ ^ 2) ∂μ).toReal := by
    rw [integral_congr_ae (hF_ae.mono fun x hx ↦ by rw [hx])]
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (((contDiff_mollifyForm
        (hF.locallyIntegrable one_le_two) m).continuous.aestronglyMeasurable.sub
        hF₀_mem.aestronglyMeasurable).norm.pow 2)
  rw [hmoll_eq_int]
  calc (∫⁻ x, ENNReal.ofReal (‖mollifyForm μ m F x - F₀ x‖ ^ 2) ∂μ).toReal
      ≤ (ENNReal.ofReal (B * ρ.rOut ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = B * ρ.rOut ^ 2 := ENNReal.toReal_ofReal (mul_nonneg hB (sq_nonneg _))

private lemma fderiv_eq_sum_wirtinger {F : (Fin n → ℂ) → ℂ} (w y : Fin n → ℂ) :
    fderiv ℝ F w y = ∑ k : Fin n,
      (y k * wirtingerDeriv F w (Pi.single k 1) +
        conj (y k) * conjWirtingerDeriv F w (Pi.single k 1)) := by
  have hy_decomp : y = ∑ k : Fin n,
      (((y k).re : ℝ) • (Pi.single k (1 : ℂ) : Fin n → ℂ) +
        ((y k).im : ℝ) • (Complex.I • (Pi.single k (1 : ℂ) : Fin n → ℂ))) := by
    ext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
      smul_zero, Complex.real_smul, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (Complex.re_add_im (y j)).symm
  conv_lhs => rw [hy_decomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_add, map_smul, map_smul, wirtingerDeriv_apply, conjWirtingerDeriv_apply]
  set a : ℂ := fderiv ℝ F w (Pi.single k 1)
  set b : ℂ := fderiv ℝ F w (Complex.I • Pi.single k 1)
  have hre : ((y k).re : ℂ) = (y k + conj (y k)) * (2 : ℂ)⁻¹ := by
    rw [Complex.add_conj]; push_cast; ring
  have him : ((y k).im : ℂ) = (conj (y k) - y k) * Complex.I * (2 : ℂ)⁻¹ := by
    rw [show conj (y k) - y k = -(y k - conj (y k)) by ring, Complex.sub_conj]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp only [Complex.real_smul, smul_eq_mul]
  rw [hre, him]
  ring

private lemma integral_norm_sq_shift_sub_le_of_contDiff_cpt {μ : Measure (Fin n → ℂ)}
    [μ.IsAddHaarMeasure] {F : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F)
    (y : Fin n → ℂ) :
    ∫ z, ‖F (z + y) - F z‖ ^ 2 ∂μ ≤
      4 * (n : ℝ) * ‖y‖ ^ 2 *
        ∑ k : Fin n, ∫ z, ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ := by
  have hdf_cont : Continuous fun z ↦ fderiv ℝ F z :=
    (hF.of_le (by norm_num)).continuous_fderiv one_ne_zero
  have hdf_y_cont : Continuous fun z ↦ fderiv ℝ F z y := hdf_cont.clm_apply continuous_const
  have hpt_ftc (z : Fin n → ℂ) :
      ‖F (z + y) - F z‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (z + t • y) y‖ ^ 2 := by
    have hderiv (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ F (z + s • y)) (fderiv ℝ F (z + t • y) y) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ z + s • y) y t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add z
      exact (hF.differentiable (by norm_num) (z + t • y)).hasFDerivAt.comp_hasDerivAt t h1
    have hcont_t : Continuous fun t : ℝ ↦ fderiv ℝ F (z + t • y) y :=
      hdf_y_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ F (z + t • y) y = F (z + y) - F z := by
      simpa only [one_smul, zero_smul, add_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_t.intervalIntegrable 0 1)
    have h1 : ‖F (z + y) - F z‖ ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (z + t • y) y‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    set c : ℝ := ∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (z + t • y) y‖
    have hc_sq : c ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (z + t • y) y‖ ^ 2 := by
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (‖fderiv ℝ F (z + t • y) y‖ - c) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
      have hexp : (fun t : ℝ ↦ (‖fderiv ℝ F (z + t • y) y‖ - c) ^ 2) =
          fun t ↦ (‖fderiv ℝ F (z + t • y) y‖ ^ 2 - (2 * c) * ‖fderiv ℝ F (z + t • y) y‖) +
            c ^ 2 := by
        ext t; ring
      have hi1 : IntervalIntegrable (fun t ↦ ‖fderiv ℝ F (z + t • y) y‖ ^ 2) volume 0 1 :=
        (hcont_t.norm.pow 2).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t ↦ (2 * c) * ‖fderiv ℝ F (z + t • y) y‖) volume 0 1 :=
        (continuous_const.mul hcont_t.norm).intervalIntegrable 0 1
      rw [hexp, intervalIntegral.integral_add (hi1.sub hi2)
          (continuous_const.intervalIntegrable 0 1),
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnn
      simp only [sub_zero, smul_eq_mul, one_mul] at hnn
      dsimp only [c] at hnn ⊢
      nlinarith
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hc_sq
  have hpt_grad (w : Fin n → ℂ) :
      ‖fderiv ℝ F w y‖ ^ 2 ≤ 2 * (n : ℝ) * ‖y‖ ^ 2 *
        ∑ k : Fin n, (‖wirtingerDeriv F w (Pi.single k 1)‖ ^ 2 +
          ‖conjWirtingerDeriv F w (Pi.single k 1)‖ ^ 2) := by
    rw [fderiv_eq_sum_wirtinger w y]
    have hcs : ‖∑ k : Fin n, (y k * wirtingerDeriv F w (Pi.single k 1) +
          conj (y k) * conjWirtingerDeriv F w (Pi.single k 1))‖ ^ 2 ≤
        (n : ℝ) * ∑ k : Fin n, ‖y k * wirtingerDeriv F w (Pi.single k 1) +
          conj (y k) * conjWirtingerDeriv F w (Pi.single k 1)‖ ^ 2 := by
      have h1 := norm_sum_le (Finset.univ : Finset (Fin n))
        (fun k ↦ y k * wirtingerDeriv F w (Pi.single k 1) +
          conj (y k) * conjWirtingerDeriv F w (Pi.single k 1))
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖y k * wirtingerDeriv F w (Pi.single k 1) +
          conj (y k) * conjWirtingerDeriv F w (Pi.single k 1)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    calc _ ≤ (n : ℝ) * ∑ k : Fin n, ‖y k * wirtingerDeriv F w (Pi.single k 1) +
            conj (y k) * conjWirtingerDeriv F w (Pi.single k 1)‖ ^ 2 := hcs
      _ ≤ (n : ℝ) * ∑ k : Fin n, (2 * ‖y‖ ^ 2 * (‖wirtingerDeriv F w (Pi.single k 1)‖ ^ 2 +
            ‖conjWirtingerDeriv F w (Pi.single k 1)‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg n)
          have htri := norm_add_le (y k * wirtingerDeriv F w (Pi.single k 1))
            (conj (y k) * conjWirtingerDeriv F w (Pi.single k 1))
          rw [norm_mul, norm_mul, Complex.norm_conj] at htri
          have hyk : ‖y k‖ ≤ ‖y‖ := norm_le_pi_norm y k
          have hle1 : ‖y k‖ * ‖wirtingerDeriv F w (Pi.single k 1)‖ +
              ‖y k‖ * ‖conjWirtingerDeriv F w (Pi.single k 1)‖ ≤
              ‖y‖ * (‖wirtingerDeriv F w (Pi.single k 1)‖ +
                ‖conjWirtingerDeriv F w (Pi.single k 1)‖) := by
            nlinarith [norm_nonneg (wirtingerDeriv F w (Pi.single k 1)),
              norm_nonneg (conjWirtingerDeriv F w (Pi.single k 1))]
          have hle2 := htri.trans hle1
          nlinarith [sq_nonneg (‖wirtingerDeriv F w (Pi.single k 1)‖ -
            ‖conjWirtingerDeriv F w (Pi.single k 1)‖), norm_nonneg y,
            norm_nonneg (y k * wirtingerDeriv F w (Pi.single k 1) +
              conj (y k) * conjWirtingerDeriv F w (Pi.single k 1))]
      _ = 2 * (n : ℝ) * ‖y‖ ^ 2 * ∑ k : Fin n, (‖wirtingerDeriv F w (Pi.single k 1)‖ ^ 2 +
            ‖conjWirtingerDeriv F w (Pi.single k 1)‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
  have hshift_cpt : HasCompactSupport (fun z ↦ ‖F (z + y) - F z‖ ^ 2) := by
    have h1 : HasCompactSupport (fun z ↦ F (z + y)) :=
      hFc.comp_homeomorph (Homeomorph.addRight y)
    exact ((h1.sub hFc).norm).comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
  have hL_int : Integrable (fun z ↦ ‖F (z + y) - F z‖ ^ 2) μ :=
    (((hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous).norm.pow 2
      ).integrable_of_hasCompactSupport hshift_cpt
  have hgrad_cpt : HasCompactSupport (fun z ↦ ‖fderiv ℝ F z y‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hFc fun z hz ↦ ?_
    by_contra hz0
    exact hz (by simp [(notMem_tsupport_iff_eventuallyEq.1 hz0).fderiv_eq])
  have hgrad_int : Integrable (fun z ↦ ‖fderiv ℝ F z y‖ ^ 2) μ :=
    (hdf_y_cont.norm.pow 2).integrable_of_hasCompactSupport hgrad_cpt
  have hprod_int : Integrable (fun p : (Fin n → ℂ) × ℝ ↦ ‖fderiv ℝ F (p.1 + p.2 • y) y‖ ^ 2)
      (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have hcont_p : Continuous fun p : (Fin n → ℂ) × ℝ ↦ ‖fderiv ℝ F (p.1 + p.2 • y) y‖ ^ 2 :=
      (hdf_y_cont.comp (continuous_fst.add (continuous_snd.smul continuous_const))).norm.pow 2
    let S : Set (Fin n → ℂ) := tsupport F + closedBall (0 : Fin n → ℂ) ‖y‖
    have hS_cpt : IsCompact S := hFc.isCompact.add (isCompact_closedBall 0 ‖y‖)
    have hK_cpt : IsCompact (S ×ˢ Set.Icc (0 : ℝ) 1) := hS_cpt.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hcont_p.continuousOn
    have hfin : (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) (S ×ˢ Set.Icc (0 : ℝ) 1) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hS_cpt.measure_lt_top
        ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top)
    refine Integrable.mono'
      (integrable_indicator_iff (hK_cpt.measurableSet) |>.2
        (integrableOn_const hfin.ne (C := max M 0)))
      hcont_p.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with
      p hp
    have ht_icc : p.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
    by_cases hzS : p.1 ∈ S
    · have hmem : p ∈ S ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hzS, ht_icc⟩
      rw [Set.indicator_of_mem hmem]
      exact (hM p hmem).trans (le_max_left _ _)
    · have hnot : p.1 + p.2 • y ∉ tsupport F := fun hmem ↦ hzS <| by
        refine ⟨p.1 + p.2 • y, hmem, -(p.2 • y), ?_, by simp⟩
        rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hp.1.le]
        exact mul_le_of_le_one_left (norm_nonneg y) hp.2
      rw [Set.indicator_of_notMem (fun h : p ∈ S ×ˢ Set.Icc (0 : ℝ) 1 ↦ hzS h.1),
        Real.norm_of_nonneg (sq_nonneg _)]
      simp [(notMem_tsupport_iff_eventuallyEq.1 hnot).fderiv_eq]
  have hfub : ∫ z, (∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (z + t • y) y‖ ^ 2) ∂μ =
      ∫ z, ‖fderiv ℝ F z y‖ ^ 2 ∂μ := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [MeasureTheory.integral_integral_swap hprod_int]
    have hinner_eq (t : ℝ) :
        ∫ z, ‖fderiv ℝ F (z + t • y) y‖ ^ 2 ∂μ = ∫ z, ‖fderiv ℝ F z y‖ ^ 2 ∂μ :=
      MeasureTheory.integral_add_right_eq_self (fun z ↦ ‖fderiv ℝ F z y‖ ^ 2) (t • y)
    simp_rw [hinner_eq]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    simp
  have hI_le : ∫ z, ‖F (z + y) - F z‖ ^ 2 ∂μ ≤ ∫ z, ‖fderiv ℝ F z y‖ ^ 2 ∂μ := by
    rw [← hfub]
    refine integral_mono hL_int ?_ hpt_ftc
    simpa only [intervalIntegral.integral_of_le zero_le_one] using hprod_int.integral_prod_left
  have hw_int (k : Fin n) : Integrable (fun z ↦ ‖wirtingerDeriv F z (Pi.single k 1)‖ ^ 2) μ := by
    have hc : Continuous fun z ↦ wirtingerDeriv F z (Pi.single k 1) := by
      simp only [wirtingerDeriv_apply]
      exact (((hdf_cont.clm_apply continuous_const).sub
        ((hdf_cont.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
    exact (hc.norm.pow 2).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact hFc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
        have h0 : wirtingerDeriv F z = 0 := by
          ext v; simp [(notMem_tsupport_iff_eventuallyEq.1 hz0).wirtingerDeriv_eq]
        simp [h0])
  have hc_int (k : Fin n) :
      Integrable (fun z ↦ ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2) μ := by
    have hc : Continuous fun z ↦ conjWirtingerDeriv F z (Pi.single k 1) := by
      simp only [conjWirtingerDeriv_apply]
      exact (((hdf_cont.clm_apply continuous_const).add
        ((hdf_cont.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
    exact (hc.norm.pow 2).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact hFc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
        have h0 : conjWirtingerDeriv F z = 0 := by
          ext v; simp [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq]
        simp [h0])
  have hgrad_le : ∫ z, ‖fderiv ℝ F z y‖ ^ 2 ∂μ ≤
      4 * (n : ℝ) * ‖y‖ ^ 2 *
        ∑ k : Fin n, ∫ z, ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ := by
    have hR_int : Integrable (fun z ↦ 2 * (n : ℝ) * ‖y‖ ^ 2 *
        ∑ k : Fin n, (‖wirtingerDeriv F z (Pi.single k 1)‖ ^ 2 +
          ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2)) μ :=
      (integrable_finsetSum _ fun k _ ↦ (hw_int k).add (hc_int k)).const_mul _
    calc ∫ z, ‖fderiv ℝ F z y‖ ^ 2 ∂μ
        ≤ ∫ z, 2 * (n : ℝ) * ‖y‖ ^ 2 *
            ∑ k : Fin n, (‖wirtingerDeriv F z (Pi.single k 1)‖ ^ 2 +
              ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2) ∂μ :=
          integral_mono hgrad_int hR_int hpt_grad
      _ = 2 * (n : ℝ) * ‖y‖ ^ 2 *
            ∑ k : Fin n, (∫ z, ‖wirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ +
              ∫ z, ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ) := by
          rw [integral_const_mul,
            integral_finsetSum (Finset.univ : Finset (Fin n))
              (f := fun k z ↦ ‖wirtingerDeriv F z (Pi.single k 1)‖ ^ 2 +
                ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2)
              (fun k _ ↦ (hw_int k).add (hc_int k))]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ integral_add (hw_int k) (hc_int k)
      _ = 4 * (n : ℝ) * ‖y‖ ^ 2 *
            ∑ k : Fin n, ∫ z, ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ := by
          have heq (k : Fin n) :
              ∫ z, ‖wirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ =
                ∫ z, ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ :=
            integral_norm_wirtingerDeriv_sq_eq_conjWirtingerDeriv_sq hF hFc k
          simp_rw [heq, ← two_mul, ← Finset.mul_sum]; ring
  exact hI_le.trans hgrad_le

/-- Uniform $L^2$ translation-modulus estimate for smoothly cut-off $(0, k+1)$-forms in
the weak $\overline{\partial}$ and flat-weight $\overline{\partial}^*$ graph domain. -/
theorem l2_translation_modulus_cutoff_coord {k : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {μ : Measure (Fin n → ℂ)} [μ.IsAddHaarMeasure]
    {χ : (Fin n → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g β θ : Finset (Fin n) → (Fin n → ℂ) → ℂ},
        (∀ I ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), MemLp (g I) 2 (μ.restrict U)) →
        (∀ M ∈ powersetCard (k + 2) (Finset.univ : Finset (Fin n)), MemLp (β M) 2 (μ.restrict U)) →
        (∀ K ∈ powersetCard k (Finset.univ : Finset (Fin n)), MemLp (θ K) 2 (μ.restrict U)) →
        HasWeakDelBarFormOn μ U (k + 1) g β →
        HasWeakDelBarAdjOn μ U 0 k g θ →
        ∀ I ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
        ∀ y : Fin n → ℂ,
          ∫ z, ‖(χ (z + y) : ℂ) * g I (z + y) - (χ z : ℂ) * g I z‖ ^ 2 ∂μ ≤
            C * (∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
                ∫ z in U, ‖g J z‖ ^ 2 ∂μ +
              ∑ M ∈ powersetCard (k + 2) (Finset.univ : Finset (Fin n)),
                ∫ z in U, ‖β M z‖ ^ 2 ∂μ +
              ∑ K ∈ powersetCard k (Finset.univ : Finset (Fin n)),
                ∫ z in U, ‖θ K z‖ ^ 2 ∂μ) * ‖y‖ ^ 2 := by
  classical
  let χC : (Fin n → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
  have hχC_sm : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ_sm
  have hχC_cpt : HasCompactSupport χC := hχ_cpt.comp_left Complex.ofReal_zero
  have hχC_ts : tsupport χC ⊆ tsupport χ := tsupport_comp_subset Complex.ofReal_zero χ
  have hχC_sub : tsupport χC ⊆ U := hχC_ts.trans hχ_sub
  obtain ⟨M₀, hM₀⟩ := hχ_cpt.exists_bound_of_continuousOn hχ_sm.continuous.continuousOn
  have hM₀_all (z : Fin n → ℂ) : ‖χC z‖ ≤ max M₀ 0 := by
    by_cases hz : z ∈ tsupport χ
    · rw [show ‖χC z‖ = ‖χ z‖ by simp [χC]]
      exact (hM₀ z hz).trans (le_max_left _ _)
    · simp [χC, image_eq_zero_of_notMem_tsupport hz]
  have hdbar_cont (j : Fin n) : Continuous fun z ↦ conjWirtingerDeriv χC z (Pi.single j 1) := by
    have hdf := (hχC_sm.of_le (by simp)).continuous_fderiv one_ne_zero
    simp only [conjWirtingerDeriv_apply]
    exact (((hdf.clm_apply continuous_const).add
      ((hdf.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  have hwderiv_cont (j : Fin n) : Continuous fun z ↦ wirtingerDeriv χC z (Pi.single j 1) := by
    have hdf := (hχC_sm.of_le (by simp)).continuous_fderiv one_ne_zero
    simp only [wirtingerDeriv_apply]
    exact (((hdf.clm_apply continuous_const).sub
      ((hdf.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  have hgrad_bd : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ j : Fin n, ∀ z : Fin n → ℂ,
      ‖conjWirtingerDeriv χC z (Pi.single j 1)‖ ≤ M₁ ∧
      ‖wirtingerDeriv χC z (Pi.single j 1)‖ ≤ M₁ := by
    have hper (j : Fin n) : ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ z : Fin n → ℂ,
        ‖conjWirtingerDeriv χC z (Pi.single j 1)‖ ≤ B₁ ∧
        ‖wirtingerDeriv χC z (Pi.single j 1)‖ ≤ B₁ := by
      obtain ⟨b₁, hb₁⟩ := hχ_cpt.exists_bound_of_continuousOn (hdbar_cont j).continuousOn
      obtain ⟨b₂, hb₂⟩ := hχ_cpt.exists_bound_of_continuousOn (hwderiv_cont j).continuousOn
      refine ⟨max (max b₁ b₂) 0, le_max_right _ _, fun z ↦ ?_⟩
      by_cases hz : z ∈ tsupport χ
      · exact ⟨(hb₁ z hz).trans ((le_max_left _ _).trans (le_max_left _ _)),
          (hb₂ z hz).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
      · have hev : χC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hχC_ts hm)
        exact ⟨by rw [hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp,
          by rw [hev.wirtingerDeriv_eq, wirtingerDeriv_apply]; simp⟩
    choose B₁ hB₁_nn hB₁ using hper
    refine ⟨∑ j : Fin n, B₁ j, Finset.sum_nonneg fun j _ ↦ hB₁_nn j, fun j z ↦ ?_⟩
    have hle : B₁ j ≤ ∑ i : Fin n, B₁ i :=
      Finset.single_le_sum (fun i _ ↦ hB₁_nn i) (Finset.mem_univ j)
    exact ⟨(hB₁ j z).1.trans hle, (hB₁ j z).2.trans hle⟩
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hgrad_bd
  set A₀ : ℝ := max M₀ 0
  have hA₀_nn : 0 ≤ A₀ := le_max_right _ _
  let C_raw : ℝ := 4 * (n : ℝ) * (2 * A₀ ^ 2 + 2 * (n : ℝ) * M₁ ^ 2 *
    ((powersetCard (k + 2) (Finset.univ : Finset (Fin n))).card +
      (powersetCard k (Finset.univ : Finset (Fin n))).card))
  refine ⟨C_raw, by positivity, ?_⟩
  intro g β θ hg_mem hβ_mem hθ_mem hweak_dbar hweak_adj I₀ hI₀ y
  let h : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun I z ↦ χC z * g I z
  have hsub {p a : (Fin n → ℂ) → ℂ} (hp : MemLp p 2 (μ.restrict U)) (ha : Continuous a)
      (ha0 : ∀ z, z ∉ tsupport χ → a z = 0) :
      MemLp (fun z ↦ a z * p z) 2 μ ∧ tsupport (fun z ↦ a z * p z) ⊆ tsupport χ := by
    obtain ⟨Ma, hMa⟩ := hχ_cpt.exists_bound_of_continuousOn ha.continuousOn
    have hbound (z : Fin n → ℂ) : ‖a z‖ ≤ max Ma 0 := by
      by_cases hz : z ∈ tsupport χ
      · exact (hMa z hz).trans (le_max_left _ _)
      · rw [ha0 z hz, norm_zero]; exact le_max_right _ _
    have hts : tsupport (fun z ↦ a z * p z) ⊆ tsupport χ :=
      closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz (by simp [ha0 z hz0]))
        hχ_cpt.isClosed
    have hmeas : AEStronglyMeasurable (fun z ↦ a z * p z) μ := by
      have hU_m : AEStronglyMeasurable (fun z ↦ a z * p z) (μ.restrict U) :=
        (ha.aestronglyMeasurable.restrict).mul hp.aestronglyMeasurable
      have hcompl : (fun z ↦ a z * p z) =ᵐ[μ.restrict Uᶜ] 0 := by
        filter_upwards [ae_restrict_mem hU.measurableSet.compl] with z hz
        simp [ha0 z fun hm ↦ hz (hχ_sub hm)]
      have hUc : AEStronglyMeasurable (fun z ↦ a z * p z) (μ.restrict Uᶜ) :=
        aestronglyMeasurable_zero.congr hcompl.symm
      rw [← Measure.restrict_add_restrict_compl (μ := μ) hU.measurableSet]
      exact AEStronglyMeasurable.add_measure hU_m hUc
    have hmem_U : MemLp (fun z ↦ a z * p z) 2 (μ.restrict U) :=
      MemLp.of_le_mul (c := max Ma 0) hp
        ((ha.aestronglyMeasurable.restrict).mul hp.aestronglyMeasurable)
        (.of_forall fun z ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg _))
    have hmem : MemLp (fun z ↦ a z * p z) 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm hmeas]
      have hsq_U : IntegrableOn (fun z ↦ ‖a z * p z‖ ^ 2) U μ := hmem_U.norm.integrable_sq
      have hsq_ind : Integrable (U.indicator fun z ↦ ‖a z * p z‖ ^ 2) μ :=
        (integrable_indicator_iff hU.measurableSet).2 hsq_U
      refine hsq_ind.congr (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ U
      · rw [Set.indicator_of_mem hz]
      · dsimp only; rw [Set.indicator_of_notMem hz, ha0 z fun hm ↦ hz (hχ_sub hm), zero_mul,
          norm_zero, zero_pow two_ne_zero]
    exact ⟨hmem, hts⟩
  have hχC_zero {z : Fin n → ℂ} (hz : z ∉ tsupport χ) : χC z = 0 := by
    simp [χC, image_eq_zero_of_notMem_tsupport hz]
  have hdχ_zero (j : Fin n) {z : Fin n → ℂ} (hz : z ∉ tsupport χ) :
      conjWirtingerDeriv χC z (Pi.single j 1) = 0 ∧ wirtingerDeriv χC z (Pi.single j 1) = 0 := by
    have hev : χC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hχC_ts hm)
    exact ⟨by rw [hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp,
      by rw [hev.wirtingerDeriv_eq, wirtingerDeriv_apply]; simp⟩
  have hh_prop (I : Finset (Fin n)) (hI : I ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n))) :
      MemLp (h I) 2 μ ∧ tsupport (h I) ⊆ tsupport χ :=
    hsub (hg_mem I hI) hχC_sm.continuous fun _ ↦ hχC_zero
  have hh_loc (I : Finset (Fin n)) (hI : I ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n))) :
      LocallyIntegrable (h I) μ := (hh_prop I hI).1.locallyIntegrable one_le_two
  let curlTerm (M : Finset (Fin n)) (z : Fin n → ℂ) : ℂ :=
    χC z * β M z + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
      conjWirtingerDeriv χC z (Pi.single j 1) * g (M.erase j) z
  let divTerm (K : Finset (Fin n)) (z : Fin n → ℂ) : ℂ :=
    χC z * θ K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
      wirtingerDeriv χC z (Pi.single j 1) * g (insert j K) z
  have hcurl_mem (M : Finset (Fin n))
      (hM : M ∈ powersetCard (k + 2) (Finset.univ : Finset (Fin n))) :
      MemLp (curlTerm M) 2 μ := by
    have h1 := (hsub (hβ_mem M hM) hχC_sm.continuous fun _ ↦ hχC_zero).1
    have h2 : MemLp (fun z ↦ ∑ j ∈ M, ((-1 : ℂ) ^ #{i ∈ M | i < j} *
        conjWirtingerDeriv χC z (Pi.single j 1)) * g (M.erase j) z) 2 μ :=
      memLp_finsetSum M fun j hj ↦ by
        have hKm : M.erase j ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
        exact (hsub (hg_mem _ hKm) (continuous_const.mul (hdbar_cont j))
          fun _ hz ↦ by simp [(hdχ_zero j hz).1]).1
    exact h1.add h2
  have hdiv_mem (K : Finset (Fin n)) (hK : K ∈ powersetCard k (Finset.univ : Finset (Fin n))) :
      MemLp (divTerm K) 2 μ := by
    have h1 := (hsub (hθ_mem K hK) hχC_sm.continuous fun _ ↦ hχC_zero).1
    have h2 : MemLp (fun z ↦ ∑ j ∈ Finset.univ \ K, ((-1 : ℂ) ^ #{i ∈ K | i < j} *
        wirtingerDeriv χC z (Pi.single j 1)) * g (insert j K) z) 2 μ :=
      memLp_finsetSum _ fun j hj ↦ by
        have hIm : insert j K ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
              (Finset.mem_powersetCard.1 hK).2]⟩
        exact (hsub (hg_mem _ hIm) (continuous_const.mul (hwderiv_cont j))
          fun _ hz ↦ by simp [(hdχ_zero j hz).2]).1
    exact h1.sub h2
  -- Bound `∫ ‖curlTerm M‖²` and `∫ ‖divTerm K‖²` in terms of `L²(U)` norms of `g, β, θ`
  set E_g : ℝ := ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
    ∫ z in U, ‖g J z‖ ^ 2 ∂μ
  set E_β : ℝ := ∑ M ∈ powersetCard (k + 2) (Finset.univ : Finset (Fin n)),
    ∫ z in U, ‖β M z‖ ^ 2 ∂μ
  set E_θ : ℝ := ∑ K ∈ powersetCard k (Finset.univ : Finset (Fin n)),
    ∫ z in U, ‖θ K z‖ ^ 2 ∂μ
  have hE_g_nn : 0 ≤ E_g := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hcurl_le (M : Finset (Fin n))
      (hM : M ∈ powersetCard (k + 2) (Finset.univ : Finset (Fin n))) :
      ∫ z, ‖curlTerm M z‖ ^ 2 ∂μ ≤
        2 * A₀ ^ 2 * ∫ z in U, ‖β M z‖ ^ 2 ∂μ + 2 * (n : ℝ) * M₁ ^ 2 * E_g := by
    have hpt (z : Fin n → ℂ) : ‖curlTerm M z‖ ^ 2 ≤
        2 * A₀ ^ 2 * ‖β M z‖ ^ 2 + 2 * (n : ℝ) * M₁ ^ 2 *
          ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ‖g J z‖ ^ 2 := by
      have htri : ‖curlTerm M z‖ ≤ ‖χC z * β M z‖ +
          ‖∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
            conjWirtingerDeriv χC z (Pi.single j 1) * g (M.erase j) z‖ :=
        norm_add_le _ _
      have h1 : ‖χC z * β M z‖ ^ 2 ≤ A₀ ^ 2 * ‖β M z‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hM₀_all z) 2) (sq_nonneg _)
      have h2 : ‖∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
            conjWirtingerDeriv χC z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 ≤
          (n : ℝ) * M₁ ^ 2 *
            ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ‖g J z‖ ^ 2 := by
        have hsum_le := norm_sum_le M (fun j ↦ (-1 : ℂ) ^ #{i ∈ M | i < j} *
          conjWirtingerDeriv χC z (Pi.single j 1) * g (M.erase j) z)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq M (fun _ ↦ (1 : ℝ))
          (fun j ↦ ‖(-1 : ℂ) ^ #{i ∈ M | i < j} *
            conjWirtingerDeriv χC z (Pi.single j 1) * g (M.erase j) z‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hMcard : (M.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ M).trans_eq (Fintype.card_fin n)
        have hterm_le : ∑ j ∈ M, ‖(-1 : ℂ) ^ #{i ∈ M | i < j} *
              conjWirtingerDeriv χC z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 ≤
            M₁ ^ 2 * ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ‖g J z‖ ^ 2 := by
          rw [Finset.mul_sum]
          have hsub_sum : ∑ j ∈ M, M₁ ^ 2 * ‖g (M.erase j) z‖ ^ 2 ≤
              ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
                M₁ ^ 2 * ‖g J z‖ ^ 2 := by
            have hinj : Set.InjOn (fun j : Fin n ↦ M.erase j) ↑M := by
              intro j₁ hj₁ j₂ hj₂ heq
              dsimp only at heq
              by_contra hne
              have hmem : j₁ ∈ M.erase j₂ := Finset.mem_erase.2 ⟨hne, hj₁⟩
              rw [← heq] at hmem
              exact Finset.notMem_erase j₁ M hmem
            have himg : M.image (fun j ↦ M.erase j) ⊆
                powersetCard (k + 1) (Finset.univ : Finset (Fin n)) := by
              intro S hS
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hS
              exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
            rw [← Finset.sum_image (f := fun J ↦ M₁ ^ 2 * ‖g J z‖ ^ 2) hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
          refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hsub_sum
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hM₁ j z).1 2) (sq_nonneg _)
        calc _ ≤ (M.card : ℝ) * ∑ j ∈ M, ‖(-1 : ℂ) ^ #{i ∈ M | i < j} *
                conjWirtingerDeriv χC z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 :=
              (pow_le_pow_left₀ (norm_nonneg _) hsum_le 2).trans hcs
          _ ≤ (n : ℝ) * (M₁ ^ 2 * ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
                ‖g J z‖ ^ 2) :=
              mul_le_mul hMcard hterm_le
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
          _ = (n : ℝ) * M₁ ^ 2 * ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
                ‖g J z‖ ^ 2 := by ring
      nlinarith [sq_nonneg (‖χC z * β M z‖ - ‖∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
        conjWirtingerDeriv χC z (Pi.single j 1) * g (M.erase j) z‖),
        norm_nonneg (curlTerm M z)]
    have hzero_out : ∀ z, z ∉ U → ‖curlTerm M z‖ ^ 2 = 0 := fun z hz ↦ by
      have hz' : z ∉ tsupport χ := fun hm ↦ hz (hχ_sub hm)
      have h0 : curlTerm M z = 0 := by
        simp [curlTerm, hχC_zero hz', fun j ↦ (hdχ_zero j hz').1]
      simp [h0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    have hR_int : IntegrableOn (fun z ↦ 2 * A₀ ^ 2 * ‖β M z‖ ^ 2 + 2 * (n : ℝ) * M₁ ^ 2 *
        ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ‖g J z‖ ^ 2) U μ :=
      ((hβ_mem M hM).norm.integrable_sq.const_mul _).add
        ((integrable_finsetSum _ fun J hJ ↦ (hg_mem J hJ).norm.integrable_sq).const_mul _)
    calc ∫ z in U, ‖curlTerm M z‖ ^ 2 ∂μ
        ≤ ∫ z in U, (2 * A₀ ^ 2 * ‖β M z‖ ^ 2 + 2 * (n : ℝ) * M₁ ^ 2 *
            ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ‖g J z‖ ^ 2) ∂μ :=
          setIntegral_mono_on (hcurl_mem M hM).norm.integrable_sq.integrableOn hR_int
            hU.measurableSet fun z _ ↦ hpt z
      _ = 2 * A₀ ^ 2 * ∫ z in U, ‖β M z‖ ^ 2 ∂μ + 2 * (n : ℝ) * M₁ ^ 2 * E_g := by
          rw [integral_add ((hβ_mem M hM).norm.integrable_sq.const_mul _)
              ((integrable_finsetSum _ fun J hJ ↦ (hg_mem J hJ).norm.integrable_sq).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_finsetSum (powersetCard (k + 1) (Finset.univ : Finset (Fin n)))
              (f := fun J z ↦ ‖g J z‖ ^ 2) fun J hJ ↦ (hg_mem J hJ).norm.integrable_sq]
  have hdiv_le (K : Finset (Fin n)) (hK : K ∈ powersetCard k (Finset.univ : Finset (Fin n))) :
      ∫ z, ‖divTerm K z‖ ^ 2 ∂μ ≤
        2 * A₀ ^ 2 * ∫ z in U, ‖θ K z‖ ^ 2 ∂μ + 2 * (n : ℝ) * M₁ ^ 2 * E_g := by
    have hpt (z : Fin n → ℂ) : ‖divTerm K z‖ ^ 2 ≤
        2 * A₀ ^ 2 * ‖θ K z‖ ^ 2 + 2 * (n : ℝ) * M₁ ^ 2 *
          ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ‖g J z‖ ^ 2 := by
      have htri : ‖divTerm K z‖ ≤ ‖χC z * θ K z‖ +
          ‖∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
            wirtingerDeriv χC z (Pi.single j 1) * g (insert j K) z‖ :=
        norm_sub_le _ _
      have h1 : ‖χC z * θ K z‖ ^ 2 ≤ A₀ ^ 2 * ‖θ K z‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hM₀_all z) 2) (sq_nonneg _)
      have h2 : ‖∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
            wirtingerDeriv χC z (Pi.single j 1) * g (insert j K) z‖ ^ 2 ≤
          (n : ℝ) * M₁ ^ 2 *
            ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ‖g J z‖ ^ 2 := by
        have hsum_le := norm_sum_le (Finset.univ \ K) (fun j ↦ (-1 : ℂ) ^ #{i ∈ K | i < j} *
          wirtingerDeriv χC z (Pi.single j 1) * g (insert j K) z)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ \ K) (fun _ ↦ (1 : ℝ))
          (fun j ↦ ‖(-1 : ℂ) ^ #{i ∈ K | i < j} *
            wirtingerDeriv χC z (Pi.single j 1) * g (insert j K) z‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hKcard : ((Finset.univ \ K).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hterm_le : ∑ j ∈ Finset.univ \ K, ‖(-1 : ℂ) ^ #{i ∈ K | i < j} *
              wirtingerDeriv χC z (Pi.single j 1) * g (insert j K) z‖ ^ 2 ≤
            M₁ ^ 2 * ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ‖g J z‖ ^ 2 := by
          rw [Finset.mul_sum]
          have hsub_sum : ∑ j ∈ Finset.univ \ K, M₁ ^ 2 * ‖g (insert j K) z‖ ^ 2 ≤
              ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
                M₁ ^ 2 * ‖g J z‖ ^ 2 := by
            have hinj : Set.InjOn (fun j : Fin n ↦ insert j K) ↑(Finset.univ \ K) := by
              intro j₁ hj₁ j₂ hj₂ heq
              dsimp only at heq
              have h1 : j₁ ∈ insert j₂ K := heq ▸ Finset.mem_insert_self j₁ K
              rcases Finset.mem_insert.1 h1 with rfl | hmem
              · rfl
              · exact absurd hmem (Finset.mem_sdiff.1 hj₁).2
            have himg : (Finset.univ \ K).image (fun j ↦ insert j K) ⊆
                powersetCard (k + 1) (Finset.univ : Finset (Fin n)) := by
              intro S hS
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hS
              exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
                  (Finset.mem_powersetCard.1 hK).2]⟩
            rw [← Finset.sum_image (f := fun J ↦ M₁ ^ 2 * ‖g J z‖ ^ 2) hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
          refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hsub_sum
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hM₁ j z).2 2) (sq_nonneg _)
        calc _ ≤ ((Finset.univ \ K).card : ℝ) * ∑ j ∈ Finset.univ \ K,
                ‖(-1 : ℂ) ^ #{i ∈ K | i < j} *
                  wirtingerDeriv χC z (Pi.single j 1) * g (insert j K) z‖ ^ 2 :=
              (pow_le_pow_left₀ (norm_nonneg _) hsum_le 2).trans hcs
          _ ≤ (n : ℝ) * (M₁ ^ 2 * ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
                ‖g J z‖ ^ 2) :=
              mul_le_mul hKcard hterm_le
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
          _ = (n : ℝ) * M₁ ^ 2 * ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
                ‖g J z‖ ^ 2 := by ring
      nlinarith [sq_nonneg (‖χC z * θ K z‖ - ‖∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        wirtingerDeriv χC z (Pi.single j 1) * g (insert j K) z‖),
        norm_nonneg (divTerm K z)]
    have hzero_out : ∀ z, z ∉ U → ‖divTerm K z‖ ^ 2 = 0 := fun z hz ↦ by
      have hz' : z ∉ tsupport χ := fun hm ↦ hz (hχ_sub hm)
      have h0 : divTerm K z = 0 := by
        simp [divTerm, hχC_zero hz', fun j ↦ (hdχ_zero j hz').2]
      simp [h0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    have hR_int : IntegrableOn (fun z ↦ 2 * A₀ ^ 2 * ‖θ K z‖ ^ 2 + 2 * (n : ℝ) * M₁ ^ 2 *
        ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ‖g J z‖ ^ 2) U μ :=
      ((hθ_mem K hK).norm.integrable_sq.const_mul _).add
        ((integrable_finsetSum _ fun J hJ ↦ (hg_mem J hJ).norm.integrable_sq).const_mul _)
    calc ∫ z in U, ‖divTerm K z‖ ^ 2 ∂μ
        ≤ ∫ z in U, (2 * A₀ ^ 2 * ‖θ K z‖ ^ 2 + 2 * (n : ℝ) * M₁ ^ 2 *
            ∑ J ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ‖g J z‖ ^ 2) ∂μ :=
          setIntegral_mono_on (hdiv_mem K hK).norm.integrable_sq.integrableOn hR_int
            hU.measurableSet fun z _ ↦ hpt z
      _ = 2 * A₀ ^ 2 * ∫ z in U, ‖θ K z‖ ^ 2 ∂μ + 2 * (n : ℝ) * M₁ ^ 2 * E_g := by
          rw [integral_add ((hθ_mem K hK).norm.integrable_sq.const_mul _)
              ((integrable_finsetSum _ fun J hJ ↦ (hg_mem J hJ).norm.integrable_sq).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_finsetSum (powersetCard (k + 1) (Finset.univ : Finset (Fin n)))
              (f := fun J z ↦ ‖g J z‖ ^ 2) fun J hJ ↦ (hg_mem J hJ).norm.integrable_sq]
  -- Apply `morrey_kohn_hormander_identity` with `φ = 0` to `fm m` for every `m`
  let fm (m : ℕ) (I : Finset (Fin n)) : (Fin n → ℂ) → ℂ :=
    if I ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)) then mollifyForm μ m (h I) else 0
  have hfm_c2 (m : ℕ) (I : Finset (Fin n)) : ContDiff ℝ 2 (fm m I) := by
    dsimp only [fm]; split_ifs with hI
    · exact (contDiff_mollifyForm (hh_loc I hI) m).of_le (by simp)
    · exact contDiff_const
  have hfm_cpt (m : ℕ) (I : Finset (Fin n)) : HasCompactSupport (fm m I) := by
    dsimp only [fm]; split_ifs with hI
    · exact HasCompactSupport.of_support_subset_isCompact
        (hχ_cpt.isCompact.add (isCompact_closedBall 0
          (ContDiffBump.shrinking (c := (0 : Fin n → ℂ)) one_pos m).rOut))
        ((subset_tsupport _).trans (tsupport_mollifyForm_subset (hh_prop I hI).2 le_rfl))
    · exact HasCompactSupport.zero
  have hfm_eq_I₀ (m : ℕ) : fm m I₀ = mollifyForm μ m (h I₀) := by
    dsimp only [fm]; exact ite_eq_left_iff.2 fun hc ↦ (hc hI₀).elim
  have hfm_shift_le (m : ℕ) :
      ∫ z, ‖mollifyForm μ m (h I₀) (z + y) - mollifyForm μ m (h I₀) z‖ ^ 2 ∂μ ≤
        C_raw * (E_g + E_β + E_θ) * ‖y‖ ^ 2 := by
    have hF_c2 : ContDiff ℝ 2 (mollifyForm μ m (h I₀)) := hfm_eq_I₀ m ▸ hfm_c2 m I₀
    have hF_cpt : HasCompactSupport (mollifyForm μ m (h I₀)) := hfm_eq_I₀ m ▸ hfm_cpt m I₀
    have hshift := integral_norm_sq_shift_sub_le_of_contDiff_cpt (μ := μ) hF_c2 hF_cpt y
    have hid := morrey_kohn_hormander_identity (μ := μ) isOpen_univ
      (φ := (0 : (Fin n → ℂ) → ℝ)) contDiffOn_const k (hfm_c2 m) (hfm_cpt m)
      (fun _ ↦ Set.subset_univ _)
    have hlevi0 (K : Finset (Fin n)) :
        ∫ z, (leviForm (0 : (Fin n → ℂ) → ℝ) z (signedFormSlice (fm m) K z)
          (signedFormSlice (fm m) K z)).re * Real.exp (-(0 : (Fin n → ℂ) → ℝ) z) ∂μ = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
      dsimp only
      have h0 : (0 : (Fin n → ℂ) → ℝ) = (0 : ℝ) • (0 : (Fin n → ℂ) → ℝ) := by ext; simp
      rw [h0, TauCeti.leviForm_smul]; simp
    have hgrad_le_sum :
        ∑ j : Fin n, ∫ z, ‖conjWirtingerDeriv (mollifyForm μ m (h I₀)) z (Pi.single j 1)‖ ^ 2 ∂μ ≤
          ∑ M ∈ powersetCard (k + 2) (Finset.univ : Finset (Fin n)),
              ∫ z, ‖delBarCoeff (fm m) M z‖ ^ 2 ∂μ +
            ∑ K ∈ powersetCard k (Finset.univ : Finset (Fin n)),
              ∫ z, ‖weightedDelBarAdj 0 (fm m) K z‖ ^ 2 ∂μ := by
      have hsingle :
          ∑ j : Fin n, ∫ z, ‖conjWirtingerDeriv (fm m I₀) z (Pi.single j 1)‖ ^ 2 ∂μ ≤
            ∑ I ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)), ∑ j : Fin n,
              ∫ z, ‖conjWirtingerDeriv (fm m I) z (Pi.single j 1)‖ ^ 2 ∂μ :=
        Finset.single_le_sum
          (f := fun I ↦ ∑ j : Fin n, ∫ z, ‖conjWirtingerDeriv (fm m I) z (Pi.single j 1)‖ ^ 2 ∂μ)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hI₀
      simp only [hlevi0, Finset.sum_const_zero, add_zero] at hid
      simp only [Pi.zero_apply, neg_zero, Real.exp_zero, mul_one] at hid
      rw [← hfm_eq_I₀ m]
      exact hsingle.trans hid.symm.le
    have hdbar_m (M : Finset (Fin n))
        (hM : M ∈ powersetCard (k + 2) (Finset.univ : Finset (Fin n))) :
        ∫ z, ‖delBarCoeff (fm m) M z‖ ^ 2 ∂μ ≤ ∫ z, ‖curlTerm M z‖ ^ 2 ∂μ := by
      have heq (z : Fin n → ℂ) : delBarCoeff (fm m) M z = mollifyForm μ m (curlTerm M) z := by
        have h1 : delBarCoeff (fm m) M z = delBarCoeff (fun I ↦ mollifyForm μ m (h I)) M z := by
          rw [delBarCoeff_def, delBarCoeff_def]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hKm : M.erase j ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)) :=
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
              rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
          simp only [fm, hKm, ↓reduceIte]
        rw [h1]
        exact delBarCoeff_mollifyForm_cutoff_eq hweak_dbar hχC_sm hχC_cpt hχC_sub hh_loc m hM z
      simp_rw [heq]
      exact integral_norm_sq_mollifyForm_le m (hcurl_mem M hM)
    have hadj_m (K : Finset (Fin n)) (hK : K ∈ powersetCard k (Finset.univ : Finset (Fin n))) :
        ∫ z, ‖weightedDelBarAdj 0 (fm m) K z‖ ^ 2 ∂μ ≤ ∫ z, ‖divTerm K z‖ ^ 2 ∂μ := by
      have heq (z : Fin n → ℂ) :
          weightedDelBarAdj 0 (fm m) K z = mollifyForm μ m (divTerm K) z := by
        have h1 : weightedDelBarAdj 0 (fm m) K z =
            weightedDelBarAdj 0 (fun I ↦ mollifyForm μ m (h I)) K z := by
          rw [weightedDelBarAdj_def, weightedDelBarAdj_def]
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hIm : insert j K ∈ powersetCard (k + 1) (Finset.univ : Finset (Fin n)) :=
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
              rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
                (Finset.mem_powersetCard.1 hK).2]⟩
          simp only [fm, hIm, ↓reduceIte]
        rw [h1]
        have h2 := weightedDelBarAdj_mollifyForm_cutoff_eq (μ := μ) (φ := 0) (φ_ext := 0)
          contDiff_const hweak_adj hχ_sm hχ_cpt hχ_sub (fun _ _ ↦ EventuallyEq.rfl) hh_loc m hK z
        have hdφ0 (j : Fin n) (w : Fin n → ℂ) :
            wirtingerDeriv (fun _ : Fin n → ℂ ↦ (0 : ℂ)) w (Pi.single j 1) = 0 := by
          rw [wirtingerDeriv_apply]; simp
        simpa only [wderivC_def, Pi.zero_apply, Complex.ofReal_zero, hdφ0, mul_zero, zero_mul,
          Finset.sum_const_zero, sub_zero, add_zero] using h2
      simp_rw [heq]
      exact integral_norm_sq_mollifyForm_le m (hdiv_mem K hK)
    have hsum_bd :
        ∑ M ∈ powersetCard (k + 2) (Finset.univ : Finset (Fin n)),
            ∫ z, ‖delBarCoeff (fm m) M z‖ ^ 2 ∂μ +
          ∑ K ∈ powersetCard k (Finset.univ : Finset (Fin n)),
            ∫ z, ‖weightedDelBarAdj 0 (fm m) K z‖ ^ 2 ∂μ ≤
        (2 * A₀ ^ 2 + 2 * (n : ℝ) * M₁ ^ 2 *
          ((powersetCard (k + 2) (Finset.univ : Finset (Fin n))).card +
            (powersetCard k (Finset.univ : Finset (Fin n))).card)) * (E_g + E_β + E_θ) := by
      have h1 : ∑ M ∈ powersetCard (k + 2) (Finset.univ : Finset (Fin n)),
            ∫ z, ‖delBarCoeff (fm m) M z‖ ^ 2 ∂μ ≤
          2 * A₀ ^ 2 * E_β +
            ((powersetCard (k + 2) (Finset.univ : Finset (Fin n))).card : ℝ) *
              (2 * (n : ℝ) * M₁ ^ 2 * E_g) := by
        calc _ ≤ ∑ M ∈ powersetCard (k + 2) (Finset.univ : Finset (Fin n)),
                (2 * A₀ ^ 2 * ∫ z in U, ‖β M z‖ ^ 2 ∂μ + 2 * (n : ℝ) * M₁ ^ 2 * E_g) :=
              Finset.sum_le_sum fun M hM ↦ (hdbar_m M hM).trans (hcurl_le M hM)
          _ = 2 * A₀ ^ 2 * E_β +
                ((powersetCard (k + 2) (Finset.univ : Finset (Fin n))).card : ℝ) *
                  (2 * (n : ℝ) * M₁ ^ 2 * E_g) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ K ∈ powersetCard k (Finset.univ : Finset (Fin n)),
            ∫ z, ‖weightedDelBarAdj 0 (fm m) K z‖ ^ 2 ∂μ ≤
          2 * A₀ ^ 2 * E_θ +
            ((powersetCard k (Finset.univ : Finset (Fin n))).card : ℝ) *
              (2 * (n : ℝ) * M₁ ^ 2 * E_g) := by
        calc _ ≤ ∑ K ∈ powersetCard k (Finset.univ : Finset (Fin n)),
                (2 * A₀ ^ 2 * ∫ z in U, ‖θ K z‖ ^ 2 ∂μ + 2 * (n : ℝ) * M₁ ^ 2 * E_g) :=
              Finset.sum_le_sum fun K hK ↦ (hadj_m K hK).trans (hdiv_le K hK)
          _ = 2 * A₀ ^ 2 * E_θ +
                ((powersetCard k (Finset.univ : Finset (Fin n))).card : ℝ) *
                  (2 * (n : ℝ) * M₁ ^ 2 * E_g) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hE_β_nn : 0 ≤ E_β := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hE_θ_nn : 0 ≤ E_θ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hpos1 : 0 ≤ 2 * A₀ ^ 2 * E_g := by positivity
      have hpos2 : 0 ≤ 2 * (n : ℝ) * M₁ ^ 2 *
          (((powersetCard (k + 2) (Finset.univ : Finset (Fin n))).card : ℝ) +
            ((powersetCard k (Finset.univ : Finset (Fin n))).card : ℝ)) * (E_β + E_θ) := by
        positivity
      linarith
    calc ∫ z, ‖mollifyForm μ m (h I₀) (z + y) - mollifyForm μ m (h I₀) z‖ ^ 2 ∂μ
        ≤ 4 * (n : ℝ) * ‖y‖ ^ 2 *
            ∑ j : Fin n,
              ∫ z, ‖conjWirtingerDeriv (mollifyForm μ m (h I₀)) z (Pi.single j 1)‖ ^ 2 ∂μ :=
          hshift
      _ ≤ 4 * (n : ℝ) * ‖y‖ ^ 2 *
            ((2 * A₀ ^ 2 + 2 * (n : ℝ) * M₁ ^ 2 *
              ((powersetCard (k + 2) (Finset.univ : Finset (Fin n))).card +
                (powersetCard k (Finset.univ : Finset (Fin n))).card)) * (E_g + E_β + E_θ)) :=
          mul_le_mul_of_nonneg_left (hgrad_le_sum.trans hsum_bd) (by positivity)
      _ = C_raw * (E_g + E_β + E_θ) * ‖y‖ ^ 2 := by dsimp only [C_raw]; ring
  -- Pass `m → ∞` using `tendsto_eLpNorm_mollifyForm_sub`
  let F : (Fin n → ℂ) → ℂ := h I₀
  have hF_mem : MemLp F 2 μ := (hh_prop I₀ hI₀).1
  have hlim_sub : Tendsto (fun m ↦ eLpNorm (mollifyForm μ m F - F) 2 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_mollifyForm_sub hF_mem
  have hlim_int : Tendsto (fun m ↦ ∫ z, ‖mollifyForm μ m F (z + y) - mollifyForm μ m F z‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ z, ‖F (z + y) - F z‖ ^ 2 ∂μ)) := by
    have hshift_eq (G : (Fin n → ℂ) → ℂ) (hG : MemLp G 2 μ) :
        ∫ z, ‖G (z + y) - G z‖ ^ 2 ∂μ =
          ((eLpNorm (fun z ↦ G (z + y) - G z) 2 μ).toReal) ^ 2 := by
      have hdiff : MemLp (fun z ↦ G (z + y) - G z) 2 μ :=
        (hG.comp_measurePreserving (measurePreserving_add_right μ y)).sub hG
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hdiff.aestronglyMeasurable]
      have h1 : ∫⁻ z, ‖G (z + y) - G z‖ₑ ^ (2 : ℝ) ∂μ =
          ENNReal.ofReal (∫ z, ‖G (z + y) - G z‖ ^ 2 ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hdiff.norm.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun z ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        norm_cast
      have hnn : 0 ≤ ∫ z, ‖G (z + y) - G z‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      simp only [ENNReal.toReal_ofNat]
      rw [h1, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
        ← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    have hlim_enorm : Tendsto (fun m ↦ eLpNorm (fun z ↦ mollifyForm μ m F (z + y) -
        mollifyForm μ m F z) 2 μ) atTop (𝓝 (eLpNorm (fun z ↦ F (z + y) - F z) 2 μ)) := by
      have htri (m : ℕ) :
          eLpNorm (fun z ↦ (mollifyForm μ m F (z + y) - mollifyForm μ m F z) -
              (F (z + y) - F z)) 2 μ ≤
            eLpNorm (mollifyForm μ m F - F) 2 μ + eLpNorm (mollifyForm μ m F - F) 2 μ := by
        have hrew : (fun z ↦ (mollifyForm μ m F (z + y) - mollifyForm μ m F z) -
              (F (z + y) - F z)) =
            (fun z ↦ (mollifyForm μ m F - F) (z + y)) - (mollifyForm μ m F - F) := by
          ext z; simp only [Pi.sub_apply]; ring
        rw [hrew]
        have h1 := eLpNorm_sub_le (f := fun z ↦ (mollifyForm μ m F - F) (z + y))
          (g := mollifyForm μ m F - F) (p := 2) (μ := μ) one_le_two
        have hsh : eLpNorm (fun z ↦ (mollifyForm μ m F - F) (z + y)) 2 μ =
            eLpNorm (mollifyForm μ m F - F) 2 μ :=
          eLpNorm_comp_measurePreserving
            ((contDiff_mollifyForm (hh_loc I₀ hI₀) m).continuous.aestronglyMeasurable.sub
              hF_mem.aestronglyMeasurable)
            (measurePreserving_add_right μ y)
        rwa [hsh] at h1
      have hdiff_lim : Tendsto (fun m ↦ eLpNorm (fun z ↦ (mollifyForm μ m F (z + y) -
          mollifyForm μ m F z) - (F (z + y) - F z)) 2 μ) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hlim_sub.add hlim_sub) (fun _ ↦ bot_le) htri
      have hF_diff : MemLp (fun z ↦ F (z + y) - F z) 2 μ :=
        (hF_mem.comp_measurePreserving (measurePreserving_add_right μ y)).sub hF_mem
      have hm_diff (m : ℕ) : MemLp (fun z ↦ mollifyForm μ m F (z + y) - mollifyForm μ m F z) 2 μ :=
        let hGm := (contDiff_mollifyForm (hh_loc I₀ hI₀) m).continuous.memLp_of_hasCompactSupport
          (hfm_eq_I₀ m ▸ hfm_cpt m I₀)
        (hGm.comp_measurePreserving (measurePreserving_add_right μ y)).sub hGm
      -- Convert via `Lp` norm convergence
      have hLp_lim : Tendsto (fun m ↦ (hm_diff m).toLp _) atTop (𝓝 (hF_diff.toLp _)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have h0 : Tendsto (fun m ↦ (eLpNorm (fun z ↦ (mollifyForm μ m F (z + y) -
            mollifyForm μ m F z) - (F (z + y) - F z)) 2 μ).toReal) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.toReal_zero] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdiff_lim
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h0) ε hε
        refine ⟨N, fun m hm ↦ ?_⟩
        have hdist : dist ((hm_diff m).toLp _) (hF_diff.toLp _) =
            (eLpNorm (fun z ↦ (mollifyForm μ m F (z + y) - mollifyForm μ m F z) -
              (F (z + y) - F z)) 2 μ).toReal := by
          rw [dist_eq_norm, Lp.norm_def]
          congr 1
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ((hm_diff m).toLp _) (hF_diff.toLp _),
            (hm_diff m).coeFn_toLp, hF_diff.coeFn_toLp] with z hz1 hz2 hz3
          rw [hz1, Pi.sub_apply, hz2, hz3]
        rw [hdist]
        simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN m hm
      have hnorm_lim := hLp_lim.norm
      have hnorm_eq (m : ℕ) : ‖(hm_diff m).toLp _‖ =
          (eLpNorm (fun z ↦ mollifyForm μ m F (z + y) - mollifyForm μ m F z) 2 μ).toReal := by
        rw [Lp.norm_def]
        congr 1
        exact eLpNorm_congr_ae (hm_diff m).coeFn_toLp
      have hnorm_eq₀ : ‖hF_diff.toLp _‖ =
          (eLpNorm (fun z ↦ F (z + y) - F z) 2 μ).toReal := by
        rw [Lp.norm_def]
        congr 1
        exact eLpNorm_congr_ae hF_diff.coeFn_toLp
      simp_rw [hnorm_eq, hnorm_eq₀] at hnorm_lim
      have hof := (ENNReal.continuous_ofReal.tendsto _).comp hnorm_lim
      refine hof.congr' (.of_forall fun m ↦ ENNReal.ofReal_toReal (hm_diff m).eLpNorm_ne_top)
        |>.trans ?_
      rw [ENNReal.ofReal_toReal hF_diff.eLpNorm_ne_top]
    have hF_diff : MemLp (fun z ↦ F (z + y) - F z) 2 μ :=
      (hF_mem.comp_measurePreserving (measurePreserving_add_right μ y)).sub hF_mem
    have htoReal :=
      ((ENNReal.continuousAt_toReal hF_diff.eLpNorm_ne_top).tendsto.comp hlim_enorm).pow 2
    rw [hshift_eq F hF_mem]
    refine htoReal.congr fun m ↦ (hshift_eq (mollifyForm μ m F)
      ((contDiff_mollifyForm (hh_loc I₀ hI₀) m).continuous.memLp_of_hasCompactSupport
        (hfm_eq_I₀ m ▸ hfm_cpt m I₀))).symm
  exact le_of_tendsto hlim_int (.of_forall hfm_shift_le)

end TranslationModulus

end PaperLib.Complex
