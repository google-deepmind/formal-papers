module

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.PeriodicDtN

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Subcritical and Critical Conormal Remainder Asymptotics for $K_\infty$

Small-$u$ asymptotic bounds for the pointwise periodic Dirichlet-to-Neumann operator
$K_\infty R = -\mathcal{H}(R')$ acting on $2\pi$-periodic $C^2$-conormal remainders
`HasConormalOrder R α` in the subcritical ($\alpha \in (0, 1)$) and critical logarithmic
($\alpha = 1$) regimes.

## Main declarations

* `PaperLib.MeasureTheory.exists_hasPeriodicDtN_and_isLittleO_of_hasConormalOrder_lt_one`:
  $K_\infty R(u) = o(|u|^{\alpha - 1})$ as $u \to 0$ ($u \ne 0$) for $\alpha \in (0, 1)$.
* `PaperLib.MeasureTheory.exists_hasPeriodicDtN_and_isLittleO_log_of_hasConormalOrder_one`:
  $K_\infty R(u) = o(\log |u|)$ as $u \to 0$ ($u \ne 0$) for $\alpha = 1$.

## References

* Spencer Locke, Dmitry E. Pelinovsky, *Peaked Stokes waves as solutions of Babenko's equation*,
  arXiv:2410.20452 (2024) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace PaperLib.MeasureTheory

section ConormalSubcritical

private lemma mem_nhdsNE_Ioo_sdiff_zero {δ : ℝ} (hδ : 0 < δ) :
    Ioo (-δ) δ \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
  Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩))
    self_mem_nhdsWithin

private lemma contDiffOn_two_deriv_props {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hc : ContDiffOn ℝ 2 f U) :
    DifferentiableOn ℝ f U ∧ DifferentiableOn ℝ (deriv f) U ∧ ContDiffOn ℝ 1 (deriv f) U := by
  have hd1 : ContDiffOn ℝ ((1 : ℕ) + 1) f U := hc
  obtain ⟨hdf, hcd1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).mp hd1
  have hcd1' : ContDiffOn ℝ 1 (deriv f) U := by simpa using hcd1
  have hddf : DifferentiableOn ℝ (deriv f) U := hcd1'.differentiableOn one_ne_zero
  exact ⟨hdf, hddf, hcd1'⟩

private lemma isOpen_Ioo_sdiff_zero (δ : ℝ) : IsOpen (Ioo (-δ) δ \ {0}) :=
  isOpen_Ioo.sdiff isClosed_singleton

private lemma measurableSet_gt_abs_sub (u ρ : ℝ) : MeasurableSet {y : ℝ | ρ < |u - y|} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet

private lemma measurableSet_annulus_abs (a b : ℝ) : MeasurableSet {y : ℝ | a < |y| ∧ |y| ≤ b} :=
  (isOpen_lt continuous_const continuous_abs).measurableSet.inter
    (isClosed_le continuous_abs continuous_const).measurableSet

private lemma integrableOn_abs_rpow_annulus {p a b : ℝ} (hp : -1 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ p) {y : ℝ | a < |y| ∧ |y| ≤ b} := by
  rcases eq_or_lt_of_le (ha.trans hab) with hb0 | hb_pos
  · have hemp : {y : ℝ | a < |y| ∧ |y| ≤ b} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h; linarith [abs_nonneg y]
    rw [hemp]; exact integrableOn_empty
  · have hsub : {y : ℝ | a < |y| ∧ |y| ≤ b} ⊆ Icc (-b) b := fun y hy ↦ abs_le.mp hy.2
    have hpos : Integrable ((Ioo 0 b).indicator fun y : ℝ ↦ y ^ p) volume :=
      (integrable_indicator_iff measurableSet_Ioo).2
        ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := p) hb_pos).2 hp)
    have hioo : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Ioo (-b) b) := by
      refine Integrable.congr ((hpos.add hpos.comp_neg).integrableOn (s := Ioo (-b) b)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
        with y hy hne
      rcases lt_or_gt_of_ne (show y ≠ 0 from hne) with hlt | hgt
      · rw [Pi.add_apply, indicator_of_notMem (fun h ↦ by linarith [h.1]),
          indicator_of_mem (show -y ∈ Ioo 0 b from ⟨by linarith, by linarith [hy.1]⟩),
          zero_add, abs_of_neg hlt]
      · rw [Pi.add_apply, indicator_of_mem (show y ∈ Ioo 0 b from ⟨hgt, hy.2⟩),
          indicator_of_notMem (fun h ↦ by linarith [h.1]), add_zero, abs_of_pos hgt]
    exact ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hioo).mono_set hsub

private lemma integral_Ioc_abs_rpow_le {p a b : ℝ} (hp : -1 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ y in {y : ℝ | a < |y| ∧ |y| ≤ b}, |y| ^ p ≤ 2 * b ^ (p + 1) / (p + 1) := by
  rcases eq_or_lt_of_le (ha.trans hab) with hb0 | hb_pos
  · have hemp : {y : ℝ | a < |y| ∧ |y| ≤ b} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h; linarith [abs_nonneg y]
    rw [hemp, setIntegral_empty, ← hb0, Real.zero_rpow (by linarith)]; norm_num
  · have hint_icc : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Icc (-b) b) := by
      have h0 : IntegrableOn (fun y : ℝ ↦ |y| ^ p) {y : ℝ | (0 : ℝ) < |y| ∧ |y| ≤ b} :=
        integrableOn_abs_rpow_annulus hp le_rfl hb_pos.le
      have hae : {y : ℝ | (0 : ℝ) < |y| ∧ |y| ≤ b} =ᵐ[volume] Icc (-b) b := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun y hy ↦ ?_) (measure_empty),
          measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ ?_) (measure_singleton (0 : ℝ))⟩
        · simp only [Set.mem_sdiff, mem_ofPred_eq, mem_Icc] at hy
          exact absurd (abs_le.mp hy.1.2) hy.2
        · by_contra hy0
          simp only [mem_ofPred_eq, mem_Icc, not_and, not_le] at hy1 hy2
          exact (hy2 (abs_pos.mpr hy0)).not_ge (abs_le.mpr hy1)
      exact (integrableOn_congr_set_ae hae).mp h0
    have hle := setIntegral_mono_set hint_icc
      (Eventually.of_forall fun y ↦ Real.rpow_nonneg (abs_nonneg y) p)
      (Eventually.of_forall fun y (hy : y ∈ {y : ℝ | a < |y| ∧ |y| ≤ b}) ↦ abs_le.mp hy.2)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at hle
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := -b) (b := 0) (c := b)
      (hint_icc.mono_set (by
        rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
      (hint_icc.mono_set (by
        rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
    have h2 : ∫ y in (0 : ℝ)..b, |y| ^ p = ∫ y in (0 : ℝ)..b, y ^ p :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hb_pos.le] at hy; rw [abs_of_nonneg hy.1]
    have h1 : ∫ y in (-b)..0, |y| ^ p = ∫ y in (0 : ℝ)..b, y ^ p := by
      have hneg := intervalIntegral.integral_comp_neg (fun y : ℝ ↦ |y| ^ p) (a := -b) (b := 0)
      rw [neg_zero, neg_neg] at hneg
      simp_rw [abs_neg] at hneg
      exact hneg.trans h2
    have hval : ∫ y in (0 : ℝ)..b, y ^ p = b ^ (p + 1) / (p + 1) := by
      rw [integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]
    rw [← hsplit, h1, h2, hval] at hle
    linarith [show b ^ (p + 1) / (p + 1) + b ^ (p + 1) / (p + 1) =
      2 * b ^ (p + 1) / (p + 1) by ring]

private lemma annulus_eq_union {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    {y : ℝ | a < |y| ∧ |y| ≤ b} = Ico (-b) (-a) ∪ Ioc a b ∧
    Disjoint (Ico (-b) (-a)) (Ioc a b) ∧
    (0 : ℝ) ∉ uIcc a b ∧ (0 : ℝ) ∉ uIcc (-b) (-a) := by
  refine ⟨?_, disjoint_left.2 fun y h1 h2 ↦ by linarith [h1.2, h2.1], ?_, ?_⟩
  · ext y; simp only [mem_ofPred_eq, mem_union, mem_Ico, mem_Ioc]
    rcases lt_or_ge y 0 with hy | hy
    · rw [abs_of_neg hy]
      constructor
      · intro h; exact Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨by linarith, by linarith⟩
        · linarith
    · rw [abs_of_nonneg hy]
      constructor
      · intro h; exact Or.inr ⟨h.1, h.2⟩
      · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
        · linarith
        · exact ⟨h1, h2⟩
  · rw [uIcc_of_le hab]; exact fun h ↦ by linarith [h.1]
  · rw [uIcc_of_le (by linarith)]; exact fun h ↦ by linarith [h.2]

private lemma integral_tail_abs_rpow_le {p a b : ℝ} (hp : p < -1) (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in {y : ℝ | a < |y| ∧ |y| ≤ b}, |y| ^ p ≤ 2 * a ^ (p + 1) / (-(p + 1)) := by
  obtain ⟨hsplit, hdisj, hnot0_r, _⟩ := annulus_eq_union ha hab
  have hint_r : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Ioc a b) :=
    ((ContinuousOn.rpow_const (continuous_abs.continuousOn) fun y (hy : y ∈ Icc a b) ↦
      Or.inl (abs_pos.mpr (ha.trans_le hy.1).ne').ne').integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hint_l : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Ico (-b) (-a)) :=
    ((ContinuousOn.rpow_const (continuous_abs.continuousOn) fun y (hy : y ∈ Icc (-b) (-a)) ↦
      Or.inl (abs_pos.mpr (by linarith [hy.2] : y < 0).ne).ne').integrableOn_Icc).mono_set
      Ico_subset_Icc_self
  have hval_r_int : ∫ y in a..b, |y| ^ p = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
    have hcongr : ∫ y in a..b, |y| ^ p = ∫ y in a..b, y ^ p :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hab] at hy; rw [abs_of_pos (ha.trans_le hy.1)]
    rw [hcongr, integral_rpow (Or.inr ⟨by linarith, hnot0_r⟩)]
  have hval_r : ∫ y in Ioc a b, |y| ^ p = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
    rw [← intervalIntegral.integral_of_le hab]; exact hval_r_int
  have hval_l : ∫ y in Ico (-b) (-a), |y| ^ p = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hneg := intervalIntegral.integral_comp_neg (fun y : ℝ ↦ |y| ^ p) (a := -b) (b := -a)
    rw [neg_neg, neg_neg] at hneg
    simp_rw [abs_neg] at hneg
    rw [hneg]
    exact hval_r_int
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint_l hint_r, hval_l, hval_r]
  have hb_nonneg : 0 ≤ b ^ (p + 1) := Real.rpow_nonneg (ha.trans_le hab).le _
  have h1 : (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) ≤ a ^ (p + 1) / (-(p + 1)) := by
    have heq :
        (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) = (a ^ (p + 1) - b ^ (p + 1)) / (-(p + 1)) := by
      rw [← neg_div_neg_eq]; congr 1; ring
    rw [heq]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith [show a ^ (p + 1) / (-(p + 1)) + a ^ (p + 1) / (-(p + 1)) =
    2 * a ^ (p + 1) / (-(p + 1)) by ring]

private lemma integral_annulus_inv_abs_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in {y : ℝ | a < |y| ∧ |y| ≤ b}, |y|⁻¹ ≤ 2 * (Real.log b - Real.log a) := by
  obtain ⟨hsplit, hdisj, hnot0_r, _⟩ := annulus_eq_union ha hab
  have hint_r : IntegrableOn (fun y : ℝ ↦ |y|⁻¹) (Ioc a b) :=
    ((continuous_abs.continuousOn.inv₀ fun y (hy : y ∈ Icc a b) ↦
      (abs_pos.mpr (ha.trans_le hy.1).ne').ne').integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_l : IntegrableOn (fun y : ℝ ↦ |y|⁻¹) (Ico (-b) (-a)) :=
    ((continuous_abs.continuousOn.inv₀ fun y (hy : y ∈ Icc (-b) (-a)) ↦ by
      have hy_neg : y < 0 := by have := hy.2; linarith
      exact (abs_pos.mpr hy_neg.ne).ne').integrableOn_Icc).mono_set
      Ico_subset_Icc_self
  have hval_r_int : ∫ y in a..b, |y|⁻¹ = Real.log b - Real.log a := by
    have hcongr : ∫ y in a..b, |y|⁻¹ = ∫ y in a..b, y⁻¹ :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hab] at hy; rw [abs_of_pos (ha.trans_le hy.1)]
    rw [hcongr, integral_inv hnot0_r, Real.log_div (ha.trans_le hab).ne' ha.ne']
  have hval_r : ∫ y in Ioc a b, |y|⁻¹ = Real.log b - Real.log a := by
    rw [← intervalIntegral.integral_of_le hab]; exact hval_r_int
  have hval_l : ∫ y in Ico (-b) (-a), |y|⁻¹ = Real.log b - Real.log a := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hneg := intervalIntegral.integral_comp_neg (fun y : ℝ ↦ |y|⁻¹) (a := -b) (b := -a)
    rw [neg_neg, neg_neg] at hneg
    simp_rw [abs_neg] at hneg
    rw [hneg]
    exact hval_r_int
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint_l hint_r, hval_l, hval_r]
  linarith

private lemma hasCauchyPV_indicator_Ioo_div_sub_of_hasDerivWithin {g g' : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_int : IntegrableOn g (Ioo (-Real.pi) Real.pi))
    {u ρ M : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) (hρ0 : 0 < ρ) (hρ_pi : ρ < Real.pi - |u|)
    (hdiff : ∀ y ∈ Icc (u - ρ) (u + ρ), HasDerivAt g (g' y) y)
    (hM : ∀ y ∈ Icc (u - ρ) (u + ρ), |g' y| ≤ M) :
    ∃ L : ℝ,
      HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ g y / (y - u)) u L ∧
      |L| ≤ 2 * ρ * M +
        |∫ y in Ioo (-Real.pi) Real.pi ∩ {y : ℝ | ρ < |u - y|}, g y / (y - u)| := by
  set gi : ℝ → ℝ := (Ioo (-Real.pi) Real.pi).indicator g
  have hgi_meas : AEStronglyMeasurable gi volume := hg_meas.indicator measurableSet_Ioo
  have hsub_pi : Icc (u - ρ) (u + ρ) ⊆ Ioo (-Real.pi) Real.pi := fun y hy ↦ by
    have hu_abs : |u| < Real.pi - ρ := by have := abs_lt.mpr hu; linarith
    have hu_b := abs_lt.mp hu_abs
    exact ⟨by linarith [hy.1, hu_b.1], by linarith [hy.2, hu_b.2]⟩
  have hmem_u : u ∈ Icc (u - ρ) (u + ρ) := ⟨by linarith [hρ0.le], by linarith [hρ0.le]⟩
  have hlip_icc : ∀ y ∈ Icc (u - ρ) (u + ρ), |gi y - gi u| ≤ M * |u - y| := fun y hy ↦ by
    simp only [gi, indicator_of_mem (hsub_pi hy), indicator_of_mem hu]
    have hmv := (convex_Icc (u - ρ) (u + ρ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hdiff x hx).hasDerivWithinAt) (fun x hx ↦ by simpa using hM x hx)
      hmem_u hy
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmv
  have hgi_lip : ∃ L0 : ℝ, ∀ y : ℝ, |u - y| ≤ ρ → |gi y - gi u| ≤ L0 * |u - y| :=
    ⟨M, fun y hy ↦ hlip_icc y (by
      have := abs_le.mp hy; exact ⟨by linarith [this.1], by linarith [this.2]⟩)⟩
  have hgi_far : IntegrableOn (fun y : ℝ ↦ gi y / (u - y)) {y : ℝ | ρ < |u - y|} := by
    have hgi_int : Integrable gi volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg_int
    refine (hgi_int.norm.mul_const ρ⁻¹).integrableOn.mono'
      ((hgi_int.aestronglyMeasurable.mul
        ((continuous_const.sub continuous_id).aemeasurable.inv.aestronglyMeasurable)).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_gt_abs_sub u ρ)] with y hy
    rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hρ0 hy.le) (abs_nonneg _)
  have hpv := (hasCauchyPV_div_sub_of_lipschitz hρ0 hgi_meas hgi_lip hgi_far).neg
  have hneg_eq : (fun y : ℝ ↦ -(gi y / (u - y))) =
      (Ioo (-Real.pi) Real.pi).indicator fun y ↦ g y / (y - u) := by
    funext y
    by_cases hy : y ∈ Ioo (-Real.pi) Real.pi
    · simp only [gi, indicator_of_mem hy]; rw [← div_neg, neg_sub]
    · simp [gi, hy]
  rw [hneg_eq] at hpv
  set I1 := ∫ y in {y : ℝ | |u - y| ≤ ρ}, (gi y - gi u) / (u - y)
  set I2 := ∫ y in {y : ℝ | ρ < |u - y|}, gi y / (u - y)
  have hM0 : 0 ≤ M := (abs_nonneg (g' u)).trans (hM u hmem_u)
  have hset_eq : {y : ℝ | |u - y| ≤ ρ} = Icc (u - ρ) (u + ρ) := by
    ext y; simp only [mem_ofPred_eq, mem_Icc, abs_le]; constructor <;> intro h <;>
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hI1_le : |I1| ≤ 2 * ρ * M := by
    have hvol : volume.real {y : ℝ | |u - y| ≤ ρ} = 2 * ρ := by
      rw [hset_eq, Real.volume_real_Icc_of_le (by linarith)]; ring
    have hfin : volume {y : ℝ | |u - y| ≤ ρ} < ⊤ := hset_eq ▸ measure_Icc_lt_top
    have hnorm := norm_setIntegral_le_of_norm_le_const (f := fun y ↦ (gi y - gi u) / (u - y))
      (C := M) hfin
      (fun y hy ↦ by
        rcases eq_or_ne y u with rfl | hyu
        · rw [sub_self, zero_div, norm_zero]; exact hM0
        · rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hyu)))]
          exact hlip_icc y (hset_eq ▸ hy))
    rw [Real.norm_eq_abs, hvol] at hnorm
    linarith [show M * (2 * ρ) = 2 * ρ * M by ring]
  have hI2_eq : I2 = -(∫ y in Ioo (-Real.pi) Real.pi ∩ {y : ℝ | ρ < |u - y|}, g y / (y - u)) := by
    dsimp only [I2, gi]
    rw [← integral_indicator (measurableSet_gt_abs_sub u ρ),
      ← integral_indicator (measurableSet_Ioo.inter (measurableSet_gt_abs_sub u ρ)), ← integral_neg]
    congr 1; funext y
    by_cases hy1 : y ∈ Ioo (-Real.pi) Real.pi
    · by_cases hy2 : ρ < |u - y|
      · have hm2 : y ∈ {y : ℝ | ρ < |u - y|} := hy2
        simp only [indicator_of_mem hm2, indicator_of_mem hy1,
          indicator_of_mem (mem_inter hy1 hm2)]
        rw [← div_neg, neg_sub]
      · have hm2 : y ∉ {y : ℝ | ρ < |u - y|} := hy2
        simp [hy1, hm2]
    · simp [hy1]
  refine ⟨-(I1 + I2), hpv, ?_⟩
  rw [abs_neg, hI2_eq, ← sub_eq_add_neg]
  exact (abs_sub I1 _).trans (add_le_add hI1_le le_rfl)

private lemma exists_conormal_deriv_bounds {R : ℝ → ℝ} {α ε : ℝ}
    (h : HasConormalOrder R α) (hε : 0 < ε) :
    ∃ δ₁ > 0, δ₁ < Real.pi / 2 ∧
      ContDiffOn ℝ 1 (deriv R) (Ioo (-δ₁) δ₁ \ {0}) ∧
      (∀ y ∈ Icc (-δ₁) δ₁ \ {0}, |deriv R y| ≤ ε * |y| ^ (α - 1)) ∧
      (∀ y ∈ Ioo (-δ₁) δ₁ \ {0}, |deriv (deriv R) y| ≤ ε * |y| ^ (α - 2)) := by
  rw [hasConormalOrder_def] at h
  rcases h with ⟨δ, hδ, hc, _, ho1, ho2⟩
  obtain ⟨r₁, hr₁, hbd1⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp ((isLittleO_iff.mp ho1) hε)
  obtain ⟨r₂, hr₂, hbd2⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp ((isLittleO_iff.mp ho2) hε)
  set δ₁ := min (δ / 2) (min (Real.pi / 4) (min (r₁ / 2) (r₂ / 2)))
  have hδ₁ : 0 < δ₁ :=
    lt_min (half_pos hδ) (lt_min (by positivity) (lt_min (half_pos hr₁) (half_pos hr₂)))
  have hsub_δ : Ioo (-δ₁) δ₁ \ {0} ⊆ Ioo (-δ) δ \ {0} :=
    sdiff_subset_sdiff_left
      (Ioo_subset_Ioo (neg_le_neg ((min_le_left _ _).trans (half_le_self hδ.le)))
        ((min_le_left _ _).trans (half_le_self hδ.le)))
  obtain ⟨_, _, hcd1⟩ := contDiffOn_two_deriv_props (isOpen_Ioo_sdiff_zero δ₁) (hc.mono hsub_δ)
  have hδ₁_pi : δ₁ < Real.pi / 2 :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith [Real.pi_pos]))
  refine ⟨δ₁, hδ₁, hδ₁_pi, hcd1, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hy_r₁ : y ∈ Metric.ball 0 r₁ ∩ {0}ᶜ := by
      refine ⟨Metric.mem_ball.mpr ?_, hy.2⟩
      rw [Real.dist_eq, sub_zero]
      have hy_le : |y| ≤ r₁ / 2 :=
        (abs_le.mpr hy.1).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    have h0 := hbd1 hy_r₁
    rwa [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] at h0
  · have hy_r₂ : y ∈ Metric.ball 0 r₂ ∩ {0}ᶜ := by
      refine ⟨Metric.mem_ball.mpr ?_, hy.2⟩
      rw [Real.dist_eq, sub_zero]
      have hy_lt : |y| < r₂ / 2 :=
        (abs_lt.mpr hy.1).trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    have h0 := hbd2 hy_r₂
    rwa [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] at h0

private lemma exists_cauchyPV_bound_of_conormal_deriv {g : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable g volume) (hint : IntegrableOn g (Ioo (-Real.pi) Real.pi))
    {α ε δ₁ u : ℝ} (hε : 0 < ε) (hδ₁_pi : δ₁ < Real.pi / 2)
    (hcd1 : ContDiffOn ℝ 1 g (Ioo (-δ₁) δ₁ \ {0}))
    (hbd2 : ∀ y ∈ Ioo (-δ₁) δ₁ \ {0}, |deriv g y| ≤ ε * |y| ^ (α - 2))
    (hu0 : u ≠ 0) (hu_δ : |u| < δ₁ / 2) :
    ∃ L : ℝ,
      HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ g y / (y - u)) u L ∧
      |L| ≤ max ((2 : ℝ) ^ (2 - α)) ((2 : ℝ) ^ (α - 2)) * ε * |u| ^ (α - 1) +
        |∫ y in Ioo (-Real.pi) Real.pi ∩ {y : ℝ | |u| / 2 < |u - y|}, g y / (y - u)| := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu0
  have hu_pi : u ∈ Ioo (-Real.pi) Real.pi := abs_lt.mp (by linarith [Real.pi_pos])
  set ρ := |u| / 2
  have hρ0 : 0 < ρ := half_pos hu_pos
  have hρ_pi : ρ < Real.pi - |u| := by dsimp [ρ]; linarith [Real.pi_pos]
  have hsub_U : Icc (u - ρ) (u + ρ) ⊆ Ioo (-δ₁) δ₁ \ {0} := fun y hy ↦ by
    have hu_b := abs_lt.mp hu_δ
    have hy_abs : |y| < δ₁ := abs_lt.mpr
      ⟨by dsimp [ρ] at hy; linarith [hy.1, hu_b.1], by dsimp [ρ] at hy; linarith [hy.2, hu_b.2]⟩
    have hy0 : y ≠ 0 := fun h0 ↦ by
      subst h0; dsimp [ρ] at hy
      rcases lt_or_gt_of_ne hu0 with hlt | hgt
      · rw [abs_of_neg hlt] at hy; linarith [hy.2]
      · rw [abs_of_pos hgt] at hy; linarith [hy.1]
    exact ⟨abs_lt.mp hy_abs, hy0⟩
  have hlow_y : ∀ y ∈ Icc (u - ρ) (u + ρ), |u| / 2 ≤ |y| := fun y hy ↦ by
    have h1 := abs_sub_abs_le_abs_sub u y
    have h2 : |u - y| ≤ ρ := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    dsimp [ρ] at h2; linarith
  have hhigh_y : ∀ y ∈ Icc (u - ρ) (u + ρ), |y| ≤ 2 * |u| := fun y hy ↦ by
    have h1 := abs_sub_abs_le_abs_sub y u
    have h2 : |u - y| ≤ ρ := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [abs_sub_comm] at h1; dsimp [ρ] at h2; linarith
  set C₂ : ℝ := max ((2 : ℝ) ^ (2 - α)) ((2 : ℝ) ^ (α - 2))
  have hM_y : ∀ y ∈ Icc (u - ρ) (u + ρ), |deriv g y| ≤ ε * (C₂ * |u| ^ (α - 2)) := fun y hy ↦ by
    refine (hbd2 y (hsub_U hy)).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rcases le_total α 2 with hα2 | hα2
    · refine (Real.rpow_le_rpow_of_nonpos hρ0 (hlow_y y hy) (by linarith)).trans ?_
      dsimp [ρ]
      rw [div_eq_mul_inv, Real.mul_rpow hu_pos.le (inv_nonneg.mpr (by norm_num)),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2) (α - 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(α - 2) = 2 - α by ring, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu_pos.le _)
    · refine (Real.rpow_le_rpow (abs_nonneg y) (hhigh_y y hy) (by linarith)).trans ?_
      rw [Real.mul_rpow (by norm_num) hu_pos.le]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu_pos.le _)
  obtain ⟨L, hpv, hL⟩ :=
    hasCauchyPV_indicator_Ioo_div_sub_of_hasDerivWithin hmeas hint hu_pi hρ0 hρ_pi
      (fun y hy ↦ ((hcd1.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioo_sdiff_zero δ₁).mem_nhds (hsub_U hy))).hasDerivAt) hM_y
  have hpow_eq : 2 * ρ * (ε * (C₂ * |u| ^ (α - 2))) = C₂ * ε * |u| ^ (α - 1) := by
    dsimp [ρ]
    rw [show 2 * (|u| / 2) * (ε * (C₂ * |u| ^ (α - 2))) =
        C₂ * ε * (|u| ^ (1 : ℝ) * |u| ^ (α - 2)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hu_pos, show (1 : ℝ) + (α - 2) = α - 1 by ring]
  refine ⟨L, hpv, ?_⟩
  linarith

private lemma setIntegral_abs_div_sub_annulus_le {g : ℝ → ℝ}
    (hint : IntegrableOn g (Ioo (-Real.pi) Real.pi))
    {α ε δ₁ u : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hδ₁_pi : δ₁ < Real.pi / 2)
    (hbd1 : ∀ y ∈ Icc (-δ₁) δ₁ \ {0}, |g y| ≤ ε * |y| ^ (α - 1))
    (hu0 : u ≠ 0) (hu_δ : |u| < δ₁ / 2) :
    |∫ y in Ioo (-Real.pi) Real.pi ∩ {y : ℝ | |u| / 2 < |u - y|}, g y / (y - u)| ≤
      (4 * (1 / 2) ^ α / α + 8 * (1 / 2) ^ (α - 1)) * ε * |u| ^ (α - 1) +
        (2 * ε * ∫ y in {y : ℝ | 2 * |u| < |y| ∧ |y| ≤ δ₁}, |y| ^ (α - 2)) +
        (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |g y| := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu0
  have hδ₁_pos : 0 < δ₁ := by linarith
  set S := Ioo (-Real.pi) Real.pi ∩ {y : ℝ | |u| / 2 < |u - y|}
  set A0 := {y : ℝ | (0 : ℝ) < |y| ∧ |y| < |u| / 2}
  set B1 := {y : ℝ | |u| / 2 ≤ |y| ∧ |y| ≤ 2 * |u|} ∩ {y : ℝ | |u| / 2 < |u - y|}
  set B2 := {y : ℝ | 2 * |u| < |y| ∧ |y| ≤ δ₁}
  set A2 := Ioo (-Real.pi) Real.pi ∩ {y : ℝ | δ₁ < |y|}
  have hS_meas : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_gt_abs_sub u (|u| / 2))
  have hA0_meas : MeasurableSet A0 :=
    ((isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt continuous_abs continuous_const)).measurableSet
  have hB1_meas : MeasurableSet B1 :=
    (((isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)).measurableSet).inter
      (measurableSet_gt_abs_sub u (|u| / 2))
  have hB2_meas : MeasurableSet B2 := measurableSet_annulus_abs (2 * |u|) δ₁
  have hA2_meas : MeasurableSet A2 :=
    measurableSet_Ioo.inter (isOpen_lt continuous_const continuous_abs).measurableSet
  have hae_set : S =ᵐ[volume] (A0 ∪ B1 ∪ B2 ∪ A2 : Set ℝ) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun y ⟨hyS, hnot⟩ ↦ ?_) (measure_singleton (0 : ℝ)), ?_⟩
    · by_contra hy0
      simp only [S, A0, B1, B2, A2, mem_inter_iff, mem_ofPred_eq, mem_union, not_or, not_and,
        not_le, not_lt] at hyS hnot
      have hy_pos : 0 < |y| := abs_pos.mpr hy0
      by_cases h1 : |y| < |u| / 2
      · exact (hnot.1.1.1 hy_pos).not_gt h1
      · push Not at h1
        by_cases h2 : |y| ≤ 2 * |u|
        · exact (hnot.1.1.2 ⟨h1, h2⟩).not_gt hyS.2
        · push Not at h2
          by_cases h3 : |y| ≤ δ₁
          · exact (hnot.1.2 h2).not_ge h3
          · push Not at h3
            exact (hnot.2 hyS.1).not_gt h3
    · rw [sdiff_eq_empty.mpr ?_, measure_empty]
      rintro y (((hy | hy) | hy) | hy)
      · simp only [A0, mem_ofPred_eq] at hy
        refine ⟨abs_lt.mp (hy.2.trans (by linarith [Real.pi_pos])), ?_⟩
        change |u| / 2 < |u - y|
        have := abs_sub_abs_le_abs_sub u y; linarith [hy.2, hu_pos]
      · simp only [B1, mem_inter_iff, mem_ofPred_eq] at hy
        exact ⟨abs_lt.mp (hy.1.2.trans_lt (by linarith [Real.pi_pos])), hy.2⟩
      · simp only [B2, mem_ofPred_eq] at hy
        refine ⟨abs_lt.mp (hy.2.trans_lt (by linarith [Real.pi_pos])), ?_⟩
        change |u| / 2 < |u - y|
        have := abs_sub_abs_le_abs_sub y u; rw [abs_sub_comm] at this; linarith [hy.1, hu_pos]
      · simp only [A2, mem_inter_iff, mem_ofPred_eq] at hy
        refine ⟨hy.1, ?_⟩
        change |u| / 2 < |u - y|
        have := abs_sub_abs_le_abs_sub y u; rw [abs_sub_comm] at this; linarith [hy.2]
  have hint_S : IntegrableOn (fun y : ℝ ↦ g y / (y - u)) S := by
    refine IntegrableOn.mono_set (hint.norm.mul_const (|u| / 2)⁻¹) inter_subset_left |>.mono'
      (((hint.aestronglyMeasurable.mono_set inter_subset_left).mul
        ((continuous_id.sub continuous_const).aemeasurable.inv.aestronglyMeasurable.restrict)).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) ?_
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs, div_eq_mul_inv, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hu_pos) hy.2.le) (abs_nonneg _)
  have hint_u : IntegrableOn (fun y : ℝ ↦ g y / (y - u)) (A0 ∪ B1 ∪ B2 ∪ A2) :=
    (integrableOn_congr_set_ae hae_set).mp hint_S
  have hd01 : Disjoint A0 B1 := disjoint_left.2 fun _ h0 h1 ↦ by
    simp only [A0, B1, mem_ofPred_eq, mem_inter_iff] at h0 h1; linarith [h0.2, h1.1.1]
  have hd012 : Disjoint (A0 ∪ B1) B2 := disjoint_left.2 fun _ h01 h2 ↦ by
    rcases h01 with h0 | h1
    · simp only [A0, B2, mem_ofPred_eq] at h0 h2; linarith [h0.2, h2.1]
    · simp only [B1, B2, mem_inter_iff, mem_ofPred_eq] at h1 h2; linarith [h1.1.2, h2.1]
  have hd0123 : Disjoint (A0 ∪ B1 ∪ B2) A2 := disjoint_left.2 fun _ h012 h3 ↦ by
    rcases h012 with (h0 | h1) | h2
    · simp only [A0, A2, mem_inter_iff, mem_ofPred_eq] at h0 h3; linarith [h0.2, h3.2]
    · simp only [B1, A2, mem_inter_iff, mem_ofPred_eq] at h1 h3; linarith [h1.1.2, h3.2]
    · simp only [B2, A2, mem_inter_iff, mem_ofPred_eq] at h2 h3; linarith [h2.2, h3.2]
  rw [setIntegral_congr_set hae_set,
    setIntegral_union hd0123 hA2_meas (hint_u.mono_set subset_union_left)
      (hint_u.mono_set subset_union_right),
    setIntegral_union hd012 hB2_meas
      (hint_u.mono_set (subset_union_left.trans subset_union_left))
      (hint_u.mono_set (subset_union_right.trans subset_union_left)),
    setIntegral_union hd01 hB1_meas
      (hint_u.mono_set (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (hint_u.mono_set (subset_union_right.trans (subset_union_left.trans subset_union_left)))]
  have hA0_le : |∫ y in A0, g y / (y - u)| ≤ (4 * (1 / 2) ^ α / α) * ε * |u| ^ (α - 1) := by
    have hint_pow : IntegrableOn (fun y : ℝ ↦ |y| ^ (α - 1)) A0 :=
      (integrableOn_abs_rpow_annulus (by linarith) le_rfl (half_pos hu_pos).le).mono_set
        fun _ hy ↦ ⟨hy.1, hy.2.le⟩
    have hmono := norm_integral_le_of_norm_le (hint_pow.const_mul ((2 / |u|) * ε))
      (by filter_upwards [ae_restrict_mem hA0_meas] with y hy
          simp only [A0, mem_ofPred_eq] at hy
          have hy_δ : y ∈ Icc (-δ₁) δ₁ \ {0} :=
            ⟨abs_le.mp (hy.2.le.trans (by linarith)), abs_pos.mp hy.1⟩
          have hsub : |u| / 2 ≤ |y - u| := by
            have := abs_sub_abs_le_abs_sub u y; rw [abs_sub_comm] at this; linarith [hy.2]
          rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
          calc |g y| * |y - u|⁻¹
              ≤ (ε * |y| ^ (α - 1)) * (|u| / 2)⁻¹ :=
                mul_le_mul (hbd1 y hy_δ) (inv_anti₀ (half_pos hu_pos) hsub)
                  (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
            _ = (2 / |u|) * ε * |y| ^ (α - 1) := by field_simp [hu_pos.ne'])
    have hpow_int : ∫ y in A0, |y| ^ (α - 1) ≤ 2 * (|u| / 2) ^ α / α := by
      have hsub_int := setIntegral_mono_set
        (integrableOn_abs_rpow_annulus (p := α - 1) (by linarith) le_rfl (half_pos hu_pos).le)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall fun y (hy : y ∈ A0) ↦ ⟨hy.1, hy.2.le⟩)
      have hhi := integral_Ioc_abs_rpow_le (p := α - 1) (a := 0) (b := |u| / 2)
        (by linarith) le_rfl (half_pos hu_pos).le
      rw [show α - 1 + 1 = α by ring] at hhi
      exact hsub_int.trans hhi
    rw [Real.norm_eq_abs, integral_const_mul] at hmono
    have hcalc : (2 / |u|) * ε * (2 * (|u| / 2) ^ α / α) =
        (4 * (1 / 2) ^ α / α) * ε * |u| ^ (α - 1) := by
      rw [show |u| / 2 = |u| * (1 / 2) by ring, Real.mul_rpow hu_pos.le (by norm_num),
        show (2 / |u|) * ε * (2 * (|u| ^ α * (1 / 2 : ℝ) ^ α) / α) =
          (4 * (1 / 2) ^ α / α) * ε * (|u| ^ α * |u|⁻¹) by ring,
        ← Real.rpow_neg_one, ← Real.rpow_add hu_pos, show α + (-1) = α - 1 by ring]
    calc |∫ y in A0, g y / (y - u)|
        ≤ (2 / |u|) * ε * ∫ y in A0, |y| ^ (α - 1) := hmono
      _ ≤ (2 / |u|) * ε * (2 * (|u| / 2) ^ α / α) :=
          mul_le_mul_of_nonneg_left hpow_int (by positivity)
      _ = (4 * (1 / 2) ^ α / α) * ε * |u| ^ (α - 1) := hcalc
  have hB1_le : |∫ y in B1, g y / (y - u)| ≤ 8 * (1 / 2) ^ (α - 1) * ε * |u| ^ (α - 1) := by
    have hB1_sub : B1 ⊆ Icc (-(2 * |u|)) (2 * |u|) := fun _ hy ↦ abs_le.mp hy.1.2
    have hvol : volume.real B1 ≤ 4 * |u| := by
      have hm := measureReal_mono (h₂ := (measure_Icc_lt_top (μ := volume)).ne) hB1_sub
      rwa [Real.volume_real_Icc_of_le (by linarith),
        show 2 * |u| - -(2 * |u|) = 4 * |u| by ring] at hm
    have hfinB1 : volume B1 < ⊤ :=
      lt_of_le_of_lt (measure_mono hB1_sub) measure_Icc_lt_top
    have hconst := norm_setIntegral_le_of_norm_le_const (C := (2 / |u|) * (ε * (|u| / 2) ^ (α - 1)))
      hfinB1
      (fun y (hy : y ∈ B1) ↦ by
        simp only [B1, mem_inter_iff, mem_ofPred_eq] at hy
        have hy_δ : y ∈ Icc (-δ₁) δ₁ \ {0} :=
          ⟨abs_le.mp (hy.1.2.trans (by linarith)), abs_pos.mp ((half_pos hu_pos).trans_le hy.1.1)⟩
        have hρ_le : |u| / 2 ≤ |y - u| := by rw [abs_sub_comm]; exact hy.2.le
        rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
        calc |g y| * |y - u|⁻¹
            ≤ (ε * |y| ^ (α - 1)) * (|u| / 2)⁻¹ :=
              mul_le_mul (hbd1 y hy_δ) (inv_anti₀ (half_pos hu_pos) hρ_le)
                (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
          _ ≤ (ε * (|u| / 2) ^ (α - 1)) * (|u| / 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (half_pos hu_pos) hy.1.1 (by linarith)) hε.le)
                (by positivity)
          _ = (2 / |u|) * (ε * (|u| / 2) ^ (α - 1)) := by field_simp [hu_pos.ne'])
    have hcalc : (2 / |u|) * (ε * (|u| / 2) ^ (α - 1)) * (4 * |u|) =
        8 * (1 / 2) ^ (α - 1) * ε * |u| ^ (α - 1) := by
      rw [show |u| / 2 = |u| * (1 / 2) by ring, Real.mul_rpow hu_pos.le (by norm_num)]
      field_simp [hu_pos.ne']; ring
    exact hconst.trans ((mul_le_mul_of_nonneg_left hvol (by positivity)).trans_eq hcalc)
  have hB2_le : |∫ y in B2, g y / (y - u)| ≤ 2 * ε * ∫ y in B2, |y| ^ (α - 2) := by
    have hB2_sub : B2 ⊆ Icc (-δ₁) δ₁ := fun _ hy ↦ abs_le.mp hy.2
    have hfinB2 : volume B2 < ⊤ := lt_of_le_of_lt (measure_mono hB2_sub) measure_Icc_lt_top
    have hint_pow : IntegrableOn (fun y : ℝ ↦ |y| ^ (α - 2)) B2 := by
      refine (integrableOn_const (hs := hfinB2.ne) (C := (2 * |u|) ^ (α - 2))).mono'
        ((continuous_abs.aemeasurable.pow_const (α - 2)).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem hB2_meas] with y hy
      simp only [B2, mem_ofPred_eq] at hy
      have hy_lo : 2 * |u| ≤ |y| := hy.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hy_lo (by linarith [hα1])
    have hmono := norm_integral_le_of_norm_le (hint_pow.const_mul (2 * ε))
      (by filter_upwards [ae_restrict_mem hB2_meas] with y hy
          simp only [B2, mem_ofPred_eq] at hy
          have hy_lo : 2 * |u| < |y| := hy.1
          have hy_hi : |y| ≤ δ₁ := hy.2
          have hy_pos : 0 < |y| := (by positivity : 0 < 2 * |u|).trans hy_lo
          have hy_δ : y ∈ Icc (-δ₁) δ₁ \ {0} := ⟨abs_le.mp hy_hi, abs_pos.mp hy_pos⟩
          have hsub : |y| / 2 ≤ |y - u| := by
            have := abs_sub_abs_le_abs_sub y u; linarith [hy_lo, hu_pos]
          rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
          calc |g y| * |y - u|⁻¹
              ≤ (ε * |y| ^ (α - 1)) * (|y| / 2)⁻¹ :=
                mul_le_mul (hbd1 y hy_δ) (inv_anti₀ (half_pos hy_pos) hsub)
                  (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
            _ = (2 * ε) * (|y| ^ (α - 1) * |y|⁻¹) := by field_simp [hy_pos.ne']
            _ = 2 * ε * |y| ^ (α - 2) := by
                rw [← Real.rpow_neg_one, ← Real.rpow_add hy_pos, show α - 1 + (-1) = α - 2 by ring])
    rw [integral_const_mul] at hmono; exact hmono
  have hA2_le : |∫ y in A2, g y / (y - u)| ≤ (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |g y| := by
    have hmono := norm_integral_le_of_norm_le (f := fun y ↦ g y / (y - u))
      (IntegrableOn.mono_set (hint.norm.mul_const (2 / δ₁)) inter_subset_left)
      (by filter_upwards [ae_restrict_mem hA2_meas] with y hy
          simp only [mem_inter_iff, mem_ofPred_eq] at hy
          have hy_gt : δ₁ < |y| := hy.2
          have hsub : δ₁ / 2 ≤ |y - u| := by
            have := abs_sub_abs_le_abs_sub y u; linarith [hy_gt, hu_δ]
          rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
          calc |g y| * |y - u|⁻¹ ≤ |g y| * (δ₁ / 2)⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hδ₁_pos) hsub) (abs_nonneg _)
            _ = |g y| * (2 / δ₁) := by field_simp [hδ₁_pos.ne'])
    rw [integral_mul_const] at hmono
    simp_rw [Real.norm_eq_abs] at hmono
    have hset_le : ∫ y in A2, |g y| ≤ ∫ y in Ioo (-Real.pi) Real.pi, |g y| :=
      setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall inter_subset_left)
    calc |∫ y in A2, g y / (y - u)|
        ≤ (∫ y in A2, |g y|) * (2 / δ₁) := hmono
      _ ≤ (∫ y in Ioo (-Real.pi) Real.pi, |g y|) * (2 / δ₁) :=
          mul_le_mul_of_nonneg_right hset_le (by positivity)
      _ = (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |g y| := mul_comm _ _
  have h1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hA0_le hB1_le)) hB2_le)) hA2_le)
  linarith [show (4 * (1 / 2) ^ α / α) * ε * |u| ^ (α - 1) +
      8 * (1 / 2) ^ (α - 1) * ε * |u| ^ (α - 1) =
      (4 * (1 / 2) ^ α / α + 8 * (1 / 2) ^ (α - 1)) * ε * |u| ^ (α - 1) by ring]

private lemma hasPeriodicDtN_of_hasCauchyPV_indicator_Ioo {R : ℝ → ℝ}
    (hper : Function.Periodic (deriv R) (2 * Real.pi))
    (hint : IntegrableOn (deriv R) (Ioo (-Real.pi) Real.pi))
    {u Lc : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (hpv : HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ deriv R y / (y - u)) u Lc) :
    HasPeriodicDtN R u (-Real.pi⁻¹ * Lc - periodicHilbertCorrection (deriv R) u) := by
  rw [hasPeriodicDtN_def, hasPeriodicHilbertPV_iff_hasCauchyPV hper hint hu]
  have hL : Real.pi * (-(-Real.pi⁻¹ * Lc - periodicHilbertCorrection (deriv R) u) -
      periodicHilbertCorrection (deriv R) u) = Lc := by
    field_simp [Real.pi_ne_zero]; ring
  rwa [hL]

private lemma exists_bound_periodicHilbertCorrection {g : ℝ → ℝ}
    (hint : IntegrableOn g (Ioo (-Real.pi) Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      |periodicHilbertCorrection g u| ≤ M := by
  have hcont := (contDiffOn_periodicHilbertCorrection hint).continuousOn
  have hsub : Icc (-(Real.pi / 2)) (Real.pi / 2) ⊆ Ioo (-Real.pi) Real.pi := fun _ hx ↦
    ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  obtain ⟨z₀, -, hz₀⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
    (continuous_abs.comp_continuousOn (hcont.mono hsub))
  exact ⟨|periodicHilbertCorrection g z₀|, abs_nonneg _, fun u hu ↦ hz₀ ⟨hu.1.le, hu.2.le⟩⟩

private lemma exists_hasPeriodicDtN_near_zero_of_hasConormalOrder {R : ℝ → ℝ} {α : ℝ}
    (hR : HasConormalOrder R α) (hmeas : AEStronglyMeasurable (deriv R) volume)
    (hper : Function.Periodic (deriv R) (2 * Real.pi))
    (hint : IntegrableOn (deriv R) (Ioo (-Real.pi) Real.pi)) :
    ∃ δ₀ > 0, ∀ u ∈ Ioo (-δ₀) δ₀ \ {0}, ∃ L, HasPeriodicDtN R u L := by
  obtain ⟨δ₁, hδ₁, hδ₁_pi, hcd1, _, hbd2⟩ := exists_conormal_deriv_bounds hR zero_lt_one
  refine ⟨δ₁ / 2, half_pos hδ₁, fun u hu ↦ ?_⟩
  have hu_abs : |u| < δ₁ / 2 := abs_lt.mpr hu.1
  have hu_pi : u ∈ Ioo (-Real.pi) Real.pi := abs_lt.mp (by linarith [Real.pi_pos])
  obtain ⟨Lc, hpv, _⟩ := exists_cauchyPV_bound_of_conormal_deriv hmeas hint zero_lt_one hδ₁_pi
    hcd1 hbd2 hu.2 hu_abs
  exact ⟨_, hasPeriodicDtN_of_hasCauchyPV_indicator_Ioo hper hint hu_pi hpv⟩

/-- For `α ∈ (0, 1)`, any `2π`-periodic function `R` with measurable integrable derivative on
`(-π, π)` and `HasConormalOrder R α` admits a pointwise periodic Dirichlet-to-Neumann value
near `0` satisfying `periodicDtN R u = o(|u| ^ (α - 1))` as `u → 0` (`u ≠ 0`). -/
theorem exists_hasPeriodicDtN_and_isLittleO_of_hasConormalOrder_lt_one {R : ℝ → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hR : HasConormalOrder R α)
    (hmeas : AEStronglyMeasurable (deriv R) volume)
    (hper : Function.Periodic (deriv R) (2 * Real.pi))
    (hint : IntegrableOn (deriv R) (Ioo (-Real.pi) Real.pi)) :
    ∃ δ₀ > 0, (∀ u ∈ Ioo (-δ₀) δ₀ \ {0}, ∃ L, HasPeriodicDtN R u L) ∧
      (periodicDtN R =o[𝓝[≠] 0] fun u ↦ |u| ^ (α - 1)) := by
  refine ⟨_, (exists_hasPeriodicDtN_near_zero_of_hasConormalOrder hR hmeas hper hint).choose_spec.1,
    (exists_hasPeriodicDtN_near_zero_of_hasConormalOrder hR hmeas hper hint).choose_spec.2, ?_⟩
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨M_corr, hM_corr, hcorr⟩ := exists_bound_periodicHilbertCorrection hint
  set K := Real.pi⁻¹ * (max ((2 : ℝ) ^ (2 - α)) ((2 : ℝ) ^ (α - 2)) + 4 * (1 / 2) ^ α / α +
    8 * (1 / 2) ^ (α - 1) + 4 * (2 : ℝ) ^ (α - 1) / (1 - α))
  have hK : 0 < K := mul_pos (inv_pos.mpr Real.pi_pos)
    (by have := hα.1; have := hα.2; positivity)
  set ε := (c / 2) / K
  have hε : 0 < ε := div_pos (half_pos hc) hK
  obtain ⟨δ₁, hδ₁, hδ₁_pi, hcd1, hbd1, hbd2⟩ := exists_conormal_deriv_bounds hR hε
  set C₀ := Real.pi⁻¹ * ((2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) + M_corr
  have hC₀ : 0 ≤ C₀ := by
    have := integral_nonneg (μ := volume.restrict (Ioo (-Real.pi) Real.pi))
      (fun y ↦ abs_nonneg (deriv R y))
    positivity
  set r := min (δ₁ / 2) (((c / 2) / (C₀ + 1)) ^ (1 / (1 - α)))
  have hr : 0 < r := lt_min (half_pos hδ₁) (Real.rpow_pos_of_pos (by positivity) _)
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hr] with u hu
  have hu_abs : |u| < r := abs_lt.mpr hu.1
  have hu_pos : 0 < |u| := abs_pos.mpr hu.2
  have hu_δ : |u| < δ₁ / 2 := hu_abs.trans_le (min_le_left _ _)
  have hu_pi2 : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp (by linarith)
  have hu_pi : u ∈ Ioo (-Real.pi) Real.pi := abs_lt.mp (by linarith [Real.pi_pos])
  obtain ⟨Lc, hpv, hLc⟩ := exists_cauchyPV_bound_of_conormal_deriv hmeas hint hε hδ₁_pi
    hcd1 hbd2 hu.2 hu_δ
  have hann := setIntegral_abs_div_sub_annulus_le hint hα.1 hα.2.le hε hδ₁_pi hbd1 hu.2 hu_δ
  have htail := integral_tail_abs_rpow_le (p := α - 2) (a := 2 * |u|) (b := δ₁)
    (by linarith [hα.2]) (by positivity) (by linarith)
  rw [show α - 2 + 1 = α - 1 by ring, show -(α - 1) = 1 - α by ring] at htail
  have htail_mul : 2 * ε * (2 * (2 * |u|) ^ (α - 1) / (1 - α)) =
      (4 * (2 : ℝ) ^ (α - 1) / (1 - α)) * ε * |u| ^ (α - 1) := by
    rw [Real.mul_rpow (by norm_num) hu_pos.le]; ring
  have hLc_tot : |Lc| ≤ (K * Real.pi) * ε * |u| ^ (α - 1) +
      (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y| := by
    have hKpi : K * Real.pi = max ((2 : ℝ) ^ (2 - α)) ((2 : ℝ) ^ (α - 2)) + 4 * (1 / 2) ^ α / α +
        8 * (1 / 2) ^ (α - 1) + 4 * (2 : ℝ) ^ (α - 1) / (1 - α) := by
      dsimp [K]; rw [mul_comm, mul_inv_cancel_left₀ Real.pi_ne_zero]
    have ht := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * ε)
    rw [htail_mul] at ht
    have hlin : |Lc| ≤ (max ((2 : ℝ) ^ (2 - α)) ((2 : ℝ) ^ (α - 2)) + 4 * (1 / 2) ^ α / α +
        8 * (1 / 2) ^ (α - 1) + 4 * (2 : ℝ) ^ (α - 1) / (1 - α)) * ε * |u| ^ (α - 1) +
        (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y| := by
      linarith [hLc, hann, ht]
    rwa [← hKpi] at hlin
  have hC₀_le : C₀ ≤ (c / 2) * |u| ^ (α - 1) := by
    have h1 : |u| ^ (1 - α) ≤ ((c / 2) / (C₀ + 1)) := by
      have hp := Real.rpow_le_rpow hu_pos.le
        (hu_abs.le.trans (min_le_right _ _)) (by have := hα.2; positivity : 0 ≤ 1 - α)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith [hα.2]),
        Real.rpow_one] at hp
    have h2 : C₀ * |u| ^ (1 - α) ≤ c / 2 := by
      calc C₀ * |u| ^ (1 - α) ≤ (C₀ + 1) * ((c / 2) / (C₀ + 1)) :=
            mul_le_mul (by linarith) h1 (Real.rpow_nonneg hu_pos.le _) (by positivity)
        _ = c / 2 := mul_div_cancel₀ _ (by linarith)
    calc C₀ = (C₀ * |u| ^ (1 - α)) * |u| ^ (α - 1) := by
          rw [mul_assoc, ← Real.rpow_add hu_pos, show 1 - α + (α - 1) = 0 by ring,
            Real.rpow_zero, mul_one]
      _ ≤ (c / 2) * |u| ^ (α - 1) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu_pos.le _)
  rw [(hasPeriodicDtN_of_hasCauchyPV_indicator_Ioo hper hint hu_pi hpv).periodicDtN_eq,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
  have hpi_Lc : Real.pi⁻¹ * |Lc| ≤ (c / 2) * |u| ^ (α - 1) +
      Real.pi⁻¹ * ((2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) := by
    calc Real.pi⁻¹ * |Lc| ≤ Real.pi⁻¹ * ((K * Real.pi) * ε * |u| ^ (α - 1) +
          (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) :=
          mul_le_mul_of_nonneg_left hLc_tot (inv_nonneg.mpr Real.pi_pos.le)
      _ = (K * ε) * |u| ^ (α - 1) +
          Real.pi⁻¹ * ((2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) := by
          field_simp [Real.pi_ne_zero]
      _ = (c / 2) * |u| ^ (α - 1) +
          Real.pi⁻¹ * ((2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) := by
          rw [mul_div_cancel₀ _ hK.ne']
  calc |-Real.pi⁻¹ * Lc - periodicHilbertCorrection (deriv R) u|
      ≤ |-Real.pi⁻¹ * Lc| + |periodicHilbertCorrection (deriv R) u| := abs_sub _ _
    _ ≤ Real.pi⁻¹ * |Lc| + M_corr := by
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos)]
        exact add_le_add_right (hcorr u hu_pi2) _
    _ ≤ (c / 2) * |u| ^ (α - 1) + C₀ := by dsimp [C₀]; linarith
    _ ≤ c * |u| ^ (α - 1) := by linarith

/-- At the critical exponent `α = 1`, any `2π`-periodic function `R` with measurable integrable
derivative on `(-π, π)` and `HasConormalOrder R 1` admits a pointwise periodic
Dirichlet-to-Neumann value near `0` satisfying `periodicDtN R u = o(Real.log |u|)` as `u → 0`
(`u ≠ 0`). -/
theorem exists_hasPeriodicDtN_and_isLittleO_log_of_hasConormalOrder_one {R : ℝ → ℝ}
    (hR : HasConormalOrder R 1)
    (hmeas : AEStronglyMeasurable (deriv R) volume)
    (hper : Function.Periodic (deriv R) (2 * Real.pi))
    (hint : IntegrableOn (deriv R) (Ioo (-Real.pi) Real.pi)) :
    ∃ δ₀ > 0, (∀ u ∈ Ioo (-δ₀) δ₀ \ {0}, ∃ L, HasPeriodicDtN R u L) ∧
      (periodicDtN R =o[𝓝[≠] 0] fun u ↦ Real.log |u|) := by
  refine ⟨_, (exists_hasPeriodicDtN_near_zero_of_hasConormalOrder hR hmeas hper hint).choose_spec.1,
    (exists_hasPeriodicDtN_near_zero_of_hasConormalOrder hR hmeas hper hint).choose_spec.2, ?_⟩
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨M_corr, hM_corr, hcorr⟩ := exists_bound_periodicHilbertCorrection hint
  set K := Real.pi⁻¹ * 16
  have hK : 0 < K := by positivity
  set ε := (c / 2) / K
  have hε : 0 < ε := div_pos (half_pos hc) hK
  obtain ⟨δ₁, hδ₁, hδ₁_pi, hcd1, hbd1, hbd2⟩ := exists_conormal_deriv_bounds hR hε
  set C₀ := Real.pi⁻¹ * ((2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) + M_corr
  set r := min (δ₁ / 2) (min (1 / 4) (Real.exp (-((C₀ + 1) / (c / 2) + 1))))
  have hr : 0 < r := lt_min (half_pos hδ₁) (lt_min (by norm_num) (Real.exp_pos _))
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hr] with u hu
  have hu_abs : |u| < r := abs_lt.mpr hu.1
  have hu_pos : 0 < |u| := abs_pos.mpr hu.2
  have hu_δ : |u| < δ₁ / 2 := hu_abs.trans_le (min_le_left _ _)
  have hu_pi2 : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp (by linarith)
  have hu_pi : u ∈ Ioo (-Real.pi) Real.pi := abs_lt.mp (by linarith [Real.pi_pos])
  have hlog_neg : Real.log |u| < 0 :=
    Real.log_neg hu_pos
      ((hu_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans (by norm_num))
  have hlog_ge : (C₀ + 1) / (c / 2) + 1 ≤ -Real.log |u| := by
    have hlt := Real.log_lt_log hu_pos
      (hu_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.log_exp] at hlt; linarith
  have hone_le_log : 1 ≤ -Real.log |u| := by
    have h0 : 0 ≤ (C₀ + 1) / (c / 2) := by positivity
    linarith
  obtain ⟨Lc, hpv, hLc⟩ := exists_cauchyPV_bound_of_conormal_deriv hmeas hint hε hδ₁_pi
    hcd1 hbd2 hu.2 hu_δ
  have hann := setIntegral_abs_div_sub_annulus_le hint zero_lt_one le_rfl hε hδ₁_pi hbd1 hu.2 hu_δ
  have hinv := integral_annulus_inv_abs_le (a := 2 * |u|) (b := δ₁) (by positivity) (by linarith)
  have hinv_log : Real.log δ₁ - Real.log (2 * |u|) ≤ -Real.log |u| := by
    have h1 : Real.log δ₁ - Real.log (2 * |u|) = Real.log (δ₁ / 2) - Real.log |u| := by
      rw [← Real.log_div hδ₁.ne' (by positivity),
        ← Real.log_div (half_pos hδ₁).ne' hu_pos.ne',
        show δ₁ / (2 * |u|) = (δ₁ / 2) / |u| by ring]
    have h2 : Real.log (δ₁ / 2) ≤ 0 :=
      Real.log_nonpos (half_pos hδ₁).le (by linarith [Real.pi_le_four])
    linarith
  have hLc_tot : |Lc| ≤ (Real.pi * (c / 2)) * (-Real.log |u|) +
      (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y| := by
    have hsimp1 :
        max ((2 : ℝ) ^ (2 - (1 : ℝ))) ((2 : ℝ) ^ ((1 : ℝ) - 2)) * ε * |u| ^ ((1 : ℝ) - 1) =
          2 * ε := by
      rw [sub_self, Real.rpow_zero, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
        show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_one,
        Real.rpow_neg_one, max_eq_left (by norm_num)]
    have hsimp2 : (4 * (1 / 2 : ℝ) ^ (1 : ℝ) / 1 + 8 * (1 / 2 : ℝ) ^ ((1 : ℝ) - 1)) *
        ε * |u| ^ ((1 : ℝ) - 1) = 10 * ε := by
      rw [sub_self, Real.rpow_zero, Real.rpow_one, mul_one]; norm_num
    have hsimp3 : (∫ y in {y : ℝ | 2 * |u| < |y| ∧ |y| ≤ δ₁}, |y| ^ ((1 : ℝ) - 2)) ≤
        2 * (-Real.log |u|) := by
      have heq : (fun y : ℝ ↦ |y| ^ ((1 : ℝ) - 2)) = fun y : ℝ ↦ |y|⁻¹ :=
        funext fun y ↦ by rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      rw [heq]; linarith
    have h16 : 16 * ε = Real.pi * (c / 2) := by
      dsimp [ε, K]; field_simp [Real.pi_ne_zero]
    have h3 : 2 * ε * (∫ y in {y : ℝ | 2 * |u| < |y| ∧ |y| ≤ δ₁}, |y| ^ ((1 : ℝ) - 2)) ≤
        4 * ε * (-Real.log |u|) := by
      calc 2 * ε * (∫ y in {y : ℝ | 2 * |u| < |y| ∧ |y| ≤ δ₁}, |y| ^ ((1 : ℝ) - 2))
          ≤ 2 * ε * (2 * (-Real.log |u|)) :=
            mul_le_mul_of_nonneg_left hsimp3 (by positivity)
        _ = 4 * ε * (-Real.log |u|) := by ring
    have h4 : 12 * ε ≤ 12 * ε * (-Real.log |u|) := by
      nlinarith [show 0 ≤ 12 * ε by positivity]
    have hlin : |Lc| ≤ 12 * ε + 4 * ε * (-Real.log |u|) +
        (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y| := by
      rw [hsimp1] at hLc
      rw [hsimp2] at hann
      calc |Lc|
          ≤ 2 * ε +
              |∫ y in Ioo (-Real.pi) Real.pi ∩ {y : ℝ | |u| / 2 < |u - y|},
                deriv R y / (y - u)| := hLc
        _ ≤ 2 * ε +
              ((10 * ε +
                2 * ε * ∫ y in {y : ℝ | 2 * |u| < |y| ∧ |y| ≤ δ₁}, |y| ^ ((1 : ℝ) - 2)) +
              (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) := by gcongr
        _ ≤ 2 * ε + ((10 * ε + 4 * ε * (-Real.log |u|)) +
              (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) := by gcongr
        _ = 12 * ε + 4 * ε * (-Real.log |u|) +
              (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y| := by ring
    have h16_log : 12 * ε * (-Real.log |u|) + 4 * ε * (-Real.log |u|) =
        (Real.pi * (c / 2)) * (-Real.log |u|) := by
      rw [← h16]; ring
    linarith [hlin, h4, h16_log]
  have hC₀_le : C₀ ≤ (c / 2) * (-Real.log |u|) := by
    have h1 : (C₀ + 1) ≤ (c / 2) * (-Real.log |u|) :=
      (div_le_iff₀' (half_pos hc)).mp (by linarith)
    linarith
  rw [(hasPeriodicDtN_of_hasCauchyPV_indicator_Ioo hper hint hu_pi hpv).periodicDtN_eq,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hlog_neg]
  have hpi_Lc : Real.pi⁻¹ * |Lc| ≤ (c / 2) * (-Real.log |u|) +
      Real.pi⁻¹ * ((2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) := by
    calc Real.pi⁻¹ * |Lc| ≤ Real.pi⁻¹ * ((Real.pi * (c / 2)) * (-Real.log |u|) +
          (2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) :=
          mul_le_mul_of_nonneg_left hLc_tot (inv_nonneg.mpr Real.pi_pos.le)
      _ = (c / 2) * (-Real.log |u|) +
          Real.pi⁻¹ * ((2 / δ₁) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) := by
          field_simp [Real.pi_ne_zero]
  calc |-Real.pi⁻¹ * Lc - periodicHilbertCorrection (deriv R) u|
      ≤ Real.pi⁻¹ * |Lc| + M_corr := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos)]
        exact add_le_add_right (hcorr u hu_pi2) _
    _ ≤ (c / 2) * (-Real.log |u|) + C₀ := by dsimp [C₀]; linarith
    _ ≤ c * (-Real.log |u|) := by linarith

end ConormalSubcritical

end PaperLib.MeasureTheory
