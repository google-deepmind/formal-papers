module

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.PeriodicDtN

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Supercritical Conormal Remainder Asymptotics for $K_\infty$

Small-$u$ symmetric second-difference asymptotics for the pointwise periodic Dirichlet-to-Neumann
operator $K_\infty R = -\mathcal{H}(R')$ acting on $2\pi$-periodic $C^2$-conormal remainders
`HasConormalOrder R α` in the supercritical regime $\alpha \in (1, 3)$, together with concrete
model remainder and Fourier mode witnesses.

## Main declarations

* `PaperLib.MeasureTheory.exists_hasPeriodicDtN_and_symm_isLittleO_of_hasConormalOrder_Ioo`,
  `PaperLib.MeasureTheory.isLittleO_sub_zero_of_even_hasConormalOrder_Ioo`:
  symmetric second-difference bound
  $\tfrac{1}{2}(K_\infty R(u) + K_\infty R(-u)) - K_\infty R(0) = o(|u|^{\alpha - 1})$ and
  even-function specialization $K_\infty R(u) - K_\infty R(0) = o(|u|^{\alpha - 1})$ for
  $\alpha \in (1, 3)$.
* `PaperLib.MeasureTheory.hasConormalOrder_periodicSymmExt_abs_rpow_of_lt`,
  `PaperLib.MeasureTheory.periodicDtN_cos_one_eq_cos`: concrete model remainder and Fourier mode
  witnesses.

## References

* Spencer Locke, Dmitry E. Pelinovsky, *Peaked Stokes waves as solutions of Babenko's equation*,
  arXiv:2410.20452 (2024) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace PaperLib.MeasureTheory

section ConormalAsymptotics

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

private lemma exists_symm_second_diff_bound {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ (Ioo (-Real.pi) Real.pi)) {r : ℝ} (hr0 : 0 < r)
    (hr_pi : r < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioo (-r) r, |(1 / 2) * (φ u + φ (-u)) - φ 0| ≤ C * |u| ^ 2 := by
  have hsub : Icc (-r) r ⊆ Ioo (-Real.pi) Real.pi := fun _ hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hd, _, hcd1⟩ := contDiffOn_two_deriv_props isOpen_Ioo
    (hφ.of_le (WithTop.coe_le_coe.mpr le_top))
  have hd2 : ContDiffOn ℝ ((0 : ℕ) + 1) (deriv φ) (Ioo (-Real.pi) Real.pi) := by simpa using hcd1
  obtain ⟨_, hcd0⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mp hd2
  have h0_icc : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
  obtain ⟨z₀, -, hz₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_icc⟩
    (continuous_abs.comp_continuousOn (hcd0.2.continuousOn.mono hsub))
  set M := |deriv (deriv φ) z₀|
  have hM0 : 0 ≤ M := abs_nonneg _
  refine ⟨M, hM0, fun u hu ↦ ?_⟩
  have hu_icc : u ∈ Icc (-r) r := ⟨hu.1.le, hu.2.le⟩
  have hneg_u_icc : -u ∈ Icc (-r) r := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hd_lip : ∀ t ∈ Icc (-r) r, |deriv φ t - deriv φ 0| ≤ M * |t| := fun t ht ↦ by
    have hmv := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ ((hcd1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub hx))).hasDerivAt.hasDerivWithinAt)
      (fun x hx ↦ by simpa [M] using hz₀ hx) h0_icc ht
    simpa [Real.norm_eq_abs] using hmv
  have hquad : ∀ v ∈ Icc (-r) r, |φ v - φ 0 - v * deriv φ 0| ≤ M * |v| ^ 2 := fun v hv ↦ by
    set ψ : ℝ → ℝ := fun t ↦ φ t - φ 0 - t * deriv φ 0
    have hψ_deriv : ∀ t ∈ Icc (-r) r, HasDerivWithinAt ψ (deriv φ t - deriv φ 0) (Icc (-r) r) t :=
      fun t ht ↦ by
        have hd_t : HasDerivAt φ (deriv φ t) t :=
          (hd.differentiableAt (isOpen_Ioo.mem_nhds (hsub ht))).hasDerivAt
        have hd_sub : HasDerivAt (fun s : ℝ ↦ φ s - φ 0) (deriv φ t) t := hd_t.sub_const (φ 0)
        have hd_lin : HasDerivAt (fun s : ℝ ↦ s * deriv φ 0) (1 * deriv φ 0) t :=
          (hasDerivAt_id t).mul_const (deriv φ 0)
        have hfun : ψ = fun s : ℝ ↦ (φ s - φ 0) - s * deriv φ 0 := by funext s; dsimp [ψ]
        rw [hfun, show deriv φ t - deriv φ 0 = deriv φ t - 1 * deriv φ 0 by ring]
        exact (hd_sub.sub hd_lin).hasDerivWithinAt
    have hsub_v : uIcc 0 v ⊆ Icc (-r) r := uIcc_subset_Icc h0_icc hv
    have hmv := (convex_uIcc 0 v).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hψ_deriv t (hsub_v ht)).mono hsub_v)
      (fun t ht ↦ by
        have ht_le : |t| ≤ |v| := by
          rcases le_total 0 v with hv0 | hv0
          · rw [uIcc_of_le hv0] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg hv0]; exact ht.2
          · rw [uIcc_of_ge hv0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos hv0]; linarith [ht.1]
        rw [Real.norm_eq_abs]
        exact (hd_lip t (hsub_v ht)).trans (mul_le_mul_of_nonneg_left ht_le hM0))
      left_mem_uIcc right_mem_uIcc
    simpa [ψ, Real.norm_eq_abs, sq, mul_assoc] using hmv
  have h1 := hquad u hu_icc
  have h2 := hquad (-u) hneg_u_icc
  rw [abs_neg] at h2
  have hid : (1 / 2) * (φ u + φ (-u)) - φ 0 =
      (1 / 2) * ((φ u - φ 0 - u * deriv φ 0) + (φ (-u) - φ 0 - (-u) * deriv φ 0)) := by ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2) * |(φ u - φ 0 - u * deriv φ 0) + (φ (-u) - φ 0 - (-u) * deriv φ 0)|
      ≤ (1 / 2) * (|φ u - φ 0 - u * deriv φ 0| + |φ (-u) - φ 0 - (-u) * deriv φ 0|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ (1 / 2) * (M * |u| ^ 2 + M * |u| ^ 2) := by linarith
    _ = M * |u| ^ 2 := by ring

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

private lemma exists_cauchyPV_inner_disk_bound {g : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable g volume) (hint : IntegrableOn g (Ioo (-Real.pi) Real.pi))
    {α ε δ₁ u : ℝ} (hα1 : 1 < α) (hε : 0 < ε) (hδ₁_pi : δ₁ < Real.pi / 2)
    (hcd1 : ContDiffOn ℝ 1 g (Ioo (-δ₁) δ₁ \ {0}))
    (hbd1 : ∀ y ∈ Icc (-δ₁) δ₁ \ {0}, |g y| ≤ ε * |y| ^ (α - 1))
    (hbd2 : ∀ y ∈ Ioo (-δ₁) δ₁ \ {0}, |deriv g y| ≤ ε * |y| ^ (α - 2))
    (hu0 : u ≠ 0) (hu_δ : |u| < δ₁ / 2) :
    ∃ Lin : ℝ,
      HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦
        ({y : ℝ | |y| ≤ 2 * |u|}.indicator g) y / (y - u)) u Lin ∧
      |Lin| ≤
        (max ((2 : ℝ) ^ (2 - α)) ((2 : ℝ) ^ (α - 2)) + 4 * (2 : ℝ) ^ α / α) *
          ε * |u| ^ (α - 1) := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu0
  have hu_pi : u ∈ Ioo (-Real.pi) Real.pi := abs_lt.mp (by linarith [Real.pi_pos])
  set D := {y : ℝ | |y| ≤ 2 * |u|}
  have hD_meas : MeasurableSet D := (isClosed_le continuous_abs continuous_const).measurableSet
  set ρ := |u| / 2
  have hρ0 : 0 < ρ := half_pos hu_pos
  have hρ_pi : ρ < Real.pi - |u| := by dsimp [ρ]; linarith [Real.pi_pos]
  have hsub_D : Icc (u - ρ) (u + ρ) ⊆ Ioo (-(2 * |u|)) (2 * |u|) := fun y hy ↦ by
    have h1 := abs_sub_abs_le_abs_sub y u
    have h2 : |u - y| ≤ ρ := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [abs_sub_comm] at h1; dsimp [ρ] at h2; exact abs_lt.mp (by linarith)
  have hsub_U : Icc (u - ρ) (u + ρ) ⊆ Ioo (-δ₁) δ₁ \ {0} := fun y hy ↦ by
    have hy_D := abs_lt.mpr (hsub_D hy)
    have hy0 : y ≠ 0 := fun h0 ↦ by
      subst h0; dsimp [ρ] at hy
      rcases lt_or_gt_of_ne hu0 with hlt | hgt
      · rw [abs_of_neg hlt] at hy; linarith [hy.2]
      · rw [abs_of_pos hgt] at hy; linarith [hy.1]
    exact ⟨abs_lt.mp (hy_D.trans (by linarith)), hy0⟩
  have hlow_y : ∀ y ∈ Icc (u - ρ) (u + ρ), |u| / 2 ≤ |y| := fun y hy ↦ by
    have h1 := abs_sub_abs_le_abs_sub u y
    have h2 : |u - y| ≤ ρ := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    dsimp [ρ] at h2; linarith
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
    · refine (Real.rpow_le_rpow (abs_nonneg y) (abs_lt.mpr (hsub_D hy)).le (by linarith)).trans ?_
      rw [Real.mul_rpow (by norm_num) hu_pos.le]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu_pos.le _)
  obtain ⟨Lin, hpv, hLin⟩ := hasCauchyPV_indicator_Ioo_div_sub_of_hasDerivWithin
    (hmeas.indicator hD_meas) (hint.indicator hD_meas) hu_pi hρ0 hρ_pi
    (fun y hy ↦ by
      have hev : D.indicator g =ᶠ[𝓝 y] g :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds (hsub_D hy)) fun z hz ↦
          indicator_of_mem (abs_lt.mpr hz).le g
      exact ((hcd1.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioo_sdiff_zero δ₁).mem_nhds (hsub_U hy))).hasDerivAt.congr_of_eventuallyEq hev)
    hM_y
  set D0 := {y : ℝ | (0 : ℝ) < |y| ∧ |y| ≤ 2 * |u|}
  have hD0_meas : MeasurableSet D0 := measurableSet_annulus_abs 0 (2 * |u|)
  have hint_pow : IntegrableOn (fun y : ℝ ↦ |y| ^ (α - 1)) D0 :=
    integrableOn_abs_rpow_annulus (by linarith) le_rfl (by positivity)
  have htail_le : |∫ y in Ioo (-Real.pi) Real.pi ∩ {y : ℝ | ρ < |u - y|},
      D.indicator g y / (y - u)| ≤ (4 * (2 : ℝ) ^ α / α) * ε * |u| ^ (α - 1) := by
    have hdom : ∀ᵐ y ∂volume.restrict (Ioo (-Real.pi) Real.pi ∩ {y : ℝ | ρ < |u - y|}),
        ‖D.indicator g y / (y - u)‖ ≤ D0.indicator (fun z ↦ (2 / |u|) * ε * |z| ^ (α - 1)) y := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.inter (measurableSet_gt_abs_sub u ρ)),
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
        with y hy hy0
      by_cases hyD : y ∈ D
      · have hyD0 : y ∈ D0 := ⟨abs_pos.mpr hy0, hyD⟩
        have hy_δ : y ∈ Icc (-δ₁) δ₁ \ {0} :=
          ⟨abs_le.mp (hyD.trans (by linarith)), hy0⟩
        have hρ_lt : ρ < |y - u| := by rw [abs_sub_comm]; exact hy.2
        rw [indicator_of_mem hyD0, Real.norm_eq_abs, abs_div, div_eq_mul_inv, indicator_of_mem hyD]
        calc |g y| * |y - u|⁻¹
            ≤ (ε * |y| ^ (α - 1)) * ρ⁻¹ :=
              mul_le_mul (hbd1 y hy_δ) (inv_anti₀ hρ0 hρ_lt.le)
                (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
          _ = (2 / |u|) * ε * |y| ^ (α - 1) := by dsimp [ρ]; field_simp [hu_pos.ne']
      · rw [indicator_of_notMem hyD, zero_div, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) _
    have hmono := norm_integral_le_of_norm_le
      ((integrable_indicator_iff hD0_meas).mpr
        (hint_pow.const_mul ((2 / |u|) * ε))).integrableOn hdom
    rw [Real.norm_eq_abs, setIntegral_indicator hD0_meas, integral_const_mul] at hmono
    have hsub_int : ∫ y in (Ioo (-Real.pi) Real.pi ∩ {y : ℝ | ρ < |u - y|}) ∩ D0,
        |y| ^ (α - 1) ≤ ∫ y in D0, |y| ^ (α - 1) :=
      setIntegral_mono_set hint_pow (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall inter_subset_right)
    have hpow := integral_Ioc_abs_rpow_le (p := α - 1) (a := 0) (b := 2 * |u|)
      (by linarith) le_rfl (by positivity)
    rw [show α - 1 + 1 = α by ring] at hpow
    have hcalc : (2 / |u|) * ε * (2 * (2 * |u|) ^ α / α) =
        (4 * (2 : ℝ) ^ α / α) * ε * |u| ^ (α - 1) := by
      rw [Real.mul_rpow (by norm_num) hu_pos.le,
        show (2 / |u|) * ε * (2 * ((2 : ℝ) ^ α * |u| ^ α) / α) =
          (4 * (2 : ℝ) ^ α / α) * ε * (|u| ^ α * |u|⁻¹) by ring,
        ← Real.rpow_neg_one, ← Real.rpow_add hu_pos, show α + (-1) = α - 1 by ring]
    calc |∫ y in Ioo (-Real.pi) Real.pi ∩ {y : ℝ | ρ < |u - y|}, D.indicator g y / (y - u)|
        ≤ (2 / |u|) * ε * ∫ y in (Ioo (-Real.pi) Real.pi ∩ {y : ℝ | ρ < |u - y|}) ∩ D0,
            |y| ^ (α - 1) := hmono
      _ ≤ (2 / |u|) * ε * ∫ y in D0, |y| ^ (α - 1) :=
          mul_le_mul_of_nonneg_left hsub_int (by positivity)
      _ ≤ (2 / |u|) * ε * (2 * (2 * |u|) ^ α / α) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (4 * (2 : ℝ) ^ α / α) * ε * |u| ^ (α - 1) := hcalc
  have hpow_eq : 2 * ρ * (ε * (C₂ * |u| ^ (α - 2))) = C₂ * ε * |u| ^ (α - 1) := by
    dsimp [ρ]
    rw [show 2 * (|u| / 2) * (ε * (C₂ * |u| ^ (α - 2))) =
        C₂ * ε * (|u| ^ (1 : ℝ) * |u| ^ (α - 2)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hu_pos, show (1 : ℝ) + (α - 2) = α - 1 by ring]
  refine ⟨Lin, hpv, ?_⟩
  dsimp [C₂] at hpow_eq
  linarith [show (max ((2 : ℝ) ^ (2 - α)) ((2 : ℝ) ^ (α - 2)) + 4 * (2 : ℝ) ^ α / α) * ε *
    |u| ^ (α - 1) = max ((2 : ℝ) ^ (2 - α)) ((2 : ℝ) ^ (α - 2)) * ε * |u| ^ (α - 1) +
      (4 * (2 : ℝ) ^ α / α) * ε * |u| ^ (α - 1) by ring]

private lemma exists_cauchyPV_outer_diff_bound {g : ℝ → ℝ}
    (hint : IntegrableOn g (Ioo (-Real.pi) Real.pi))
    {α ε δ₁ u : ℝ} (hα3 : α < 3) (hε : 0 < ε) (hδ₁_pi : δ₁ < Real.pi / 2)
    (hbd1 : ∀ y ∈ Icc (-δ₁) δ₁ \ {0}, |g y| ≤ ε * |y| ^ (α - 1))
    (hu0 : u ≠ 0) (hu_δ : |u| < δ₁ / 2) :
    let E := Ioo (-Real.pi) Real.pi \ {y : ℝ | |y| ≤ 2 * |u|}
    HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ (E.indicator g) y / (y - u)) u
      (∫ y in E, g y / (y - u)) ∧
    HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ (E.indicator g) y / (y - (-u))) (-u)
      (∫ y in E, g y / (y - (-u))) ∧
    |(1 / 2) * ((∫ y in E, g y / (y - u)) + (∫ y in E, g y / (y - (-u)))) -
      (∫ y in E, g y / y)| ≤
      (8 * (2 : ℝ) ^ (α - 3) / (3 * (3 - α))) * ε * |u| ^ (α - 1) +
        (4 / (3 * δ₁ ^ 3)) * (∫ y in Ioo (-Real.pi) Real.pi, |g y|) * |u| ^ 2 := by
  intro E
  have hu_pos : 0 < |u| := abs_pos.mpr hu0
  have hδ₁_pos : 0 < δ₁ := by linarith
  have hE_meas : MeasurableSet E :=
    measurableSet_Ioo.diff (isClosed_le continuous_abs continuous_const).measurableSet
  have hint_shift : ∀ v : ℝ, |v| = |u| → IntegrableOn (fun y : ℝ ↦ g y / (y - v)) E := by
    intro v hv
    refine IntegrableOn.mono_set (hint.norm.mul_const |u|⁻¹) Set.sdiff_subset |>.mono'
      (((hint.aestronglyMeasurable.mono_set Set.sdiff_subset).mul
        ((continuous_id.sub continuous_const).aemeasurable.inv.aestronglyMeasurable.restrict)).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) ?_
    filter_upwards [ae_restrict_mem hE_meas] with y hy
    have hy2 : 2 * |u| < |y| := not_le.mp hy.2
    have hsub : |u| ≤ |y - v| := by
      have := abs_sub_abs_le_abs_sub y v; rw [hv] at this; linarith [hy2, hu_pos]
    rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hu_pos hsub) (abs_nonneg _)
  have hint_0 : IntegrableOn (fun y : ℝ ↦ g y / y) E := by
    refine IntegrableOn.mono_set (hint.norm.mul_const |u|⁻¹) Set.sdiff_subset |>.mono'
      (((hint.aestronglyMeasurable.mono_set Set.sdiff_subset).mul
        (continuous_id.aemeasurable.inv.aestronglyMeasurable.restrict)).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) ?_
    filter_upwards [ae_restrict_mem hE_meas] with y hy
    have hy2 : 2 * |u| < |y| := not_le.mp hy.2
    rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hu_pos (by linarith)) (abs_nonneg _)
  have hpv_shift : ∀ v : ℝ, |v| = |u| →
      HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ (E.indicator g) y / (y - v)) v
        (∫ y in E, g y / (y - v)) := by
    intro v hv
    have heq_int : ∫ y in E, g y / (y - v) =
        ∫ y : ℝ, (Ioo (-Real.pi) Real.pi).indicator (fun z ↦ (E.indicator g) z / (z - v)) y := by
      rw [← integral_indicator hE_meas]
      congr 1; funext y
      by_cases hyE : y ∈ E
      · rw [indicator_of_mem hyE, indicator_of_mem hyE.1, indicator_of_mem hyE]
      · rw [indicator_of_notMem hyE]
        by_cases hyI : y ∈ Ioo (-Real.pi) Real.pi <;> simp [hyI, hyE]
    rw [heq_int]
    refine HasCauchyPV.of_integrable ?_ v
    have heq_f : ((Ioo (-Real.pi) Real.pi).indicator fun z ↦ (E.indicator g) z / (z - v)) =
        E.indicator (fun z ↦ g z / (z - v)) := by
      funext y; by_cases hyE : y ∈ E
      · rw [indicator_of_mem hyE, indicator_of_mem hyE.1, indicator_of_mem hyE]
      · rw [indicator_of_notMem hyE]
        by_cases hyI : y ∈ Ioo (-Real.pi) Real.pi <;> simp [hyI, hyE]
    rw [heq_f]
    exact (integrable_indicator_iff hE_meas).mpr (hint_shift v hv)
  refine ⟨hpv_shift u rfl, hpv_shift (-u) (abs_neg u), ?_⟩
  have hu_int := hint_shift u rfl
  have hneg_int := hint_shift (-u) (abs_neg u)
  have hcomb_int : ∫ y in E, (1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y =
      (1 / 2) * ((∫ y in E, g y / (y - u)) + (∫ y in E, g y / (y - (-u)))) -
        (∫ y in E, g y / y) := by
    have h1 := integral_sub ((hu_int.add hneg_int).const_mul (1 / 2)) hint_0
    simp only [Pi.add_apply, integral_const_mul, integral_add hu_int hneg_int] at h1
    exact h1
  rw [← hcomb_int]
  set Emid := {y : ℝ | 2 * |u| < |y| ∧ |y| ≤ δ₁}
  set Efar := Ioo (-Real.pi) Real.pi ∩ {y : ℝ | δ₁ < |y|}
  have hEmid_meas : MeasurableSet Emid := measurableSet_annulus_abs (2 * |u|) δ₁
  have hEfar_meas : MeasurableSet Efar :=
    measurableSet_Ioo.inter (isOpen_lt continuous_const continuous_abs).measurableSet
  have hE_split : E = Emid ∪ Efar := by
    ext y; simp only [E, Emid, Efar, Set.mem_sdiff, mem_ofPred_eq, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨hyI, hy2⟩
      have hy2' : 2 * |u| < |y| := not_le.mp hy2
      by_cases hle : |y| ≤ δ₁
      · exact Or.inl ⟨hy2', hle⟩
      · exact Or.inr ⟨hyI, not_le.mp hle⟩
    · rintro (⟨hy2, hle⟩ | ⟨hyI, hgt⟩)
      · exact ⟨abs_lt.mp (hle.trans_lt (by linarith [Real.pi_pos])), not_le.mpr hy2⟩
      · exact ⟨hyI, not_le.mpr (by linarith)⟩
  have hE_disj : Disjoint Emid Efar := disjoint_left.2 fun _ h1 h2 ↦ by
    simp only [Emid, Efar, mem_ofPred_eq, mem_inter_iff] at h1 h2; linarith [h1.2, h2.2]
  have hint_diff : IntegrableOn (fun y ↦ (1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y)
      (Emid ∪ Efar) := by
    rw [← hE_split]; exact ((hu_int.add hneg_int).const_mul (1 / 2)).sub hint_0
  rw [hE_split, setIntegral_union hE_disj hEfar_meas
    (hint_diff.mono_set subset_union_left) (hint_diff.mono_set subset_union_right)]
  have hpt : ∀ y : ℝ, 2 * |u| < |y| →
      |(1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y| ≤
        (4 / 3) * |u| ^ 2 * (|g y| * |y| ^ (-3 : ℝ)) := by
    intro y hy2
    have hy0 : y ≠ 0 := abs_pos.mp ((by positivity : 0 < 2 * |u|).trans hy2)
    have hyu1 : y - u ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; linarith
    have hyu2 : y + u ≠ 0 := fun h ↦ by
      have : y = -u := eq_neg_of_add_eq_zero_left h; subst this; rw [abs_neg] at hy2; linarith
    have hquad : (3 / 4) * |y| ^ 2 ≤ y ^ 2 - u ^ 2 := by
      have hsq : (2 * |u|) ^ 2 ≤ |y| ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (by positivity), abs_abs]; exact hy2.le)
      rw [mul_pow, sq_abs, sq_abs] at hsq
      have hy_sq : |y| ^ 2 = y ^ 2 := sq_abs y
      linarith
    have hy2u2_pos : 0 < y ^ 2 - u ^ 2 := by
      have : 0 < (3 / 4 : ℝ) * |y| ^ 2 := by positivity
      linarith
    have hid : (1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y =
        g y * (u ^ 2 / (y * (y ^ 2 - u ^ 2))) := by
      rw [sub_neg_eq_add]; field_simp [hy0, hyu1, hyu2, hy2u2_pos.ne']; ring
    rw [hid, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos hy2u2_pos]
    have hden : (3 / 4) * |y| ^ (3 : ℝ) ≤ |y| * (y ^ 2 - u ^ 2) := by
      calc (3 / 4) * |y| ^ (3 : ℝ) = |y| * ((3 / 4) * |y| ^ 2) := by
            rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add (abs_pos.mpr hy0),
              Real.rpow_one, Real.rpow_two]; ring
        _ ≤ |y| * (y ^ 2 - u ^ 2) := mul_le_mul_of_nonneg_left hquad (abs_nonneg y)
    have hdiv : u ^ 2 / (|y| * (y ^ 2 - u ^ 2)) ≤ (4 / 3) * |u| ^ 2 * |y| ^ (-3 : ℝ) := by
      have hnum : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      calc u ^ 2 / (|y| * (y ^ 2 - u ^ 2))
          = |u| ^ 2 / (|y| * (y ^ 2 - u ^ 2)) := by rw [hnum]
        _ ≤ |u| ^ 2 / ((3 / 4) * |y| ^ (3 : ℝ)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
        _ = (4 / 3) * |u| ^ 2 * (|y| ^ (3 : ℝ))⁻¹ := by ring
        _ = (4 / 3) * |u| ^ 2 * |y| ^ (-3 : ℝ) := by
            rw [← Real.rpow_neg (abs_nonneg y)]
    calc |g y| * (u ^ 2 / (|y| * (y ^ 2 - u ^ 2)))
        ≤ |g y| * ((4 / 3) * |u| ^ 2 * |y| ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
      _ = (4 / 3) * |u| ^ 2 * (|g y| * |y| ^ (-3 : ℝ)) := by ring
  have hEmid_le : |∫ y in Emid, (1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y| ≤
      (8 * (2 : ℝ) ^ (α - 3) / (3 * (3 - α))) * ε * |u| ^ (α - 1) := by
    have hint_pow : IntegrableOn (fun y : ℝ ↦ |y| ^ (α - 4)) Emid := by
      have hsub : Emid ⊆ Icc (-δ₁) (-2 * |u|) ∪ Icc (2 * |u|) δ₁ := by
        intro y hy
        simp only [Emid, mem_ofPred_eq] at hy
        rcases lt_or_ge y 0 with hy0 | hy0
        · rw [abs_of_neg hy0] at hy
          exact Or.inl ⟨by linarith [hy.2], by linarith [hy.1]⟩
        · rw [abs_of_nonneg hy0] at hy
          exact Or.inr ⟨hy.1.le, hy.2⟩
      refine (IntegrableOn.union ?_ ?_).mono_set hsub
      · exact ((ContinuousOn.rpow_const (continuous_abs.continuousOn)
          fun y (hy : y ∈ Icc (-δ₁) (-2 * |u|)) ↦
            Or.inl (abs_pos.mpr (by linarith [hy.2, hu_pos])).ne').integrableOn_Icc)
      · exact ((ContinuousOn.rpow_const (continuous_abs.continuousOn)
          fun y (hy : y ∈ Icc (2 * |u|) δ₁) ↦
            Or.inl (abs_pos.mpr (by linarith [hy.1, hu_pos])).ne').integrableOn_Icc)
    have hmono := norm_integral_le_of_norm_le (hint_pow.const_mul ((4 / 3) * ε * |u| ^ 2))
      (by filter_upwards [ae_restrict_mem hEmid_meas] with y hy
          simp only [Emid, mem_ofPred_eq] at hy
          have hy_lo : 2 * |u| < |y| := hy.1
          have hy_hi : |y| ≤ δ₁ := hy.2
          have hy_pos : 0 < |y| := (by positivity : 0 < 2 * |u|).trans hy_lo
          have hy_δ : y ∈ Icc (-δ₁) δ₁ \ {0} := ⟨abs_le.mp hy_hi, abs_pos.mp hy_pos⟩
          rw [Real.norm_eq_abs]
          calc |(1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y|
              ≤ (4 / 3) * |u| ^ 2 * (|g y| * |y| ^ (-3 : ℝ)) := hpt y hy_lo
            _ ≤ (4 / 3) * |u| ^ 2 * ((ε * |y| ^ (α - 1)) * |y| ^ (-3 : ℝ)) := by
                gcongr; exact hbd1 y hy_δ
            _ = (4 / 3) * ε * |u| ^ 2 * |y| ^ (α - 4) := by
                rw [mul_assoc ε, ← Real.rpow_add hy_pos, show α - 1 + -3 = α - 4 by ring]; ring)
    have htail := integral_tail_abs_rpow_le (p := α - 4) (a := 2 * |u|) (b := δ₁)
      (by linarith) (by positivity) (by linarith)
    rw [show α - 4 + 1 = α - 3 by ring, show -(α - 3) = 3 - α by ring] at htail
    rw [Real.norm_eq_abs, integral_const_mul] at hmono
    have hcalc : (4 / 3) * ε * |u| ^ 2 * (2 * (2 * |u|) ^ (α - 3) / (3 - α)) =
        (8 * (2 : ℝ) ^ (α - 3) / (3 * (3 - α))) * ε * |u| ^ (α - 1) := by
      rw [Real.mul_rpow (by norm_num) hu_pos.le,
        show (4 / 3) * ε * |u| ^ 2 * (2 * ((2 : ℝ) ^ (α - 3) * |u| ^ (α - 3)) / (3 - α)) =
          (8 * (2 : ℝ) ^ (α - 3) / (3 * (3 - α))) * ε * (|u| ^ (2 : ℝ) * |u| ^ (α - 3)) by
          rw [Real.rpow_two]; field_simp [show 3 - α ≠ 0 by linarith]; ring,
        ← Real.rpow_add hu_pos, show (2 : ℝ) + (α - 3) = α - 1 by ring]
    calc |∫ y in Emid, (1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y|
        ≤ (4 / 3) * ε * |u| ^ 2 * ∫ y in Emid, |y| ^ (α - 4) := hmono
      _ ≤ (4 / 3) * ε * |u| ^ 2 * (2 * (2 * |u|) ^ (α - 3) / (3 - α)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (8 * (2 : ℝ) ^ (α - 3) / (3 * (3 - α))) * ε * |u| ^ (α - 1) := hcalc
  have hEfar_le : |∫ y in Efar, (1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y| ≤
      (4 / (3 * δ₁ ^ 3)) * (∫ y in Ioo (-Real.pi) Real.pi, |g y|) * |u| ^ 2 := by
    have hmono := norm_integral_le_of_norm_le
      (f := fun y ↦ (1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y)
      (IntegrableOn.mono_set (hint.norm.mul_const ((4 / (3 * δ₁ ^ 3)) * |u| ^ 2)) inter_subset_left)
      (by filter_upwards [ae_restrict_mem hEfar_meas] with y hy
          simp only [mem_inter_iff, mem_ofPred_eq] at hy
          have hy_gt : δ₁ < |y| := hy.2
          have hpow : |y| ^ (-3 : ℝ) ≤ δ₁ ^ (-3 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hδ₁_pos hy_gt.le (by norm_num)
          rw [Real.norm_eq_abs]
          calc |(1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y|
              ≤ (4 / 3) * |u| ^ 2 * (|g y| * |y| ^ (-3 : ℝ)) := hpt y (by linarith [hy_gt])
            _ ≤ (4 / 3) * |u| ^ 2 * (|g y| * δ₁ ^ (-3 : ℝ)) := by gcongr
            _ = |g y| * ((4 / (3 * δ₁ ^ 3)) * |u| ^ 2) := by
                rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ₁_pos.le,
                  Real.rpow_natCast]; ring)
    rw [integral_mul_const] at hmono
    simp_rw [Real.norm_eq_abs] at hmono
    have hset_le : ∫ y in Efar, |g y| ≤ ∫ y in Ioo (-Real.pi) Real.pi, |g y| :=
      setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall inter_subset_left)
    calc |∫ y in Efar, (1 / 2) * (g y / (y - u) + g y / (y - (-u))) - g y / y|
        ≤ (∫ y in Efar, |g y|) * ((4 / (3 * δ₁ ^ 3)) * |u| ^ 2) := hmono
      _ ≤ (∫ y in Ioo (-Real.pi) Real.pi, |g y|) * ((4 / (3 * δ₁ ^ 3)) * |u| ^ 2) :=
          mul_le_mul_of_nonneg_right hset_le (by positivity)
      _ = (4 / (3 * δ₁ ^ 3)) * (∫ y in Ioo (-Real.pi) Real.pi, |g y|) * |u| ^ 2 := by ring
  exact (abs_add_le _ _).trans (add_le_add hEmid_le hEfar_le)

/-- For `α ∈ (1, 3)`, any `2π`-periodic function `R` with measurable integrable derivative on
`(-π, π)` and `HasConormalOrder R α` admits a pointwise periodic Dirichlet-to-Neumann value at
`0` and on a punctured neighborhood of `0`, and its symmetric second difference satisfies
`(1 / 2) * (periodicDtN R u + periodicDtN R (-u)) - periodicDtN R 0 = o(|u| ^ (α - 1))` as
`u → 0` (`u ≠ 0`). -/
theorem exists_hasPeriodicDtN_and_symm_isLittleO_of_hasConormalOrder_Ioo {R : ℝ → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (1 : ℝ) 3) (hR : HasConormalOrder R α)
    (hmeas : AEStronglyMeasurable (deriv R) volume)
    (hper : Function.Periodic (deriv R) (2 * Real.pi))
    (hint : IntegrableOn (deriv R) (Ioo (-Real.pi) Real.pi)) :
    (∃ L₀, HasPeriodicDtN R 0 L₀) ∧
    (∃ δ₀ > 0, ∀ u ∈ Ioo (-δ₀) δ₀ \ {0}, ∃ L, HasPeriodicDtN R u L) ∧
    ((fun u ↦ (1 / 2) * (periodicDtN R u + periodicDtN R (-u)) - periodicDtN R 0)
      =o[𝓝[≠] 0] fun u ↦ |u| ^ (α - 1)) := by
  have hint0 : IntegrableOn (fun y : ℝ ↦ deriv R y / y) (Ioo (-Real.pi) Real.pi) := by
    obtain ⟨δ₁₀, hδ₁₀, hδ₁₀_pi, _, hbd1₀, _⟩ := exists_conormal_deriv_bounds hR zero_lt_one
    set D0 := {y : ℝ | (0 : ℝ) < |y| ∧ |y| ≤ δ₁₀}
    set E0 := Ioo (-Real.pi) Real.pi \ {y : ℝ | |y| ≤ δ₁₀}
    have hD0_meas : MeasurableSet D0 := measurableSet_annulus_abs 0 δ₁₀
    have hE0_meas : MeasurableSet E0 :=
      measurableSet_Ioo.diff (isClosed_le continuous_abs continuous_const).measurableSet
    have hae0 : Ioo (-Real.pi) Real.pi =ᵐ[volume] (D0 ∪ E0 : Set ℝ) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun y ⟨hyI, hnot⟩ ↦ ?_) (measure_singleton (0 : ℝ)), ?_⟩
      · by_contra hy0
        simp only [D0, E0, mem_union, mem_ofPred_eq, Set.mem_sdiff, not_or, not_and, not_le]
          at hyI hnot
        by_cases hle : |y| ≤ δ₁₀
        · exact (hnot.1 (abs_pos.mpr hy0)).not_ge hle
        · exact hnot.2 hyI (lt_of_not_ge hle)
      · rw [sdiff_eq_empty.mpr ?_, measure_empty]
        rintro y (hy | hy)
        · simp only [D0, mem_ofPred_eq] at hy
          exact abs_lt.mp (hy.2.trans_lt (by linarith [Real.pi_pos]))
        · exact hy.1
    have hint_D0 : IntegrableOn (fun y : ℝ ↦ deriv R y / y) D0 := by
      refine (integrableOn_abs_rpow_annulus (p := α - 2) (by linarith [hα.1]) le_rfl hδ₁₀.le).mono'
        ((hmeas.restrict.mul
          (continuous_id.aemeasurable.inv.aestronglyMeasurable.restrict)).congr
          (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) ?_
      filter_upwards [ae_restrict_mem hD0_meas] with y hy
      have hy_pos : 0 < |y| := hy.1
      have hy_δ : y ∈ Icc (-δ₁₀) δ₁₀ \ {0} := ⟨abs_le.mp hy.2, abs_pos.mp hy_pos⟩
      rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
      calc |deriv R y| * |y|⁻¹ ≤ (1 * |y| ^ (α - 1)) * |y|⁻¹ :=
            mul_le_mul_of_nonneg_right (hbd1₀ y hy_δ) (inv_nonneg.mpr (abs_nonneg _))
        _ = |y| ^ (α - 2) := by
            rw [one_mul, ← Real.rpow_neg_one, ← Real.rpow_add hy_pos,
              show α - 1 + (-1) = α - 2 by ring]
    have hint_E0 : IntegrableOn (fun y : ℝ ↦ deriv R y / y) E0 := by
      refine IntegrableOn.mono_set (hint.norm.mul_const δ₁₀⁻¹) Set.sdiff_subset |>.mono'
        ((hmeas.restrict.mul
          (continuous_id.aemeasurable.inv.aestronglyMeasurable.restrict)).congr
          (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) ?_
      filter_upwards [ae_restrict_mem hE0_meas] with y hy
      rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ₁₀ (not_le.mp hy.2).le) (abs_nonneg _)
    exact (integrableOn_congr_set_ae hae0).mpr (hint_D0.union hint_E0)
  have hpv0 : HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ deriv R y / (y - 0)) 0
      (∫ y in Ioo (-Real.pi) Real.pi, deriv R y / y) := by
    have heq : ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ deriv R y / (y - 0)) =
        (Ioo (-Real.pi) Real.pi).indicator fun y ↦ deriv R y / y := by simp
    rw [heq, ← integral_indicator measurableSet_Ioo]
    exact HasCauchyPV.of_integrable ((integrable_indicator_iff measurableSet_Ioo).mpr hint0) 0
  have h0_mem : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi :=
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hL0 := hasPeriodicDtN_of_hasCauchyPV_indicator_Ioo hper hint h0_mem hpv0
  refine ⟨⟨_, hL0⟩, exists_hasPeriodicDtN_near_zero_of_hasConormalOrder hR hmeas hper hint, ?_⟩
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨C_φ, hC_φ, hφ⟩ := exists_symm_second_diff_bound
    (contDiffOn_periodicHilbertCorrection hint) (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
  set K := Real.pi⁻¹ * (max ((2 : ℝ) ^ (2 - α)) ((2 : ℝ) ^ (α - 2)) + 4 * (2 : ℝ) ^ α / α +
    (2 : ℝ) ^ α / (α - 1) + 8 * (2 : ℝ) ^ (α - 3) / (3 * (3 - α)))
  have hK : 0 < K := mul_pos (inv_pos.mpr Real.pi_pos)
    (by have := hα.1; have := hα.2; positivity)
  set ε := (c / 2) / K
  have hε : 0 < ε := div_pos (half_pos hc) hK
  obtain ⟨δ₁, hδ₁, hδ₁_pi, hcd1, hbd1, hbd2⟩ := exists_conormal_deriv_bounds hR hε
  set C₂_quad := Real.pi⁻¹ * ((4 / (3 * δ₁ ^ 3)) * ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) + C_φ
  have hC₂_quad : 0 ≤ C₂_quad := by
    have := integral_nonneg (μ := volume.restrict (Ioo (-Real.pi) Real.pi))
      (fun y ↦ abs_nonneg (deriv R y))
    positivity
  set r := min (δ₁ / 2) (((c / 2) / (C₂_quad + 1)) ^ (1 / (3 - α)))
  have hr : 0 < r := lt_min (half_pos hδ₁) (Real.rpow_pos_of_pos (by positivity) _)
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hr] with u hu
  have hu_abs : |u| < r := abs_lt.mpr hu.1
  have hu_pos : 0 < |u| := abs_pos.mpr hu.2
  have hu_δ : |u| < δ₁ / 2 := hu_abs.trans_le (min_le_left _ _)
  have hu_pi2 : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp (by linarith)
  have hu_pi : u ∈ Ioo (-Real.pi) Real.pi := abs_lt.mp (by linarith [Real.pi_pos])
  have hnegu_pi : -u ∈ Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [hu_pi.2], by linarith [hu_pi.1]⟩
  obtain ⟨Lin_u, hpv_in_u, hLin_u⟩ := exists_cauchyPV_inner_disk_bound hmeas hint hα.1 hε hδ₁_pi
    hcd1 hbd1 hbd2 hu.2 hu_δ
  obtain ⟨Lin_nu, hpv_in_nu, hLin_nu⟩ := exists_cauchyPV_inner_disk_bound hmeas hint hα.1 hε hδ₁_pi
    hcd1 hbd1 hbd2 (neg_ne_zero.mpr hu.2) (by rwa [abs_neg])
  rw [abs_neg] at hpv_in_nu hLin_nu
  obtain ⟨hpv_out_u, hpv_out_nu, hout_diff⟩ := exists_cauchyPV_outer_diff_bound hint hα.2 hε hδ₁_pi
    hbd1 hu.2 hu_δ
  set D := {y : ℝ | |y| ≤ 2 * |u|}
  set E := Ioo (-Real.pi) Real.pi \ D
  have hD_meas : MeasurableSet D := (isClosed_le continuous_abs continuous_const).measurableSet
  have hE_meas : MeasurableSet E := measurableSet_Ioo.diff hD_meas
  have hD_sub : D ⊆ Ioo (-Real.pi) Real.pi :=
    fun _ hy ↦ abs_lt.mp (hy.trans_lt (by linarith [Real.pi_pos]))
  have hpv_tot : ∀ v L_in L_out : ℝ, |v| = |u| →
      HasCauchyPV
        ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ (D.indicator (deriv R)) y / (y - v)) v L_in →
      HasCauchyPV
        ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ (E.indicator (deriv R)) y / (y - v)) v L_out →
      HasCauchyPV
        ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ deriv R y / (y - v)) v (L_in + L_out) := by
    intro v L_in L_out hv h1 h2
    have hsum : ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ deriv R y / (y - v)) =
        (fun y ↦
          ((Ioo (-Real.pi) Real.pi).indicator fun z ↦ (D.indicator (deriv R)) z / (z - v)) y +
          ((Ioo (-Real.pi) Real.pi).indicator fun z ↦ (E.indicator (deriv R)) z / (z - v)) y) := by
      funext y
      by_cases hyI : y ∈ Ioo (-Real.pi) Real.pi
      · by_cases hyD : y ∈ D
        · simp [hyI, hyD, E]
        · simp [hyI, hyD, E]
      · simp [hyI]
    have hint_D_glob : Integrable (D.indicator (deriv R)) :=
      (integrable_indicator_iff hD_meas).mpr (hint.mono_set hD_sub)
    have hint_E_glob : Integrable ((Ioo (-Real.pi) Real.pi).indicator fun z ↦
        (E.indicator (deriv R)) z / (z - v)) := by
      have heqE : ((Ioo (-Real.pi) Real.pi).indicator fun z ↦ (E.indicator (deriv R)) z / (z - v)) =
          E.indicator fun z ↦ deriv R z / (z - v) := by
        funext z
        by_cases hzE : z ∈ E
        · rw [indicator_of_mem hzE.1, indicator_of_mem hzE, indicator_of_mem hzE]
        · rw [indicator_of_notMem hzE]
          by_cases hzI : z ∈ Ioo (-Real.pi) Real.pi <;> simp [hzI, hzE]
      rw [heqE, integrable_indicator_iff hE_meas]
      refine IntegrableOn.mono_set (hint.norm.mul_const |u|⁻¹) Set.sdiff_subset |>.mono'
        (((hmeas.aemeasurable.div
          (measurable_id.sub measurable_const).aemeasurable).aestronglyMeasurable.restrict).mono_set
          Set.sdiff_subset) ?_
      filter_upwards [ae_restrict_mem hE_meas] with y hy
      have hy2 : 2 * |u| < |y| := not_le.mp hy.2
      have hsub : |u| ≤ |y - v| := by
        have := abs_sub_abs_le_abs_sub y v; rw [hv] at this; linarith [hy2, hu_pos]
      rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hu_pos hsub) (abs_nonneg _)
    rw [hsum]
    refine h1.add h2
      (Filter.Eventually.mono self_mem_nhdsWithin fun η (hη : 0 < η) ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ hint_E_glob.integrableOn)
    refine (hint_D_glob.norm.mul_const η⁻¹).integrableOn.mono'
      ((((hmeas.indicator hD_meas).aemeasurable.div
        (measurable_id.sub measurable_const).aemeasurable).indicator
        measurableSet_Ioo).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem (measurableSet_gt_abs_sub v η)] with y hy
    by_cases hyI : y ∈ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hyI, Real.norm_eq_abs, abs_div, Real.norm_eq_abs, div_eq_mul_inv,
        abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hη hy.le) (abs_nonneg _)
    · rw [indicator_of_notMem hyI, norm_zero]
      exact mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hη.le)
  have hpv_u := hpv_tot u Lin_u (∫ y in E, deriv R y / (y - u)) rfl hpv_in_u hpv_out_u
  have hpv_nu := hpv_tot (-u) Lin_nu (∫ y in E, deriv R y / (y - (-u))) (abs_neg u)
    hpv_in_nu hpv_out_nu
  have hdt_u := (hasPeriodicDtN_of_hasCauchyPV_indicator_Ioo hper hint hu_pi hpv_u).periodicDtN_eq
  have hdt_nu :=
    (hasPeriodicDtN_of_hasCauchyPV_indicator_Ioo hper hint hnegu_pi hpv_nu).periodicDtN_eq
  have hdt_0 := hL0.periodicDtN_eq
  set D0 := {y : ℝ | (0 : ℝ) < |y| ∧ |y| ≤ 2 * |u|}
  have hD0_meas : MeasurableSet D0 := measurableSet_annulus_abs 0 (2 * |u|)
  have hae_IE : Ioo (-Real.pi) Real.pi =ᵐ[volume] (D0 ∪ E : Set ℝ) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun y ⟨hyI, hnot⟩ ↦ ?_) (measure_singleton (0 : ℝ)), ?_⟩
    · by_contra hy0
      simp only [D0, E, D, mem_union, mem_ofPred_eq, Set.mem_sdiff, not_or, not_and, not_le]
        at hyI hnot
      by_cases hle : |y| ≤ 2 * |u|
      · exact (hnot.1 (abs_pos.mpr hy0)).not_ge hle
      · exact hnot.2 hyI (lt_of_not_ge hle)
    · rw [sdiff_eq_empty.mpr ?_, measure_empty]
      rintro y (hy | hy)
      · simp only [D0, mem_ofPred_eq] at hy
        exact hD_sub hy.2
      · exact hy.1
  have hdisj_D0E : Disjoint D0 E := disjoint_left.2 fun _ hy0 hyE ↦ hyE.2 hy0.2
  have hint_DE : IntegrableOn (fun y : ℝ ↦ deriv R y / y) (D0 ∪ E) :=
    (integrableOn_congr_set_ae hae_IE).mp hint0
  have hint_D0_2 : IntegrableOn (fun y : ℝ ↦ deriv R y / y) D0 := hint_DE.mono_set subset_union_left
  have hint_E_2 : IntegrableOn (fun y : ℝ ↦ deriv R y / y) E := hint_DE.mono_set subset_union_right
  have hint0_split : ∫ y in Ioo (-Real.pi) Real.pi, deriv R y / y =
      (∫ y in D0, deriv R y / y) + (∫ y in E, deriv R y / y) := by
    rw [setIntegral_congr_set hae_IE, setIntegral_union hdisj_D0E hE_meas hint_D0_2 hint_E_2]
  have hD0_le : |∫ y in D0, deriv R y / y| ≤ ((2 : ℝ) ^ α / (α - 1)) * ε * |u| ^ (α - 1) := by
    have hint_pow : IntegrableOn (fun y : ℝ ↦ |y| ^ (α - 2)) D0 :=
      integrableOn_abs_rpow_annulus (p := α - 2) (by linarith [hα.1]) le_rfl (by positivity)
    have hmono := norm_integral_le_of_norm_le
      (f := fun y : ℝ ↦ deriv R y / y)
      (hint_pow.const_mul ε)
      (by filter_upwards [ae_restrict_mem hD0_meas] with y hy
          simp only [D0, mem_ofPred_eq] at hy
          have hy_pos : 0 < |y| := hy.1
          have hy_δ : y ∈ Icc (-δ₁) δ₁ \ {0} :=
            ⟨abs_le.mp (hy.2.trans (by linarith)), abs_pos.mp hy_pos⟩
          rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
          calc |deriv R y| * |y|⁻¹ ≤ (ε * |y| ^ (α - 1)) * |y|⁻¹ :=
                mul_le_mul_of_nonneg_right (hbd1 y hy_δ) (inv_nonneg.mpr (abs_nonneg _))
            _ = ε * (|y| ^ (α - 1) * |y|⁻¹) := by ring
            _ = ε * |y| ^ (α - 2) := by
                rw [← Real.rpow_neg_one, ← Real.rpow_add hy_pos, show α - 1 + (-1) = α - 2 by ring])
    have hpow := integral_Ioc_abs_rpow_le (p := α - 2) (a := 0) (b := 2 * |u|)
      (by linarith [hα.1]) le_rfl (by positivity)
    rw [show α - 2 + 1 = α - 1 by ring] at hpow
    rw [Real.norm_eq_abs, integral_const_mul] at hmono
    have hcalc : ε * (2 * (2 * |u|) ^ (α - 1) / (α - 1)) =
        ((2 : ℝ) ^ α / (α - 1)) * ε * |u| ^ (α - 1) := by
      rw [Real.mul_rpow (by norm_num) hu_pos.le,
        show (2 : ℝ) * ((2 : ℝ) ^ (α - 1) * |u| ^ (α - 1)) =
          ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (α - 1)) * |u| ^ (α - 1) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (1 : ℝ) + (α - 1) = α by ring]
      ring
    calc |∫ y in D0, deriv R y / y|
        ≤ ε * ∫ y in D0, |y| ^ (α - 2) := hmono
      _ ≤ ε * (2 * (2 * |u|) ^ (α - 1) / (α - 1)) :=
          mul_le_mul_of_nonneg_left hpow hε.le
      _ = ((2 : ℝ) ^ α / (α - 1)) * ε * |u| ^ (α - 1) := hcalc
  have hquad_le : C₂_quad * |u| ^ 2 ≤ (c / 2) * |u| ^ (α - 1) := by
    have h3α : 0 < 3 - α := by linarith [hα.2]
    have hu_rpow : |u| ^ (3 - α) ≤ (c / 2) / (C₂_quad + 1) := by
      calc |u| ^ (3 - α) ≤ r ^ (3 - α) := Real.rpow_le_rpow (abs_nonneg _) hu_abs.le h3α.le
        _ ≤ (((c / 2) / (C₂_quad + 1)) ^ (1 / (3 - α))) ^ (3 - α) :=
            Real.rpow_le_rpow (by positivity) (min_le_right _ _) h3α.le
        _ = (c / 2) / (C₂_quad + 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h3α.ne', Real.rpow_one]
    calc C₂_quad * |u| ^ 2
        = C₂_quad * (|u| ^ (3 - α) * |u| ^ (α - 1)) := by
            rw [← Real.rpow_add hu_pos, show (3 - α) + (α - 1) = (2 : ℝ) by ring,
              Real.rpow_two]
      _ ≤ (C₂_quad + 1) * (((c / 2) / (C₂_quad + 1)) * |u| ^ (α - 1)) := by
            gcongr; linarith
      _ = (c / 2) * |u| ^ (α - 1) := by field_simp [show C₂_quad + 1 ≠ 0 by positivity]
  have hdecomp : (1 / 2) * (periodicDtN R u + periodicDtN R (-u)) - periodicDtN R 0 =
      -Real.pi⁻¹ * ((1 / 2) * Lin_u) + (-Real.pi⁻¹ * ((1 / 2) * Lin_nu)) +
      (-Real.pi⁻¹ * ((1 / 2) * ((∫ y in E, deriv R y / (y - u)) +
        (∫ y in E, deriv R y / (y - (-u)))) - ∫ y in E, deriv R y / y)) +
      Real.pi⁻¹ * (∫ y in D0, deriv R y / y) -
      ((1 / 2) *
          (periodicHilbertCorrection (deriv R) u + periodicHilbertCorrection (deriv R) (-u)) -
        periodicHilbertCorrection (deriv R) 0) := by
    rw [hdt_u, hdt_nu, hdt_0, hint0_split]
    ring
  have hpi_inv : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu_pos _), hdecomp]
  set M_in := max ((2 : ℝ) ^ (2 - α)) ((2 : ℝ) ^ (α - 2)) + 4 * (2 : ℝ) ^ α / α
  have h_in_u : |-Real.pi⁻¹ * ((1 / 2) * Lin_u)| ≤
      Real.pi⁻¹ * ((1 / 2) * (M_in * ε * |u| ^ (α - 1))) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hpi_inv, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLin_u (by norm_num)) hpi_inv
  have h_in_nu : |-Real.pi⁻¹ * ((1 / 2) * Lin_nu)| ≤
      Real.pi⁻¹ * ((1 / 2) * (M_in * ε * |u| ^ (α - 1))) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hpi_inv, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLin_nu (by norm_num)) hpi_inv
  have h_out : |-Real.pi⁻¹ * ((1 / 2) * ((∫ y in E, deriv R y / (y - u)) +
      (∫ y in E, deriv R y / (y - (-u)))) - ∫ y in E, deriv R y / y)| ≤
      Real.pi⁻¹ * ((8 * (2 : ℝ) ^ (α - 3) / (3 * (3 - α))) * ε * |u| ^ (α - 1) +
        (4 / (3 * δ₁ ^ 3)) * (∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) * |u| ^ 2) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hpi_inv]
    exact mul_le_mul_of_nonneg_left hout_diff hpi_inv
  have h_d0 : |Real.pi⁻¹ * (∫ y in D0, deriv R y / y)| ≤
      Real.pi⁻¹ * (((2 : ℝ) ^ α / (α - 1)) * ε * |u| ^ (α - 1)) := by
    rw [abs_mul, abs_of_nonneg hpi_inv]
    exact mul_le_mul_of_nonneg_left hD0_le hpi_inv
  have h_phi := hφ u hu_pi2
  have htri : |-Real.pi⁻¹ * ((1 / 2) * Lin_u) + (-Real.pi⁻¹ * ((1 / 2) * Lin_nu)) +
      (-Real.pi⁻¹ * ((1 / 2) * ((∫ y in E, deriv R y / (y - u)) +
        (∫ y in E, deriv R y / (y - (-u)))) - ∫ y in E, deriv R y / y)) +
      Real.pi⁻¹ * (∫ y in D0, deriv R y / y) -
      ((1 / 2) *
          (periodicHilbertCorrection (deriv R) u + periodicHilbertCorrection (deriv R) (-u)) -
        periodicHilbertCorrection (deriv R) 0)| ≤
      |-Real.pi⁻¹ * ((1 / 2) * Lin_u)| + |-Real.pi⁻¹ * ((1 / 2) * Lin_nu)| +
      |-Real.pi⁻¹ * ((1 / 2) * ((∫ y in E, deriv R y / (y - u)) +
        (∫ y in E, deriv R y / (y - (-u)))) - ∫ y in E, deriv R y / y)| +
      |Real.pi⁻¹ * (∫ y in D0, deriv R y / y)| +
      |(1 / 2) *
          (periodicHilbertCorrection (deriv R) u + periodicHilbertCorrection (deriv R) (-u)) -
        periodicHilbertCorrection (deriv R) 0| := by
    calc _ ≤ |-Real.pi⁻¹ * ((1 / 2) * Lin_u) + (-Real.pi⁻¹ * ((1 / 2) * Lin_nu)) +
            (-Real.pi⁻¹ * ((1 / 2) * ((∫ y in E, deriv R y / (y - u)) +
              (∫ y in E, deriv R y / (y - (-u)))) - ∫ y in E, deriv R y / y)) +
            Real.pi⁻¹ * (∫ y in D0, deriv R y / y)| +
          |(1 / 2) *
              (periodicHilbertCorrection (deriv R) u + periodicHilbertCorrection (deriv R) (-u)) -
            periodicHilbertCorrection (deriv R) 0| := abs_sub _ _
      _ ≤ _ := by
          have := abs_add_le (-Real.pi⁻¹ * ((1 / 2) * Lin_u) + (-Real.pi⁻¹ * ((1 / 2) * Lin_nu)) +
            (-Real.pi⁻¹ * ((1 / 2) * ((∫ y in E, deriv R y / (y - u)) +
              (∫ y in E, deriv R y / (y - (-u)))) - ∫ y in E, deriv R y / y)))
            (Real.pi⁻¹ * (∫ y in D0, deriv R y / y))
          have := abs_add_le (-Real.pi⁻¹ * ((1 / 2) * Lin_u) + (-Real.pi⁻¹ * ((1 / 2) * Lin_nu)))
            (-Real.pi⁻¹ * ((1 / 2) * ((∫ y in E, deriv R y / (y - u)) +
              (∫ y in E, deriv R y / (y - (-u)))) - ∫ y in E, deriv R y / y))
          have := abs_add_le (-Real.pi⁻¹ * ((1 / 2) * Lin_u)) (-Real.pi⁻¹ * ((1 / 2) * Lin_nu))
          linarith
  have hsum_id : Real.pi⁻¹ * ((1 / 2) * (M_in * ε * |u| ^ (α - 1))) +
      Real.pi⁻¹ * ((1 / 2) * (M_in * ε * |u| ^ (α - 1))) +
      Real.pi⁻¹ * ((8 * (2 : ℝ) ^ (α - 3) / (3 * (3 - α))) * ε * |u| ^ (α - 1) +
        (4 / (3 * δ₁ ^ 3)) * (∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|) * |u| ^ 2) +
      Real.pi⁻¹ * (((2 : ℝ) ^ α / (α - 1)) * ε * |u| ^ (α - 1)) +
      C_φ * |u| ^ 2 =
      K * ε * |u| ^ (α - 1) + C₂_quad * |u| ^ 2 := by
    dsimp [K, C₂_quad, M_in]; ring
  have hKe : K * ε = c / 2 := mul_div_cancel₀ _ hK.ne'
  linarith [htri, h_in_u, h_in_nu, h_out, h_d0, h_phi, hsum_id, hquad_le,
    (show K * ε * |u| ^ (α - 1) = (c / 2) * |u| ^ (α - 1) by rw [hKe])]

/-- Specialization of `exists_hasPeriodicDtN_and_symm_isLittleO_of_hasConormalOrder_Ioo` to an even
remainder `R`, where `periodicDtN R (-u) = periodicDtN R u` yields
`periodicDtN R u - periodicDtN R 0 = o(|u| ^ (α - 1))` as `u → 0` (`u ≠ 0`). -/
theorem isLittleO_sub_zero_of_even_hasConormalOrder_Ioo {R : ℝ → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (1 : ℝ) 3) (hR : HasConormalOrder R α) (heven : Function.Even R)
    (hmeas : AEStronglyMeasurable (deriv R) volume)
    (hper : Function.Periodic (deriv R) (2 * Real.pi))
    (hint : IntegrableOn (deriv R) (Ioo (-Real.pi) Real.pi)) :
    (fun u ↦ periodicDtN R u - periodicDtN R 0) =o[𝓝[≠] 0] fun u ↦ |u| ^ (α - 1) := by
  obtain ⟨_, ⟨δ₀, hδ₀, hEx⟩, hsymm⟩ :=
    exists_hasPeriodicDtN_and_symm_isLittleO_of_hasConormalOrder_Ioo hα hR hmeas hper hint
  refine hsymm.congr' ?_ EventuallyEq.rfl
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hδ₀] with u hu
  obtain ⟨L, hL⟩ := hEx u hu
  rw [hL.periodicDtN_eq, (hL.neg_arg_of_even heven).periodicDtN_eq]
  ring

/-- Concrete model witness: `periodicSymmExt (fun y ↦ |y| ^ β)` has `HasConormalOrder` of every
strictly smaller order `α < β`. -/
theorem hasConormalOrder_periodicSymmExt_abs_rpow_of_lt {α β : ℝ} (hαβ : α < β) :
    HasConormalOrder (periodicSymmExt fun y : ℝ ↦ |y| ^ β) α := by
  have hev_eq : periodicSymmExt (fun y : ℝ ↦ |y| ^ β) =ᶠ[𝓝 (0 : ℝ)] fun y : ℝ ↦ |y| ^ β :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩)
      fun y hy ↦ periodicSymmExt_of_mem_Ioo hy
  have h1 : HasConormalOrder (fun y : ℝ ↦ |y| ^ β) α := by
    rw [hasConormalOrder_def]
    refine ⟨1, zero_lt_one, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases lt_or_gt_of_ne hu.2 with hlt | hgt
      · have hev : (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ (-x) ^ β :=
          Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x (hx : x < 0) ↦ by
            dsimp only; rw [abs_of_neg hx]
        exact (((Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hlt).ne').comp u
          contDiff_neg.contDiffAt).congr_of_eventuallyEq hev).contDiffWithinAt
      · have hev : (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ β :=
          Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun x (hx : 0 < x) ↦ by
            dsimp only; rw [abs_of_pos hx]
        exact ((Real.contDiffAt_rpow_const_of_ne hgt.ne').congr_of_eventuallyEq
          hev).contDiffWithinAt
    · rw [isLittleO_iff]
      intro c hc
      set r := min (1 : ℝ) (c ^ (1 / (β - α)))
      have hr : 0 < r := lt_min zero_lt_one (Real.rpow_pos_of_pos hc _)
      filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hr] with u hu
      have hu_pos : 0 < |u| := abs_pos.mpr hu.2
      have hu_lt : |u| < r := abs_lt.mpr hu.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _),
        abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
      have hsub : |u| ^ (β - α) ≤ c := by
        calc |u| ^ (β - α) ≤ r ^ (β - α) :=
              Real.rpow_le_rpow hu_pos.le hu_lt.le (sub_pos.mpr hαβ).le
          _ ≤ (c ^ (1 / (β - α))) ^ (β - α) :=
              Real.rpow_le_rpow (by positivity) (min_le_right _ _) (sub_pos.mpr hαβ).le
          _ = c := by rw [← Real.rpow_mul hc.le, one_div_mul_cancel (sub_ne_zero.mpr hαβ.ne'),
              Real.rpow_one]
      calc |u| ^ β = |u| ^ (β - α) * |u| ^ α := by
            rw [← Real.rpow_add hu_pos, sub_add_cancel]
        _ ≤ c * |u| ^ α := mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hu_pos.le _)
    · rw [isLittleO_iff]
      intro c hc
      set M := |β| + 1
      set r := min (1 : ℝ) ((c / M) ^ (1 / (β - α)))
      have hr : 0 < r := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
      filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hr] with u hu
      have hu_pos : 0 < |u| := abs_pos.mpr hu.2
      have hu_lt : |u| < r := abs_lt.mpr hu.1
      have hd : deriv (fun x : ℝ ↦ |x| ^ β) u = β * |u| ^ (β - 1) * Real.sign u := by
        rcases lt_or_gt_of_ne hu.2 with hlt | hgt
        · have hev : (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ (-x) ^ β :=
            Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x (hx : x < 0) ↦ by
              dsimp only; rw [abs_of_neg hx]
          have h' := ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hlt).ne')).comp u
            (hasDerivAt_id u).neg).congr_of_eventuallyEq hev |>.deriv
          rw [h']; simp [abs_of_neg hlt, Real.sign_of_neg hlt]
        · have hev : (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ β :=
            Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun x (hx : 0 < x) ↦ by
              dsimp only; rw [abs_of_pos hx]
          have h' := ((Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).congr_of_eventuallyEq hev).deriv
          rw [h']; simp [abs_of_pos hgt, Real.sign_of_pos hgt]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hd, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hu_pos.le _), abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
      have hsgn : |Real.sign u| ≤ 1 := by
        rcases Real.sign_apply_eq u with h | h | h <;> rw [h] <;> norm_num
      have hsub : |u| ^ (β - α) ≤ c / M := by
        calc |u| ^ (β - α) ≤ r ^ (β - α) :=
              Real.rpow_le_rpow hu_pos.le hu_lt.le (sub_pos.mpr hαβ).le
          _ ≤ ((c / M) ^ (1 / (β - α))) ^ (β - α) :=
              Real.rpow_le_rpow (by positivity) (min_le_right _ _) (sub_pos.mpr hαβ).le
          _ = c / M := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_ne_zero.mpr hαβ.ne'),
                Real.rpow_one]
      calc |β| * |u| ^ (β - 1) * |Real.sign u|
          ≤ M * |u| ^ (β - 1) * 1 := by gcongr; linarith
        _ = (M * |u| ^ (β - α)) * |u| ^ (α - 1) := by
            rw [mul_one, mul_assoc, ← Real.rpow_add hu_pos,
              show β - α + (α - 1) = β - 1 by ring]
        _ ≤ (M * (c / M)) * |u| ^ (α - 1) := by gcongr
        _ = c * |u| ^ (α - 1) := by field_simp [show M ≠ 0 by positivity]
    · rw [isLittleO_iff]
      intro c hc
      set M := |β * (β - 1)| + 1
      set r := min (1 : ℝ) ((c / M) ^ (1 / (β - α)))
      have hr : 0 < r := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
      filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hr] with u hu
      have hu_pos : 0 < |u| := abs_pos.mpr hu.2
      have hu_lt : |u| < r := abs_lt.mpr hu.1
      have hd1_ev : deriv (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u]
          fun x : ℝ ↦ β * |x| ^ (β - 1) * Real.sign x := by
        filter_upwards [isOpen_ne.mem_nhds hu.2] with x (hx : x ≠ 0)
        rcases lt_or_gt_of_ne hx with hlt | hgt
        · have hev : (fun z : ℝ ↦ |z| ^ β) =ᶠ[𝓝 x] fun z : ℝ ↦ (-z) ^ β :=
            Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun z (hz : z < 0) ↦ by
              dsimp only; rw [abs_of_neg hz]
          have h' := ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hlt).ne')).comp x
            (hasDerivAt_id x).neg).congr_of_eventuallyEq hev |>.deriv
          rw [h']; simp [abs_of_neg hlt, Real.sign_of_neg hlt]
        · have hev : (fun z : ℝ ↦ |z| ^ β) =ᶠ[𝓝 x] fun z : ℝ ↦ z ^ β :=
            Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun z (hz : 0 < z) ↦ by
              dsimp only; rw [abs_of_pos hz]
          have h' := ((Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).congr_of_eventuallyEq hev).deriv
          rw [h']; simp [abs_of_pos hgt, Real.sign_of_pos hgt]
      have hd2 : deriv (deriv (fun x : ℝ ↦ |x| ^ β)) u = β * (β - 1) * |u| ^ (β - 2) := by
        rw [hd1_ev.deriv_eq]
        rcases lt_or_gt_of_ne hu.2 with hlt | hgt
        · have hev_s : (fun x : ℝ ↦ β * |x| ^ (β - 1) * Real.sign x) =ᶠ[𝓝 u]
              fun x : ℝ ↦ (-β) * (-x) ^ (β - 1) :=
            Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x (hx : x < 0) ↦ by
              dsimp only; rw [abs_of_neg hx, Real.sign_of_neg hx]; ring
          have h' := (((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hlt).ne')).comp u
            (hasDerivAt_id u).neg).const_mul (-β)).congr_of_eventuallyEq hev_s |>.deriv
          rw [h', abs_of_neg hlt, show β - 1 - 1 = β - 2 by ring]; ring
        · have hev_s : (fun x : ℝ ↦ β * |x| ^ (β - 1) * Real.sign x) =ᶠ[𝓝 u]
              fun x : ℝ ↦ β * x ^ (β - 1) :=
            Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun x (hx : 0 < x) ↦ by
              dsimp only; rw [abs_of_pos hx, Real.sign_of_pos hx]; ring
          have h' := ((Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).const_mul
            β).congr_of_eventuallyEq hev_s |>.deriv
          rw [h', abs_of_pos hgt, show β - 1 - 1 = β - 2 by ring]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hd2, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hu_pos.le _), abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
      have hsub : |u| ^ (β - α) ≤ c / M := by
        calc |u| ^ (β - α) ≤ r ^ (β - α) :=
              Real.rpow_le_rpow hu_pos.le hu_lt.le (sub_pos.mpr hαβ).le
          _ ≤ ((c / M) ^ (1 / (β - α))) ^ (β - α) :=
              Real.rpow_le_rpow (by positivity) (min_le_right _ _) (sub_pos.mpr hαβ).le
          _ = c / M := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_ne_zero.mpr hαβ.ne'),
                Real.rpow_one]
      calc |β * (β - 1)| * |u| ^ (β - 2)
          ≤ M * |u| ^ (β - 2) := by gcongr; linarith
        _ = (M * |u| ^ (β - α)) * |u| ^ (α - 2) := by
            rw [mul_assoc, ← Real.rpow_add hu_pos, show β - α + (α - 2) = β - 2 by ring]
        _ ≤ (M * (c / M)) * |u| ^ (α - 2) := by gcongr
        _ = c * |u| ^ (α - 2) := by field_simp [show M ≠ 0 by positivity]
  rw [hasConormalOrder_def] at h1 ⊢
  rcases h1 with ⟨δ, hδ, hc, ho0, ho1, ho2⟩
  set δ' := min δ Real.pi
  have hδ' : 0 < δ' := lt_min hδ Real.pi_pos
  have hsub' : Ioo (-δ') δ' \ {0} ⊆ Ioo (-δ) δ \ {0} :=
    sdiff_subset_sdiff_left (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hev_eq' : periodicSymmExt (fun y : ℝ ↦ |y| ^ β) =ᶠ[𝓝[≠] 0] fun y : ℝ ↦ |y| ^ β :=
    hev_eq.filter_mono nhdsWithin_le_nhds
  have hd1_eq : deriv (periodicSymmExt fun y : ℝ ↦ |y| ^ β) =ᶠ[𝓝[≠] 0]
      deriv (fun y : ℝ ↦ |y| ^ β) :=
    Filter.Eventually.mono (mem_nhdsNE_Ioo_sdiff_zero Real.pi_pos) fun u hu ↦
      (by filter_upwards [isOpen_Ioo.mem_nhds hu.1] with z hz
          exact periodicSymmExt_of_mem_Ioo hz :
        periodicSymmExt (fun y : ℝ ↦ |y| ^ β) =ᶠ[𝓝 u] fun y : ℝ ↦ |y| ^ β).deriv_eq
  have hd2_eq : deriv (deriv (periodicSymmExt fun y : ℝ ↦ |y| ^ β)) =ᶠ[𝓝[≠] 0]
      deriv (deriv (fun y : ℝ ↦ |y| ^ β)) :=
    Filter.Eventually.mono (mem_nhdsNE_Ioo_sdiff_zero Real.pi_pos) fun u hu ↦ by
      have hloc : deriv (periodicSymmExt fun y : ℝ ↦ |y| ^ β) =ᶠ[𝓝 u]
          deriv (fun y : ℝ ↦ |y| ^ β) :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hu.1) fun z hz ↦
          (by filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
              exact periodicSymmExt_of_mem_Ioo hw :
            periodicSymmExt (fun y : ℝ ↦ |y| ^ β) =ᶠ[𝓝 z] fun y : ℝ ↦ |y| ^ β).deriv_eq
      exact hloc.deriv_eq
  refine ⟨δ', hδ', (hc.mono hsub').congr fun y hy ↦ periodicSymmExt_of_mem_Ioo
      ⟨by linarith [hy.1.1, min_le_right δ Real.pi], by linarith [hy.1.2, min_le_right δ Real.pi]⟩,
    ho0.congr' hev_eq'.symm EventuallyEq.rfl,
    ho1.congr' hd1_eq.symm EventuallyEq.rfl,
    ho2.congr' hd2_eq.symm EventuallyEq.rfl⟩

/-- Concrete witness evaluating `periodicDtN` on the fundamental cosine mode `Real.cos`:
`periodicDtN Real.cos 0 = 1`. -/
theorem periodicDtN_cos_one_eq_cos : periodicDtN Real.cos 0 = 1 := by
  have h := periodicDtN_cos_mul (n := 1) le_rfl 0
  simpa using h

end ConormalAsymptotics

end PaperLib.MeasureTheory
