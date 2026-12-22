module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatSpreading
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MartingaleProblem
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildComparison
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildExistence
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildSemiflow
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MuellerPositivity
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeExistence
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeNonneg
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Mueller's Strict Positivity Theorem for Narrow-Wedge SHE

This module proves Mueller's (1991) strict positivity theorem for the 1D narrow-wedge ($\delta_0$)
multiplicative stochastic heat equation on $(0, T] \times \mathbb{R}$:
* `narrowWedgeMildShe_strict_positivity`: almost sure strict positivity $Z_t(x) > 0$ on
  $(0, T] \times \mathbb{R}$, combining the small-time $L^2$/Chebyshev bound at $(\delta, 0)$
  with `narrowWedgeMildShe_nonneg`, `IsNarrowWedgeMildSheSolution.shift`,
  `randomInitMildShe_comparison`, and `wholeLineMildShe_strict_positivity`.
* `narrowWedgeSheMartingale_strict_positivity`: transfer to arbitrary solutions of the
  narrow-wedge martingale problem via `narrowWedgeSheMartingale_law_unique`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Strict Positivity of Narrow-Wedge Mild and Martingale Solutions -/

section StrictPositivity

private lemma narrowWedge_smallTime_nonpos_measure_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    {M : ℝ} (hM : 0 ≤ M)
    (hZ_bd : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) 2 μ ∧ ∫ om, (Z om t x) ^ 2 ∂μ ≤ M * lineHeatKernel α t.val x ^ 2)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) T) :
    μ {om | Z om ⟨δ, hδ⟩ 0 ≤ 0} ≤
      ENNReal.ofReal ((lam ^ 2 * M * Real.pi / (2 * √(Real.pi * α))) * √δ) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let δpt : Ioc (0 : ℝ) T := ⟨δ, hδ⟩
  obtain ⟨hp, heq⟩ := hZ.mild_eq δpt 0
  let H := lineNarrowWedgeMildIntegrand α lam Z δpt 0
  have hiso := hJ.isometry H hp
  let g : ℝ := lineHeatKernel α δ 0
  have hg_pos : 0 < g := lineHeatKernel_pos hα hδ.1 0
  have hdiff_ae : (fun om ↦ Z om δpt 0 - g) =ᵐ[μ] J H := by
    filter_upwards [heq] with om hom; linarith
  have hsq_eq : ∫⁻ om, ENNReal.ofReal ((Z om δpt 0 - g) ^ 2) ∂μ =
      ∫⁻ zom, ENNReal.ofReal ((H zom.1 zom.2) ^ 2) ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
    have h1 : ∫⁻ om, ENNReal.ofReal ((Z om δpt 0 - g) ^ 2) ∂μ =
        ∫⁻ om, ENNReal.ofReal ((J H om) ^ 2) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hdiff_ae] with om hom; rw [hom]
    have hsq_int : Integrable (fun zom : (ℝ × ℝ) × Ω ↦ (H zom.1 zom.2) ^ 2)
        (posHalfLineSpaceTimeMeasure.prod μ) := hp.1.integrable_sq
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hiso.1.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _), hiso.2.2,
      ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
  let clampIoc : ℝ → Ioc (0 : ℝ) T := fun s ↦
    if hs : s ∈ Ioc (0 : ℝ) T then ⟨s, hs⟩ else ⟨δ, hδ⟩
  have hclamp_m : Measurable clampIoc := by
    have heq : (fun s : ℝ ↦ (clampIoc s).val) = fun s : ℝ ↦ if s ∈ Ioc (0 : ℝ) T then s else δ := by
      ext s; dsimp only [clampIoc]; split_ifs <;> rfl
    have hm : Measurable (fun s : ℝ ↦ (clampIoc s).val) := by
      rw [heq]; exact Measurable.ite measurableSet_Ioc measurable_id measurable_const
    exact hm.subtype_mk
  have hH_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ((H p.1 p.2) ^ 2)) := by
    have hs_set : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioo (0 : ℝ) δ} :=
      measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst)
    have hK : Measurable (fun p : (ℝ × ℝ) × Ω ↦
        lineHeatKernel α (δ - p.1.1) (0 - p.1.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
          (measurable_const.sub (measurable_snd.comp measurable_fst)))
    have hev : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clampIoc p.1.1) p.1.2) :=
      (measurable_eval_Ioc_path hZ.measurable).comp
        (((hclamp_m.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hbody : Measurable (fun p : (ℝ × ℝ) × Ω ↦
        ENNReal.ofReal ((lam * lineHeatKernel α (δ - p.1.1) (0 - p.1.2) *
          Z p.2 (clampIoc p.1.1) p.1.2) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (((measurable_const.mul hK).mul hev).pow_const 2)
    have heqH : (fun p : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ((H p.1 p.2) ^ 2)) =
        fun p ↦ if p.1.1 ∈ Ioo (0 : ℝ) δ then
          ENNReal.ofReal ((lam * lineHeatKernel α (δ - p.1.1) (0 - p.1.2) *
            Z p.2 (clampIoc p.1.1) p.1.2) ^ 2) else 0 := by
      ext p; dsimp only [H]; rw [lineNarrowWedgeMildIntegrand_def]; dsimp only [δpt]
      by_cases hs : 0 < p.1.1 ∧ p.1.1 < δ
      · have hsIoc : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans hδ.2⟩
        have hc : clampIoc p.1.1 = ⟨p.1.1, hsIoc⟩ := by
          dsimp only [clampIoc]; rw [dite_eq_left hsIoc]
        simp [hs, hc]
      · simp [hs]
    rw [heqH]
    exact Measurable.ite hs_set hbody measurable_const
  have hRHS_le : ∫⁻ zom, ENNReal.ofReal ((H zom.1 zom.2) ^ 2)
        ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
      ENNReal.ofReal ((lam ^ 2 * M * Real.pi / (2 * √(Real.pi * α))) * √δ * g ^ 2) := by
    rw [lintegral_prod _ hH_m.aemeasurable, posHalfLineSpaceTimeMeasure_def]
    rw [lintegral_prod _ hH_m.lintegral_prod_right'.aemeasurable]
    have hinner_s : ∀ s : ℝ, ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((H (s, y) om) ^ 2) ∂μ ≤
        (Ioo (0 : ℝ) δ).indicator
          (fun s ↦ ENNReal.ofReal ((lam ^ 2 * M * √δ / (2 * √(Real.pi * α))) * g ^ 2 *
            (√((δ - s) * (s - 0)))⁻¹)) s := fun s ↦ by
      by_cases hs : s ∈ Ioo (0 : ℝ) δ
      · rw [indicator_of_mem hs]
        have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans hδ.2⟩
        have hy_le : ∀ y : ℝ, ∫⁻ om, ENNReal.ofReal ((H (s, y) om) ^ 2) ∂μ ≤
            ENNReal.ofReal (lam ^ 2 * M *
              (lineHeatKernel α (δ - s) (0 - y) ^ 2 * lineHeatKernel α s y ^ 2)) := fun y ↦ by
          have h1 : ∀ om, ENNReal.ofReal ((H (s, y) om) ^ 2) =
              ENNReal.ofReal (lam ^ 2 * lineHeatKernel α (δ - s) (0 - y) ^ 2) *
                ENNReal.ofReal ((Z om ⟨s, hsIoc⟩ y) ^ 2) := fun om ↦ by
            rw [← ENNReal.ofReal_mul (by positivity)]
            have hs' : 0 < s ∧ s < δ := hs
            dsimp only [H]; rw [lineNarrowWedgeMildIntegrand_def]; dsimp only [δpt]
            rw [dite_eq_left hs']; ring_nf
          simp_rw [h1]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal (hZ_bd ⟨s, hsIoc⟩ y).1.integrable_sq
              (.of_forall fun _ ↦ sq_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc lam ^ 2 * lineHeatKernel α (δ - s) (0 - y) ^ 2 *
                ∫ om, (Z om ⟨s, hsIoc⟩ y) ^ 2 ∂μ
              ≤ lam ^ 2 * lineHeatKernel α (δ - s) (0 - y) ^ 2 *
                  (M * lineHeatKernel α s y ^ 2) :=
                mul_le_mul_of_nonneg_left (hZ_bd ⟨s, hsIoc⟩ y).2 (by positivity)
            _ = _ := by ring
        calc ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((H (s, y) om) ^ 2) ∂μ
            ≤ ∫⁻ y : ℝ, ENNReal.ofReal (lam ^ 2 * M *
                (lineHeatKernel α (δ - s) (0 - y) ^ 2 * lineHeatKernel α s y ^ 2)) :=
              lintegral_mono hy_le
          _ = ENNReal.ofReal (∫ y : ℝ, lam ^ 2 * M *
                (lineHeatKernel α (δ - s) (0 - y) ^ 2 * lineHeatKernel α s y ^ 2)) :=
              (ofReal_integral_eq_lintegral_ofReal
                ((integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 0).const_mul _)
                (.of_forall fun _ ↦ by positivity)).symm
          _ = ENNReal.ofReal ((lam ^ 2 * M * √δ / (2 * √(Real.pi * α))) * g ^ 2 *
                (√((δ - s) * (s - 0)))⁻¹) := by
              rw [MeasureTheory.integral_const_mul,
                integral_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 0, sub_zero]
              congr 1; dsimp only [g]
              have hpa : √(Real.pi * α) ≠ 0 := by positivity
              have hsr : √((δ - s) * s) ≠ 0 :=
                (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hs.2) hs.1)).ne'
              field_simp [hpa, hsr]
      · rw [indicator_of_notMem hs]
        have hzero : ∀ y om, ENNReal.ofReal ((H (s, y) om) ^ 2) = 0 := fun y om ↦ by
          have hns : ¬ (0 < s ∧ s < δ) := hs
          dsimp only [H]; rw [lineNarrowWedgeMildIntegrand_def]; dsimp only [δpt]
          rw [dite_eq_right hns, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero]
        simp [hzero]
    calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((H (s, y) om) ^ 2) ∂μ
        ≤ ∫⁻ s in Ioi (0 : ℝ), (Ioo (0 : ℝ) δ).indicator
            (fun s ↦ ENNReal.ofReal ((lam ^ 2 * M * √δ / (2 * √(Real.pi * α))) * g ^ 2 *
              (√((δ - s) * (s - 0)))⁻¹)) s := lintegral_mono hinner_s
      _ = ∫⁻ s in Ioo (0 : ℝ) δ, ENNReal.ofReal
            ((lam ^ 2 * M * √δ / (2 * √(Real.pi * α))) * g ^ 2 *
              (√((δ - s) * (s - 0)))⁻¹) := by
          rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_left.mpr Ioo_subset_Ioi_self]
      _ = ENNReal.ofReal (∫ s in Ioo (0 : ℝ) δ,
            (lam ^ 2 * M * √δ / (2 * √(Real.pi * α))) * g ^ 2 *
              (√((δ - s) * (s - 0)))⁻¹) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_inv_sqrt_mul_sqrt hδ.1).const_mul _)
            (.of_forall fun _ ↦ by positivity)).symm
      _ = ENNReal.ofReal ((lam ^ 2 * M * Real.pi / (2 * √(Real.pi * α))) * √δ * g ^ 2) := by
          rw [MeasureTheory.integral_const_mul, integral_Ioo_inv_sqrt_mul_sqrt hδ.1]
          congr 1; ring
  -- Chebyshev / Markov inequality using g^2 ≤ (Z om δpt 0 - g)^2 when Z om δpt 0 ≤ 0
  let A : Set Ω := {om | Z om δpt 0 ≤ 0}
  have hA_sub : A ⊆ {om | ENNReal.ofReal (g ^ 2) ≤ ENNReal.ofReal ((Z om δpt 0 - g) ^ 2)} := by
    intro om hom
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : g ≤ -(Z om δpt 0 - g) := by linarith [show Z om δpt 0 ≤ 0 from hom]
    calc g ^ 2 ≤ (-(Z om δpt 0 - g)) ^ 2 := pow_le_pow_left₀ hg_pos.le h1 2
      _ = (Z om δpt 0 - g) ^ 2 := neg_sq _
  have hm_sq : AEMeasurable (fun om ↦ ENNReal.ofReal ((Z om δpt 0 - g) ^ 2)) μ :=
    (ENNReal.measurable_ofReal.comp
      ((((continuous_eval_const 0).comp (continuous_eval_const δpt)).measurable.comp
        hZ.measurable |>.sub measurable_const).pow_const 2)).aemeasurable
  have hmk := mul_meas_ge_le_lintegral₀ hm_sq (ENNReal.ofReal (g ^ 2))
  have hmul : ENNReal.ofReal (g ^ 2) * μ A ≤
      ENNReal.ofReal (g ^ 2) *
        ENNReal.ofReal ((lam ^ 2 * M * Real.pi / (2 * √(Real.pi * α))) * √δ) := by
    calc ENNReal.ofReal (g ^ 2) * μ A
        ≤ ENNReal.ofReal (g ^ 2) *
            μ {om | ENNReal.ofReal (g ^ 2) ≤ ENNReal.ofReal ((Z om δpt 0 - g) ^ 2)} := by
          gcongr
      _ ≤ ∫⁻ om, ENNReal.ofReal ((Z om δpt 0 - g) ^ 2) ∂μ := hmk
      _ ≤ ENNReal.ofReal ((lam ^ 2 * M * Real.pi / (2 * √(Real.pi * α))) * √δ * g ^ 2) :=
          hsq_eq.le.trans hRHS_le
      _ = ENNReal.ofReal (g ^ 2) *
            ENNReal.ofReal ((lam ^ 2 * M * Real.pi / (2 * √(Real.pi * α))) * √δ) := by
          rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  have hg2_ne0 : ENNReal.ofReal (g ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hg_pos)).ne'
  have hcancel : (ENNReal.ofReal (g ^ 2))⁻¹ * (ENNReal.ofReal (g ^ 2) * μ A) ≤
      (ENNReal.ofReal (g ^ 2))⁻¹ * (ENNReal.ofReal (g ^ 2) *
        ENNReal.ofReal ((lam ^ 2 * M * Real.pi / (2 * √(Real.pi * α))) * √δ)) := by gcongr
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hg2_ne0 ENNReal.ofReal_ne_top,
    one_mul, one_mul] at hcancel

/-- **Mueller's strict positivity theorem for narrow-wedge mild SHE solutions**: any
`IsNarrowWedgeMildSheSolution` on $(0, T]$ satisfies $Z_t(x) > 0$ simultaneously for all
$(t, x) \in (0, T] \times \mathbb{R}$, almost surely. -/
public theorem narrowWedgeMildShe_strict_positivity.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z) :
    ∀ᵐ om ∂μ, IsStrictPositivePath (Z om) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases hZ.growth with ⟨M, hM, hZ_bd⟩
  have hZ_nn : ∀ᵐ om ∂μ, ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), 0 ≤ Z om t x :=
    narrowWedgeMildShe_nonneg hα hT hJ hZ
  let Cnw : ℝ := lam ^ 2 * M * Real.pi / (2 * √(Real.pi * α))
  -- Propagate positivity from t = δ ∈ (0, T) to all (t, x) with δ < t ≤ T
  have hprop_δ : ∀ δ : ℝ, (hδ : δ ∈ Ioo (0 : ℝ) T) →
      ∀ᵐ om ∂μ, 0 < Z om ⟨δ, hδ.1, hδ.2.le⟩ 0 →
        ∀ (t : Ioc (0 : ℝ) T), δ < t.val → ∀ x : ℝ, 0 < Z om t x := fun δ hδ ↦ by
    let δpt : Ioc (0 : ℝ) T := ⟨δ, hδ.1, hδ.2.le⟩
    have hTδ : 0 < T - δ := sub_pos.mpr hδ.2
    have hJs := hJ.shift_sub hδ.1.le
    have hZshift := hZ.shift hα hT hJ hδ
    let Zs : Ω → C(Icc (0 : ℝ) (T - δ), C(ℝ, ℝ)) := fun om ↦ shiftPathIoc hδ.1 (Z om)
    -- Adaptedness on each rational q at time δ (gives (shiftFiltration ℱ δ) 0-measurability)
    have had : ∀ q : ℚ, ∃ Y : Ω → ℝ, Measurable[(shiftFiltration ℱ δ) 0] Y ∧
        (fun om ↦ Z om δpt (q : ℝ)) =ᵐ[μ] Y := fun q ↦ by
      have hfil : (shiftFiltration ℱ δ) 0 = ℱ δ := by rw [shiftFiltration_apply, zero_add]
      rw [hfil]
      exact hZ.adapted δpt (q : ℝ)
    choose Yq hYq_m hYq_ae using had
    have hQ_ae : ∀ᵐ om ∂μ, ∀ q : ℚ, Z om δpt (q : ℝ) = Yq q om := ae_all_iff.mpr hYq_ae
    have hstep_m : ∀ m : ℕ, ∀ᵐ om ∂μ,
        (∀ x ∈ Icc (-((m : ℝ) + 1)⁻¹) ((m : ℝ) + 1)⁻¹, ((m : ℝ) + 1)⁻¹ ≤ Z om δpt x) →
          ∀ (t : Ioc (0 : ℝ) T), δ < t.val → ∀ x : ℝ, 0 < Z om t x := fun m ↦ by
      let eps : ℝ := ((m : ℝ) + 1)⁻¹
      have heps_pos : 0 < eps := by dsimp only [eps]; positivity
      let rm : ℝ := eps / 2
      have hrm_pos : 0 < rm := half_pos heps_pos
      let ψ : C(ℝ, ℝ) := trapFun 0 rm rm
      let Fm : Set Ω := {om | ∀ x : ℝ, eps * ψ x ≤ Z om δpt x}
      let Em : Set Ω := ⋂ q : ℚ, {om | eps * ψ (q : ℝ) ≤ Yq q om}
      have hEm_meas : MeasurableSet[(shiftFiltration ℱ δ) 0] Em :=
        MeasurableSet.iInter fun q ↦ measurableSet_le measurable_const (hYq_m q)
      have hEm_iff : ∀ᵐ om ∂μ, om ∈ Em ↔ om ∈ Fm := by
        filter_upwards [hQ_ae] with om hom
        constructor
        · intro hE x
          have hcl : IsClosed {y : ℝ | eps * ψ y ≤ Z om δpt y} :=
            isClosed_le (continuous_const.mul ψ.continuous) (Z om δpt).continuous
          have hsub : range ((↑) : ℚ → ℝ) ⊆ {y : ℝ | eps * ψ y ≤ Z om δpt y} := by
            rintro _ ⟨q, rfl⟩
            have h1 : eps * ψ (q : ℝ) ≤ Yq q om := mem_iInter.mp hE q
            rwa [← hom q] at h1
          have hx : x ∈ closure (range ((↑) : ℚ → ℝ)) := by
            rw [Rat.denseRange_cast.closure_eq]; trivial
          exact hcl.closure_subset_iff.mpr hsub hx
        · intro hF
          exact mem_iInter.mpr fun q ↦ by
            change eps * ψ (q : ℝ) ≤ Yq q om
            rw [← hom q]; exact hF (q : ℝ)
      obtain ⟨U, hU, -⟩ := exists_wholeLineMildShe_on (lam := lam) hα hTδ hJs
        (hasSubexpGrowth_trapFun 0 rm rm)
      have hψ_pos : ∃ x₀ : ℝ, 0 < ψ x₀ := ⟨0, by
        have h1 : ψ 0 = 1 := trapFun_eq_one hrm_pos (by simp [hrm_pos.le])
        linarith⟩
      have hU_pos : ∀ᵐ om ∂μ, IsStrictPositivePath (restrictContinuousToPos (T - δ) (U om)) :=
        wholeLineMildShe_strict_positivity.{u} hα hTδ hJs (trapFun_nonneg 0 rm rm) hψ_pos hU
      let Yind : Ω → ℝ := Em.indicator (fun _ ↦ eps)
      have hYind_m : Measurable[(shiftFiltration ℱ δ) 0] Yind :=
        measurable_const.indicator hEm_meas
      have hYind_bd : ∀ om, |Yind om| ≤ eps := fun om ↦ by
        by_cases h : om ∈ Em
        · rw [show Yind om = eps from indicator_of_mem h _, abs_of_pos heps_pos]
        · rw [show Yind om = 0 from indicator_of_notMem h _, abs_zero]; exact heps_pos.le
      have hYU := hU.toRandomInit.mul_bdd_F0 hJs hYind_m hYind_bd
      have hinit_le : ∀ y : ℝ, ∀ᵐ om ∂μ,
          (Yind om • U om) ⟨0, ⟨le_rfl, hTδ.le⟩⟩ y ≤ Zs om ⟨0, ⟨le_rfl, hTδ.le⟩⟩ y := fun y ↦ by
        filter_upwards [hEm_iff, hZ_nn] with om hiff hnn
        change Yind om * U om ⟨0, ⟨le_rfl, hTδ.le⟩⟩ y ≤ Zs om ⟨0, ⟨le_rfl, hTδ.le⟩⟩ y
        have hZs0 : Zs om ⟨0, ⟨le_rfl, hTδ.le⟩⟩ y = Z om δpt y := by
          dsimp only [Zs]; rw [shiftPathIoc_apply]
          congr 2; exact Subtype.ext (add_zero δ)
        rw [hZs0, hU.init ⟨le_rfl, hTδ.le⟩ om y]
        by_cases hE : om ∈ Em
        · rw [show Yind om = eps from indicator_of_mem hE _]
          exact (hiff.mp hE) y
        · rw [show Yind om = 0 from indicator_of_notMem hE _, zero_mul]
          exact hnn δpt y
      have hcomp := randomInitMildShe_comparison hα hTδ hJs hYU hZshift hinit_le
      filter_upwards [hEm_iff, hU_pos, hcomp, hZ_nn] with om hiff hUpos hle hnn hbox t ht_gt x
      have hFm : om ∈ Fm := fun y ↦ by
        by_cases hy : |y| ≤ eps
        · have hy_in : y ∈ Icc (-eps) eps := abs_le.mp hy
          calc eps * ψ y ≤ eps * 1 := mul_le_mul_of_nonneg_left (trapFun_le_one _ _ _ _) heps_pos.le
            _ = eps := mul_one _
            _ ≤ Z om δpt y := hbox y hy_in
        · have hge : rm + rm ≤ |y - 0| := by
            rw [sub_zero]; dsimp only [rm]; linarith [not_le.mp hy]
          rw [show ψ y = 0 from trapFun_eq_zero hrm_pos hge, mul_zero]
          exact hnn δpt y
      have hEm : om ∈ Em := hiff.mpr hFm
      have hYeq : Yind om = eps := indicator_of_mem hEm _
      let s : Ioc (0 : ℝ) (T - δ) := ⟨t.val - δ, sub_pos.mpr ht_gt, by linarith [t.property.2]⟩
      have hU_gt : 0 < U om ⟨s.val, s.property.1.le, s.property.2⟩ x :=
        (isStrictPositivePath_iff_forall_pos _).mp hUpos s x
      have hZs_eq : Zs om ⟨s.val, s.property.1.le, s.property.2⟩ x = Z om t x := by
        dsimp only [Zs]; rw [shiftPathIoc_apply]
        congr 2; exact Subtype.ext (by dsimp only [s]; ring)
      have hle_t : eps * U om ⟨s.val, s.property.1.le, s.property.2⟩ x ≤ Z om t x := by
        have h1 := hle ⟨s.val, s.property.1.le, s.property.2⟩ x
        change Yind om * U om ⟨s.val, s.property.1.le, s.property.2⟩ x ≤
          Zs om ⟨s.val, s.property.1.le, s.property.2⟩ x at h1
        rwa [hYeq, hZs_eq] at h1
      exact (mul_pos heps_pos hU_gt).trans_le hle_t
    filter_upwards [ae_all_iff.mpr hstep_m] with om hom hpos t ht_gt x
    obtain ⟨r, hr_pos, hr_bd⟩ :=
      Metric.continuousAt_iff.mp (Z om δpt).continuous.continuousAt (Z om δpt 0 / 2) (half_pos hpos)
    obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / r) (2 / Z om δpt 0))
    have hminv_lt_r : ((m : ℝ) + 1)⁻¹ < r := by
      have h1 : 1 / r < (m : ℝ) + 1 := (le_max_left _ _).trans_lt (hm.trans (lt_add_one _))
      rw [inv_lt_comm₀ (by positivity) hr_pos]
      simpa only [one_div] using h1
    have hminv_le_val : ((m : ℝ) + 1)⁻¹ ≤ Z om δpt 0 / 2 := by
      have h1 : 2 / Z om δpt 0 < (m : ℝ) + 1 :=
        (le_max_right _ _).trans_lt (hm.trans (lt_add_one _))
      have h2 := (div_lt_iff₀ hpos).mp h1
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      linarith
    refine hom m (fun y hy ↦ ?_) t ht_gt x
    have hdist : dist y 0 < r := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr hy).trans_lt hminv_lt_r
    have h1 := hr_bd hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  -- For each t₀ = T / (k + 1), show μ {om | ∃ t ≥ t₀, ∃ x, Z om t x ≤ 0} = 0
  let Bad : ℕ → Set Ω := fun k ↦
    {om | ∃ (t : Ioc (0 : ℝ) T), T / ((k : ℝ) + 1) ≤ t.val ∧ ∃ x : ℝ, Z om t x ≤ 0}
  have hBad_null : ∀ k : ℕ, μ (Bad k) = 0 := fun k ↦ by
    let t₀ : ℝ := T / ((k : ℝ) + 1)
    have ht₀_pos : 0 < t₀ := div_pos hT (by positivity)
    have ht₀_le : t₀ ≤ T := div_le_self hT.le (by linarith)
    refine le_antisymm ?_ zero_le
    have hbd_n : ∀ n : ℕ, μ (Bad k) ≤ ENNReal.ofReal (Cnw * √(t₀ / ((n : ℝ) + 2))) := fun n ↦ by
      let δ : ℝ := t₀ / ((n : ℝ) + 2)
      have hδ_pos : 0 < δ := div_pos ht₀_pos (by positivity)
      have hδ_lt_t₀ : δ < t₀ := div_lt_self ht₀_pos (by linarith)
      have hδ_Ioo : δ ∈ Ioo (0 : ℝ) T := ⟨hδ_pos, hδ_lt_t₀.trans_le ht₀_le⟩
      have hδ_Ioc : δ ∈ Ioc (0 : ℝ) T := ⟨hδ_pos, hδ_Ioo.2.le⟩
      have hgood := hprop_δ δ hδ_Ioo
      let Exc : Set Ω := {om | ¬ (0 < Z om ⟨δ, hδ_Ioc⟩ 0 →
        ∀ (t : Ioc (0 : ℝ) T), δ < t.val → ∀ x : ℝ, 0 < Z om t x)}
      have hExc_null : μ Exc = 0 := ae_iff.mp hgood
      have hsub : Bad k ⊆ {om | Z om ⟨δ, hδ_Ioc⟩ 0 ≤ 0} ∪ Exc := by
        rintro om ⟨t, ht_ge, x, hle⟩
        by_cases h0 : Z om ⟨δ, hδ_Ioc⟩ 0 ≤ 0
        · exact Or.inl h0
        · exact Or.inr fun h_imp ↦
            not_lt_of_ge hle (h_imp (lt_of_not_ge h0) t (hδ_lt_t₀.trans_le ht_ge) x)
      calc μ (Bad k)
          ≤ μ ({om | Z om ⟨δ, hδ_Ioc⟩ 0 ≤ 0} ∪ Exc) := measure_mono hsub
        _ ≤ μ {om | Z om ⟨δ, hδ_Ioc⟩ 0 ≤ 0} + μ Exc := measure_union_le _ _
        _ = μ {om | Z om ⟨δ, hδ_Ioc⟩ 0 ≤ 0} := by rw [hExc_null, add_zero]
        _ ≤ ENNReal.ofReal (Cnw * √δ) :=
            narrowWedge_smallTime_nonpos_measure_le hα hJ hZ hM hZ_bd hδ_Ioc
    have hzero : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (Cnw * √(t₀ / ((n : ℝ) + 2)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
      have h1 : Tendsto (fun n : ℕ ↦ t₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      simpa only [Function.comp_def, mul_zero] using h2.const_mul Cnw
    exact ge_of_tendsto hzero (.of_forall hbd_n)
  have hall_null : μ (⋃ k : ℕ, Bad k) = 0 := measure_iUnion_null hBad_null
  have hae : ∀ᵐ om ∂μ, om ∉ ⋃ k : ℕ, Bad k := by
    rw [ae_iff]
    have hset : {om : Ω | ¬ om ∉ ⋃ k : ℕ, Bad k} = ⋃ k : ℕ, Bad k := by
      ext; simp only [mem_ofPred_eq, not_not]
    rwa [hset]
  filter_upwards [hae] with om hom
  rw [isStrictPositivePath_iff_forall_pos]
  intro t x
  by_contra hle
  have hle' : Z om t x ≤ 0 := le_of_not_gt hle
  obtain ⟨k, hk⟩ := exists_nat_gt (T / t.val)
  refine hom (mem_iUnion.mpr ⟨k, t, ?_, x, hle'⟩)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  have h1 := (div_lt_iff₀ t.property.1).mp (hk.trans (lt_add_one (k : ℝ)))
  linarith

/-- **Mueller's strict positivity theorem for narrow-wedge SHE martingale solutions**: transferred
from `narrowWedgeMildShe_strict_positivity` via `narrowWedgeSheMartingale_law_unique`. -/
public theorem narrowWedgeSheMartingale_strict_positivity.{u} {α lam T : ℝ}
    (hα : 0 < α) (hT : 0 < T)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (hZ : IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z) :
    ∀ᵐ om ∂μ, IsStrictPositivePath (Z om) := by
  obtain ⟨Ω₀, mΩ₀, μ₀, _, ℱ₀, W₀, J₀, Z₀, hJ₀, hZ₀⟩ :=
    exists_narrowWedgeMildShe.{u} (lam := lam) hα hT
  have hlaw : μ.map Z = μ₀.map Z₀ :=
    narrowWedgeSheMartingale_law_unique hα hT hZ (hZ₀.toMartingaleSolution hα hT hJ₀)
  let S : Set C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := {F | IsStrictPositivePath F}
  have hS_meas : MeasurableSet S := measurableSet_isStrictPositivePath hT
  have h0_ae : ∀ᵐ om ∂μ₀, IsStrictPositivePath (Z₀ om) :=
    narrowWedgeMildShe_strict_positivity.{u} hα hT hJ₀ hZ₀
  have h0_null : μ₀ (Z₀ ⁻¹' Sᶜ) = 0 := ae_iff.mp h0_ae
  have hZ_null : μ (Z ⁻¹' Sᶜ) = 0 := by
    rw [← Measure.map_apply hZ.measurable hS_meas.compl, hlaw,
      Measure.map_apply hZ₀.measurable hS_meas.compl, h0_null]
  exact ae_iff.mpr hZ_null

end StrictPositivity

end ProbabilityTheory
