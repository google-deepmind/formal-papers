module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildSemiflow
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterGrid
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterIntegrand
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildContinuity
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini

/-!
# Discretization Error Estimate for Trotter Walsh Integrands

This module proves that the cell-averaged Trotter discretization `trotterWalshIntegrand` of any
continuous random-initial mild SHE solution `Z` converges to `lineSheMildIntegrand` in weighted
space-time $L^2$ uniformly in $(m, x)$ as $N \to \infty$.

## Main declarations

* `trotter_hzdisc_err_small`: uniform exponentially weighted $L^2(\nu \otimes \mu)$ smallness
  of `HZdisc - Hcont` for large $N$.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section TrotterErrorEstimate

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma hzdisc_interior_step_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T) {N m k : ℕ} (hmT : m ≤ N + 1) (hkm : k < m)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z) {x : ℝ}
    {C c ε L Llip δ_cont ρ : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hε : 0 < ε) (hL : 0 < L)
    (hLlip_nn : 0 ≤ Llip) (hδ_nn : 0 ≤ δ_cont)
    (hh_one : trotterH T N ≤ 1) (hdt_ρ : trotterDt T N ≤ ρ) (hh_ρ : trotterH T N ≤ ρ)
    (hgrid : L + 1 ≤ ((N : ℝ) + 1) * trotterH T N)
    (hk_lo : ε ≤ trotterTime T N k) (hk_hi : ε ≤ trotterTime T N m - trotterTime T N (k + 1))
    (hLip : ∀ r₁ r₂ u₁ u₂ : ℝ, ε ≤ r₁ → ε ≤ r₂ →
      |lineHeatKernel α r₁ u₁ - lineHeatKernel α r₂ u₂| ≤ Llip * (|r₁ - r₂| + |u₁ - u₂|))
    (hZ_bd : ∀ (t : Icc (0 : ℝ) T) (y : ℝ), MemLp (fun om ↦ Z om t y) 2 μ ∧
      ∫ om, Z om t y ^ 2 ∂μ ≤ C * Real.exp (c * |y|))
    (hZ_uc : ∀ (t₁ t₂ : Icc (0 : ℝ) T), ε ≤ t₁.val → ε ≤ t₂.val →
      ∀ y₁ ∈ Icc (-(L + 1)) (L + 1), ∀ y₂ ∈ Icc (-(L + 1)) (L + 1),
        |t₁.val - t₂.val| ≤ ρ → |y₁ - y₂| ≤ ρ →
          ∫ om, (Z om t₁ y₁ - Z om t₂ y₂) ^ 2 ∂μ ≤ δ_cont) :
    let Zgrid : ℕ → Ω × ℝ → ℝ := fun r p ↦ Z p.1 (trotterIdxTime hT N r) p.2
    let HZdisc := trotterWalshIntegrand T α lam N m Zgrid x
    let Hcont := lineSheMildIntegrand α lam Z (trotterIdxTime hT N m) x
    let Kε : ℝ := (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ))
    ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)), ∫⁻ y in Ioc (-L) L, ∫⁻ om,
        ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
      ENNReal.ofReal (trotterDt T N * (2 * L) * (2 * (lam ^ 2 + 1) *
        ((Llip + 1) ^ 2 * (trotterDt T N + trotterH T N) ^ 2 *
          (C + 1) * Real.exp (c * (L + 1)) + Kε ^ 2 * δ_cont))) := by
  intro Zgrid HZdisc Hcont Kε
  let Δt : ℝ := trotterDt T N
  let h : ℝ := trotterH T N
  have hdt_pos : 0 < Δt := trotterDt_pos hT N
  have hh_pos : 0 < h := trotterH_pos hT N
  have hkT : k ≤ N + 1 := hkm.le.trans hmT
  let tk : Icc (0 : ℝ) T := trotterIdxTime hT N k
  have htk_val : tk.val = trotterTime T N k := trotterIdxTime_val hT hkT
  have htm_val : (trotterIdxTime hT N m).val = trotterTime T N m := trotterIdxTime_val hT hmT
  have htm_tk_ge : ε ≤ trotterTime T N m - trotterTime T N k := by
    have : trotterTime T N k ≤ trotterTime T N (k + 1) := by
      rw [trotterTime_succ]; linarith
    linarith
  have htm_tk_pos : 0 < trotterTime T N m - trotterTime T N k := hε.trans_le htm_tk_ge
  have hZk_m : Measurable (Zgrid k) :=
    (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
      ((((continuous_eval_const tk).measurable.comp hZm).comp measurable_fst).prodMk measurable_snd)
  let B : ℝ := 2 * (lam ^ 2 + 1) * ((Llip + 1) ^ 2 * (Δt + h) ^ 2 *
    (C + 1) * Real.exp (c * (L + 1)) + Kε ^ 2 * δ_cont)
  have hB_nn : 0 ≤ B := by positivity
  have hpt : ∀ s ∈ Ioc (trotterTime T N k) (trotterTime T N (k + 1)), ∀ y ∈ Ioc (-L) L,
      ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
        ENNReal.ofReal B := by
    intro s hs y hy
    have hs_pos : 0 < s := (trotterTime_nonneg hT N k).trans_lt hs.1
    have hs_ge : ε ≤ s := hk_lo.trans hs.1.le
    have hk1_le : trotterTime T N (k + 1) ≤ trotterTime T N m := by
      rw [trotterTime_def, trotterTime_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hdt_pos.le
    have hs_le : s ≤ trotterTime T N m := hs.2.trans hk1_le
    have htm_s_ge : ε ≤ trotterTime T N m - s := by linarith [hs.2]
    have htm_s_pos : 0 < trotterTime T N m - s := hε.trans_le htm_s_ge
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs_pos.le, hs_le.trans (trotterTime_le_T hT hmT)⟩
    let st : Icc (0 : ℝ) T := ⟨s, hsT⟩
    have hy_in_grid : y ∈ Ioc (-(((N : ℝ) + 1) * h)) (((N : ℝ) + 1) * h) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨j₀, hj₀⟩ := (mem_iUnion_trotterCell_iff hT N y).mpr hy_in_grid
    have hHZ_eq : ∀ om, HZdisc (s, y) om = (lam / h) * ∫ y' in trotterCell T N j₀,
        lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y' := by
      intro om
      dsimp only [HZdisc]
      rw [trotterWalshIntegrand_eq_on_Ioc hT N m Zgrid x hkm hs y om,
        Finset.sum_eq_single j₀ (fun j _ hne ↦ indicator_of_notMem
          (Set.disjoint_left.mp (trotterCell_pairwiseDisjoint hT N hne.symm) hj₀) _)
          (fun hn ↦ (hn (Finset.mem_univ _)).elim), indicator_of_mem hj₀]
    have hHc_eq : ∀ om, Hcont (s, y) om =
        lam * lineHeatKernel α (trotterTime T N m - s) (x - y) * Z om st y := by
      intro om; dsimp only [Hcont]
      have hcond : 0 < (s, y).1 ∧ (s, y).1 ≤ (trotterIdxTime hT N m).val :=
        ⟨hs_pos, by rw [htm_val]; exact hs_le⟩
      rw [lineSheMildIntegrand_def, dite_eq_left hcond]
      exact congrArg (fun r ↦ lam * lineHeatKernel α (r - s) (x - y) * Z om st y) htm_val
    have hdiff_sq : ∀ om, (HZdisc (s, y) om - Hcont (s, y) om) ^ 2 ≤
        (lam ^ 2 / h) * ∫ y' in trotterCell T N j₀,
          (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y' -
            lineHeatKernel α (trotterTime T N m - s) (x - y) * Z om st y) ^ 2 := by
      intro om
      have hcont1 : Continuous (fun y' : ℝ ↦
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y') :=
        (continuous_lineHeatKernel_sub_const hα htm_tk_pos x).mul (Z om tk).continuous
      have hint1 : IntegrableOn (fun y' : ℝ ↦
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y')
          (trotterCell T N j₀) := by
        rw [trotterCell_def]
        exact (hcont1.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      let c_val : ℝ := lineHeatKernel α (trotterTime T N m - s) (x - y) * Z om st y
      have hint2 : IntegrableOn (fun _ : ℝ ↦ c_val) (trotterCell T N j₀) :=
        integrableOn_const (by
          rw [trotterCell_def, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      have hc_int : ∫ _y' in trotterCell T N j₀, c_val = h * c_val := by
        rw [setIntegral_const, Measure.real_def, trotterCell_def, Real.volume_Ioc,
          add_sub_cancel_left, ENNReal.toReal_ofReal hh_pos.le, smul_eq_mul]
      have hdiff_eq : HZdisc (s, y) om - Hcont (s, y) om =
          (lam / h) * ∫ y' in trotterCell T N j₀,
            (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y' -
              c_val) := by
        rw [hHZ_eq om, hHc_eq om, integral_sub hint1 hint2, hc_int, mul_sub,
          show (lam / h) * (h * c_val) = lam * c_val by field_simp [hh_pos.ne']]
        dsimp only [c_val]; ring
      have hdiff_cont : Continuous (fun y' : ℝ ↦
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y' -
            c_val) := hcont1.sub continuous_const
      have hsq_int : IntegrableOn (fun y' : ℝ ↦
          (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y' -
            c_val) ^ 2) (trotterCell T N j₀) := by
        rw [trotterCell_def]
        exact ((hdiff_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hcs := (sq_setIntegral_Ioc_le (a := trotterCellLeft T N j₀)
        (b := trotterCellLeft T N j₀ + h) (by linarith)
        hdiff_cont.aestronglyMeasurable (by simpa only [trotterCell_def] using hsq_int)).2
      rw [add_sub_cancel_left] at hcs
      rw [hdiff_eq]
      calc ((lam / h) * ∫ y' in trotterCell T N j₀, _) ^ 2
          = (lam / h) ^ 2 * (∫ y' in trotterCell T N j₀, _) ^ 2 := by ring
        _ ≤ (lam / h) ^ 2 * (h * ∫ y' in trotterCell T N j₀, _) :=
            mul_le_mul_of_nonneg_left (by simpa only [trotterCell_def] using hcs) (sq_nonneg _)
        _ = (lam ^ 2 / h) * ∫ y' in trotterCell T N j₀, _ := by
            rw [← mul_assoc]; congr 1; field_simp [hh_pos.ne']
    have hsplit_y' : ∀ y' ∈ trotterCell T N j₀, ∀ om,
        (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y' -
          lineHeatKernel α (trotterTime T N m - s) (x - y) * Z om st y) ^ 2 ≤
        2 * (Llip ^ 2 * (Δt + h) ^ 2 * (Z om tk y') ^ 2 +
          Kε ^ 2 * (Z om tk y' - Z om st y) ^ 2) := by
      intro y' hy' om
      have hdy : |y' - y| ≤ h := by
        rw [trotterCell_def, mem_Ioc] at hj₀ hy'
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hds : |s - trotterTime T N k| ≤ Δt := by
        rw [trotterTime_succ] at hs
        exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hKdiff : |lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') -
          lineHeatKernel α (trotterTime T N m - s) (x - y)| ≤ Llip * (Δt + h) := by
        have h1 := hLip (trotterTime T N m - trotterTime T N k) (trotterTime T N m - s)
          (x - y') (x - y) htm_tk_ge htm_s_ge
        have hsub1 : |(trotterTime T N m - trotterTime T N k) - (trotterTime T N m - s)| =
            |s - trotterTime T N k| := by congr 1; ring
        have hsub2 : |(x - y') - (x - y)| = |y' - y| := by rw [← abs_neg]; congr 1; ring
        rw [hsub1, hsub2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hLlip_nn)
      have hKbd : lineHeatKernel α (trotterTime T N m - s) (x - y) ≤ Kε := by
        refine (lineHeatKernel_le hα htm_s_pos (x - y)).trans ?_
        dsimp only [Kε]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left htm_s_ge (by positivity)) (by norm_num)
      have hKnn : 0 ≤ lineHeatKernel α (trotterTime T N m - s) (x - y) :=
        lineHeatKernel_nonneg _ _ _
      set A := (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') -
        lineHeatKernel α (trotterTime T N m - s) (x - y)) * Z om tk y'
      set B' := lineHeatKernel α (trotterTime T N m - s) (x - y) * (Z om tk y' - Z om st y)
      have hAB : lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y' -
          lineHeatKernel α (trotterTime T N m - s) (x - y) * Z om st y = A + B' := by
        dsimp only [A, B']; ring
      have hA2 : A ^ 2 ≤ Llip ^ 2 * (Δt + h) ^ 2 * Z om tk y' ^ 2 := by
        rw [show A ^ 2 = |lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') -
            lineHeatKernel α (trotterTime T N m - s) (x - y)| ^ 2 * Z om tk y' ^ 2 by
          dsimp only [A]; rw [mul_pow, sq_abs], ← mul_pow Llip (Δt + h) 2]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hKdiff 2) (sq_nonneg _)
      have hB2 : B' ^ 2 ≤ Kε ^ 2 * (Z om tk y' - Z om st y) ^ 2 := by
        rw [show B' ^ 2 = lineHeatKernel α (trotterTime T N m - s) (x - y) ^ 2 *
            (Z om tk y' - Z om st y) ^ 2 by dsimp only [B']; ring]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hKnn hKbd 2) (sq_nonneg _)
      have h2sq : (A + B') ^ 2 ≤ 2 * A ^ 2 + 2 * B' ^ 2 := by
        have hsq : 0 ≤ (A - B') ^ 2 := sq_nonneg _
        have hid : (A + B') ^ 2 + (A - B') ^ 2 = 2 * A ^ 2 + 2 * B' ^ 2 := by ring
        linarith
      rw [hAB]; linarith
    let g_om : Ω × ℝ → ℝ := fun p ↦
      2 * (Llip ^ 2 * (Δt + h) ^ 2 * (Z p.1 tk p.2) ^ 2 +
        Kε ^ 2 * (Z p.1 tk p.2 - Z p.1 st y) ^ 2)
    have hZst_m : Measurable (fun om : Ω ↦ Z om st y) :=
      ((continuous_eval_const y).comp (continuous_eval_const st)).measurable.comp hZm
    have hg_m : Measurable g_om :=
      measurable_const.mul ((measurable_const.mul (hZk_m.pow_const 2)).add
        (measurable_const.mul ((hZk_m.sub (hZst_m.comp measurable_fst)).pow_const 2)))
    have hpt_om : ∀ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ≤
        ENNReal.ofReal (lam ^ 2 / h) * ∫⁻ y' in trotterCell T N j₀,
          ENNReal.ofReal (g_om (om, y')) := by
      intro om
      have hcont_g : Continuous (fun y' : ℝ ↦ g_om (om, y')) := by
        dsimp only [g_om]
        have h1 : Continuous (fun y' : ℝ ↦ Z om tk y') := (Z om tk).continuous
        fun_prop
      have hint_g : IntegrableOn (fun y' : ℝ ↦ g_om (om, y')) (trotterCell T N j₀) := by
        rw [trotterCell_def]
        exact (hcont_g.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hcont_d : Continuous (fun y' : ℝ ↦
          (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y' -
            lineHeatKernel α (trotterTime T N m - s) (x - y) * Z om st y) ^ 2) :=
        (((continuous_lineHeatKernel_sub_const hα htm_tk_pos x).mul (Z om tk).continuous).sub
          continuous_const).pow 2
      have hint_d : IntegrableOn (fun y' : ℝ ↦
          (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * Z om tk y' -
            lineHeatKernel α (trotterTime T N m - s) (x - y) * Z om st y) ^ 2)
          (trotterCell T N j₀) := by
        rw [trotterCell_def]
        exact (hcont_d.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on hint_d hint_g
        (by rw [trotterCell_def]; exact measurableSet_Ioc)
        (fun y' hy' ↦ hsplit_y' y' hy' om)
      have h1 : (HZdisc (s, y) om - Hcont (s, y) om) ^ 2 ≤
          (lam ^ 2 / h) * ∫ y' in trotterCell T N j₀, g_om (om, y') :=
        (hdiff_sq om).trans (mul_le_mul_of_nonneg_left hmono (by positivity))
      refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal hint_g
          (.of_forall fun _ ↦ by dsimp only [g_om]; positivity)]
    have hy'_bd : ∀ y' ∈ trotterCell T N j₀,
        ∫⁻ om, ENNReal.ofReal (g_om (om, y')) ∂μ ≤
        ENNReal.ofReal (2 * (Llip ^ 2 * (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1)) +
          Kε ^ 2 * δ_cont)) := by
      intro y' hy'
      have hdy : |y' - y| ≤ h := by
        rw [trotterCell_def, mem_Ioc] at hj₀ hy'
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hy'_abs : |y'| ≤ L + 1 := by
        have hy_abs : |y| ≤ L := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        calc |y'| = |(y' - y) + y| := by ring_nf
          _ ≤ |y' - y| + |y| := abs_add_le _ _
          _ ≤ L + 1 := by linarith
      have hy_mem : y ∈ Icc (-(L + 1)) (L + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hy'_mem : y' ∈ Icc (-(L + 1)) (L + 1) := abs_le.mp hy'_abs
      have hdt_abs : |tk.val - st.val| ≤ ρ := by
        rw [htk_val]
        have hs' := hs; rw [trotterTime_succ] at hs'
        have : |trotterTime T N k - s| ≤ Δt :=
          abs_le.mpr ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
        exact this.trans hdt_ρ
      have huc := hZ_uc tk st (by rw [htk_val]; exact hk_lo) hs_ge y' hy'_mem y hy_mem
        hdt_abs (hdy.trans hh_ρ)
      have hbd1 : ∫ om, (Z om tk y') ^ 2 ∂μ ≤ (C + 1) * Real.exp (c * (L + 1)) := by
        calc ∫ om, (Z om tk y') ^ 2 ∂μ ≤ C * Real.exp (c * |y'|) := (hZ_bd tk y').2
          _ ≤ (C + 1) * Real.exp (c * (L + 1)) :=
              mul_le_mul (by linarith) (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hy'_abs hc)) (Real.exp_pos _).le (by linarith)
      have hint1 : Integrable (fun om ↦ Llip ^ 2 * (Δt + h) ^ 2 * (Z om tk y') ^ 2) μ :=
        (hZ_bd tk y').1.integrable_sq.const_mul _
      have hint2 : Integrable (fun om ↦ Kε ^ 2 * (Z om tk y' - Z om st y) ^ 2) μ :=
        ((hZ_bd tk y').1.sub (hZ_bd st y).1).integrable_sq.const_mul _
      have hint_tot : Integrable (fun om ↦ g_om (om, y')) μ := (hint1.add hint2).const_mul 2
      rw [← ofReal_integral_eq_lintegral_ofReal hint_tot
        (.of_forall fun _ ↦ by dsimp only [g_om]; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heval : ∫ om, g_om (om, y') ∂μ =
          2 * (Llip ^ 2 * (Δt + h) ^ 2 * (∫ om, (Z om tk y') ^ 2 ∂μ) +
            Kε ^ 2 * ∫ om, (Z om tk y' - Z om st y) ^ 2 ∂μ) := by
        dsimp only [g_om]
        rw [integral_const_mul, integral_add hint1 hint2, integral_const_mul, integral_const_mul]
      rw [heval]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two
      · calc Llip ^ 2 * (Δt + h) ^ 2 * (∫ om, (Z om tk y') ^ 2 ∂μ)
            ≤ Llip ^ 2 * (Δt + h) ^ 2 * ((C + 1) * Real.exp (c * (L + 1))) :=
              mul_le_mul_of_nonneg_left hbd1 (by positivity)
          _ = Llip ^ 2 * (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1)) := by ring
      · exact mul_le_mul_of_nonneg_left huc (sq_nonneg Kε)
    calc ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ
        ≤ ∫⁻ om, (ENNReal.ofReal (lam ^ 2 / h) * ∫⁻ y' in trotterCell T N j₀,
            ENNReal.ofReal (g_om (om, y'))) ∂μ := lintegral_mono hpt_om
      _ = ENNReal.ofReal (lam ^ 2 / h) * ∫⁻ om, (∫⁻ y' in trotterCell T N j₀,
            ENNReal.ofReal (g_om (om, y'))) ∂μ :=
          lintegral_const_mul _ (Measurable.lintegral_prod_right' hg_m.ennreal_ofReal)
      _ = ENNReal.ofReal (lam ^ 2 / h) * ∫⁻ y' in trotterCell T N j₀, ∫⁻ om,
            ENNReal.ofReal (g_om (om, y')) ∂μ := by
          rw [lintegral_lintegral_swap hg_m.ennreal_ofReal.aemeasurable]
      _ ≤ ENNReal.ofReal (lam ^ 2 / h) * ∫⁻ _y' in trotterCell T N j₀,
            ENNReal.ofReal (2 * (Llip ^ 2 * (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1)) +
              Kε ^ 2 * δ_cont)) :=
          mul_le_mul_of_nonneg_left
            (setLIntegral_mono_ae' (by rw [trotterCell_def]; exact measurableSet_Ioc)
              (.of_forall hy'_bd)) zero_le
      _ = ENNReal.ofReal (lam ^ 2 * (2 * (Llip ^ 2 * (Δt + h) ^ 2 * (C + 1) *
            Real.exp (c * (L + 1)) + Kε ^ 2 * δ_cont))) := by
          rw [setLIntegral_const, trotterCell_def, Real.volume_Ioc, add_sub_cancel_left,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hh_pos.ne']; ring
      _ ≤ ENNReal.ofReal B := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hLsq : Llip ^ 2 ≤ (Llip + 1) ^ 2 :=
            pow_le_pow_left₀ hLlip_nn (by linarith) 2
          have hinner : Llip ^ 2 * (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1)) ≤
              (Llip + 1) ^ 2 * (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1)) := by
            have hfac : 0 ≤ (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1)) := by positivity
            calc Llip ^ 2 * (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1))
                = Llip ^ 2 * ((Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1))) := by ring
              _ ≤ (Llip + 1) ^ 2 * ((Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1))) :=
                  mul_le_mul_of_nonneg_right hLsq hfac
              _ = (Llip + 1) ^ 2 * (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1)) := by ring
          have h1 : 0 ≤ Llip ^ 2 * (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1)) +
              Kε ^ 2 * δ_cont := by positivity
          dsimp only [B]
          calc lam ^ 2 * (2 * (Llip ^ 2 * (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1)) +
                  Kε ^ 2 * δ_cont))
              = 2 * lam ^ 2 * (Llip ^ 2 * (Δt + h) ^ 2 * (C + 1) * Real.exp (c * (L + 1)) +
                  Kε ^ 2 * δ_cont) := by ring
            _ ≤ 2 * (lam ^ 2 + 1) * ((Llip + 1) ^ 2 * (Δt + h) ^ 2 * (C + 1) *
                  Real.exp (c * (L + 1)) + Kε ^ 2 * δ_cont) :=
                mul_le_mul (by linarith) (add_le_add hinner le_rfl) h1 (by positivity)
  calc ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)), ∫⁻ y in Ioc (-L) L, ∫⁻ om,
          ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ
      ≤ ∫⁻ _s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          ∫⁻ _y in Ioc (-L) L, ENNReal.ofReal B :=
        setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun s hs ↦
          setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun y hy ↦ hpt s hs y hy))
    _ = ENNReal.ofReal (Δt * (2 * L) * B) := by
        rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioc, Real.volume_Ioc,
          show L - -L = 2 * L by ring, trotterTime_succ, add_sub_cancel_left,
          ← ENNReal.ofReal_mul hB_nn, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma bdry_sums_inv_sqrt_le {T : ℝ} (hT : 0 < T) {N m : ℕ} (hmT : m ≤ N + 1)
    {ε : ℝ} (hε : 0 < ε) (hdt_le : trotterDt T N ≤ ε) :
    let S_left := (Finset.range m).filter (fun k ↦ trotterTime T N k < ε)
    let S_right := (Finset.range m).filter
      (fun k ↦ trotterTime T N m - trotterTime T N (k + 1) < ε)
    let S_bdry := S_left ∪ S_right
    (∑ k ∈ S_bdry, trotterDt T N / √(trotterTime T N m - trotterTime T N k)) +
      (∑ k ∈ S_bdry, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
        (√(trotterTime T N m - s))⁻¹) ≤ 12 * √ε := by
  intro S_left S_right S_bdry
  let Δt : ℝ := trotterDt T N
  have hdt_pos : 0 < Δt := trotterDt_pos hT N
  have htm_nn : 0 ≤ trotterTime T N m := trotterTime_nonneg hT N m
  have hS_sub : S_bdry ⊆ Finset.range m :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hleft_card : (S_left.card : ℝ) * Δt ≤ 2 * ε := by
    rcases S_left.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]; linarith
    · let km := S_left.max' hne
      have hkm_mem : km ∈ S_left := Finset.max'_mem S_left hne
      have hkm_lt : trotterTime T N km < ε := (Finset.mem_filter.mp hkm_mem).2
      have hsub : S_left ⊆ Finset.range (km + 1) := fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_left k hk))
      have hle : (S_left.card : ℝ) ≤ (km : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      rw [trotterTime_def] at hkm_lt
      calc (S_left.card : ℝ) * Δt ≤ ((km : ℝ) + 1) * Δt :=
            mul_le_mul_of_nonneg_right hle hdt_pos.le
        _ = (km : ℝ) * Δt + Δt := by ring
        _ ≤ 2 * ε := by linarith
  have hright_card : (S_right.card : ℝ) * Δt ≤ 2 * ε := by
    rcases S_right.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]; linarith
    · let km := S_right.min' hne
      have hkm_mem : km ∈ S_right := Finset.min'_mem S_right hne
      have hkm_m : km < m := Finset.mem_range.mp (Finset.mem_filter.mp hkm_mem).1
      have hkm_lt : trotterTime T N m - trotterTime T N (km + 1) < ε :=
        (Finset.mem_filter.mp hkm_mem).2
      have hsub : S_right ⊆ Finset.Ico km m := fun k hk ↦
        Finset.mem_Ico.mpr ⟨Finset.min'_le S_right k hk,
          Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩
      have hcard : S_right.card ≤ m - km := by
        simpa [Nat.card_Ico] using Finset.card_le_card hsub
      have hle : (S_right.card : ℝ) ≤ ((m - km : ℕ) : ℝ) := by exact_mod_cast hcard
      have hsub_t : ((m - km : ℕ) : ℝ) * Δt = trotterTime T N m - trotterTime T N km :=
        (trotterTime_sub N m km hkm_m.le).symm
      rw [trotterTime_succ] at hkm_lt
      calc (S_right.card : ℝ) * Δt ≤ ((m - km : ℕ) : ℝ) * Δt :=
            mul_le_mul_of_nonneg_right hle hdt_pos.le
        _ = trotterTime T N m - trotterTime T N km := hsub_t
        _ ≤ 2 * ε := by linarith
  have hdisc : ∑ k ∈ S_bdry, Δt / √(trotterTime T N m - trotterTime T N k) ≤ 4 * √ε := by
    have hcongr : ∑ k ∈ S_bdry, Δt / √(trotterTime T N m - trotterTime T N k) =
        ∑ k ∈ S_bdry, Δt / √(((m - k : ℕ) : ℝ) * Δt) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [trotterTime_sub N m k (Finset.mem_range.mp (hS_sub hk)).le]
    rw [hcongr]
    have hcard_u : (S_bdry.card : ℝ) * Δt ≤ 4 * ε := by
      have h1 : (S_bdry.card : ℝ) ≤ (S_left.card : ℝ) + (S_right.card : ℝ) := by
        exact_mod_cast Finset.card_union_le S_left S_right
      calc (S_bdry.card : ℝ) * Δt ≤ ((S_left.card : ℝ) + (S_right.card : ℝ)) * Δt :=
            mul_le_mul_of_nonneg_right h1 hdt_pos.le
        _ = (S_left.card : ℝ) * Δt + (S_right.card : ℝ) * Δt := by ring
        _ ≤ 4 * ε := by linarith
    calc ∑ k ∈ S_bdry, Δt / √(((m - k : ℕ) : ℝ) * Δt)
        ≤ 2 * √((S_bdry.card : ℝ) * Δt) := sum_trotter_inv_sqrt_filter_le hdt_pos S_bdry hS_sub
      _ ≤ 2 * √(4 * ε) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard_u) zero_le_two
      _ = 4 * √ε := by
          have h4 : √(4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]; ring
  have hdisj : ∀ (A : Finset ℕ), Set.PairwiseDisjoint (↑A : Set ℕ)
      fun k ↦ Ioc (trotterTime T N k) (trotterTime T N (k + 1)) := fun A k₁ _ k₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro s h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : trotterTime T N (k₁ + 1) ≤ trotterTime T N k₂ := by
        rw [trotterTime_def, trotterTime_def]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hdt_pos.le
      linarith [h1.2, h2.1]
    · have hle : trotterTime T N (k₂ + 1) ≤ trotterTime T N k₁ := by
        rw [trotterTime_def, trotterTime_def]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hdt_pos.le
      linarith [h2.2, h1.1]
  have hint_all : IntegrableOn (fun s : ℝ ↦ (√(trotterTime T N m - s))⁻¹)
      (Ioc 0 (trotterTime T N m)) :=
    (integrableOn_inv_sqrt_sub htm_nn).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hcont_left : ∑ k ∈ S_left, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
      (√(trotterTime T N m - s))⁻¹ ≤ 2 * √(2 * ε) := by
    have hsub_u : (⋃ k ∈ S_left, Ioc (trotterTime T N k) (trotterTime T N (k + 1))) ⊆
        Ioc 0 (min (trotterTime T N m) (2 * ε)) := by
      intro s hs; simp only [mem_iUnion, mem_Ioc] at hs
      rcases hs with ⟨k, hk, h1, h2⟩
      have hkm : k < m := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hlt : trotterTime T N k < ε := (Finset.mem_filter.mp hk).2
      have hk1_m : trotterTime T N (k + 1) ≤ trotterTime T N m := by
        rw [trotterTime_def, trotterTime_def]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hdt_pos.le
      have hk1_e : trotterTime T N (k + 1) ≤ 2 * ε := by rw [trotterTime_succ]; linarith
      exact ⟨(trotterTime_nonneg hT N k).trans_lt h1, le_min (h2.trans hk1_m) (h2.trans hk1_e)⟩
    rw [← integral_biUnion_finset S_left (fun _ _ ↦ measurableSet_Ioc) (hdisj S_left)
      (fun k hk ↦ hint_all.mono_set (Ioc_subset_Ioc (trotterTime_nonneg hT N k) (by
        rw [trotterTime_def, trotterTime_def]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.mem_range.mp (Finset.mem_filter.mp hk).1) hdt_pos.le)))]
    have hmono := setIntegral_mono_set
      (hint_all.mono_set (Ioc_subset_Ioc le_rfl (min_le_left _ _)))
      (.of_forall fun _ ↦ by positivity) (Eventually.of_forall hsub_u)
    calc _ ≤ ∫ s in Ioc 0 (min (trotterTime T N m) (2 * ε)), (√(trotterTime T N m - s))⁻¹ := hmono
      _ ≤ 2 * √(min (trotterTime T N m) (2 * ε) - 0) :=
          integral_Ioc_inv_sqrt_sub_le (le_min htm_nn (by linarith)) (min_le_left _ _)
      _ ≤ 2 * √(2 * ε) := by
          rw [sub_zero]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) zero_le_two
  have hcont_right : ∑ k ∈ S_right, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
      (√(trotterTime T N m - s))⁻¹ ≤ 2 * √(2 * ε) := by
    have hsub_u : (⋃ k ∈ S_right, Ioc (trotterTime T N k) (trotterTime T N (k + 1))) ⊆
        Ioc (max 0 (trotterTime T N m - 2 * ε)) (trotterTime T N m) := by
      intro s hs; simp only [mem_iUnion, mem_Ioc] at hs
      rcases hs with ⟨k, hk, h1, h2⟩
      have hkm : k < m := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hlt : trotterTime T N m - trotterTime T N (k + 1) < ε := (Finset.mem_filter.mp hk).2
      have hk1_m : trotterTime T N (k + 1) ≤ trotterTime T N m := by
        rw [trotterTime_def, trotterTime_def]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hdt_pos.le
      rw [trotterTime_succ] at hlt
      exact ⟨max_lt ((trotterTime_nonneg hT N k).trans_lt h1) (by linarith), h2.trans hk1_m⟩
    rw [← integral_biUnion_finset S_right (fun _ _ ↦ measurableSet_Ioc) (hdisj S_right)
      (fun k hk ↦ hint_all.mono_set (Ioc_subset_Ioc (trotterTime_nonneg hT N k) (by
        rw [trotterTime_def, trotterTime_def]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.mem_range.mp (Finset.mem_filter.mp hk).1) hdt_pos.le)))]
    have hmono := setIntegral_mono_set
      (hint_all.mono_set (Ioc_subset_Ioc (le_max_left _ _) le_rfl))
      (.of_forall fun _ ↦ by positivity) (Eventually.of_forall hsub_u)
    calc _ ≤ ∫ s in Ioc (max 0 (trotterTime T N m - 2 * ε)) (trotterTime T N m),
            (√(trotterTime T N m - s))⁻¹ := hmono
      _ ≤ 2 * √(trotterTime T N m - max 0 (trotterTime T N m - 2 * ε)) :=
          integral_Ioc_inv_sqrt_sub_le (max_le htm_nn (by linarith)) le_rfl
      _ ≤ 2 * √(2 * ε) := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by linarith [le_max_right (0 : ℝ) (trotterTime T N m - 2 * ε)]))
          zero_le_two
  have hcont : ∑ k ∈ S_bdry, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
      (√(trotterTime T N m - s))⁻¹ ≤ 8 * √ε := by
    have hnn : ∀ k, 0 ≤ ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
        (√(trotterTime T N m - s))⁻¹ := fun k ↦
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity
    have hsub_sum : ∑ k ∈ S_bdry, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
        (√(trotterTime T N m - s))⁻¹ ≤
        (∑ k ∈ S_left, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          (√(trotterTime T N m - s))⁻¹) +
        (∑ k ∈ S_right, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          (√(trotterTime T N m - s))⁻¹) := by
      have h1 := Finset.sum_union_inter (s₁ := S_left) (s₂ := S_right)
        (f := fun k ↦ ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          (√(trotterTime T N m - s))⁻¹)
      have h2 : 0 ≤ ∑ k ∈ S_left ∩ S_right,
          ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            (√(trotterTime T N m - s))⁻¹ := Finset.sum_nonneg fun k _ ↦ hnn k
      linarith
    have hsqrt2 : √(2 * ε) ≤ 2 * √ε := by
      rw [Real.sqrt_mul zero_le_two]
      have hle : √(2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg ε)
    linarith
  have _ := hmT
  linarith

public theorem trotter_hzdisc_err_small {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ T J α lam Z)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hZ_bd : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun om ↦ Z om t x) 2 μ ∧
      ∫ om, (Z om t x) ^ 2 ∂μ ≤ C * Real.exp (c * |x|))
    {β₁ : ℝ} (hβ₁ : 0 < β₁) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m ≤ N + 1, 1 ≤ m → ∀ x : ℝ,
      let Zgrid : ℕ → Ω × ℝ → ℝ := fun r p ↦ Z p.1 (trotterIdxTime hT N r) p.2
      let HZdisc := trotterWalshIntegrand T α lam N m Zgrid x
      let Hcont := lineSheMildIntegrand α lam Z (trotterIdxTime hT N m) x
      ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m - (c + 1) * |x|)) *
        ∫⁻ p, ENNReal.ofReal ((HZdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)
          ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤ ENNReal.ofReal η := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let K0 : ℝ := Real.exp (c ^ 2 * α * T / 4) / √(Real.pi * α)
  let K1 : ℝ := Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)
  have hK0_pos : 0 < K0 := by positivity
  have hK1_pos : 0 < K1 := by positivity
  let Cbig : ℝ := 8 * (lam ^ 2 + 1) * (C + 1) * K0 * √T
  have hCbig_pos : 0 < Cbig := by positivity
  let R₀ : ℝ := max 1 (Real.log (Cbig / η) + 1)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR₀_tail : Cbig * Real.exp (-R₀) ≤ η := by
    have hlog : Real.log (Cbig / η) < R₀ := by
      have := le_max_right (1 : ℝ) (Real.log (Cbig / η) + 1); linarith
    have hexp : Cbig / η < Real.exp R₀ := by
      rw [← Real.exp_log (by positivity : 0 < Cbig / η)]
      exact Real.exp_lt_exp.mpr hlog
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos R₀)).mpr (by linarith [(div_lt_iff₀ hη).mp hexp])
  let Cbdry : ℝ := 24 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * R₀)
  have hCbdry_pos : 0 < Cbdry := by positivity
  let ε : ℝ := min (T / 4) ((η / (3 * Cbdry)) ^ 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hbdry_le : Cbdry * √ε ≤ η / 3 := by
    have hsq : √ε ≤ η / (3 * Cbdry) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    calc Cbdry * √ε ≤ Cbdry * (η / (3 * Cbdry)) := mul_le_mul_of_nonneg_left hsq hCbdry_pos.le
      _ = η / 3 := by field_simp [hCbdry_pos.ne']
  let Csp : ℝ := 8 * (lam ^ 2 + 1) * (C + 1) * K1 * Real.exp ((c + 1) * R₀) * √T
  have hCsp_pos : 0 < Csp := by positivity
  let L : ℝ := max (R₀ + 2) (Real.log (3 * Csp / η) + 2)
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsp_le : Csp * Real.exp (-(L - 1)) ≤ η / 3 := by
    have hlog : Real.log (3 * Csp / η) < L - 1 := by
      have := le_max_right (R₀ + 2) (Real.log (3 * Csp / η) + 2); linarith
    have hexp : 3 * Csp / η < Real.exp (L - 1) := by
      rw [← Real.exp_log (by positivity : 0 < 3 * Csp / η)]
      exact Real.exp_lt_exp.mpr hlog
    rw [Real.exp_neg]
    have h1 : 3 * Csp * (Real.exp (L - 1))⁻¹ ≤ η :=
      (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith [(div_lt_iff₀ hη).mp hexp])
    linarith
  obtain ⟨Llip, hLlip_nn, hLip⟩ := abs_lineHeatKernel_sub_le_of_ge hα hε_pos
  let Kε : ℝ := (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ))
  let Cbox_m : ℝ := 2 * T * (2 * L) * (lam ^ 2 + 1) * Kε ^ 2
  have hCbox_m_pos : 0 < Cbox_m := by positivity
  let δ_cont : ℝ := η / (6 * Cbox_m)
  have hδ_pos : 0 < δ_cont := by positivity
  obtain ⟨ρ, hρ_pos, hZ_uc⟩ := randomInitMildShe_L2_unifCont hα hT hJ hZ (K := L + 1)
    hε_pos hδ_pos
  let Cbox_k : ℝ := 2 * T * (2 * L) * (lam ^ 2 + 1) * (Llip + 1) ^ 2 * (C + 1) *
    Real.exp (c * (L + 1))
  have hCbox_k_pos : 0 < Cbox_k := by positivity
  let h_req : ℝ := min 1 (min ρ (min (√ε) (√(η / (24 * Cbox_k)))))
  have hh_req_pos : 0 < h_req :=
    lt_min zero_lt_one (lt_min hρ_pos (lt_min (by positivity) (by positivity)))
  let N₀ : ℕ := max ⌈T / h_req ^ 2⌉₊ ⌈(L + 1) ^ 2 / T⌉₊
  refine ⟨N₀, fun N hN m hmT _ x ↦ ?_⟩
  intro Zgrid HZdisc Hcont
  let Δt : ℝ := trotterDt T N
  let h : ℝ := trotterH T N
  have hdt_pos : 0 < Δt := trotterDt_pos hT N
  have hh_pos : 0 < h := trotterH_pos hT N
  have hh_sq : h ^ 2 = Δt := trotterH_sq hT N
  have hN1_ge1 : T / h_req ^ 2 ≤ (N : ℝ) + 1 := by
    have h1 : ⌈T / h_req ^ 2⌉₊ ≤ N := le_trans (le_max_left _ _) hN
    have h2 : T / h_req ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    linarith
  have hN1_ge2 : (L + 1) ^ 2 / T ≤ (N : ℝ) + 1 := by
    have h1 : ⌈(L + 1) ^ 2 / T⌉₊ ≤ N := le_trans (le_max_right _ _) hN
    have h2 : (L + 1) ^ 2 / T ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    linarith
  have hdt_le_hreq_sq : Δt ≤ h_req ^ 2 := by
    dsimp only [Δt]; rw [trotterDt_def]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr
      (by have := (div_le_iff₀ (by positivity : 0 < h_req ^ 2)).mp hN1_ge1; linarith)
  have hh_le_hreq : h ≤ h_req := by
    have h1 : √Δt ≤ √(h_req ^ 2) := Real.sqrt_le_sqrt hdt_le_hreq_sq
    rwa [Real.sqrt_sq hh_req_pos.le] at h1
  have hh_le_one : h ≤ 1 := hh_le_hreq.trans (min_le_left _ _)
  have hh_le_ρ : h ≤ ρ := hh_le_hreq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdt_le_h : Δt ≤ h := by
    rw [← hh_sq, sq]; exact (mul_le_mul_of_nonneg_right hh_le_one hh_pos.le).trans_eq (one_mul h)
  have hdt_le_ρ : Δt ≤ ρ := hdt_le_h.trans hh_le_ρ
  have hdt_le_ε : Δt ≤ ε := by
    have h1 : h ≤ √ε := hh_le_hreq.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    calc Δt = h ^ 2 := hh_sq.symm
      _ ≤ (√ε) ^ 2 := pow_le_pow_left₀ hh_pos.le h1 2
      _ = ε := Real.sq_sqrt hε_pos.le
  have hdt_h_sq : (Δt + h) ^ 2 ≤ η / (6 * Cbox_k) := by
    have h1 : h ≤ √(η / (24 * Cbox_k)) := hh_le_hreq.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    calc (Δt + h) ^ 2 ≤ (2 * h) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * h ^ 2 := by ring
      _ ≤ 4 * (√(η / (24 * Cbox_k))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh_pos.le h1 2) (by norm_num)
      _ = 4 * (η / (24 * Cbox_k)) := by rw [Real.sq_sqrt (by positivity)]
      _ = η / (6 * Cbox_k) := by field_simp [hCbox_k_pos.ne']; ring
  have hgrid_cov : L + 1 ≤ ((N : ℝ) + 1) * h := by
    have hsq : (L + 1) ^ 2 ≤ (((N : ℝ) + 1) * h) ^ 2 := by
      rw [mul_pow, hh_sq]; dsimp only [Δt]; rw [trotterDt_def]
      have hne : (N : ℝ) + 1 ≠ 0 := by positivity
      calc (L + 1) ^ 2 ≤ T * ((N : ℝ) + 1) := by
            have := (div_le_iff₀ hT).mp hN1_ge2; linarith
        _ = ((N : ℝ) + 1) ^ 2 * (T / ((N : ℝ) + 1)) := by field_simp [hne]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt
  have hZgrid_m : ∀ k, Measurable (Zgrid k) := fun k ↦
    (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
      ((((continuous_eval_const (trotterIdxTime hT N k)).measurable.comp hZ.measurable).comp
        measurable_fst).prodMk measurable_snd)
  have hHZdisc_m : Measurable (Function.uncurry HZdisc) :=
    measurable_trotterWalshIntegrand N m (fun k _ ↦ hZgrid_m k) x
  have hHcont_m : Measurable (Function.uncurry Hcont) :=
    measurable_lineSheMildIntegrand α lam hZ.measurable (trotterIdxTime hT N m) x
  have hdiff_m : Measurable (Function.uncurry (fun z om ↦ HZdisc z om - Hcont z om)) :=
    hHZdisc_m.sub hHcont_m
  have htm_val : (trotterIdxTime hT N m).val = trotterTime T N m := trotterIdxTime_val hT hmT
  have hpart := lintegral_time_partition_eq (μ := μ) (D := fun z om ↦ HZdisc z om - Hcont z om) hT
    hdiff_m fun s hs hnot y om ↦ by
      have hgt : trotterTime T N m < s := by
        by_contra hle; exact hnot ⟨hs, le_of_not_gt hle⟩
      have h1 : HZdisc (s, y) om = 0 := trotterWalshIntegrand_eq_zero_of_gt hT N m Zgrid x hgt y om
      have h2 : Hcont (s, y) om = 0 := by
        dsimp only [Hcont]
        rw [lineSheMildIntegrand_def, dite_eq_right (fun h ↦ not_lt.mpr (htm_val ▸ h.2) hgt)]
      rw [h1, h2, sub_zero]
  have hstep_bd : ∀ k (hkm : k < m) (w : ℝ) (hw : 0 ≤ w) (Bfac : ℝ) (hBfac : 0 ≤ Bfac)
      (S_y : Set ℝ) (hSm : MeasurableSet S_y)
      (hcell_w : ∀ j : Fin (2 * (N + 1)), (trotterCell T N j ∩ S_y).Nonempty →
        ∀ y' ∈ trotterCell T N j, C * Real.exp (c * |y'|) ≤ Bfac * Real.exp (w * |y'|))
      (hy_w : ∀ y ∈ S_y, C * Real.exp (c * |y|) ≤ Bfac * Real.exp (w * |y|)),
      ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)), ∫⁻ y in S_y, ∫⁻ om,
          ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
        ENNReal.ofReal (2 * (lam ^ 2 + 1) * Bfac *
          (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp (w * |x|) *
          (Δt / √(trotterTime T N m - trotterTime T N k) +
            ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
              (√(trotterTime T N m - s))⁻¹)) := by
    intro k hkm w hw Bfac hBfac S_y hSm hcell_w hy_w
    have h1 := trotterWalshIntegrand_step_le (lam := lam) hα hT hmT hkm (hZgrid_m k) x hw hBfac
      (S_y := S_y) fun j hne y' hy' ↦ ⟨(hZ_bd _ y').1, (hZ_bd _ y').2.trans (hcell_w j hne y' hy')⟩
    have h2 := hcont_step_le (lam := lam) hα hT hmT hkm hw hBfac hSm hZ_bd hy_w (x := x)
    have h3 := lintegral_triple_sub_sq_le (μ := μ) hHZdisc_m hHcont_m
      (S_s := Ioc (trotterTime T N k) (trotterTime T N (k + 1))) (S_y := S_y)
    have hcomb : 2 * ENNReal.ofReal (lam ^ 2 * Bfac *
          (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp (w * |x|) *
          (Δt / √(trotterTime T N m - trotterTime T N k))) +
        2 * ENNReal.ofReal (lam ^ 2 * Bfac *
          (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp (w * |x|) *
          ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            (√(trotterTime T N m - s))⁻¹) ≤
        ENNReal.ofReal (2 * (lam ^ 2 + 1) * Bfac *
          (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp (w * |x|) *
          (Δt / √(trotterTime T N m - trotterTime T N k) +
            ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
              (√(trotterTime T N m - s))⁻¹)) := by
      have hi_nn : 0 ≤ ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          (√(trotterTime T N m - s))⁻¹ :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity
      have hd_nn : 0 ≤ Δt / √(trotterTime T N m - trotterTime T N k) := by positivity
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set d_i := Δt / √(trotterTime T N m - trotterTime T N k) +
        ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)), (√(trotterTime T N m - s))⁻¹
      have hfac_nn : 0 ≤ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
          Real.exp (w * |x|) * d_i := by positivity
      calc 2 * (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
              Real.exp (w * |x|) * (Δt / √(trotterTime T N m - trotterTime T N k))) +
            2 * (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
              Real.exp (w * |x|) * ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                (√(trotterTime T N m - s))⁻¹)
          = lam ^ 2 * (2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
              Real.exp (w * |x|) * d_i) := by dsimp only [d_i]; ring
        _ ≤ (lam ^ 2 + 1) * (2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
              Real.exp (w * |x|) * d_i) := mul_le_mul_of_nonneg_right (by linarith) hfac_nn
        _ = 2 * (lam ^ 2 + 1) * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
              Real.exp (w * |x|) * d_i := by ring
    exact h3.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 zero_le)
      (mul_le_mul_of_nonneg_left h2 zero_le)).trans hcomb)
  have hsum_all_le : (∑ k ∈ Finset.range m, Δt / √(trotterTime T N m - trotterTime T N k)) +
      (∑ k ∈ Finset.range m, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
        (√(trotterTime T N m - s))⁻¹) ≤ 4 * √T := by
    have htm_le : trotterTime T N m ≤ T := trotterTime_le_T hT hmT
    have htm_nn : 0 ≤ trotterTime T N m := trotterTime_nonneg hT N m
    have h1 : ∑ k ∈ Finset.range m, Δt / √(trotterTime T N m - trotterTime T N k) ≤ 2 * √T := by
      have hcongr : ∑ k ∈ Finset.range m, Δt / √(trotterTime T N m - trotterTime T N k) =
          ∑ k ∈ Finset.range m, Δt / √(((m - k : ℕ) : ℝ) * Δt) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [trotterTime_sub N m k (Finset.mem_range.mp hk).le]
      rw [hcongr]
      calc _ ≤ 2 * √(((Finset.range m).card : ℝ) * Δt) :=
            sum_trotter_inv_sqrt_filter_le hdt_pos (Finset.range m) Subset.rfl
        _ = 2 * √(trotterTime T N m) := by rw [Finset.card_range, trotterTime_def]
        _ ≤ 2 * √T := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htm_le) zero_le_two
    have h2 : ∑ k ∈ Finset.range m, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
        (√(trotterTime T N m - s))⁻¹ ≤ 2 * √T := by
      have hint_all : IntegrableOn (fun s : ℝ ↦ (√(trotterTime T N m - s))⁻¹)
          (Ioc 0 (trotterTime T N m)) :=
        (integrableOn_inv_sqrt_sub htm_nn).congr_set_ae Ioo_ae_eq_Ioc.symm
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ)
          fun k ↦ Ioc (trotterTime T N k) (trotterTime T N (k + 1)) := fun k₁ _ k₂ _ hne ↦ by
        dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro s ha hb
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : trotterTime T N (k₁ + 1) ≤ trotterTime T N k₂ := by
            rw [trotterTime_def, trotterTime_def]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hdt_pos.le
          linarith [ha.2, hb.1]
        · have hle : trotterTime T N (k₂ + 1) ≤ trotterTime T N k₁ := by
            rw [trotterTime_def, trotterTime_def]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hdt_pos.le
          linarith [hb.2, ha.1]
      have hsub_u : (⋃ k ∈ Finset.range m, Ioc (trotterTime T N k) (trotterTime T N (k + 1))) ⊆
          Ioc 0 (trotterTime T N m) := by
        intro s hs; simp only [mem_iUnion, mem_Ioc, Finset.mem_range] at hs
        rcases hs with ⟨k, hkm, ha, hb⟩
        have hk1 : trotterTime T N (k + 1) ≤ trotterTime T N m := by
          rw [trotterTime_def, trotterTime_def]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hdt_pos.le
        exact ⟨(trotterTime_nonneg hT N k).trans_lt ha, hb.trans hk1⟩
      rw [← integral_biUnion_finset (Finset.range m) (fun _ _ ↦ measurableSet_Ioc) hdisj
        (fun k hk ↦ hint_all.mono_set (Ioc_subset_Ioc (trotterTime_nonneg hT N k) (by
          rw [trotterTime_def, trotterTime_def]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hk) hdt_pos.le)))]
      calc _ ≤ ∫ s in Ioc 0 (trotterTime T N m), (√(trotterTime T N m - s))⁻¹ :=
            setIntegral_mono_set hint_all (.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall hsub_u)
        _ ≤ 2 * √(trotterTime T N m - 0) := integral_Ioc_inv_sqrt_sub_le htm_nn le_rfl
        _ ≤ 2 * √T := by
            rw [sub_zero]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htm_le) zero_le_two
    linarith
  have hrew : (∫⁻ p, ENNReal.ofReal ((HZdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)
      ∂(posHalfLineSpaceTimeMeasure.prod μ)) =
      ∑ k ∈ Finset.range m, ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
        ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ := hpart
  rw [hrew]
  by_cases hx_big : R₀ ≤ |x|
  · -- Large |x| case: crude bound times exp(-R₀) ≤ η
    have hsum_crude : ∑ k ∈ Finset.range m,
          ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
        ENNReal.ofReal (Cbig * Real.exp (c * |x|)) := by
      have hterm : ∀ k ∈ Finset.range m,
          ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
          ENNReal.ofReal (2 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * |x|) *
            (Δt / √(trotterTime T N m - trotterTime T N k) +
              ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                (√(trotterTime T N m - s))⁻¹)) := fun k hk ↦ by
        have h := hstep_bd k (Finset.mem_range.mp hk) c hc (C + 1) (by positivity)
          Set.univ MeasurableSet.univ
          (fun _ _ y' _ ↦ mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
          (fun y _ ↦ mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
        simpa only [Measure.restrict_univ] using h
      calc _ ≤ ∑ k ∈ Finset.range m, ENNReal.ofReal
              (2 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * |x|) *
                (Δt / √(trotterTime T N m - trotterTime T N k) +
                  ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                    (√(trotterTime T N m - s))⁻¹)) := Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (∑ k ∈ Finset.range m,
              2 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * |x|) *
                (Δt / √(trotterTime T N m - trotterTime T N k) +
                  ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                    (√(trotterTime T N m - s))⁻¹)) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (by positivity)
              (add_nonneg (by positivity)
                (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity))).symm
        _ ≤ ENNReal.ofReal (Cbig * Real.exp (c * |x|)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            refine ENNReal.ofReal_le_ofReal ?_
            calc 2 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * |x|) * _
                ≤ 2 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * |x|) * (4 * √T) :=
                  mul_le_mul_of_nonneg_left hsum_all_le (by positivity)
              _ = Cbig * Real.exp (c * |x|) := by dsimp only [Cbig]; ring
    calc ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m - (c + 1) * |x|)) * _
        ≤ ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m - (c + 1) * |x|)) *
            ENNReal.ofReal (Cbig * Real.exp (c * |x|)) :=
          mul_le_mul_of_nonneg_left hsum_crude zero_le
      _ = ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m - (c + 1) * |x|) *
            (Cbig * Real.exp (c * |x|))) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ ≤ ENNReal.ofReal η := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.exp (-β₁ * trotterTime T N m - (c + 1) * |x|) *
              (Cbig * Real.exp (c * |x|)) =
              Cbig * Real.exp (-β₁ * trotterTime T N m - |x|) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          rw [h1]
          have h2 : -β₁ * trotterTime T N m - |x| ≤ -R₀ := by
            have := mul_nonneg hβ₁.le (trotterTime_nonneg hT N m); linarith
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hCbig_pos.le).trans hR₀_tail
  · -- Small |x| < R₀ case: split range m into S_bdry and S_int
    have hx_le : |x| ≤ R₀ := le_of_not_ge hx_big
    let S_left := (Finset.range m).filter (fun k ↦ trotterTime T N k < ε)
    let S_right := (Finset.range m).filter
      (fun k ↦ trotterTime T N m - trotterTime T N (k + 1) < ε)
    let S_bdry := S_left ∪ S_right
    let S_int := Finset.range m \ S_bdry
    have hS_bdry_sub : S_bdry ⊆ Finset.range m :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsplit_sum : ∀ f : ℕ → ℝ≥0∞, ∑ k ∈ Finset.range m, f k =
        (∑ k ∈ S_bdry, f k) + ∑ k ∈ S_int, f k := fun f ↦ by
      rw [← Finset.sum_union (Finset.disjoint_sdiff (s := S_bdry) (t := Finset.range m)),
        Finset.union_sdiff_of_subset hS_bdry_sub]
    have hbdry_tot : ∑ k ∈ S_bdry,
          ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
        ENNReal.ofReal (η / 3) := by
      have hterm : ∀ k ∈ S_bdry,
          ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
          ENNReal.ofReal (2 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * R₀) *
            (Δt / √(trotterTime T N m - trotterTime T N k) +
              ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                (√(trotterTime T N m - s))⁻¹)) := fun k hk ↦ by
        have h := hstep_bd k (Finset.mem_range.mp (hS_bdry_sub hk)) c hc (C + 1) (by positivity)
          Set.univ MeasurableSet.univ
          (fun _ _ y' _ ↦ mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
          (fun y _ ↦ mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
        simp only [Measure.restrict_univ] at h
        refine h.trans (ENNReal.ofReal_le_ofReal ?_)
        have hexp : Real.exp (c * |x|) ≤ Real.exp (c * R₀) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_le hc)
        have hsum_nn : 0 ≤ Δt / √(trotterTime T N m - trotterTime T N k) +
            ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
              (√(trotterTime T N m - s))⁻¹ :=
          add_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by positivity)) hsum_nn
      calc _ ≤ ∑ k ∈ S_bdry, ENNReal.ofReal
              (2 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * R₀) *
                (Δt / √(trotterTime T N m - trotterTime T N k) +
                  ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                    (√(trotterTime T N m - s))⁻¹)) := Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (2 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * R₀) *
              ((∑ k ∈ S_bdry, Δt / √(trotterTime T N m - trotterTime T N k)) +
                ∑ k ∈ S_bdry, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                  (√(trotterTime T N m - s))⁻¹)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (by positivity)
              (add_nonneg (by positivity)
                (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity)),
              ← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ ENNReal.ofReal (η / 3) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hb := bdry_sums_inv_sqrt_le hT hmT hε_pos hdt_le_ε
            calc 2 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * R₀) * _
                ≤ 2 * (lam ^ 2 + 1) * (C + 1) * K0 * Real.exp (c * R₀) * (12 * √ε) :=
                  mul_le_mul_of_nonneg_left hb (by positivity)
              _ = Cbdry * √ε := by dsimp only [Cbdry]; ring
              _ ≤ η / 3 := hbdry_le
    -- Split spatial integral on S_int into Ioc (-L) L and (Ioc (-L) L)ᶜ
    have hspat_split : ∀ k ∈ S_int,
        ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ =
        (∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          ∫⁻ y in Ioc (-L) L, ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ) +
        (∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          ∫⁻ y in (Ioc (-L) L)ᶜ,
            ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ) := by
      intro k _
      have hDm2 : Measurable (fun p : (ℝ × ℝ) × Ω ↦
          ENNReal.ofReal ((HZdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)) :=
        (hdiff_m.pow_const 2).ennreal_ofReal
      have hmy : Measurable (fun z : ℝ × ℝ ↦
          ∫⁻ om, ENNReal.ofReal ((HZdisc z om - Hcont z om) ^ 2) ∂μ) :=
        Measurable.lintegral_prod_right' hDm2
      have hys : ∀ s, ∫⁻ y : ℝ, ∫⁻ om,
          ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ =
          (∫⁻ y in Ioc (-L) L,
            ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ) +
          (∫⁻ y in (Ioc (-L) L)ᶜ,
            ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ) := fun s ↦
        (lintegral_add_compl _ measurableSet_Ioc).symm
      simp_rw [hys]
      exact lintegral_add_left (Measurable.lintegral_prod_right' hmy) _
    have hint_in : ∑ k ∈ S_int,
          ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            ∫⁻ y in Ioc (-L) L, ∫⁻ om,
              ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
        ENNReal.ofReal (η / 3) := by
      let B : ℝ := 2 * (lam ^ 2 + 1) * ((Llip + 1) ^ 2 * (Δt + h) ^ 2 *
        (C + 1) * Real.exp (c * (L + 1)) + Kε ^ 2 * δ_cont)
      have hterm : ∀ k ∈ S_int,
          ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            ∫⁻ y in Ioc (-L) L, ∫⁻ om,
              ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
          ENNReal.ofReal (Δt * (2 * L) * B) := fun k hk ↦ by
        have hkm : k < m := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
        have hnot : k ∉ S_bdry := (Finset.mem_sdiff.mp hk).2
        have hnl : ¬ trotterTime T N k < ε := fun hlt ↦
          hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm, hlt⟩))
        have hnr : ¬ trotterTime T N m - trotterTime T N (k + 1) < ε := fun hlt ↦
          hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm, hlt⟩))
        exact hzdisc_interior_step_le hα hT hmT hkm hZ.measurable hC hc hε_pos hL_pos
          hLlip_nn hδ_pos.le hh_le_one hdt_le_ρ hh_le_ρ hgrid_cov (not_lt.mp hnl) (not_lt.mp hnr)
          hLip hZ_bd hZ_uc
      calc _ ≤ ∑ _k ∈ S_int, ENNReal.ofReal (Δt * (2 * L) * B) := Finset.sum_le_sum hterm
        _ = ENNReal.ofReal ((S_int.card : ℝ) * (Δt * (2 * L) * B)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (η / 3) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hcard_le : (S_int.card : ℝ) * Δt ≤ T := by
              have h1 : (S_int.card : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans
                  (by simp : (Finset.range m).card ≤ m)
              calc (S_int.card : ℝ) * Δt ≤ (m : ℝ) * Δt :=
                    mul_le_mul_of_nonneg_right h1 hdt_pos.le
                _ = trotterTime T N m := (trotterTime_def T N m).symm
                _ ≤ T := trotterTime_le_T hT hmT
            have hB_nn : 0 ≤ B := by positivity
            have hmul_le : (S_int.card : ℝ) * (Δt * (2 * L) * B) ≤ T * (2 * L) * B := by
              have h1 : (S_int.card : ℝ) * (Δt * (2 * L) * B) =
                  ((S_int.card : ℝ) * Δt) * ((2 * L) * B) := by ring
              rw [h1]
              calc _ ≤ T * ((2 * L) * B) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
                _ = T * (2 * L) * B := by ring
            have hTB : T * (2 * L) * B = Cbox_k * (Δt + h) ^ 2 + Cbox_m * δ_cont := by
              dsimp only [B, Cbox_k, Cbox_m]; ring
            have h1 : Cbox_k * (Δt + h) ^ 2 ≤ η / 6 := by
              calc Cbox_k * (Δt + h) ^ 2 ≤ Cbox_k * (η / (6 * Cbox_k)) :=
                    mul_le_mul_of_nonneg_left hdt_h_sq hCbox_k_pos.le
                _ = η / 6 := by field_simp [hCbox_k_pos.ne']
            have h2 : Cbox_m * δ_cont = η / 6 := by
              dsimp only [δ_cont]; field_simp [hCbox_m_pos.ne']
            linarith
    have hint_out : ∑ k ∈ S_int,
          ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            ∫⁻ y in (Ioc (-L) L)ᶜ,
              ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
        ENNReal.ofReal (η / 3) := by
      let Bfac : ℝ := (C + 1) * Real.exp (-(L - 1))
      have hterm : ∀ k ∈ S_int,
          ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            ∫⁻ y in (Ioc (-L) L)ᶜ,
              ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
          ENNReal.ofReal (2 * (lam ^ 2 + 1) * Bfac * K1 * Real.exp ((c + 1) * R₀) *
            (Δt / √(trotterTime T N m - trotterTime T N k) +
              ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                (√(trotterTime T N m - s))⁻¹)) := fun k hk ↦ by
        have hkm : k < m := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
        have hcell_w : ∀ j : Fin (2 * (N + 1)), (trotterCell T N j ∩ (Ioc (-L) L)ᶜ).Nonempty →
            ∀ y' ∈ trotterCell T N j,
              C * Real.exp (c * |y'|) ≤ Bfac * Real.exp ((c + 1) * |y'|) := by
          intro j ⟨y₀, hy₀_c, hy₀_o⟩ y' hy'
          have hy₀_abs : L ≤ |y₀| := by
            simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hy₀_o
            rcases hy₀_o with hlo | hhi
            · linarith [neg_le_abs y₀]
            · exact hhi.le.trans (le_abs_self y₀)
          have hdy : |y' - y₀| ≤ 1 := by
            rw [trotterCell_def, mem_Ioc] at hy₀_c hy'
            exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hh_le_one
          have hy'_abs : L - 1 ≤ |y'| := by
            have : |y₀| ≤ |y' - y₀| + |y'| := by
              calc |y₀| = |(y₀ - y') + y'| := by ring_nf
                _ ≤ |y₀ - y'| + |y'| := abs_add_le _ _
                _ = |y' - y₀| + |y'| := by rw [abs_sub_comm]
            linarith
          dsimp only [Bfac]
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul (by linarith)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by linarith)
        have hy_w : ∀ y ∈ (Ioc (-L) L)ᶜ,
            C * Real.exp (c * |y|) ≤ Bfac * Real.exp ((c + 1) * |y|) := by
          intro y hy
          have hy_abs : L ≤ |y| := by
            simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hy
            rcases hy with hlo | hhi
            · linarith [neg_le_abs y]
            · exact hhi.le.trans (le_abs_self y)
          dsimp only [Bfac]
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul (by linarith)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by linarith)
        have h := hstep_bd k hkm (c + 1) (by positivity) Bfac (by positivity)
          (Ioc (-L) L)ᶜ measurableSet_Ioc.compl hcell_w hy_w
        refine h.trans (ENNReal.ofReal_le_ofReal ?_)
        have hexp : Real.exp ((c + 1) * |x|) ≤ Real.exp ((c + 1) * R₀) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_le (by positivity))
        have hsum_nn : 0 ≤ Δt / √(trotterTime T N m - trotterTime T N k) +
            ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
              (√(trotterTime T N m - s))⁻¹ :=
          add_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by positivity)) hsum_nn
      calc _ ≤ ∑ k ∈ S_int, ENNReal.ofReal
              (2 * (lam ^ 2 + 1) * Bfac * K1 * Real.exp ((c + 1) * R₀) *
                (Δt / √(trotterTime T N m - trotterTime T N k) +
                  ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                    (√(trotterTime T N m - s))⁻¹)) := Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (2 * (lam ^ 2 + 1) * Bfac * K1 * Real.exp ((c + 1) * R₀) *
              ((∑ k ∈ S_int, Δt / √(trotterTime T N m - trotterTime T N k)) +
                ∑ k ∈ S_int, ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                  (√(trotterTime T N m - s))⁻¹)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (by positivity)
              (add_nonneg (by positivity)
                (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity)),
              ← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ ENNReal.ofReal (η / 3) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hsub1 : ∑ k ∈ S_int, Δt / √(trotterTime T N m - trotterTime T N k) ≤
                ∑ k ∈ Finset.range m, Δt / √(trotterTime T N m - trotterTime T N k) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
            have hsub2 : ∑ k ∈ S_int,
                  ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                    (√(trotterTime T N m - s))⁻¹ ≤
                ∑ k ∈ Finset.range m,
                  ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
                    (√(trotterTime T N m - s))⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
                setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity
            calc _ ≤ 2 * (lam ^ 2 + 1) * Bfac * K1 * Real.exp ((c + 1) * R₀) * (4 * √T) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = Csp * Real.exp (-(L - 1)) := by dsimp only [Csp, Bfac]; ring
              _ ≤ η / 3 := hsp_le
    have hsum_tot : ∑ k ∈ Finset.range m,
          ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((HZdisc (s, y) om - Hcont (s, y) om) ^ 2) ∂μ ≤
        ENNReal.ofReal η := by
      rw [hsplit_sum, Finset.sum_congr rfl hspat_split, Finset.sum_add_distrib]
      calc _ ≤ ENNReal.ofReal (η / 3) + (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) :=
            add_le_add hbdry_tot (add_le_add hint_in hint_out)
        _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hwt_le : ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m - (c + 1) * |x|)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
      have h1 : 0 ≤ β₁ * trotterTime T N m := mul_nonneg hβ₁.le (trotterTime_nonneg hT N m)
      have h2 : 0 ≤ (c + 1) * |x| := mul_nonneg (by positivity) (abs_nonneg x)
      linarith
    calc _ ≤ 1 * ENNReal.ofReal η := mul_le_mul' hwt_le hsum_tot
      _ = ENNReal.ofReal η := one_mul _

end TrotterErrorEstimate

end ProbabilityTheory
