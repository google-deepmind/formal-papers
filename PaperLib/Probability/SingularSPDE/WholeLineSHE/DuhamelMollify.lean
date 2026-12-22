module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.PosMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelCutoff
import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelStep
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMoments

/-!
# Full-Line Positive-Time Mollified Duhamel Identity

This module establishes Step 2 of the weak-to-mild Duhamel argument: sending the spatial cutoff
radius $R = n + 1 \to \infty$ in `step1_trunc_duhamel` under an exponential second-moment growth
bound yields the full-line mollified Duhamel identity on $[a, t] \subset (0, T]$ for every
$\delta > 0$ and $x \in \mathbb{R}$.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory

private lemma integrable_tail_ite {g : ℝ → ℝ} (hg : Integrable g) (R : ℝ) :
    Integrable (fun y : ℝ ↦ if R ≤ |y| then g y else 0) :=
  (hg.indicator (measurableSet_le measurable_const continuous_abs.measurable)).congr
    (.of_forall fun y ↦ by
      by_cases h : R ≤ |y|
      · exact (indicator_of_mem h g).trans (ite_eq_left h).symm
      · exact (indicator_of_notMem h g).trans (ite_eq_right h).symm)

private lemma tendsto_integral_tail_of_integrable {g : ℝ → ℝ} (hg : Integrable g)
    (hg_nn : ∀ y, 0 ≤ g y) :
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ, if (n : ℝ) + 1 ≤ |y| then g y else 0) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (f := fun _ : ℝ ↦ (0 : ℝ)) g
    (fun n ↦ (integrable_tail_ite hg ((n : ℝ) + 1)).aestronglyMeasurable) hg
    (fun n ↦ .of_forall fun y ↦ by
      by_cases h : (n : ℝ) + 1 ≤ |y|
      · rw [ite_eq_left h, Real.norm_eq_abs, abs_of_nonneg (hg_nn y)]
      · rw [ite_eq_right h, norm_zero]; exact hg_nn y)
    (.of_forall fun y ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.floor |y| + 1) fun n hn ↦ by
      have hlt : |y| < (n : ℝ) + 1 := by
        have h1 : (Nat.floor |y| + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Nat.lt_floor_add_one |y|]
      rw [ite_eq_right (not_le.mpr hlt)])
  rwa [integral_zero] at h

section Step2FullLineDuhamel

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **Full-line positive-time mollified Duhamel identity**: for any positive-time SHE martingale
solution `Z` satisfying the Walsh martingale representation and an exponential $L^2$-growth bound
on $[a, t]$, letting $R \to \infty$ in the truncated backward heat-kernel test yields the full-line
mollified Duhamel identity on $[a, t]$ for every $\delta > 0$ and $x \in \mathbb{R}$. -/
public theorem duhamel_posTime_mollified {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hα : 0 < α) (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (hRep : ∀ (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b ≤ T) (φ : ℝ → ℝ)
      (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ),
      let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
        if h : z.1 ∈ Ioc a b then lam * Z om ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2 else 0
      IsLinePredictableWalshIntegrand μ ℱ T H ∧ shePosLinearMartingale α a Z φ b =ᵐ[μ] J H)
    {a t δ x C c : ℝ} (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ T) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hbd : ∀ (s : Ioc (0 : ℝ) T), a ≤ s.val → s.val ≤ t → ∀ y : ℝ,
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * Real.exp (c * |y|)) :
    let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
      if h : z.1 ∈ Ioc a t then
        lam * Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 * lineHeatKernel α (t + δ - z.1) (x - z.2)
      else 0
    IsLinePredictableWalshIntegrand μ ℱ T H ∧
    Integrable (fun om ↦ ∫ y, Z om ⟨t, ha.trans_le hat, ht⟩ y * lineHeatKernel α δ (x - y)) μ ∧
    Integrable (fun om ↦ ∫ y, Z om ⟨a, ha, hat.trans ht⟩ y *
      lineHeatKernel α (t + δ - a) (x - y)) μ ∧
    (fun om ↦ (∫ y, Z om ⟨t, ha.trans_le hat, ht⟩ y * lineHeatKernel α δ (x - y)) -
      ∫ y, Z om ⟨a, ha, hat.trans ht⟩ y * lineHeatKernel α (t + δ - a) (x - y)) =ᵐ[μ] J H := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  have ht_pos : 0 < t := ha.trans_le hat
  let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
    if h : z.1 ∈ Ioc a t then
      lam * Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 * lineHeatKernel α (t + δ - z.1) (x - z.2)
    else 0
  let Rseq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hRge1 : ∀ n, 1 ≤ Rseq n := fun n ↦ by
    dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hRpos : ∀ n, 0 < Rseq n := fun n ↦ lt_of_lt_of_le zero_lt_one (hRge1 n)
  let Hn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z om ↦
    if h : z.1 ∈ Ioc a t then
      lam * Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 * truncHeatPhi α t δ x (Rseq n) z.1 z.2
    else 0
  -- Step 1 for each R = n + 1
  have hstep1 : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (Hn n) ∧
      (fun om ↦ lineSpatialPairing (Z om ⟨t, ht_pos, ht⟩) (truncHeatPhi α t δ x (Rseq n) t) -
        lineSpatialPairing (Z om ⟨a, ha, hat.trans ht⟩) (truncHeatPhi α t δ x (Rseq n) a) -
        ∫ s in a..t, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
          (truncHeatErr α t δ x (Rseq n) s)) =ᵐ[μ] J (Hn n) :=
    fun n ↦ step1_trunc_duhamel hα hJ hZ hRep ha hat ht hδ (hRge1 n)
  -- Integrability of limit pairings at times t and a
  have hZt_prod := integrable_pairing_heatKernel (F := fun om ↦ Z om ⟨t, ht_pos, ht⟩) hα hδ hC hc x
    ((continuous_eval_const (⟨t, ht_pos, ht⟩ : Ioc (0 : ℝ) T)).measurable.comp hZ.measurable)
    (hbd ⟨t, ht_pos, ht⟩ hat le_rfl)
  have hZa_prod := integrable_pairing_heatKernel (F := fun om ↦ Z om ⟨a, ha, hat.trans ht⟩)
    hα (by linarith : 0 < t + δ - a) hC hc x
    ((continuous_eval_const (⟨a, ha, hat.trans ht⟩ : Ioc (0 : ℝ) T)).measurable.comp hZ.measurable)
    (hbd ⟨a, ha, hat.trans ht⟩ le_rfl hat)
  have hZt_int : Integrable (fun om ↦
      ∫ y, Z om ⟨t, ht_pos, ht⟩ y * lineHeatKernel α δ (x - y)) μ := hZt_prod.integral_prod_right
  have hZa_int : Integrable (fun om ↦
      ∫ y, Z om ⟨a, ha, hat.trans ht⟩ y * lineHeatKernel α (t + δ - a) (x - y)) μ :=
    hZa_prod.integral_prod_right
  -- Helper: L¹ convergence of ⟨Z_u, χ_{R_n} G_r⟩ → ∫ Z_u G_r as n → ∞
  have hpair_lim : ∀ (u : Ioc (0 : ℝ) T) (hau : a ≤ u.val) (hut : u.val ≤ t) {r : ℝ} (hr : 0 < r)
      (hprod : Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦
        Z om u y * lineHeatKernel α r (x - y)) ((volume : Measure ℝ).prod μ)),
      (∀ n, Integrable (fun om ↦ ∫ y, Z om u y * (cutoffChi (Rseq n) y *
        lineHeatKernel α r (x - y))) μ) ∧
      Tendsto (fun n ↦ ∫ om, |(∫ y, Z om u y * (cutoffChi (Rseq n) y *
        lineHeatKernel α r (x - y))) - ∫ y, Z om u y * lineHeatKernel α r (x - y)| ∂μ)
        atTop (𝓝 0) := fun u hau hut {r} hr hprod ↦ by
    have hprod_n : ∀ n, Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦
        Z om u y * (cutoffChi (Rseq n) y * lineHeatKernel α r (x - y)))
        ((volume : Measure ℝ).prod μ) := fun n ↦ by
      refine hprod.norm.mono' ?_ (.of_forall fun p ↦ ?_)
      · exact (hprod.aestronglyMeasurable.mul
          (((cutoffChi_contDiff (Rseq n)).continuous.measurable.comp
            measurable_fst).aestronglyMeasurable)).congr (.of_forall fun p ↦ by
            dsimp only [Function.uncurry, Pi.mul_apply, Function.comp_apply]; ring)
      · dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          show Z p.2 u p.1 * (cutoffChi (Rseq n) p.1 * lineHeatKernel α r (x - p.1)) =
            cutoffChi (Rseq n) p.1 * (Z p.2 u p.1 * lineHeatKernel α r (x - p.1)) by ring,
          abs_mul, abs_of_nonneg (cutoffChi_nonneg _ _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (cutoffChi_le_one _ _)
    refine ⟨fun n ↦ (hprod_n n).integral_prod_right, ?_⟩
    have hdom_y : Integrable (fun y : ℝ ↦
        √C * (lineHeatKernel α r (x - y) * Real.exp ((c / 2) * |y|))) :=
      (integrable_lineHeatKernel_mul_exp_abs hα hr (c / 2) x).const_mul (√C)
    have htail_tend : Tendsto (fun n ↦ ∫ y : ℝ,
        if Rseq n ≤ |y| then √C * (lineHeatKernel α r (x - y) * Real.exp ((c / 2) * |y|)) else 0)
        atTop (𝓝 0) :=
      tendsto_integral_tail_of_integrable hdom_y fun y ↦
        mul_nonneg (by positivity) (mul_nonneg (lineHeatKernel_nonneg _ _ _) (by positivity))
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) htail_tend
    have hsub_prod := (hprod_n n).sub hprod
    have hcs_y : ∀ y, ∫ om, |Z om u y| ∂μ ≤ √C * Real.exp ((c / 2) * |y|) := fun y ↦ by
      have hle := (integral_abs_le_sqrt_integral_sq (hbd u hau hut y).1).trans
        (Real.sqrt_le_sqrt (hbd u hau hut y).2)
      rw [Real.sqrt_mul hC, show √(Real.exp (c * |y|)) = Real.exp ((c / 2) * |y|) by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring] at hle
      exact hle
    have hae_sub : ∀ᵐ om ∂μ,
        |(∫ y, Z om u y * (cutoffChi (Rseq n) y * lineHeatKernel α r (x - y))) -
          ∫ y, Z om u y * lineHeatKernel α r (x - y)| ≤
        ∫ y, |Z om u y * (cutoffChi (Rseq n) y * lineHeatKernel α r (x - y)) -
          Z om u y * lineHeatKernel α r (x - y)| := by
      filter_upwards [(hprod_n n).prod_left_ae, hprod.prod_left_ae] with om h1 h2
      dsimp only [Function.uncurry] at h1 h2
      rw [← integral_sub h1 h2]; exact abs_integral_le_integral_abs
    have hsub_abs : Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦
        |Z om u y * (cutoffChi (Rseq n) y * lineHeatKernel α r (x - y)) -
          Z om u y * lineHeatKernel α r (x - y)|) ((volume : Measure ℝ).prod μ) :=
      hsub_prod.norm.congr (.of_forall fun p ↦ by simp [Function.uncurry, Real.norm_eq_abs])
    calc ∫ om, |(∫ y, Z om u y * (cutoffChi (Rseq n) y * lineHeatKernel α r (x - y))) -
            ∫ y, Z om u y * lineHeatKernel α r (x - y)| ∂μ
        ≤ ∫ om, (∫ y, |Z om u y * (cutoffChi (Rseq n) y * lineHeatKernel α r (x - y)) -
            Z om u y * lineHeatKernel α r (x - y)|) ∂μ :=
          integral_mono_ae ((hprod_n n).integral_prod_right.sub hprod.integral_prod_right).abs
            hsub_abs.integral_prod_right hae_sub
      _ = ∫ y, ∫ om, |Z om u y * (cutoffChi (Rseq n) y * lineHeatKernel α r (x - y)) -
            Z om u y * lineHeatKernel α r (x - y)| ∂μ :=
          (integral_integral_swap hsub_abs).symm
      _ ≤ ∫ y, if Rseq n ≤ |y| then
            √C * (lineHeatKernel α r (x - y) * Real.exp ((c / 2) * |y|)) else 0 := by
          refine integral_mono hsub_abs.integral_prod_left
            (integrable_tail_ite hdom_y (Rseq n)) fun y ↦ ?_
          by_cases hy : Rseq n ≤ |y|
          · rw [ite_eq_left hy]
            have hpt : ∀ om, |Z om u y * (cutoffChi (Rseq n) y * lineHeatKernel α r (x - y)) -
                Z om u y * lineHeatKernel α r (x - y)| ≤
                |Z om u y| * lineHeatKernel α r (x - y) := fun om ↦ by
              rw [show Z om u y * (cutoffChi (Rseq n) y * lineHeatKernel α r (x - y)) -
                  Z om u y * lineHeatKernel α r (x - y) =
                  Z om u y * ((cutoffChi (Rseq n) y - 1) * lineHeatKernel α r (x - y)) by ring,
                abs_mul, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _), ← mul_assoc]
              have hle1 : |cutoffChi (Rseq n) y - 1| ≤ 1 := by
                rw [abs_le]; constructor <;>
                  linarith [cutoffChi_nonneg (Rseq n) y, cutoffChi_le_one (Rseq n) y]
              calc |Z om u y| * |cutoffChi (Rseq n) y - 1| * lineHeatKernel α r (x - y)
                  ≤ |Z om u y| * 1 * lineHeatKernel α r (x - y) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)) (lineHeatKernel_nonneg _ _ _)
                _ = |Z om u y| * lineHeatKernel α r (x - y) := by ring
            calc ∫ om, |Z om u y * (cutoffChi (Rseq n) y * lineHeatKernel α r (x - y)) -
                    Z om u y * lineHeatKernel α r (x - y)| ∂μ
                ≤ ∫ om, |Z om u y| * lineHeatKernel α r (x - y) ∂μ :=
                  integral_mono ((((hbd u hau hut y).1.integrable one_le_two).mul_const _).sub
                    (((hbd u hau hut y).1.integrable one_le_two).mul_const _)).abs
                    (((hbd u hau hut y).1.integrable one_le_two).abs.mul_const _) hpt
              _ = (∫ om, |Z om u y| ∂μ) * lineHeatKernel α r (x - y) := integral_mul_const _ _
              _ ≤ (√C * Real.exp ((c / 2) * |y|)) * lineHeatKernel α r (x - y) :=
                  mul_le_mul_of_nonneg_right (hcs_y y) (lineHeatKernel_nonneg _ _ _)
              _ = √C * (lineHeatKernel α r (x - y) * Real.exp ((c / 2) * |y|)) := by ring
          · rw [ite_eq_right hy]
            rw [cutoffChi_eq_one_of_abs_le (hRpos n) (le_of_not_ge hy)]
            simp
  have hZt_lim := hpair_lim ⟨t, ht_pos, ht⟩ hat le_rfl hδ hZt_prod
  have hZa_lim := hpair_lim ⟨a, ha, hat.trans ht⟩ le_rfl hat (by linarith) hZa_prod
  -- L¹ convergence of error term ∫_a^t ⟨Z_s, truncHeatErr R_n s⟩ ds → 0
  obtain ⟨Kerr, hKerr_nn, hKerr⟩ := exists_truncHeatErr_bound (x := x) hα ht_pos hδ
  have hErr_lim : (∀ n, Integrable (fun om ↦ ∫ s in a..t, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (truncHeatErr α t δ x (Rseq n) s)) μ) ∧
      Tendsto (fun n ↦ ∫ om, |∫ s in a..t, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (truncHeatErr α t δ x (Rseq n) s)| ∂μ) atTop (𝓝 0) := by
    have hdom_y : Integrable (fun y : ℝ ↦
        Kerr * √C * (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|))) :=
      (integrable_lineHeatKernel_mul_exp_abs hα
        (by positivity : 0 < 2 * (t + δ)) (c / 2) x).const_mul _
    have hprod_err : ∀ n, Integrable (Function.uncurry fun (z : ℝ × ℝ) (om : Ω) ↦
        if h : z.1 ∈ Ioc a t then Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 *
          truncHeatErr α t δ x (Rseq n) z.1 z.2 else 0) (ν.prod μ) := fun n ↦ by
      have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc a t} :=
        measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)
      let cl : ℝ → Ioc (0 : ℝ) T := fun s ↦
        ⟨max a (min t s), ha.trans_le (le_max_left _ _),
          max_le (hat.trans ht) ((min_le_left _ _).trans ht)⟩
      have hcl_m : Measurable cl := by fun_prop
      have hZ_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (cl p.1.1) p.1.2) :=
        (measurable_eval_Ioc_path hZ.measurable).comp
          (((hcl_m.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      have hE_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ truncHeatErr α t δ x (Rseq n) p.1.1 p.1.2) := by
        simp_rw [truncHeatErr_def]
        have hd1m : Measurable (deriv (cutoffChi (Rseq n))) :=
          ((cutoffChi_contDiff (Rseq n)).continuous_deriv (by simp)).measurable
        have hd2m : Measurable (deriv (deriv (cutoffChi (Rseq n)))) := by
          have hcd2 : ContDiff ℝ (2 : ℕ) (cutoffChi (Rseq n)) :=
            (cutoffChi_contDiff (Rseq n)).of_le (by simp)
          have hcd1 : ContDiff ℝ (1 : ℕ) (deriv (cutoffChi (Rseq n))) :=
            (contDiff_succ_iff_deriv.mp hcd2).2.2
          exact (hcd1.continuous_deriv (by simp)).measurable
        have hGm : Measurable (fun p : (ℝ × ℝ) × Ω ↦
            lineHeatKernel α (t + δ - p.1.1) (x - p.1.2)) :=
          (measurable_lineHeatKernel α).comp
            ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
              (measurable_const.sub (measurable_snd.comp measurable_fst)))
        exact measurable_const.mul
          (((hd2m.comp (measurable_snd.comp measurable_fst)).mul hGm).add
            ((measurable_const.mul (hd1m.comp (measurable_snd.comp measurable_fst))).mul
              (((measurable_const.sub (measurable_snd.comp measurable_fst)).div
                (measurable_const.mul
                  (measurable_const.sub (measurable_fst.comp measurable_fst)))).mul
                hGm)))
      have heq_m : (Function.uncurry fun (z : ℝ × ℝ) (om : Ω) ↦
          if h : z.1 ∈ Ioc a t then Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 *
            truncHeatErr α t δ x (Rseq n) z.1 z.2 else 0) =
          fun p ↦ if p.1.1 ∈ Ioc a t then
            Z p.2 (cl p.1.1) p.1.2 * truncHeatErr α t δ x (Rseq n) p.1.1 p.1.2 else 0 := by
        ext p; dsimp only [Function.uncurry]
        by_cases h : p.1.1 ∈ Ioc a t
        · rw [dite_eq_left h, ite_eq_left h]
          have hcl : cl p.1.1 = ⟨p.1.1, ha.trans h.1, h.2.trans ht⟩ := by
            ext; dsimp only [cl]; rw [min_eq_right h.2, max_eq_right h.1.le]
          rw [hcl]
        · rw [dite_eq_right h, ite_eq_right h]
      have hmeas : Measurable (Function.uncurry fun (z : ℝ × ℝ) (om : Ω) ↦
          if h : z.1 ∈ Ioc a t then Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 *
            truncHeatErr α t δ x (Rseq n) z.1 z.2 else 0) := by
        rw [heq_m]; exact (hZ_m.mul hE_m).ite hset measurable_const
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [← hasFiniteIntegral_norm_iff,
      hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ norm_nonneg _)]
      have hlint : ∫⁻ p : (ℝ × ℝ) × Ω, ENNReal.ofReal ‖if h : p.1.1 ∈ Ioc a t then
            Z p.2 ⟨p.1.1, ha.trans h.1, h.2.trans ht⟩ p.1.2 *
              truncHeatErr α t δ x (Rseq n) p.1.1 p.1.2 else 0‖ ∂(ν.prod μ) ≤
          ENNReal.ofReal ((t - a) * ∫ y : ℝ, if Rseq n ≤ |y| then
            Kerr * √C * (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|))
            else 0) := by
        have hmn : AEMeasurable (fun p : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ‖if h : p.1.1 ∈ Ioc a t then
            Z p.2 ⟨p.1.1, ha.trans h.1, h.2.trans ht⟩ p.1.2 *
              truncHeatErr α t δ x (Rseq n) p.1.1 p.1.2 else 0‖) (ν.prod μ) :=
          hmeas.norm.ennreal_ofReal.aemeasurable
        rw [lintegral_prod _ hmn]
        dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
        rw [lintegral_prod _ hmn.lintegral_prod_right']
        have hsy : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
            ∫⁻ om, ENNReal.ofReal ‖if h : s ∈ Ioc a t then
              Z om ⟨s, ha.trans h.1, h.2.trans ht⟩ y *
                truncHeatErr α t δ x (Rseq n) s y else 0‖ ∂μ ≤
            (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal (if Rseq n ≤ |y| then
              Kerr * √C * (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|))
              else 0)) s := fun s _ y ↦ by
          by_cases hs : s ∈ Ioc a t
          · rw [indicator_of_mem hs]
            have hE_bd := hKerr (Rseq n) (hRge1 n) s ⟨ha.le.trans hs.1.le, hs.2⟩ y
            by_cases hy : Rseq n ≤ |y|
            · rw [ite_eq_left hy] at hE_bd ⊢
              have hZ_s := hbd ⟨s, ha.trans hs.1, hs.2.trans ht⟩ hs.1.le hs.2 y
              have hcs : ∫ om, |Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y| ∂μ ≤
                  √C * Real.exp ((c / 2) * |y|) := by
                have hle := (integral_abs_le_sqrt_integral_sq hZ_s.1).trans
                  (Real.sqrt_le_sqrt hZ_s.2)
                rw [Real.sqrt_mul hC, show √(Real.exp (c * |y|)) = Real.exp ((c / 2) * |y|) by
                  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring] at hle
                exact hle
              have hdom_om : ∀ om, ENNReal.ofReal ‖if h : s ∈ Ioc a t then
                    Z om ⟨s, ha.trans h.1, h.2.trans ht⟩ y *
                      truncHeatErr α t δ x (Rseq n) s y else 0‖ ≤
                  ENNReal.ofReal (|Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y| *
                    (Kerr * lineHeatKernel α (2 * (t + δ)) (x - y))) := fun om ↦ by
                rw [dite_eq_left hs, Real.norm_eq_abs, abs_mul]
                exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE_bd (abs_nonneg _))
              calc ∫⁻ om, _ ∂μ
                  ≤ ∫⁻ om, ENNReal.ofReal (|Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y| *
                      (Kerr * lineHeatKernel α (2 * (t + δ)) (x - y))) ∂μ := lintegral_mono hdom_om
                _ = ENNReal.ofReal ((∫ om, |Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y| ∂μ) *
                      (Kerr * lineHeatKernel α (2 * (t + δ)) (x - y))) := by
                    rw [← ofReal_integral_eq_lintegral_ofReal
                      ((hZ_s.1.integrable one_le_two).abs.mul_const _)
                      (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _)
                        (mul_nonneg hKerr_nn (lineHeatKernel_nonneg _ _ _))),
                      integral_mul_const]
                _ ≤ ENNReal.ofReal (Kerr * √C * (lineHeatKernel α (2 * (t + δ)) (x - y) *
                      Real.exp ((c / 2) * |y|))) := by
                    refine ENNReal.ofReal_le_ofReal ?_
                    calc _ ≤ (√C * Real.exp ((c / 2) * |y|)) *
                          (Kerr * lineHeatKernel α (2 * (t + δ)) (x - y)) :=
                        mul_le_mul_of_nonneg_right hcs
                          (mul_nonneg hKerr_nn (lineHeatKernel_nonneg _ _ _))
                      _ = _ := by ring
            · rw [ite_eq_right hy] at hE_bd ⊢
              have h0 : truncHeatErr α t δ x (Rseq n) s y = 0 :=
                abs_eq_zero.mp (le_antisymm hE_bd (abs_nonneg _))
              simp_rw [dite_eq_left hs, h0]; simp
          · rw [indicator_of_notMem hs]; simp_rw [dite_eq_right hs]; simp
        calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, _
            ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal
                (if Rseq n ≤ |y| then Kerr * √C *
                  (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|)) else 0)) s :=
              setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy s hs y
          _ = ENNReal.ofReal ((t - a) * ∫ y : ℝ, if Rseq n ≤ |y| then
                Kerr * √C * (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|))
                else 0) := by
              have hinner : ∀ s : ℝ, ∫⁻ y : ℝ, (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal
                  (if Rseq n ≤ |y| then Kerr * √C *
                    (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|)) else 0)) s =
                  (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal (∫ y : ℝ, if Rseq n ≤ |y| then
                    Kerr * √C * (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|))
                    else 0)) s := fun s ↦ by
                by_cases hs : s ∈ Ioc a t
                · simp_rw [indicator_of_mem hs]
                  rw [← ofReal_integral_eq_lintegral_ofReal
                    (integrable_tail_ite hdom_y (Rseq n))
                    (.of_forall fun y ↦ by
                      dsimp only
                      by_cases h : Rseq n ≤ |y|
                      · rw [ite_eq_left h]
                        exact mul_nonneg (by positivity)
                          (mul_nonneg (lineHeatKernel_nonneg _ _ _) (by positivity))
                      · rw [ite_eq_right h]; exact le_rfl)]
                · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
              simp_rw [hinner]
              rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
                Measure.restrict_apply measurableSet_Ioc,
                inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)),
                Real.volume_Ioc, mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr hat)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    have hEq_om : ∀ n, ∀ᵐ om ∂μ,
        (∫ s in a..t, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
          (truncHeatErr α t δ x (Rseq n) s)) =
        ∫ z, (if h : z.1 ∈ Ioc a t then Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 *
          truncHeatErr α t δ x (Rseq n) z.1 z.2 else 0) ∂ν := fun n ↦ by
      filter_upwards [(hprod_err n).prod_left_ae] with om hom
      rw [intervalIntegral.integral_of_le hat]
      have hprod_om : Integrable (fun z : ℝ × ℝ ↦ if h : z.1 ∈ Ioc a t then
          Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 *
            truncHeatErr α t δ x (Rseq n) z.1 z.2 else 0)
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        simpa only [Function.uncurry, ν, posHalfLineSpaceTimeMeasure_def] using hom
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hprod_om]
      have hset : ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, (if h : s ∈ Ioc a t then
            Z om ⟨s, ha.trans h.1, h.2.trans ht⟩ y * truncHeatErr α t δ x (Rseq n) s y else 0) =
          ∫ s in Ioc a t, lineSpatialPairing
            (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
            (truncHeatErr α t δ x (Rseq n) s) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        congr 1; ext s
        by_cases hs : s ∈ Ioc a t
        · rw [indicator_of_mem (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le) hs),
            indicator_of_mem hs, lineSpatialPairing_def,
            dite_eq_left (show s ∈ Ioc (0 : ℝ) T from ⟨ha.trans hs.1, hs.2.trans ht⟩)]
          congr 1 with y; rw [dite_eq_left hs]
        · rw [indicator_of_notMem hs]
          by_cases h0 : 0 < s
          · rw [indicator_of_mem h0]; simp_rw [dite_eq_right hs]; simp
          · rw [indicator_of_notMem h0]
      exact hset.symm
    refine ⟨fun n ↦ (hprod_err n).integral_prod_right.congr ((hEq_om n).mono fun _ h ↦ h.symm), ?_⟩
    have htail_err : Tendsto (fun n ↦ (t - a) * ∫ y : ℝ, if Rseq n ≤ |y| then
        Kerr * √C * (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|)) else 0)
        atTop (𝓝 0) := by
      simpa using (tendsto_integral_tail_of_integrable hdom_y fun y ↦
        mul_nonneg (by positivity) (mul_nonneg (lineHeatKernel_nonneg _ _ _) (by positivity))
        ).const_mul (t - a)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) htail_err
    have hle1 : ∫ om, |∫ s in a..t, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
          (truncHeatErr α t δ x (Rseq n) s)| ∂μ ≤
        ∫ p : (ℝ × ℝ) × Ω, |if h : p.1.1 ∈ Ioc a t then
          Z p.2 ⟨p.1.1, ha.trans h.1, h.2.trans ht⟩ p.1.2 *
            truncHeatErr α t δ x (Rseq n) p.1.1 p.1.2 else 0| ∂(ν.prod μ) := by
      rw [integral_congr_ae ((hEq_om n).mono fun om h ↦ congrArg abs h)]
      calc ∫ om, |∫ z, (if h : z.1 ∈ Ioc a t then Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 *
              truncHeatErr α t δ x (Rseq n) z.1 z.2 else 0) ∂ν| ∂μ
          ≤ ∫ om, ∫ z, |if h : z.1 ∈ Ioc a t then Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 *
              truncHeatErr α t δ x (Rseq n) z.1 z.2 else 0| ∂ν ∂μ :=
            integral_mono (hprod_err n).integral_prod_right.abs
              (hprod_err n).norm.integral_prod_right fun _ ↦ abs_integral_le_integral_abs
        _ = ∫ p, _ ∂(ν.prod μ) := (integral_prod_symm _ (hprod_err n).norm).symm
    refine hle1.trans ?_
    have hnorm_eq : ∫ p : (ℝ × ℝ) × Ω, |if h : p.1.1 ∈ Ioc a t then
          Z p.2 ⟨p.1.1, ha.trans h.1, h.2.trans ht⟩ p.1.2 *
            truncHeatErr α t δ x (Rseq n) p.1.1 p.1.2 else 0| ∂(ν.prod μ) =
        ∫ z, ∫ om, |if h : z.1 ∈ Ioc a t then
          Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 *
            truncHeatErr α t δ x (Rseq n) z.1 z.2 else 0| ∂μ ∂ν :=
      integral_prod _ (hprod_err n).norm
    rw [hnorm_eq]
    have hof := ofReal_integral_eq_lintegral_ofReal (hprod_err n).norm
      (.of_forall fun _ ↦ abs_nonneg _)
    -- Re-use the same bound directly via integral_prod + integral_mono
    have hleft_int : Integrable (fun z : ℝ × ℝ ↦ ∫ om, |if h : z.1 ∈ Ioc a t then
        Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 *
          truncHeatErr α t δ x (Rseq n) z.1 z.2 else 0| ∂μ)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      simpa only [Function.uncurry, Real.norm_eq_abs, ν, posHalfLineSpaceTimeMeasure_def] using
        (hprod_err n).norm.integral_prod_left
    dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
    rw [integral_prod _ hleft_int]
    have hsy_le : ∀ s ∈ Ioi (0 : ℝ), ∫ y : ℝ, ∫ om, |if h : s ∈ Ioc a t then
          Z om ⟨s, ha.trans h.1, h.2.trans ht⟩ y *
            truncHeatErr α t δ x (Rseq n) s y else 0| ∂μ ≤
        (Ioc a t).indicator (fun _ ↦ ∫ y : ℝ, if Rseq n ≤ |y| then
          Kerr * √C * (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|))
          else 0) s := fun s _ ↦ by
      by_cases hs : s ∈ Ioc a t
      · rw [indicator_of_mem hs]
        refine integral_mono ?_ (integrable_tail_ite hdom_y (Rseq n)) fun y ↦ ?_
        · -- s-slice integrability: either use prod_right_ae or direct domination
          have hE_le : ∀ y, |truncHeatErr α t δ x (Rseq n) s y| ≤
              Kerr * lineHeatKernel α (2 * (t + δ)) (x - y) := fun y ↦ by
            have h := hKerr (Rseq n) (hRge1 n) s ⟨ha.le.trans hs.1.le, hs.2⟩ y
            by_cases hy : Rseq n ≤ |y|
            · rwa [ite_eq_left hy] at h
            · rw [ite_eq_right hy] at h
              exact h.trans (mul_nonneg hKerr_nn (lineHeatKernel_nonneg _ _ _))
          have hslice_meas : AEStronglyMeasurable (fun y : ℝ ↦ ∫ om, |if h : s ∈ Ioc a t then
              Z om ⟨s, ha.trans h.1, h.2.trans ht⟩ y *
                truncHeatErr α t δ x (Rseq n) s y else 0| ∂μ) volume := by
            have hm_y : Measurable (fun p : ℝ × Ω ↦ |Z p.2 ⟨s, ha.trans hs.1, hs.2.trans ht⟩ p.1 *
                truncHeatErr α t δ x (Rseq n) s p.1|) := by
              have hZ_s :
                  Measurable (fun p : ℝ × Ω ↦ Z p.2 ⟨s, ha.trans hs.1, hs.2.trans ht⟩ p.1) := by
                have hm : Measurable ((fun fx : C(ℝ, ℝ) × ℝ ↦ fx.1 fx.2) ∘
                    fun p : ℝ × Ω ↦ (Z p.2 ⟨s, ha.trans hs.1, hs.2.trans ht⟩, p.1)) :=
                  (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
                    ((((continuous_eval_const ⟨s, ha.trans hs.1, hs.2.trans ht⟩).measurable.comp
                      hZ.measurable).comp measurable_snd).prodMk measurable_fst)
                exact hm
              have hE_s : Measurable (fun y : ℝ ↦ truncHeatErr α t δ x (Rseq n) s y) := by
                simp_rw [truncHeatErr_def]
                have hd1m : Measurable (deriv (cutoffChi (Rseq n))) :=
                  ((cutoffChi_contDiff (Rseq n)).continuous_deriv (by simp)).measurable
                have hd2m : Measurable (deriv (deriv (cutoffChi (Rseq n)))) := by
                  have hcd2 : ContDiff ℝ (2 : ℕ) (cutoffChi (Rseq n)) :=
                    (cutoffChi_contDiff (Rseq n)).of_le (by simp)
                  have hcd1 : ContDiff ℝ (1 : ℕ) (deriv (cutoffChi (Rseq n))) :=
                    (contDiff_succ_iff_deriv.mp hcd2).2.2
                  exact (hcd1.continuous_deriv (by simp)).measurable
                have hGm : Measurable (fun y : ℝ ↦ lineHeatKernel α (t + δ - s) (x - y)) :=
                  (measurable_lineHeatKernel α).comp
                    (measurable_const.prodMk (measurable_const.sub measurable_id))
                exact measurable_const.mul ((hd2m.mul hGm).add
                  ((measurable_const.mul hd1m).mul
                    (((measurable_const.sub measurable_id).div measurable_const).mul hGm)))
              exact continuous_abs.measurable.comp (hZ_s.mul (hE_s.comp measurable_fst))
            exact ((hm_y.aestronglyMeasurable
              (μ := (volume : Measure ℝ).prod μ)).integral_prod_right').congr
              (.of_forall fun y ↦ by simp_rw [dite_eq_left hs])
          refine hdom_y.mono' hslice_meas (.of_forall fun y ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
          have hZ_s := hbd ⟨s, ha.trans hs.1, hs.2.trans ht⟩ hs.1.le hs.2 y
          have hcs : ∫ om, |Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y| ∂μ ≤
              √C * Real.exp ((c / 2) * |y|) := by
            have hle := (integral_abs_le_sqrt_integral_sq hZ_s.1).trans
              (Real.sqrt_le_sqrt hZ_s.2)
            rw [Real.sqrt_mul hC, show √(Real.exp (c * |y|)) = Real.exp ((c / 2) * |y|) by
              rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring] at hle
            exact hle
          simp_rw [dite_eq_left hs, abs_mul, integral_mul_const]
          calc (∫ om, |Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y| ∂μ) *
                |truncHeatErr α t δ x (Rseq n) s y|
              ≤ (√C * Real.exp ((c / 2) * |y|)) *
                  (Kerr * lineHeatKernel α (2 * (t + δ)) (x - y)) :=
                mul_le_mul hcs (hE_le y) (abs_nonneg _) (by positivity)
            _ = _ := by ring
        · have hE_bd := hKerr (Rseq n) (hRge1 n) s ⟨ha.le.trans hs.1.le, hs.2⟩ y
          by_cases hy : Rseq n ≤ |y|
          · rw [ite_eq_left hy] at hE_bd ⊢
            have hZ_s := hbd ⟨s, ha.trans hs.1, hs.2.trans ht⟩ hs.1.le hs.2 y
            have hcs : ∫ om, |Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y| ∂μ ≤
                √C * Real.exp ((c / 2) * |y|) := by
              have hle := (integral_abs_le_sqrt_integral_sq hZ_s.1).trans
                (Real.sqrt_le_sqrt hZ_s.2)
              rw [Real.sqrt_mul hC, show √(Real.exp (c * |y|)) = Real.exp ((c / 2) * |y|) by
                rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring] at hle
              exact hle
            simp_rw [dite_eq_left hs, abs_mul, integral_mul_const]
            calc _ ≤ (√C * Real.exp ((c / 2) * |y|)) *
                  (Kerr * lineHeatKernel α (2 * (t + δ)) (x - y)) :=
                mul_le_mul hcs hE_bd (abs_nonneg _) (by positivity)
              _ = _ := by ring
          · rw [ite_eq_right hy] at hE_bd ⊢
            have h0 : truncHeatErr α t δ x (Rseq n) s y = 0 :=
              abs_eq_zero.mp (le_antisymm hE_bd (abs_nonneg _))
            simp_rw [dite_eq_left hs, h0]; simp
      · rw [indicator_of_notMem hs]; simp_rw [dite_eq_right hs]; simp
    calc ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, _
        ≤ ∫ s in Ioi (0 : ℝ), (Ioc a t).indicator (fun _ ↦ ∫ y : ℝ, if Rseq n ≤ |y| then
            Kerr * √C * (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|))
            else 0) s :=
          setIntegral_mono_on hleft_int.integral_prod_left
            ((integrableOn_const (hs := by
              rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
              measurableSet_Ioc).integrableOn
            measurableSet_Ioi hsy_le
      _ = (t - a) * ∫ y : ℝ, if Rseq n ≤ |y| then
            Kerr * √C * (lineHeatKernel α (2 * (t + δ)) (x - y) * Real.exp ((c / 2) * |y|))
            else 0 := by
          rw [setIntegral_indicator measurableSet_Ioc,
            inter_eq_right.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)),
            setIntegral_const, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hat), smul_eq_mul]
  -- L² convergence of Walsh integrands Hn n → H
  have hH_meas : Measurable (Function.uncurry H) := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc a t} :=
      measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)
    let cl : ℝ → Ioc (0 : ℝ) T := fun s ↦
      ⟨max a (min t s), ha.trans_le (le_max_left _ _),
        max_le (hat.trans ht) ((min_le_left _ _).trans ht)⟩
    have hcl_m : Measurable cl := by fun_prop
    have hZ_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (cl p.1.1) p.1.2) :=
      (measurable_eval_Ioc_path hZ.measurable).comp
        (((hcl_m.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hK_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ lineHeatKernel α (t + δ - p.1.1) (x - p.1.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
          (measurable_const.sub (measurable_snd.comp measurable_fst)))
    have heq : Function.uncurry H = fun p ↦ if p.1.1 ∈ Ioc a t then
        lam * Z p.2 (cl p.1.1) p.1.2 * lineHeatKernel α (t + δ - p.1.1) (x - p.1.2) else 0 := by
      ext p; dsimp only [Function.uncurry, H]
      by_cases h : p.1.1 ∈ Ioc a t
      · rw [dite_eq_left h, ite_eq_left h]
        have hcl : cl p.1.1 = ⟨p.1.1, ha.trans h.1, h.2.trans ht⟩ := by
          ext; dsimp only [cl]; rw [min_eq_right h.2, max_eq_right h.1.le]
        rw [hcl]
      · rw [dite_eq_right h, ite_eq_right h]
    rw [heq]; exact ((measurable_const.mul hZ_m).mul hK_m).ite hset measurable_const
  let cG2 : ℝ := √((t + δ) / (4 * Real.pi * α)) / δ
  have hcG2_nn : 0 ≤ cG2 := by positivity
  have hdom_sq_y : Integrable (fun y : ℝ ↦
      lam ^ 2 * C * cG2 * (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|))) :=
    (integrable_lineHeatKernel_mul_exp_abs hα (by positivity : 0 < (t + δ) / 2) c x).const_mul _
  have hH_lp : MemLp (Function.uncurry H) 2 (ν.prod μ) := by
    have hlint : ∫⁻ p, ENNReal.ofReal ((H p.1 p.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal ((t - a) * ∫ y : ℝ, lam ^ 2 * C * cG2 *
          (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|))) := by
      have hm_sq : AEMeasurable (fun p : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ((H p.1 p.2) ^ 2))
          (ν.prod μ) := (ENNReal.measurable_ofReal.comp (hH_meas.pow_const 2)).aemeasurable
      rw [lintegral_prod _ hm_sq]
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
      rw [lintegral_prod _ hm_sq.lintegral_prod_right']
      have hsy : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((H (s, y) om) ^ 2) ∂μ ≤
            (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal (lam ^ 2 * C * cG2 *
              (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|)))) s := fun s _ y ↦ by
        by_cases hs : s ∈ Ioc a t
        · rw [indicator_of_mem hs]
          have hZ_s := hbd ⟨s, ha.trans hs.1, hs.2.trans ht⟩ hs.1.le hs.2 y
          have hK2 := lineHeatKernel_sq_le_half (r := t + δ - s) (r₁ := t + δ)
            hα hδ (by linarith [hs.2]) (by linarith [ha.trans hs.1]) (x - y)
          have hsq : (fun om ↦ (H (s, y) om) ^ 2) = fun om ↦
              (lam ^ 2 * lineHeatKernel α (t + δ - s) (x - y) ^ 2) *
                (Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y) ^ 2 := by
            ext om; dsimp only [H]; rw [dite_eq_left hs]; ring
          rw [← ofReal_integral_eq_lintegral_ofReal
            (by rw [hsq]; exact hZ_s.1.integrable_sq.const_mul _)
            (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          calc lam ^ 2 * lineHeatKernel α (t + δ - s) (x - y) ^ 2 *
                  ∫ om, (Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y) ^ 2 ∂μ
              ≤ lam ^ 2 * (cG2 * lineHeatKernel α ((t + δ) / 2) (x - y)) *
                  (C * Real.exp (c * |y|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hK2 (sq_nonneg _)) hZ_s.2
                  (integral_nonneg fun _ ↦ sq_nonneg _)
                  (mul_nonneg (sq_nonneg _) (mul_nonneg hcG2_nn (lineHeatKernel_nonneg _ _ _)))
            _ = _ := by ring
        · rw [indicator_of_notMem hs]; simp_rw [H, dite_eq_right hs]; simp
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, _
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal
              (lam ^ 2 * C * cG2 *
                (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|)))) s :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy s hs y
        _ = ENNReal.ofReal ((t - a) * ∫ y : ℝ, lam ^ 2 * C * cG2 *
              (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|))) := by
            have hinner : ∀ s, ∫⁻ y : ℝ, (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal
                (lam ^ 2 * C * cG2 *
                  (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|)))) s =
                (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal (∫ y : ℝ, lam ^ 2 * C * cG2 *
                  (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|)))) s := fun s ↦ by
              by_cases hs : s ∈ Ioc a t
              · simp_rw [indicator_of_mem hs]
                rw [← ofReal_integral_eq_lintegral_ofReal hdom_sq_y
                  (.of_forall fun _ ↦ mul_nonneg (by positivity)
                    (mul_nonneg (lineHeatKernel_nonneg _ _ _) (by positivity)))]
              · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
            simp_rw [hinner]
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
              Measure.restrict_apply measurableSet_Ioc,
              inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)),
              Real.volume_Ioc, mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr hat)]
    exact memLp_two_of_lintegral_sq_le hH_meas.aestronglyMeasurable
      (hlint.trans_lt ENNReal.ofReal_lt_top)
  have hHn_tend : Tendsto (fun n ↦ ∫ p, (Hn n p.1 p.2 - H p.1 p.2) ^ 2 ∂(ν.prod μ))
      atTop (𝓝 0) := by
    have htail_sq : Tendsto (fun n ↦ (t - a) * ∫ y : ℝ, if Rseq n ≤ |y| then
        lam ^ 2 * C * cG2 * (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|)) else 0)
        atTop (𝓝 0) := by
      simpa using (tendsto_integral_tail_of_integrable hdom_sq_y fun y ↦
        mul_nonneg (by positivity) (mul_nonneg (lineHeatKernel_nonneg _ _ _) (by positivity))
        ).const_mul (t - a)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) htail_sq
    have hdiff_lp := (hstep1 n).1.memLp.sub hH_lp
    have hlint : ∫⁻ p, ENNReal.ofReal ((Hn n p.1 p.2 - H p.1 p.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal ((t - a) * ∫ y : ℝ, if Rseq n ≤ |y| then
          lam ^ 2 * C * cG2 * (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|))
          else 0) := by
      have hm_sq : AEMeasurable (fun p : (ℝ × ℝ) × Ω ↦
          ENNReal.ofReal ((Hn n p.1 p.2 - H p.1 p.2) ^ 2)) (ν.prod μ) :=
        ((hdiff_lp.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal).congr
          (.of_forall fun p ↦ by simp [Function.uncurry])
      rw [lintegral_prod _ hm_sq]
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
      rw [lintegral_prod _ hm_sq.lintegral_prod_right']
      have hsy : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((Hn n (s, y) om - H (s, y) om) ^ 2) ∂μ ≤
            (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal (if Rseq n ≤ |y| then
              lam ^ 2 * C * cG2 * (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|))
              else 0)) s := fun s _ y ↦ by
        by_cases hs : s ∈ Ioc a t
        · rw [indicator_of_mem hs]
          by_cases hy : Rseq n ≤ |y|
          · rw [ite_eq_left hy]
            have hZ_s := hbd ⟨s, ha.trans hs.1, hs.2.trans ht⟩ hs.1.le hs.2 y
            have hK2 := lineHeatKernel_sq_le_half (r := t + δ - s) (r₁ := t + δ)
              hα hδ (by linarith [hs.2]) (by linarith [ha.trans hs.1]) (x - y)
            have hchi_sq : (cutoffChi (Rseq n) y - 1) ^ 2 ≤ 1 := by
              have h1 : |cutoffChi (Rseq n) y - 1| ≤ 1 := by
                rw [abs_le]; constructor <;>
                  linarith [cutoffChi_nonneg (Rseq n) y, cutoffChi_le_one (Rseq n) y]
              rw [← sq_abs]; nlinarith [abs_nonneg (cutoffChi (Rseq n) y - 1)]
            have hsq : (fun om ↦ (Hn n (s, y) om - H (s, y) om) ^ 2) = fun om ↦
                (lam ^ 2 * (cutoffChi (Rseq n) y - 1) ^ 2 *
                  lineHeatKernel α (t + δ - s) (x - y) ^ 2) *
                  (Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y) ^ 2 := by
              ext om; dsimp only [Hn, H]
              rw [dite_eq_left hs, dite_eq_left hs, truncHeatPhi_def]; ring
            rw [← ofReal_integral_eq_lintegral_ofReal
              (by rw [hsq]; exact hZ_s.1.integrable_sq.const_mul _)
              (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (lam ^ 2 * (cutoffChi (Rseq n) y - 1) ^ 2 *
                    lineHeatKernel α (t + δ - s) (x - y) ^ 2) *
                    ∫ om, (Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y) ^ 2 ∂μ
                ≤ (lam ^ 2 * 1 * (cG2 * lineHeatKernel α ((t + δ) / 2) (x - y))) *
                    (C * Real.exp (c * |y|)) :=
                  mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hchi_sq (sq_nonneg _))
                    hK2 (sq_nonneg _) (by positivity)) hZ_s.2
                    (integral_nonneg fun _ ↦ sq_nonneg _)
                    (mul_nonneg (mul_nonneg (sq_nonneg _) zero_le_one)
                      (mul_nonneg hcG2_nn (lineHeatKernel_nonneg _ _ _)))
              _ = _ := by ring
          · rw [ite_eq_right hy]
            have h0 : ∀ om, (Hn n (s, y) om - H (s, y) om) ^ 2 = 0 := fun om ↦ by
              dsimp only [Hn, H]
              rw [dite_eq_left hs, dite_eq_left hs, truncHeatPhi_def,
                cutoffChi_eq_one_of_abs_le (hRpos n) (le_of_not_ge hy), one_mul, sub_self,
                zero_pow two_ne_zero]
            simp [h0]
        · rw [indicator_of_notMem hs]; simp_rw [Hn, H, dite_eq_right hs]; simp
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, _
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal
              (if Rseq n ≤ |y| then lam ^ 2 * C * cG2 *
                (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|)) else 0)) s :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy s hs y
        _ = ENNReal.ofReal ((t - a) * ∫ y : ℝ, if Rseq n ≤ |y| then
              lam ^ 2 * C * cG2 * (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|))
              else 0) := by
            have hinner : ∀ s, ∫⁻ y : ℝ, (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal
                (if Rseq n ≤ |y| then lam ^ 2 * C * cG2 *
                  (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|)) else 0)) s =
                (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal (∫ y : ℝ, if Rseq n ≤ |y| then
                  lam ^ 2 * C * cG2 * (lineHeatKernel α ((t + δ) / 2) (x - y) * Real.exp (c * |y|))
                  else 0)) s := fun s ↦ by
              by_cases hs : s ∈ Ioc a t
              · simp_rw [indicator_of_mem hs]
                rw [← ofReal_integral_eq_lintegral_ofReal
                  (integrable_tail_ite hdom_sq_y (Rseq n))
                  (.of_forall fun y ↦ by
                    dsimp only
                    by_cases h : Rseq n ≤ |y|
                    · rw [ite_eq_left h]
                      exact mul_nonneg (by positivity)
                        (mul_nonneg (lineHeatKernel_nonneg _ _ _) (by positivity))
                    · rw [ite_eq_right h]; exact le_rfl)]
              · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
            simp_rw [hinner]
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
              Measure.restrict_apply measurableSet_Ioc,
              inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)),
              Real.volume_Ioc, mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr hat)]
    have hof := ofReal_integral_eq_lintegral_ofReal hdiff_lp.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr hat)
      (integral_nonneg fun y ↦ by
        by_cases h : Rseq n ≤ |y|
        · rw [ite_eq_left h]
          exact mul_nonneg (by positivity)
            (mul_nonneg (lineHeatKernel_nonneg _ _ _) (by positivity))
        · rw [ite_eq_right h]; exact le_rfl))).mp
      (hof.symm ▸ hlint)
  have hH_pred : IsLinePredictableWalshIntegrand μ ℱ T H :=
    isLinePredictableWalshIntegrand_of_tendsto_L2 (fun n ↦ (hstep1 n).1) hH_lp hHn_tend
  have hJH_L1 : Tendsto (fun n ↦ ∫ om, |J (Hn n) om - J H om| ∂μ) atTop (𝓝 0) :=
    tendsto_L1_of_tendsto_L2 (fun n ↦ (hJ.isometry _ (hstep1 n).1).1.sub (hJ.isometry _ hH_pred).1)
      (hJ.tendsto_L2 (fun n ↦ (hstep1 n).1) hH_pred hHn_tend)
  -- Conclude via ae_eq_of_tendsto_L1
  refine ⟨hH_pred, hZt_int, hZa_int, ?_⟩
  let fn : ℕ → Ω → ℝ := fun n om ↦
    lineSpatialPairing (Z om ⟨t, ht_pos, ht⟩) (truncHeatPhi α t δ x (Rseq n) t) -
    lineSpatialPairing (Z om ⟨a, ha, hat.trans ht⟩) (truncHeatPhi α t δ x (Rseq n) a) -
    ∫ s in a..t, lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatErr α t δ x (Rseq n) s)
  let X : Ω → ℝ := fun om ↦
    (∫ y, Z om ⟨t, ht_pos, ht⟩ y * lineHeatKernel α δ (x - y)) -
    ∫ y, Z om ⟨a, ha, hat.trans ht⟩ y * lineHeatKernel α (t + δ - a) (x - y)
  have hfn_int : ∀ n, Integrable (fn n) μ := fun n ↦ by
    have h1 : Integrable (fun om ↦ lineSpatialPairing (Z om ⟨t, ht_pos, ht⟩)
        (truncHeatPhi α t δ x (Rseq n) t)) μ := by
      simpa only [lineSpatialPairing_def, truncHeatPhi_def, add_sub_cancel_left] using hZt_lim.1 n
    have h2 : Integrable (fun om ↦ lineSpatialPairing (Z om ⟨a, ha, hat.trans ht⟩)
        (truncHeatPhi α t δ x (Rseq n) a)) μ := by
      simpa only [lineSpatialPairing_def, truncHeatPhi_def] using hZa_lim.1 n
    exact (h1.sub h2).sub (hErr_lim.1 n)
  have hfn_tend : Tendsto (fun n ↦ ∫ om, |fn n om - X om| ∂μ) atTop (𝓝 0) := by
    have hsum_tend := ((hZt_lim.2.add hZa_lim.2).add hErr_lim.2)
    rw [add_zero, add_zero] at hsum_tend
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hsum_tend
    have hi1 : Integrable (fun om ↦ |(∫ y, Z om ⟨t, ht_pos, ht⟩ y *
        (cutoffChi (Rseq n) y * lineHeatKernel α δ (x - y))) -
        ∫ y, Z om ⟨t, ht_pos, ht⟩ y * lineHeatKernel α δ (x - y)|) μ :=
      ((hZt_lim.1 n).sub hZt_int).abs
    have hi2 : Integrable (fun om ↦ |(∫ y, Z om ⟨a, ha, hat.trans ht⟩ y *
        (cutoffChi (Rseq n) y * lineHeatKernel α (t + δ - a) (x - y))) -
        ∫ y, Z om ⟨a, ha, hat.trans ht⟩ y * lineHeatKernel α (t + δ - a) (x - y)|) μ :=
      ((hZa_lim.1 n).sub hZa_int).abs
    have hi3 : Integrable (fun om ↦ |∫ s in a..t, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (truncHeatErr α t δ x (Rseq n) s)|) μ := (hErr_lim.1 n).abs
    have hi12 : Integrable (fun om ↦
        |(∫ y, Z om ⟨t, ht_pos, ht⟩ y * (cutoffChi (Rseq n) y * lineHeatKernel α δ (x - y))) -
          ∫ y, Z om ⟨t, ht_pos, ht⟩ y * lineHeatKernel α δ (x - y)| +
        |(∫ y, Z om ⟨a, ha, hat.trans ht⟩ y *
          (cutoffChi (Rseq n) y * lineHeatKernel α (t + δ - a) (x - y))) -
          ∫ y, Z om ⟨a, ha, hat.trans ht⟩ y * lineHeatKernel α (t + δ - a) (x - y)|) μ :=
      hi1.add hi2
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
    refine integral_mono ((hfn_int n).sub (hZt_int.sub hZa_int)).abs (hi12.add hi3) fun om ↦ ?_
    dsimp only [fn, X]
    rw [lineSpatialPairing_def (Z om ⟨t, ht_pos, ht⟩),
      lineSpatialPairing_def (Z om ⟨a, ha, hat.trans ht⟩)]
    simp only [truncHeatPhi_def, add_sub_cancel_left]
    set A1 := ∫ y, Z om ⟨t, ht_pos, ht⟩ y * (cutoffChi (Rseq n) y * lineHeatKernel α δ (x - y))
    set A2 := ∫ y, Z om ⟨t, ht_pos, ht⟩ y * lineHeatKernel α δ (x - y)
    set B1 := ∫ y, Z om ⟨a, ha, hat.trans ht⟩ y *
      (cutoffChi (Rseq n) y * lineHeatKernel α (t + δ - a) (x - y))
    set B2 := ∫ y, Z om ⟨a, ha, hat.trans ht⟩ y * lineHeatKernel α (t + δ - a) (x - y)
    set E := ∫ s in a..t, lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatErr α t δ x (Rseq n) s)
    have hsplit : A1 - B1 - E - (A2 - B2) = ((A1 - A2) + (B2 - B1)) + (-E) := by ring
    rw [hsplit]
    calc |((A1 - A2) + (B2 - B1)) + (-E)|
        ≤ |(A1 - A2) + (B2 - B1)| + |-E| := abs_add_le _ _
      _ ≤ (|A1 - A2| + |B2 - B1|) + |E| := by
          rw [abs_neg]; exact add_le_add (abs_add_le _ _) le_rfl
      _ = |A1 - A2| + |B1 - B2| + |E| := by rw [abs_sub_comm B2 B1]
  exact ae_eq_of_tendsto_L1 (fun n ↦ (hstep1 n).2)
    (fun n ↦ ((hfn_int n).sub (hZt_int.sub hZa_int)).abs)
    (fun n ↦ (((hJ.isometry _ (hstep1 n).1).1.sub (hJ.isometry _ hH_pred).1).integrable
      one_le_two).abs)
    (((hZt_int.sub hZa_int).sub ((hJ.isometry _ hH_pred).1.integrable one_le_two)).abs)
    hfn_tend hJH_L1


end Step2FullLineDuhamel

end ProbabilityTheory
